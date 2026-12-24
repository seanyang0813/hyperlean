//! Integration tests for persistent BLAKE3 disk caching (`--cache-dir`),
//! streaming target-cone partial verification (`--only`, `--slice-out`), and
//! bounded-RAM partitioned whole-file verification (`--low-ram`).

use hyperlean::core::Kernel;
use hyperlean::inc::disk_cache::{check_with_disk_cache, DiskCache};
use hyperlean::inc::low_ram::{verify_low_ram, verify_only_targets};
use std::fs;
use std::path::PathBuf;

const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"test","version":"4.36.0"}}}"#;

/// Build a self-contained export with `Eq`, `Nat`, `def helper`, `thm lemma1`, `thm lemma2`
/// (depending on `lemma1` + `helper`), plus an independent `def other_def` & `thm other_thm`.
fn build_fixture(
    helper_body_nat: &str,
    lemma1_alt_proof: bool,
    tamper_lemma2: bool,
    tamper_other_thm: bool,
) -> String {
    let mut lines: Vec<String> = vec![
        META.to_string(),
        // Names
        r#"{"in":1,"str":{"pre":0,"str":"u"}}"#.to_string(),
        r#"{"in":2,"str":{"pre":0,"str":"Nat"}}"#.to_string(),
        r#"{"in":3,"str":{"pre":2,"str":"zero"}}"#.to_string(),
        r#"{"in":4,"str":{"pre":2,"str":"succ"}}"#.to_string(),
        r#"{"in":5,"str":{"pre":2,"str":"rec"}}"#.to_string(),
        r#"{"in":6,"str":{"pre":0,"str":"Eq"}}"#.to_string(),
        r#"{"in":7,"str":{"pre":6,"str":"refl"}}"#.to_string(),
        r#"{"in":8,"str":{"pre":6,"str":"rec"}}"#.to_string(),
        r#"{"in":9,"str":{"pre":0,"str":"a"}}"#.to_string(),
        r#"{"in":10,"str":{"pre":0,"str":"x"}}"#.to_string(),
        r#"{"in":11,"str":{"pre":0,"str":"motive"}}"#.to_string(),
        r#"{"in":12,"str":{"pre":0,"str":"h"}}"#.to_string(),
        r#"{"in":13,"str":{"pre":0,"str":"t"}}"#.to_string(),
        r#"{"in":14,"str":{"pre":0,"str":"helper"}}"#.to_string(),
        r#"{"in":15,"str":{"pre":0,"str":"lemma1"}}"#.to_string(),
        r#"{"in":16,"str":{"pre":0,"str":"lemma2"}}"#.to_string(),
        r#"{"in":17,"str":{"pre":0,"str":"other_def"}}"#.to_string(),
        r#"{"in":18,"str":{"pre":0,"str":"other_thm"}}"#.to_string(),
        r#"{"in":19,"str":{"pre":0,"str":"zero_case"}}"#.to_string(),
        r#"{"in":20,"str":{"pre":0,"str":"succ_case"}}"#.to_string(),
        r#"{"in":21,"str":{"pre":0,"str":"ih"}}"#.to_string(),
        r#"{"in":22,"str":{"pre":0,"str":"v"}}"#.to_string(),
        // Levels: 0=Zero, 1=Succ(0)=1, 2=Param(u), 3=Param(v)
        r#"{"il":1,"succ":0}"#.to_string(),
        r#"{"il":2,"param":1}"#.to_string(),
        r#"{"il":3,"param":22}"#.to_string(),
        // Basic exprs
        r#"{"ie":0,"sort":0}"#.to_string(),        // Prop
        r#"{"ie":1,"sort":1}"#.to_string(),        // Type 0
        r#"{"ie":2,"sort":2}"#.to_string(),        // Sort u
        r#"{"ie":3,"sort":3}"#.to_string(),        // Sort v
        r#"{"ie":4,"bvar":0}"#.to_string(),
        r#"{"ie":5,"bvar":1}"#.to_string(),
        r#"{"ie":6,"bvar":2}"#.to_string(),
        r#"{"ie":7,"bvar":3}"#.to_string(),
        r#"{"ie":8,"bvar":4}"#.to_string(),
        r#"{"ie":9,"bvar":5}"#.to_string(),
        // Eq.{u}
        r#"{"ie":10,"const":{"name":6,"us":[2]}}"#.to_string(),
        r#"{"ie":11,"const":{"name":7,"us":[2]}}"#.to_string(),
        // Eq type: ∀ (a : Sort u) (x : a) (x : a), Prop
        r#"{"ie":12,"forallE":{"name":10,"type":5,"body":0,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":13,"forallE":{"name":10,"type":4,"body":12,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":14,"forallE":{"name":9,"type":2,"body":13,"binderInfo":"default"}}"#.to_string(),
        // Eq.refl type: ∀ (a : Sort u) (x : a), Eq.{u} a x x
        r#"{"ie":15,"app":{"fn":10,"arg":5}}"#.to_string(),
        r#"{"ie":16,"app":{"fn":15,"arg":4}}"#.to_string(),
        r#"{"ie":17,"app":{"fn":16,"arg":4}}"#.to_string(),
        r#"{"ie":18,"forallE":{"name":10,"type":4,"body":17,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":19,"forallE":{"name":9,"type":2,"body":18,"binderInfo":"default"}}"#.to_string(),
        // Eq.rec.{v, u}: ∀ (a : Sort u) (x : a) (motive : ∀ (y : a), Eq a x y -> Sort v) (h : motive x (Eq.refl a x)) (y : a) (t : Eq a x y), motive y t
        r#"{"ie":20,"app":{"fn":10,"arg":6}}"#.to_string(),
        r#"{"ie":21,"app":{"fn":20,"arg":5}}"#.to_string(),
        r#"{"ie":22,"app":{"fn":21,"arg":4}}"#.to_string(),
        r#"{"ie":23,"forallE":{"name":13,"type":22,"body":3,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":24,"forallE":{"name":10,"type":5,"body":23,"binderInfo":"default"}}"#.to_string(), // motive_ty
        r#"{"ie":25,"app":{"fn":11,"arg":6}}"#.to_string(),
        r#"{"ie":26,"app":{"fn":25,"arg":5}}"#.to_string(),
        r#"{"ie":27,"app":{"fn":4,"arg":5}}"#.to_string(),
        r#"{"ie":28,"app":{"fn":27,"arg":26}}"#.to_string(), // h_ty
        r#"{"ie":29,"app":{"fn":10,"arg":8}}"#.to_string(),
        r#"{"ie":30,"app":{"fn":29,"arg":7}}"#.to_string(),
        r#"{"ie":31,"app":{"fn":30,"arg":4}}"#.to_string(), // Eq a x y (under a,x,m,h,y)
        r#"{"ie":32,"app":{"fn":7,"arg":5}}"#.to_string(),
        r#"{"ie":33,"app":{"fn":32,"arg":4}}"#.to_string(), // motive y t
        r#"{"ie":34,"forallE":{"name":13,"type":31,"body":33,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":35,"forallE":{"name":10,"type":7,"body":34,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":36,"forallE":{"name":12,"type":28,"body":35,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":37,"forallE":{"name":11,"type":24,"body":36,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":38,"forallE":{"name":10,"type":4,"body":37,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":39,"forallE":{"name":9,"type":2,"body":38,"binderInfo":"default"}}"#.to_string(),
        // Eq.rec rule rhs: fun a x m h => h
        r#"{"ie":40,"lam":{"name":12,"type":28,"body":4,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":41,"lam":{"name":11,"type":24,"body":40,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":42,"lam":{"name":10,"type":4,"body":41,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":43,"lam":{"name":9,"type":2,"body":42,"binderInfo":"default"}}"#.to_string(),
        r#"{"inductive":{"types":[{"name":6,"levelParams":[1],"type":14,"numParams":2,"numIndices":1,"all":[6],"ctors":[7],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}],"ctors":[{"name":7,"levelParams":[1],"type":19,"induct":6,"cidx":0,"numParams":2,"numFields":0}],"recs":[{"name":8,"levelParams":[22,1],"type":39,"all":[6],"numParams":2,"numIndices":1,"numMotives":1,"numMinors":1,"rules":[{"ctor":7,"nfields":0,"rhs":43}],"k":true}]}}"#.to_string(),
        // Nat inductive
        r#"{"ie":50,"const":{"name":2,"us":[]}}"#.to_string(),
        r#"{"ie":51,"const":{"name":3,"us":[]}}"#.to_string(),
        r#"{"ie":52,"const":{"name":4,"us":[]}}"#.to_string(),
        r#"{"ie":53,"forallE":{"name":10,"type":50,"body":50,"binderInfo":"default"}}"#.to_string(), // Nat -> Nat
        // Nat.rec.{u}
        r#"{"ie":54,"forallE":{"name":13,"type":50,"body":2,"binderInfo":"default"}}"#.to_string(), // motive : Nat -> Sort u
        r#"{"ie":55,"app":{"fn":4,"arg":51}}"#.to_string(), // motive zero
        r#"{"ie":56,"app":{"fn":52,"arg":5}}"#.to_string(), // succ n
        r#"{"ie":57,"app":{"fn":7,"arg":56}}"#.to_string(), // motive (succ n)
        r#"{"ie":58,"app":{"fn":6,"arg":4}}"#.to_string(),  // motive n
        r#"{"ie":59,"forallE":{"name":21,"type":58,"body":57,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":60,"forallE":{"name":10,"type":50,"body":59,"binderInfo":"default"}}"#.to_string(), // succ_case
        r#"{"ie":61,"app":{"fn":7,"arg":4}}"#.to_string(), // motive t
        r#"{"ie":62,"forallE":{"name":13,"type":50,"body":61,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":63,"forallE":{"name":20,"type":60,"body":62,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":64,"forallE":{"name":19,"type":55,"body":63,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":65,"forallE":{"name":11,"type":54,"body":64,"binderInfo":"default"}}"#.to_string(),
        // zero rule rhs: fun m z s => z
        r#"{"ie":66,"lam":{"name":20,"type":60,"body":5,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":67,"lam":{"name":19,"type":55,"body":66,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":68,"lam":{"name":11,"type":54,"body":67,"binderInfo":"default"}}"#.to_string(),
        // succ rule rhs: fun m z s n => s n (Nat.rec m z s n)
        r#"{"ie":69,"const":{"name":5,"us":[2]}}"#.to_string(),
        r#"{"ie":70,"app":{"fn":69,"arg":7}}"#.to_string(),
        r#"{"ie":71,"app":{"fn":70,"arg":6}}"#.to_string(),
        r#"{"ie":72,"app":{"fn":71,"arg":5}}"#.to_string(),
        r#"{"ie":73,"app":{"fn":72,"arg":4}}"#.to_string(),
        r#"{"ie":74,"app":{"fn":5,"arg":4}}"#.to_string(),
        r#"{"ie":75,"app":{"fn":74,"arg":73}}"#.to_string(),
        r#"{"ie":76,"lam":{"name":10,"type":50,"body":75,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":77,"lam":{"name":20,"type":60,"body":76,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":78,"lam":{"name":19,"type":55,"body":77,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":79,"lam":{"name":11,"type":54,"body":78,"binderInfo":"default"}}"#.to_string(),
        r#"{"inductive":{"types":[{"name":2,"levelParams":[],"type":1,"numParams":0,"numIndices":0,"all":[2],"ctors":[3,4],"numNested":0,"isRec":true,"isUnsafe":false,"isReflexive":false}],"ctors":[{"name":3,"levelParams":[],"type":50,"induct":2,"cidx":0,"numParams":0,"numFields":0},{"name":4,"levelParams":[],"type":53,"induct":2,"cidx":1,"numParams":0,"numFields":1}],"recs":[{"name":5,"levelParams":[1],"type":65,"all":[2],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":2,"rules":[{"ctor":3,"nfields":0,"rhs":68},{"ctor":4,"nfields":1,"rhs":79}],"k":false}]}}"#.to_string(),
        // Eq.{1}, Eq.refl.{1}
        r#"{"ie":80,"const":{"name":6,"us":[1]}}"#.to_string(),
        r#"{"ie":81,"const":{"name":7,"us":[1]}}"#.to_string(),
        // helper : Nat := <helper_body_nat>
        format!(r#"{{"ie":82,"natVal":"{helper_body_nat}"}}"#),
        r#"{"def":{"name":14,"levelParams":[],"type":50,"value":82,"hints":{"regular":1}}}"#.to_string(),
        // helper const
        r#"{"ie":83,"const":{"name":14,"us":[]}}"#.to_string(),
        // lemma1 : Eq Nat helper helper
        r#"{"ie":84,"app":{"fn":80,"arg":50}}"#.to_string(),
        r#"{"ie":85,"app":{"fn":84,"arg":83}}"#.to_string(),
        r#"{"ie":86,"app":{"fn":85,"arg":83}}"#.to_string(),
        r#"{"ie":87,"app":{"fn":81,"arg":50}}"#.to_string(),
        r#"{"ie":88,"app":{"fn":87,"arg":83}}"#.to_string(), // Eq.refl Nat helper
        // Alternative proof of lemma1: (fun x : Nat => Eq.refl Nat x) helper (different body, same sig!)
        r#"{"ie":89,"app":{"fn":87,"arg":4}}"#.to_string(),
        r#"{"ie":90,"lam":{"name":10,"type":50,"body":89,"binderInfo":"default"}}"#.to_string(),
        r#"{"ie":91,"app":{"fn":90,"arg":83}}"#.to_string(),
        format!(
            r#"{{"thm":{{"name":15,"levelParams":[],"type":86,"value":{}}}}}"#,
            if lemma1_alt_proof { 91 } else { 88 }
        ),
        // lemma2 : Eq Nat helper helper := (fun (_ : Eq Nat helper helper) => Eq.refl Nat helper) lemma1
        // Depends on BOTH `helper` (Def) and `lemma1` (Thm)!
        r#"{"ie":92,"const":{"name":15,"us":[]}}"#.to_string(),
        r#"{"ie":93,"natVal":"999"}"#.to_string(),
        r#"{"ie":94,"app":{"fn":87,"arg":93}}"#.to_string(), // Eq.refl Nat 999 (wrong if helper != 999!)
        format!(
            r#"{{"ie":95,"lam":{{"name":12,"type":86,"body":{},"binderInfo":"default"}}}}"#,
            if tamper_lemma2 { 94 } else { 88 }
        ),
        r#"{"ie":96,"app":{"fn":95,"arg":92}}"#.to_string(),
        r#"{"thm":{"name":16,"levelParams":[],"type":86,"value":96}}"#.to_string(),
        // Independent branch: other_def := 7, other_thm : Eq Nat other_def 7
        r#"{"ie":97,"natVal":"7"}"#.to_string(),
        r#"{"def":{"name":17,"levelParams":[],"type":50,"value":97,"hints":{"regular":1}}}"#.to_string(),
        r#"{"ie":98,"const":{"name":17,"us":[]}}"#.to_string(),
        r#"{"ie":99,"app":{"fn":84,"arg":98}}"#.to_string(),
        r#"{"ie":100,"app":{"fn":99,"arg":97}}"#.to_string(), // Eq Nat other_def 7
        r#"{"ie":101,"app":{"fn":87,"arg":97}}"#.to_string(), // Eq.refl Nat 7
        format!(
            r#"{{"thm":{{"name":18,"levelParams":[],"type":100,"value":{}}}}}"#,
            if tamper_other_thm { 94 } else { 101 }
        ),
    ];
    lines.push(String::new());
    lines.join("\n")
}

fn temp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "hyperlean_inc_test_{}_{}",
        label,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn disk_cache_cold_warm_early_cutoff_invalidation_and_tamper() {
    let dir = temp_dir("disk_cache");
    let v1 = build_fixture("42", false, false, false);

    // 1. Cold run: 0 cache hits, all decls checked, cache saved on disk.
    let (res1, st1) = check_with_disk_cache(v1.as_bytes(), &dir, 1, None, None);
    assert!(res1.is_ok(), "cold run failed: {:?}", res1);
    assert_eq!(st1.cache_hits, 0);
    assert_eq!(st1.total_decls, 7); // Eq, Nat, helper, lemma1, lemma2, other_def, other_thm
    assert!(DiskCache::cache_path(&dir).exists());

    // 2. Warm run on identical export: all 5 constants hit disk cache!
    let (res2, st2) = check_with_disk_cache(v1.as_bytes(), &dir, 1, None, None);
    assert!(res2.is_ok(), "warm run failed: {:?}", res2);
    assert_eq!(st2.cache_hits, 5);
    assert_eq!(st2.checked_decls, 2); // only Eq + Nat inductives installed

    // 3. Early cutoff: edit ONLY `lemma1`'s proof body -> ONLY `lemma1` re-checked,
    //    `lemma2` (which depends on `lemma1`), `helper`, `other_def`, `other_thm` ALL hit cache!
    let v2_proof_edit = build_fixture("42", true, false, false);
    let (res3, st3) = check_with_disk_cache(v2_proof_edit.as_bytes(), &dir, 1, None, None);
    assert!(res3.is_ok(), "early cutoff run failed: {:?}", res3);
    assert_eq!(st3.cache_hits, 4, "downstream lemma2 must hit cache via early cutoff");
    assert_eq!(st3.checked_decls, 3); // Eq + Nat + lemma1

    // 4. Def invalidation: edit `helper` from 42 -> 43 -> invalidates `helper`, `lemma1`, `lemma2`,
    //    while independent `other_def` & `other_thm` stay cached!
    let v3_def_edit = build_fixture("43", false, false, false);
    let (res4, st4) = check_with_disk_cache(v3_def_edit.as_bytes(), &dir, 1, None, None);
    assert!(res4.is_ok(), "def edit run failed: {:?}", res4);
    assert_eq!(st4.cache_hits, 2, "only independent other_def & other_thm should stay cached");
    assert_eq!(st4.checked_decls, 5); // Eq + Nat + helper + lemma1 + lemma2

    // 5. Tampered proof MUST be rejected even with a warm cache!
    let v4_tampered = build_fixture("42", false, true, false);
    let (res5, _st5) = check_with_disk_cache(v4_tampered.as_bytes(), &dir, 1, None, None);
    assert!(res5.is_err(), "tampered lemma2 must be rejected");
    assert!(res5.unwrap_err().is_reject());

    // 6. Corrupted cache file degrades safely to full check without crashing.
    let cache_file = DiskCache::cache_path(&dir);
    let mut raw = fs::read(&cache_file).unwrap();
    raw[20] ^= 0xFF;
    fs::write(&cache_file, &raw).unwrap();
    let (res6, st6) = check_with_disk_cache(v1.as_bytes(), &dir, 1, None, None);
    assert!(res6.is_ok(), "corrupted cache fallback failed: {:?}", res6);
    assert_eq!(st6.cache_hits, 0, "corrupted cache must be ignored");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn only_target_cone_slicing_and_slice_out() {
    let dir = temp_dir("only_slice");
    let src_path = dir.join("full.ndjson");
    let slice_path = dir.join("lemma2_slice.ndjson");

    // Put a BAD proof in unrelated `other_thm`, while `lemma2` is completely valid!
    let data = build_fixture("42", false, false, true);
    fs::write(&src_path, &data).unwrap();

    // Full check must reject `other_thm`
    let mut cold = Kernel::new(1);
    assert!(cold.check_bytes(data.as_bytes()).is_err());

    // `--only lemma2` must SUCCEED and exclude `other_def` & `other_thm`
    let (res, stats) = verify_only_targets(
        &src_path,
        &["lemma2".to_string()],
        Some(&slice_path),
        None,
        1,
        None,
        None,
    );
    assert!(res.is_ok(), "--only lemma2 failed: {:?}", res);
    assert_eq!(stats.source_decls, 7);
    assert_eq!(stats.kept_decls, 5); // Eq, Nat, helper, lemma1, lemma2 (dropped other_def + other_thm)

    // The emitted `--slice-out` file must be a valid standalone export accepted by Cold Batch!
    let slice_bytes = fs::read(&slice_path).unwrap();
    let mut cold_slice = Kernel::new(1);
    assert!(
        cold_slice.check_bytes(&slice_bytes).is_ok(),
        "standalone --slice-out file must be accepted by Cold Batch Kernel"
    );

    // `--only other_thm` must REJECT
    let (res_bad, _) =
        verify_only_targets(&src_path, &["other_thm".to_string()], None, None, 1, None, None);
    assert!(res_bad.is_err() && res_bad.unwrap_err().is_reject());

    // `--only DoesNotExist` must REJECT
    let (res_missing, _) = verify_only_targets(
        &src_path,
        &["DoesNotExist".to_string()],
        None,
        None,
        1,
        None,
        None,
    );
    assert!(res_missing.is_err() && res_missing.unwrap_err().is_reject());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn low_ram_partitioned_waves_equivalence_valid_and_invalid() {
    let dir = temp_dir("low_ram");
    let valid_path = dir.join("valid.ndjson");
    let invalid_path = dir.join("invalid.ndjson");
    let cache_dir = dir.join("cache");

    let valid_data = build_fixture("42", false, false, false);
    fs::write(&valid_path, &valid_data).unwrap();

    // Partition into tiny 2-decl waves: wave 0 = [Eq, Nat], wave 1 = [helper, lemma1],
    // wave 2 = [lemma2, other_def], wave 3 = [other_thm].
    // Wave 2 depends on `lemma1` from wave 1, which MUST be stubbed as an axiom!
    let (res, st) = verify_low_ram(&valid_path, 64, Some(2), Some(&cache_dir), 1, None, None);
    assert!(res.is_ok(), "low_ram valid failed: {:?}", res);
    assert_eq!(st.total_decls, 7);
    assert_eq!(st.waves, 4);
    assert!(
        st.stubbed_proofs >= 1,
        "upstream verified lemma1 should be stubbed in wave 2, got {}",
        st.stubbed_proofs
    );

    // Invalid proof in wave 2 (`lemma2`) MUST be rejected!
    let invalid_data = build_fixture("42", false, true, false);
    fs::write(&invalid_path, &invalid_data).unwrap();
    let (res_bad, _) = verify_low_ram(&invalid_path, 64, Some(2), None, 1, None, None);
    assert!(res_bad.is_err(), "low_ram must reject tampered lemma2");
    assert!(res_bad.unwrap_err().is_reject());

    // Invalid proof in final wave (`other_thm`) MUST be rejected!
    let invalid_tail = build_fixture("42", false, false, true);
    fs::write(&invalid_path, &invalid_tail).unwrap();
    let (res_tail, _) = verify_low_ram(&invalid_path, 64, Some(2), None, 1, None, None);
    assert!(res_tail.is_err(), "low_ram must reject tampered other_thm");
    assert!(res_tail.unwrap_err().is_reject());

    let _ = fs::remove_dir_all(&dir);
}
