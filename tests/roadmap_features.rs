//! End-to-end integration tests for the 10-rank ecosystem roadmap features:
//! - Rank 1: Anti-cheat axiom auditing (`sorryAx`, `Lean.ofReduceBool`, custom axioms, BFS witness chains, `--audit`/`--audit-json`/`--strict-axioms`)
//! - Rank 4: Deterministic budgets & JSON verdicts (`--max-steps`, `--timeout-ms`, `--stack-mb`, `--json`)
//! - Rank 9: Premise retrieval & symbol indexing (`search_symbols`, `decl_info`)
//! - Rank 5 & 6: Parallel branch verification (`check_branches_parallel`) and `hyperlean-rpc` daemon.

use hyperlean::inc::audit::{audit_ndjson, AxiomCategory};
use hyperlean::inc::snapshot::VerifiedKind;
use hyperlean::inc::IncrementalSession;
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

const HEADER: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}"#;

/// Minimal valid export with standard axiom `propext`, cheat axiom `sorryAx`, custom axiom
/// `MyCustomAx`, a helper `Helper.lemma` depending on `sorryAx`, and a theorem `Main.thm`
/// depending on `Helper.lemma`.
fn sample_audit_export() -> String {
    [
        HEADER,
        // Names:
        // 1 = propext, 2 = sorryAx, 3 = MyCustomAx, 4 = Helper, 5 = Helper.lemma,
        // 6 = Main, 7 = Main.thm, 8 = CleanDef, 9 = CleanThm, 10 = Lean, 11 = Lean.ofReduceBool
        r#"{"in":1,"str":{"pre":0,"str":"propext"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"sorryAx"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"MyCustomAx"}}"#,
        r#"{"in":4,"str":{"pre":0,"str":"Helper"}}"#,
        r#"{"in":5,"str":{"pre":4,"str":"lemma"}}"#,
        r#"{"in":6,"str":{"pre":0,"str":"Main"}}"#,
        r#"{"in":7,"str":{"pre":6,"str":"thm"}}"#,
        r#"{"in":8,"str":{"pre":0,"str":"CleanDef"}}"#,
        r#"{"in":9,"str":{"pre":0,"str":"CleanThm"}}"#,
        r#"{"in":10,"str":{"pre":0,"str":"Lean"}}"#,
        r#"{"in":11,"str":{"pre":10,"str":"ofReduceBool"}}"#,
        // Levels: 1 = succ(0)
        r#"{"il":1,"succ":0}"#,
        // Exprs:
        // 0 = Sort(0) = Prop
        // 1 = Sort(1) = Type 0
        // 2 = Const(propext)
        // 3 = Const(sorryAx)
        // 4 = Const(MyCustomAx)
        // 5 = Const(Helper.lemma)
        // 6 = Const(Lean.ofReduceBool)
        // 7 = Pi(x : Prop, Prop)
        // 8 = Lam(x : Prop, bvar 0)
        // 9 = Pi(p : Prop, p -> p) = forall p : Prop, forall _ : p, p
        // 10 = bvar 0
        // 11 = Pi(_ : bvar 0, bvar 1)
        // 12 = Pi(p : Prop, Pi(_ : p, p))
        // 13 = Lam(_ : bvar 0, bvar 0)
        // 14 = Lam(p : Prop, Lam(_ : p, bvar 0))
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":1}"#,
        r#"{"ie":2,"const":{"name":1,"us":[]}}"#,
        r#"{"ie":3,"const":{"name":2,"us":[]}}"#,
        r#"{"ie":4,"const":{"name":3,"us":[]}}"#,
        r#"{"ie":5,"const":{"name":5,"us":[]}}"#,
        r#"{"ie":6,"const":{"name":11,"us":[]}}"#,
        r#"{"ie":7,"forallE":{"name":0,"type":0,"body":0,"binderInfo":"default"}}"#,
        r#"{"ie":8,"bvar":0}"#,
        r#"{"ie":9,"lam":{"name":0,"type":0,"body":8,"binderInfo":"default"}}"#,
        r#"{"ie":10,"bvar":1}"#,
        r#"{"ie":11,"forallE":{"name":0,"type":8,"body":10,"binderInfo":"default"}}"#,
        r#"{"ie":12,"forallE":{"name":0,"type":0,"body":11,"binderInfo":"default"}}"#,
        r#"{"ie":13,"lam":{"name":0,"type":8,"body":8,"binderInfo":"default"}}"#,
        r#"{"ie":14,"lam":{"name":0,"type":0,"body":13,"binderInfo":"default"}}"#,
        // Declarations:
        // propext : Prop
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        // sorryAx : Prop
        r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        // MyCustomAx : Prop
        r#"{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        // Lean.ofReduceBool : Prop
        r#"{"axiom":{"name":11,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        // Helper.lemma : Prop := sorryAx
        r#"{"def":{"name":5,"levelParams":[],"type":0,"value":3,"hints":{"regular":1},"all":[5],"safety":"safe"}}"#,
        // Main.thm : Prop := Helper.lemma
        r#"{"def":{"name":7,"levelParams":[],"type":0,"value":5,"hints":{"regular":2},"all":[7],"safety":"safe"}}"#,
        // CleanDef : Prop -> Prop := fun x => x
        r#"{"def":{"name":8,"levelParams":[],"type":7,"value":9,"hints":{"regular":1},"all":[8],"safety":"safe"}}"#,
        // CleanThm : forall p : Prop, p -> p := fun p h => h
        r#"{"thm":{"name":9,"levelParams":[],"type":12,"value":14,"all":[9]}}"#,
    ]
    .join("\n")
}

/// Clean export containing only standard `propext` + clean `CleanThm`.
fn sample_clean_export() -> String {
    [
        HEADER,
        r#"{"in":1,"str":{"pre":0,"str":"propext"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"CleanThm"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"bvar":0}"#,
        r#"{"ie":2,"bvar":1}"#,
        r#"{"ie":3,"forallE":{"name":0,"type":1,"body":2,"binderInfo":"default"}}"#,
        r#"{"ie":4,"forallE":{"name":0,"type":0,"body":3,"binderInfo":"default"}}"#,
        r#"{"ie":5,"lam":{"name":0,"type":1,"body":1,"binderInfo":"default"}}"#,
        r#"{"ie":6,"lam":{"name":0,"type":0,"body":5,"binderInfo":"default"}}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":2,"levelParams":[],"type":4,"value":6,"all":[2]}}"#,
    ]
    .join("\n")
}

/// Invalid export (ill-typed theorem: `Sort 0` claimed to inhabit `Sort 0` = `Prop : Prop`).
fn sample_invalid_export() -> String {
    [
        HEADER,
        r#"{"in":1,"str":{"pre":0,"str":"BadThm"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":0,"all":[1]}}"#,
    ]
    .join("\n")
}

#[test]
fn rank1_anti_cheat_axiom_audit_and_witness_chains() {
    let ndjson = sample_audit_export();
    let rep = audit_ndjson(ndjson.as_bytes(), 1).expect("audit_ndjson should accept valid export");
    assert_eq!(rep.total_decls, 8);
    assert!(!rep.clean_from_cheats);
    assert!(!rep.strict_clean);
    assert!(rep.standard_axioms.contains("propext"));
    assert!(rep.cheat_axioms.contains("sorryAx"));
    assert!(rep.cheat_axioms.contains("Lean.ofReduceBool"));
    assert!(rep.custom_axioms.contains("MyCustomAx"));
    assert_eq!(rep.axioms.get("propext"), Some(&AxiomCategory::Standard));
    assert_eq!(rep.axioms.get("sorryAx"), Some(&AxiomCategory::Cheat));
    assert_eq!(rep.axioms.get("MyCustomAx"), Some(&AxiomCategory::Custom));

    // Verify exact BFS shortest witness chains:
    assert_eq!(
        rep.flagged_decls.get("Helper.lemma"),
        Some(&vec!["Helper.lemma".to_string(), "sorryAx".to_string()])
    );
    assert_eq!(
        rep.flagged_decls.get("Main.thm"),
        Some(&vec![
            "Main.thm".to_string(),
            "Helper.lemma".to_string(),
            "sorryAx".to_string()
        ])
    );
    assert!(!rep.flagged_decls.contains_key("CleanDef"));
    assert!(!rep.flagged_decls.contains_key("CleanThm"));

    // Verify IncrementalSession::audit_axioms matches audit_ndjson identically:
    let mut sess = IncrementalSession::new(1);
    let check_rep = sess.check_append(ndjson.as_bytes());
    assert!(check_rep.verdict.is_ok());
    let sess_audit = sess.audit_axioms();
    assert_eq!(sess_audit, rep);

    // Clean export with only standard `propext` is both cheat-clean and strict-clean:
    let clean_rep = audit_ndjson(sample_clean_export().as_bytes(), 1).expect("clean export");
    assert!(clean_rep.clean_from_cheats);
    assert!(clean_rep.strict_clean);
    assert!(clean_rep.flagged_decls.is_empty());
}

#[test]
fn rank1_and_rank4_cli_audit_budgets_and_json_verdicts() {
    let bin = env!("CARGO_BIN_EXE_hyperlean");
    let dir = std::env::temp_dir().join(format!("hyperlean_roadmap_test_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let audit_path = dir.join("audit.ndjson");
    let clean_path = dir.join("clean.ndjson");
    let bad_path = dir.join("bad.ndjson");
    std::fs::write(&audit_path, sample_audit_export()).unwrap();
    std::fs::write(&clean_path, sample_clean_export()).unwrap();
    std::fs::write(&bad_path, sample_invalid_export()).unwrap();

    // 1. --audit-json on export with sorryAx succeeds (exit 0) and prints witness JSON
    let out = Command::new(bin)
        .arg("--audit-json")
        .arg(&audit_path)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("\"clean_from_cheats\":false"));
    assert!(stdout.contains("\"Main.thm\":[\"Main.thm\",\"Helper.lemma\",\"sorryAx\"]"));

    // 2. --strict-axioms rejects export with sorryAx/custom axiom (exit 1)
    let out = Command::new(bin)
        .arg("--strict-axioms")
        .arg(&audit_path)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));

    // 3. --strict-axioms --json accepts clean export with only standard `propext` (exit 0)
    let out = Command::new(bin)
        .arg("--strict-axioms")
        .arg("--json")
        .arg("--stack-mb")
        .arg("4")
        .arg(&clean_path)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("\"verdict\":\"accept\""));
    assert!(stdout.contains("\"exit_code\":0"));
    assert!(stdout.contains("\"strict_clean\":true"));

    // 4. --json on invalid export returns exit 1 with structured reject JSON
    let out = Command::new(bin)
        .arg("--json")
        .arg(&bad_path)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("\"verdict\":\"reject\""));
    assert!(stdout.contains("\"exit_code\":1"));

    // 5. --max-steps 1 declines cleanly (exit 2) with structured JSON
    let out = Command::new(bin)
        .arg("--max-steps")
        .arg("1")
        .arg("--json")
        .arg(&clean_path)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("\"verdict\":\"decline\""));
    assert!(stdout.contains("\"exit_code\":2"));
    assert!(stdout.contains("conversion step limit"));

    // 6. --timeout-ms 0 declines cleanly (exit 2)
    let out = Command::new(bin)
        .arg("--timeout-ms")
        .arg("0")
        .arg("--json")
        .arg(&clean_path)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("\"verdict\":\"decline\""));
    assert!(stdout.contains("timeout exceeded"));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn rank9_symbol_search_and_decl_info() {
    let mut sess = IncrementalSession::new(1);
    let rep = sess.check_append(sample_audit_export().as_bytes());
    assert!(rep.verdict.is_ok());

    // Exact/prefix/segment/substring ranking:
    let hits = sess.search_symbols("lemma", None, false, 10);
    assert_eq!(hits.len(), 1);
    assert_eq!(hits[0].name, "Helper.lemma");
    assert!(!hits[0].cheat_clean);

    // Filter clean_only excludes Helper.lemma and Main.thm:
    let clean_defs = sess.search_symbols("", Some(VerifiedKind::Def), true, 10);
    let names: Vec<&str> = clean_defs.iter().map(|s| s.name.as_str()).collect();
    assert_eq!(names, vec!["CleanDef"]);

    // decl_info returns direct_deps, reverse_deps, transitive_axioms, cheat_clean:
    let helper_info = sess.decl_info("Helper.lemma").expect("Helper.lemma info");
    assert_eq!(helper_info.kind, VerifiedKind::Def);
    assert_eq!(helper_info.direct_deps, vec!["sorryAx"]);
    assert_eq!(helper_info.reverse_deps, vec!["Main.thm"]);
    assert_eq!(helper_info.transitive_axioms, vec!["sorryAx"]);
    assert!(!helper_info.cheat_clean);

    let clean_info = sess.decl_info("CleanThm").expect("CleanThm info");
    assert_eq!(clean_info.kind, VerifiedKind::Thm);
    assert!(clean_info.transitive_axioms.is_empty());
    assert!(clean_info.cheat_clean);
}

#[test]
fn rank5_and_rank6_parallel_branches_and_rpc_daemon() {
    let base = sample_clean_export();
    // Branch 0: valid clean theorem
    let b_ok = [
        r#"{"in":10,"str":{"pre":0,"str":"BranchOk"}}"#,
        r#"{"thm":{"name":10,"levelParams":[],"type":4,"value":6,"all":[10]}}"#,
    ]
    .join("\n");
    // Branch 1: invalid theorem (Prop : Prop)
    let b_bad = [
        r#"{"in":11,"str":{"pre":0,"str":"BranchBad"}}"#,
        r#"{"thm":{"name":11,"levelParams":[],"type":0,"value":0,"all":[11]}}"#,
    ]
    .join("\n");
    // Branch 2: valid theorem using sorryAx (cheat_clean == false)
    let b_sorry = [
        r#"{"in":12,"str":{"pre":0,"str":"sorryAx"}}"#,
        r#"{"in":13,"str":{"pre":0,"str":"BranchSorry"}}"#,
        r#"{"ie":20,"const":{"name":12,"us":[]}}"#,
        r#"{"axiom":{"name":12,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"def":{"name":13,"levelParams":[],"type":0,"value":20,"hints":{"regular":1},"all":[13],"safety":"safe"}}"#,
    ]
    .join("\n");

    let mut sess = IncrementalSession::new(1);
    assert!(sess.check_append(base.as_bytes()).verdict.is_ok());
    let results = sess.check_branches_parallel(
        base.as_bytes(),
        &[b_ok.as_bytes(), b_bad.as_bytes(), b_sorry.as_bytes()],
        2,
    );
    assert_eq!(results.len(), 3);
    assert_eq!(results[0].index, 0);
    assert_eq!(results[0].exit_code, 0);
    assert!(results[0].cheat_clean);
    assert_eq!(results[1].index, 1);
    assert_eq!(results[1].exit_code, 1);
    assert!(!results[1].cheat_clean);
    assert_eq!(results[2].index, 2);
    assert_eq!(results[2].exit_code, 0);
    assert!(!results[2].cheat_clean);
    // Parent session was not mutated:
    assert!(sess.decl_info("BranchOk").is_none());

    // Spawn `hyperlean-rpc` subprocess and exercise full stateful JSON-RPC lifecycle:
    let rpc_bin = env!("CARGO_BIN_EXE_hyperlean-rpc");
    let mut child = Command::new(rpc_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn hyperlean-rpc");

    let mut stdin = child.stdin.take().unwrap();
    let stdout = child.stdout.take().unwrap();
    let mut reader = BufReader::new(stdout);

    let mut call = |req: &str| -> String {
        writeln!(stdin, "{req}").unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        reader.read_line(&mut line).unwrap();
        line
    };

    let esc_base = hyperlean::inc::audit::json_escape(&base);
    let esc_ok = hyperlean::inc::audit::json_escape(&b_ok);
    let esc_bad = hyperlean::inc::audit::json_escape(&b_bad);
    let esc_sorry = hyperlean::inc::audit::json_escape(&b_sorry);

    let r1 = call(&format!(
        "{{\"id\":1,\"method\":\"load_base\",\"params\":{{\"ndjson\":{esc_base}}}}}"
    ));
    assert!(r1.contains("\"ok\":true") && r1.contains("\"exit_code\":0"));

    let r2 = call(r#"{"id":2,"method":"fork"}"#);
    assert!(r2.contains("\"ok\":true") && r2.contains("\"snapshot\":1"));

    let r3 = call(&format!(
        "{{\"id\":3,\"method\":\"check_append\",\"params\":{{\"ndjson\":{esc_sorry}}}}}"
    ));
    assert!(r3.contains("\"ok\":true") && r3.contains("\"exit_code\":0"));

    let r4 = call(r#"{"id":4,"method":"audit_axioms"}"#);
    assert!(r4.contains("\"clean_from_cheats\":false") && r4.contains("sorryAx"));

    let r5 = call(
        r#"{"id":5,"method":"search_symbols","params":{"query":"Branch","clean_only":false}}"#,
    );
    assert!(r5.contains("BranchSorry"));

    let r6 = call(r#"{"id":6,"method":"decl_info","params":{"name":"BranchSorry"}}"#);
    assert!(r6.contains("\"cheat_clean\":false") && r6.contains("sorryAx"));

    let r7 = call(r#"{"id":7,"method":"switch","params":{"snapshot":1}}"#);
    assert!(r7.contains("\"active_snapshot\":1"));

    let r8 = call(r#"{"id":8,"method":"audit_axioms"}"#);
    assert!(r8.contains("\"clean_from_cheats\":true") && r8.contains("\"strict_clean\":true"));

    let r9 = call(r#"{"id":9,"method":"drop","params":{"snapshot":0}}"#);
    assert!(r9.contains("\"dropped\":true"));

    let r10 = call(&format!(
        "{{\"id\":10,\"method\":\"check_branches\",\"params\":{{\"branches\":[{esc_ok},{esc_bad},{esc_sorry}],\"workers\":2}}}}"
    ));
    assert!(r10.contains("\"exit_code\":0") && r10.contains("\"exit_code\":1"));

    let r11 = call(r#"{"id":11,"method":"status"}"#);
    assert!(r11.contains("\"active_snapshot\":1") && r11.contains("\"decls\":2"));

    let r12 = call(r#"{"id":12,"method":"shutdown"}"#);
    assert!(r12.contains("\"shutdown\":true"));

    let status = child.wait().unwrap();
    assert!(status.success());
}
