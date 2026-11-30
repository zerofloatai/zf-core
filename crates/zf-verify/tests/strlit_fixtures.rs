//! Wave 4 integration tests for the opt-in `--enable-str-lit` mode.
//!
//! Fixtures live in `arena/tests/strlit/`: a real-Lean-4.37 prelude closure
//! (`String`, `Char`, `List`, `Nat`, `Char.ofNat`, `String.ofList`, `Eq`) plus
//! small `*.suffix.ndjson` files concatenated at test time. These are kept out
//! of `arena/tests/*.ndjson` because `arena/run_tests.sh` runs default mode,
//! where every `strVal` input must DECLINE (exit 2).

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../arena/tests/strlit")
}

fn read(name: &str) -> String {
    std::fs::read_to_string(dir().join(name)).unwrap_or_else(|e| panic!("{}: {}", name, e))
}

fn run(args: &[&str], input: &str) -> i32 {
    let mut child = Command::new(env!("CARGO_BIN_EXE_zf-verify"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn zf-verify");
    {
        let mut stdin = child.stdin.take().unwrap();
        // The checker may exit before reading everything (early reject).
        let _ = stdin.write_all(input.as_bytes());
    }
    child.wait().unwrap().code().unwrap_or(-1)
}

fn arena(input: &str, str_lit: bool) -> i32 {
    if str_lit {
        run(&["--arena", "--enable-str-lit"], input)
    } else {
        run(&["--arena"], input)
    }
}

fn with_prelude(suffix: &str) -> String {
    let mut s = read("prelude_strlit.ndjson");
    s.push_str(&read(suffix));
    s
}

fn name_id(prelude: &str, pre: u64, last: &str) -> u64 {
    let needle = format!("\"pre\":{},\"str\":\"{}\"}}", pre, last);
    let line = prelude
        .lines()
        .find(|l| l.starts_with("{\"in\":") && l.contains(&needle))
        .unwrap_or_else(|| panic!("name {} not found", last));
    line["{\"in\":".len()..]
        .split(',')
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

/// Turn the `def` of `Pre.last` in the prelude into an `axiom` of the same type.
fn axiomatize(prelude: &str, pre_name: &str, last: &str) -> String {
    let pre = name_id(prelude, 0, pre_name);
    let id = name_id(prelude, pre, last);
    let head = format!("{{\"def\":{{\"name\":{},", id);
    let mut out = String::new();
    let mut hit = 0;
    for l in prelude.lines() {
        if l.starts_with(&head) {
            let cut = l.find(",\"value\":").expect("value key");
            out.push_str(&format!("{{\"axiom\":{{\"name\":{},{}}}}}\n", id, &l[head.len()..cut]));
            hit += 1;
        } else {
            out.push_str(l);
            out.push('\n');
        }
    }
    assert_eq!(hit, 1, "expected exactly one def of {}.{}", pre_name, last);
    out
}

#[test]
fn accept_basic_strlit_only_when_opted_in() {
    let input = with_prelude("accept_strlit_basic.suffix.ndjson");
    assert_eq!(arena(&input, true), 0, "valid strVal theorems must ACCEPT");
    assert_eq!(arena(&input, false), 2, "default mode must still DECLINE strVal");
}

#[test]
fn verify_subcommand_honours_flag() {
    let input = with_prelude("accept_strlit_basic.suffix.ndjson");
    let path = std::env::temp_dir().join("sbir_strlit_verify.ndjson");
    std::fs::write(&path, &input).unwrap();
    let p = path.to_str().unwrap();
    assert_eq!(run(&["verify", p, "--enable-str-lit"], ""), 0);
    assert_eq!(run(&["verify", p], ""), 2);
}

#[test]
fn adversarial_strlit_suffixes_reject() {
    for f in [
        "invalid_strlit_mismatch.suffix.ndjson",
        "invalid_strlit_mismatch_oflist.suffix.ndjson",
        "invalid_strlit_wrong_type.suffix.ndjson",
    ] {
        let input = with_prelude(f);
        assert_eq!(arena(&input, true), 1, "{} must REJECT under --enable-str-lit", f);
        assert_eq!(arena(&input, false), 2, "{} must DECLINE in default mode", f);
    }
}

#[test]
fn malformed_json_strings_reject_in_both_modes() {
    for f in [
        "invalid_strlit_lone_surrogate.suffix.ndjson",
        "invalid_strlit_bad_escape.suffix.ndjson",
    ] {
        let input = with_prelude(f);
        assert_eq!(arena(&input, true), 1, "{}", f);
        assert_eq!(arena(&input, false), 1, "{}", f);
    }
}

#[test]
fn missing_string_declaration_rejects() {
    let input = read("invalid_strlit_missing_string.ndjson");
    assert_eq!(arena(&input, true), 1);
    assert_eq!(arena(&input, false), 2);
}

#[test]
fn tampered_primitives_reject() {
    let prelude = read("prelude_strlit.ndjson");
    let suffix = read("accept_strlit_basic.suffix.ndjson");
    for (pre, last) in [("Char", "ofNat"), ("String", "ofList")] {
        let mut input = axiomatize(&prelude, pre, last);
        input.push_str(&suffix);
        assert_eq!(
            arena(&input, true),
            1,
            "{}.{} as an axiom must not support string literals",
            pre,
            last
        );
    }
}

#[test]
fn tampered_char_ofnat_type_rejects() {
    // Replace `Char.ofNat`'s declared type with `Nat` (def body untouched):
    // the kernel rejects the def itself, so strVal is never reached/accepted.
    let prelude = read("prelude_strlit.ndjson");
    let pre = name_id(&prelude, 0, "Char");
    let id = name_id(&prelude, pre, "ofNat");
    let head = format!("{{\"def\":{{\"name\":{},", id);
    let nat = name_id(&prelude, 0, "Nat");
    let mut out = String::new();
    let mut tampered = false;
    for l in prelude.lines() {
        if l.starts_with(&head) {
            // point the type at a fresh `Nat` const expression
            let ty_key = "\"type\":";
            let i = l.find(ty_key).unwrap() + ty_key.len();
            let j = l[i..].find(|c: char| !c.is_ascii_digit()).unwrap() + i;
            let nat_expr = "{\"ie\":999999,\"const\":{\"name\":".to_string() + &nat.to_string() + ",\"us\":[]}}\n";
            out.push_str(&nat_expr);
            out.push_str(&format!("{}{}{}\n", &l[..i], 999999, &l[j..]));
            tampered = true;
        } else {
            out.push_str(l);
            out.push('\n');
        }
    }
    assert!(tampered);
    out.push_str(&read("accept_strlit_basic.suffix.ndjson"));
    assert_eq!(arena(&out, true), 1);
}
