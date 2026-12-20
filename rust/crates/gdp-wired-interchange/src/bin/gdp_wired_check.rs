//! Standalone interchange certificate checker CLI (`gdp-wired-check`).
//!
//! Usage:
//!   `gdp-wired-check [--json] [--goals <out.json>] [doc.json...]`
//!
//! Reads standard input when `-` is given or no file arguments are passed.
//! Exits 0 when every claim of every document is accepted, 1 when any claim is refused or a
//! document is malformed, and 2 on invalid CLI usage or `--goals` write failure.

use gdp_wired_interchange::{
    Report, check_document, decided_by, from_interchange, to_interchange, try_goals_of,
};
use serde::Serialize;
use serde_json::Value;
use std::env;
use std::fs;
use std::io::{self, Read};
use std::process::ExitCode;

#[derive(Serialize)]
struct FileReport {
    file: String,
    report: Report,
}

const USAGE: &str =
    "usage: gdp-wired-check [--json] [--goals <out.json>] [<file.json>...] (- or no args reads standard input)";

fn read_input(file: &str) -> Result<Value, String> {
    let text = if file == "-" {
        let mut buf = String::new();
        io::stdin()
            .read_to_string(&mut buf)
            .map_err(|e| format!("read stdin: {e}"))?;
        buf
    } else {
        fs::read_to_string(file).map_err(|e| format!("{e}"))?
    };
    serde_json::from_str(&text).map_err(|e| format!("{e}"))
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut json_out = false;
    let mut goals_out: Option<String> = None;
    let mut files: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        if arg == "--json" {
            json_out = true;
            i += 1;
        } else if arg == "--goals" {
            if i + 1 >= args.len() {
                eprintln!("{USAGE}");
                return ExitCode::from(2);
            }
            goals_out = Some(args[i + 1].clone());
            i += 2;
        } else if arg == "--help" || arg == "-h" {
            eprintln!("{USAGE}");
            return ExitCode::from(0);
        } else if arg.starts_with("--") {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        } else {
            files.push(arg.clone());
            i += 1;
        }
    }

    if files.is_empty() {
        files.push("-".to_string());
    }

    let mut first_doc: Option<Value> = None;
    let mut results: Vec<FileReport> = Vec::with_capacity(files.len());
    for (idx, file) in files.iter().enumerate() {
        let report = match read_input(file) {
            Ok(doc) => {
                let r = check_document(&doc);
                if idx == 0 {
                    first_doc = Some(doc);
                }
                r
            }
            Err(e) => Report {
                kind: None,
                accepted: false,
                claims: Vec::new(),
                malformed: Some(format!("not JSON: {e}")),
            },
        };
        results.push(FileReport {
            file: file.clone(),
            report,
        });
    }

    if let Some(out_path) = goals_out {
        let Some(doc) = first_doc else {
            eprintln!("gdp-wired-check: cannot extract --goals from unreadable first input");
            return ExitCode::from(2);
        };
        let (cert, _, _) = match from_interchange(&doc) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("gdp-wired-check: --goals failed: {e}");
                return ExitCode::from(2);
            }
        };
        let goals_cert = match try_goals_of(&cert) {
            Ok(g) => g,
            Err(e) => {
                eprintln!("gdp-wired-check: --goals failed: {e}");
                return ExitCode::from(2);
            }
        };
        let goals_json = match to_interchange(&goals_cert, None) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("gdp-wired-check: --goals failed: {e}");
                return ExitCode::from(2);
            }
        };
        let serialized = match serde_json::to_string(&goals_json) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("gdp-wired-check: --goals serialize failed: {e}");
                return ExitCode::from(2);
            }
        };
        if let Err(e) = fs::write(&out_path, serialized) {
            eprintln!("gdp-wired-check: cannot write {out_path}: {e}");
            return ExitCode::from(2);
        }
    }

    if json_out {
        let rendered = if results.len() == 1 {
            serde_json::to_string(&results[0].report).expect("Report serializes to JSON")
        } else {
            serde_json::to_string(&results).expect("FileReport list serializes to JSON")
        };
        println!("{rendered}");
    } else {
        for item in &results {
            let r = &item.report;
            let status = if r.accepted { "accepted" } else { "refused" };
            let kind_part = match &r.kind {
                Some(k) => format!(" ({k}, by {})", decided_by(k)),
                None => String::new(),
            };
            let malformed_part = match &r.malformed {
                Some(m) => format!(": {m}"),
                None => String::new(),
            };
            println!("{}: {status}{kind_part}{malformed_part}", item.file);
            for c in &r.claims {
                let cs = if c.accepted { "accepted" } else { "refused " };
                let why = match &c.why {
                    Some(w) => format!(": {w}"),
                    None => String::new(),
                };
                println!("  {cs}  {}{why}", c.name);
            }
        }
    }

    if results.iter().all(|o| o.report.accepted) {
        ExitCode::from(0)
    } else {
        ExitCode::from(1)
    }
}
