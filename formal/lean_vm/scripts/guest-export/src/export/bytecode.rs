//! The compiled aggregation guest as Lean data (paths here are relative to `lean_vm/`). The
//! statement's `Statement/Data/Bytecode*.lean`: the guest's code from pc `0` as blocks of at most
//! `CHUNK` instructions (`Data.blocks`), written with the ISA's constructors (`lean_op`), an operand `i` as `a i`
//! and a `SET` immediate as `k k0 k1` (its limbs), which `LeanVM.Guest.guestProgram`
//! (`Statement/LeanVmGuest.lean`) joins. The proofs' `LeanVM/Guest/Data/Offsets*.lean`: the same
//! blocks in offset form, read off the statement's by `offset_blocks`, so that no proof evaluates a
//! power of `g`; and `LeanVM/Guest/Data/Functions.lean`: each compiled function as a definition
//! holding its name, entry pc, length and code, the code being its offset-form blocks
//! (`LeanVM.Guest.chunkSize` instructions each but the last), and the function table. The offset-form
//! blocks and the table are noncomputable, data for the kernel and the proofs; compiled code reads the
//! functions' names, entry pcs and lengths (`headers`) and the statement's blocks.

use super::*;
use isa::{DerefMode, Op, OutCells};
use std::fmt::Write as _;

/// Where the data modules go, relative to `lean_vm/`: the statement's generated data.
pub const DATA: &str = "../Statement/Data";

/// The proofs' function table, relative to `lean_vm/`.
pub const FUNCTIONS: &str = "LeanVM/Guest/Data/Functions.lean";

/// The proofs' offset-form blocks, relative to `lean_vm/`: `{OFFSETS}NN.lean`, one per chunk module.
pub const OFFSETS: &str = "LeanVM/Guest/Data/Offsets";

/// The bodies are not exposed, so a module that only names the data is not rebuilt when it changes; one that
/// evaluates it `import all`s `Bytecode` or `LeanVM.Guest.Data.Functions` (or `AdviceHints`), which `import all`s
/// its chunks.
pub const HIDDEN: &str = "The bodies are not exposed, for build locality; their values are those written here.";

/// The options of the statement's data modules (`DATA`), after `public section`. They change how a module is checked
/// and compiled, not its terms: no linter runs on generated text, and a definition compiles to one constant built when
/// the module is initialized, its closed subterms not extracted into constants of their own.
pub const OPTIONS: &str = "-- These change how the module is linted and compiled, not its terms.\n\
                           set_option linter.all false\nset_option compiler.extract_closed false\n\n";

/// The options of the proofs' data modules: `OPTIONS` but the linters', which `generated` turns off instead.
pub const PROOF_OPTIONS: &str = "-- This changes how the module is compiled, not its terms.\n\
                                 set_option compiler.extract_closed false\n\n";

/// A proof data module's imports (`imports`, possibly none) with `generated_module` after them
/// (`LeanVM/Generated.lean`): no linter runs on the rest. The statement's data cannot import it, and
/// turns the linters off with `OPTIONS`.
pub fn generated(imports: &str) -> String {
    let sep = if imports.is_empty() { "" } else { "\n" };
    format!("{imports}{sep}meta import LeanVM.Generated\n\ngenerated_module")
}

/// Instructions per chunk definition: `LeanVM.Guest.chunkSize`.
pub const CHUNK: usize = 2048;

/// A chunk module closes after the chunk that takes it past this many instructions.
const MODULE: usize = 16384;

/// An instruction as a Lean `LeanIsaInstruction`, every constructor by its full name: a dot-constructor (`.xor`) in
/// a list literal waits for the element type to elaborate, a full name elaborates at once, to the same term.
pub fn lean_op(op: &Op) -> String {
    match *op {
        Op::Xor { a, b, c } => format!("LeanIsaInstruction.xor (a {a}) (a {b}) (a {c})"),
        Op::Mul { a, b, c } => format!("LeanIsaInstruction.mulNative (a {a}) (a {b}) (a {c})"),
        Op::Set { o, k } => format!("LeanIsaInstruction.setConstant (a {o}) (k {} {})", k.c0, k.c1),
        Op::Deref { o1, o2, o3, mode } => {
            let mode = match mode {
                DerefMode::Cell => "cell",
                DerefMode::Pc => "pc",
                DerefMode::Fp => "fp",
            };
            format!("LeanIsaInstruction.deref (a {o1}) (a {o2}) (a {o3}) DerefMode.{mode}")
        }
        Op::Jump { oc, od, of } => format!("LeanIsaInstruction.jump (a {oc}) (a {od}) (a {of})"),
        Op::Keccak {
            m: [m0, m1, m2, m3],
            tail,
            b8,
            cap,
            out,
            in_odd,
            out_odd,
            out_cells,
            read_out,
        } => {
            // The Lean mode: the layouts and the cells written, windows at byte `2 k` (six with `wide`, the padding
            // byte after each with `pad`), or place mode.
            let window = |s: u8, pad: bool| match pad {
                false => format!("(KeccakWindow.plain {})", s / 2),
                true => format!("(KeccakWindow.padded {})", s / 2),
            };
            let mode = match (out_cells, read_out) {
                (OutCells::Window(s, pad) | OutCells::Wide(s, pad), false) => {
                    let wide = matches!(out_cells, OutCells::Wide(..));
                    format!("KeccakMode.window {in_odd} {wide} {}", window(s, pad))
                }
                (OutCells::Window(s, pad) | OutCells::Wide(s, pad), true) => {
                    let wide = matches!(out_cells, OutCells::Wide(..));
                    format!("KeccakMode.place {wide} {}", window(s, pad))
                }
                (cells, _) => {
                    let cells = match cells {
                        OutCells::One => "one",
                        OutCells::Two => "two",
                        _ => "all",
                    };
                    format!("KeccakMode.cells {in_odd} {out_odd} KeccakOutputCells.{cells}")
                }
            };
            format!(
                "LeanIsaInstruction.keccak (quad (a {m0}) (a {m1}) (a {m2}) (a {m3})) (a {tail}) (a {b8}) (a {cap}) (a {out}) ({mode})"
            )
        }
    }
}

/// A data module's header: the statement's (`DATA`) when `module` is under `Statement`, else the proofs',
/// with the compiler's options only where the module compiles something (`compiled`).
fn header_in(module: &str, about: &str, imports: &str, namespace: &str, compiled: bool) -> String {
    let (imports, options) = if module.starts_with("Statement.") {
        (imports.to_string(), OPTIONS)
    } else {
        (generated(imports), if compiled { PROOF_OPTIONS } else { "" })
    };
    format!(
        "/-\n  {module}\n\n  Generated by `guest-export` (lean_vm/scripts/guest-export) from leanVM; do not edit.\n  {about}\n  {HIDDEN}\n-/\n\nmodule\n\n\
         {imports}\n\nnamespace {namespace}\n\nopen LeanVM.Guest LeanVM.Semantics\n\nset_option maxRecDepth 200000\n\n\
         public section\n\n{options}"
    )
}

fn header(module: &str, about: &str, imports: &str) -> String {
    header_in(module, about, imports, "LeanVM.Guest.Data", true)
}

const FOOTER: &str = "end\nend LeanVM.Guest.Data\n";

/// The data modules.
pub fn files(guest: &isa::CompiledProgram) -> Vec<File> {
    let prog = &guest.prog;
    let log_size = prog.len().trailing_zeros();
    assert_eq!(prog.len(), 1 << log_size);
    let mut pc = 0;
    for (name, entry, len) in &guest.fn_ranges {
        assert!(name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'), "{name}");
        assert_eq!(*entry as usize, pc, "{name} is not laid out after its predecessor");
        pc += *len as usize;
    }
    let code_len = pc;
    assert_eq!(code_len, guest.code_len());
    assert!(code_len < prog.len());
    for op in &prog[code_len..] {
        assert!(
            matches!(*op, Op::Set { o: 0, k } if k == verifier::E::new(0, 0)),
            "the padding is not `SET fp[0] = 0`"
        );
    }

    let mut files = Vec::new();
    let mut body = String::new();
    let mut size = 0;
    let mut names: Vec<Vec<String>> = vec![Vec::new()];
    let close = |files: &mut Vec<File>, body: &mut String| {
        let module = format!("Bytecode{:02}", files.len());
        let text = header(
            &format!("Statement.Data.{module}"),
            "Blocks of the aggregation guest's code.",
            "public import Statement.LeanIsa",
        ) + body
            + FOOTER;
        files.push(File {
            path: format!("{DATA}/{module}.lean"),
            text,
        });
        body.clear();
    };
    // Chunk modules hold only the chunks, closing at a chunk boundary once past `MODULE`
    // instructions, so that no module elaborates one huge function whole (the 100k-instruction
    // `verify_sig_lean_sphincs` spans several) and the modules elaborate in parallel. The
    // function records `f{i}` go to the table module, which imports them all.
    let mut records = String::new();
    let mut headers = Vec::new();
    for (index, (name, entry, len)) in guest.fn_ranges.iter().enumerate() {
        let (entry, len) = (*entry as usize, *len as usize);
        let code = &prog[entry..entry + len];
        let chunks: Vec<String> = (0..code.len().div_ceil(CHUNK)).map(|c| format!("f{index}c{c}")).collect();
        for (c, (chunk, ops)) in chunks.iter().zip(code.chunks(CHUNK)).enumerate() {
            let ops: Vec<String> = ops.iter().map(|op| format!("  {}", lean_op(op))).collect();
            writeln!(body, "/-- `{name}` from offset {}. -/", c * CHUNK).unwrap();
            writeln!(body, "def {chunk} : List LeanIsaInstruction := [\n{}]\n", ops.join(",\n")).unwrap();
            names.last_mut().unwrap().push(chunk.clone());
            size += ops.len();
            if size >= MODULE {
                close(&mut files, &mut body);
                names.push(Vec::new());
                size = 0;
            }
        }
        let offsets: Vec<String> = chunks.iter().map(|c| format!("Offsets.{c}")).collect();
        writeln!(
            records,
            "/-- `{name}`: pc {entry} to {}. -/\nnoncomputable def f{index} : CompiledFunction :=\n  data% CompiledFunction.mk \"{name}\" {entry} {len} [{}]\n",
            entry + len,
            offsets.join(", ")
        )
        .unwrap();
        headers.push(format!("  CompiledFunction.mk \"{name}\" {entry} {len} []"));
    }
    if !body.is_empty() {
        close(&mut files, &mut body);
    } else {
        names.pop();
    }
    assert_eq!(names.len(), files.len());

    let imports: Vec<String> = files
        .iter()
        .map(|f| {
            let m = f.path.trim_start_matches(DATA).trim_start_matches('/').trim_end_matches(".lean");
            format!("public import Statement.Data.{m}\nimport all Statement.Data.{m}")
        })
        .collect();
    // the statement's table: the blocks in layout order
    let blocks: Vec<String> = guest
        .fn_ranges
        .iter()
        .enumerate()
        .flat_map(|(index, (_, _, len))| (0..(*len as usize).div_ceil(CHUNK)).map(move |c| format!("f{index}c{c}")))
        .collect();
    let rows: Vec<String> = blocks.chunks(16).map(|row| format!("  {}", row.join(", "))).collect();
    let body = format!(
        "/-- The guest's code from pc `0`, in blocks of at most {CHUNK} instructions; the padding \
         `SET fp[0] = 0` follows. -/\ndef blocks : List (List LeanIsaInstruction) := [\n{}]\n\n",
        rows.join(",\n")
    );
    let text = header(
        "Statement.Data.Bytecode",
        "The code of the aggregation guest.",
        &imports.join("\n"),
    ) + &body
        + FOOTER;
    files.push(File {
        path: format!("{DATA}/Bytecode.lean"),
        text,
    });

    // the proofs' offset-form blocks, one module per chunk module
    let mut offset_imports = Vec::new();
    for (k, chunk_names) in names.iter().enumerate() {
        let module = format!("Offsets{k:02}");
        let text = header_in(
            &format!("LeanVM.Guest.Data.{module}"),
            &format!("The blocks of `Statement.Data.Bytecode{k:02}` in offset form."),
            &format!(
                "public import LeanVM.Guest.Offset\nimport all Statement.Data.Bytecode{k:02}\n\
                 meta import LeanVM.Guest.OffsetOf"
            ),
            "LeanVM.Guest.Data.Offsets",
            false,
        ) + &format!("offset_blocks {}\n\nend\nend LeanVM.Guest.Data.Offsets\n", chunk_names.join(" "));
        files.push(File {
            path: format!("{OFFSETS}{k:02}.lean"),
            text,
        });
        offset_imports.push(format!(
            "public import LeanVM.Guest.Data.{module}\nimport all LeanVM.Guest.Data.{module}"
        ));
    }

    // the proofs' table: the compiled functions over the offset-form blocks
    let table: Vec<String> = (0..guest.fn_ranges.len()).map(|i| format!("f{i}")).collect();
    let mut body = records;
    writeln!(body, "/-- The log of the bytecode size. -/\ndef logSize : Nat := {log_size}\n").unwrap();
    writeln!(
        body,
        "/-- The compiled functions' instructions; the padding `SET fp[0] = 0` follows. -/\ndef codeLen : Nat := {code_len}\n"
    )
    .unwrap();
    let rows: Vec<String> = table.chunks(16).map(|row| format!("  {}", row.join(", "))).collect();
    writeln!(
        body,
        "/-- The compiled functions, in layout order. -/\nnoncomputable def functions : List CompiledFunction := data% [\n{}]\n",
        rows.join(",\n")
    )
    .unwrap();
    writeln!(
        body,
        "/-- The compiled functions without their code, in layout order: what compiled code reads, with the \
         statement's blocks (`LeanVM.Cli.guestFunctions`). -/\ndef headers : List CompiledFunction := data% [\n{}]\n",
        headers.join(",\n")
    )
    .unwrap();
    let text = header(
        "LeanVM.Guest.Data.Functions",
        "The function table of the aggregation guest, over the offset-form blocks of `Offsets*`.",
        &(offset_imports.join("\n")
            + "\npublic import Statement.Data.Bytecode\nimport all Statement.Data.Bytecode\n\
               public import LeanVM.Guest.Compiled\nmeta import LeanVM.Guest.DataLit"),
    ) + &body
        + FOOTER;
    files.push(File {
        path: FUNCTIONS.to_string(),
        text,
    });
    files
}
