//! The aggregation guest's source AST, after `placeholder_map`, as the Lean data
//! `LeanVM/Guest/Data/Source.lean` (`LeanVM.Guest.Source`'s types), which the Lean expansion
//! lowers to the core IR, its constants and constant arrays apart in
//! `LeanVM/Guest/Data/Consts.lean`; and the compiler's test programs
//! (`crates/zkdsl_compiler/tests/programs`) with their public inputs and witness streams, as
//! `tests/LeanVMTests/Guest/Programs.lean`.
//! Ported from the BLAKE2s-era `guest_source_lean`; new at `keccak-gkr`: `Expr::ListComp`
//! (`.listComp body var lo hi`, a `keccak_cells` argument).

use super::*;
use super::bytecode::{PROOF_OPTIONS, generated};
use crate::compiler_overlay::{
    Ast, Expr, ForBound, Func, LtBound, ParamKind, Shape, Stmt, StmtKind, compile, parse, parse_const,
    parse_with_constants,
};
use std::fmt::Write as _;
use std::path::Path;

fn string(s: &str) -> String {
    format!("{s:?}")
}

fn list(items: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", items.into_iter().collect::<Vec<_>>().join(", "))
}

fn expr(e: &Expr) -> String {
    let bin = |c: &str, a: &Expr, b: &Expr| format!("(.{c} {} {})", expr(a), expr(b));
    match e {
        Expr::Lit(n) => format!("(.lit {n})"),
        Expr::WideLit(w) => format!("(.wide {} {} {})", w.c0, w.c1, w.c2),
        Expr::Gen => ".gen".into(),
        Expr::GPow(k) => format!("(.gpow {k})"),
        Expr::GenPow(x) => format!("(.genPow {})", expr(x)),
        Expr::Pow(a, b) => bin("pow", a, b),
        Expr::Var(v) => format!("(.var {})", string(v)),
        Expr::Add(a, b) => bin("add", a, b),
        Expr::Mul(a, b) => bin("mul", a, b),
        Expr::Sub(a, b) => bin("sub", a, b),
        Expr::Div(a, b) => bin("div", a, b),
        Expr::Mod(a, b) => bin("mod", a, b),
        Expr::FieldDiv(a, b) => bin("fdiv", a, b),
        Expr::Call(f, args) => format!("(.call {} {})", string(f), list(args.iter().map(expr))),
        Expr::HeapBuf(n) => format!("(.heapBuf {n})"),
        Expr::HeapBufDyn(x) => format!("(.heapBufDyn {})", expr(x)),
        Expr::StackBuf(n) => format!("(.stackBuf {n})"),
        Expr::Index(a, i) => bin("index", a, i),
        Expr::Slice(a, lo, hi) => format!("(.slice {} {} {})", expr(a), expr(lo), expr(hi)),
        Expr::ListLit(es) => format!("(.list {})", list(es.iter().map(expr))),
        Expr::ListComp(body, var, lo, hi) => {
            format!("(.listComp {} {} {} {})", expr(body), string(var), expr(lo), expr(hi))
        }
    }
}

/// Arm lists longer than this become definitions of their own: a function's definition compiles each subterm
/// as a `let`, whose chain the compiler walks one recursion level a link, so a body holding several 256-arm
/// dispatches passes Lean's `maxRecDepth`.
const HOISTED_ARMS: usize = 64;

thread_local! {
    /// The function being written, and the arm lists hoisted out of it so far, each `(name, list)`.
    static HOISTED: std::cell::RefCell<(String, Vec<(String, String)>)> = const { std::cell::RefCell::new((String::new(), Vec::new())) };
}

/// A `match`'s arm list in place, or, past [`HOISTED_ARMS`] arms, the name of a definition holding it.
fn hoist_arms(arms: String, count: usize) -> String {
    if count <= HOISTED_ARMS {
        return arms;
    }
    HOISTED.with(|h| {
        let mut h = h.borrow_mut();
        let name = format!("arms_{}_{}", h.0, h.1.len());
        h.1.push((name.clone(), arms));
        name
    })
}

fn exprs(es: &[Expr]) -> String {
    list(es.iter().map(expr))
}

fn block(body: &[Stmt], indent: usize) -> String {
    if body.is_empty() {
        return "[]".into();
    }
    let pad = " ".repeat(indent);
    let items: Vec<String> = body.iter().map(|s| format!("{pad}{}", stmt(s, indent))).collect();
    format!("[\n{}]", items.join(",\n"))
}

fn stmt(s: &Stmt, indent: usize) -> String {
    let inner = indent + 2;
    let kind = match &s.kind {
        StmtKind::Let(x, e) => format!(".let_ {} {}", string(x), expr(e)),
        StmtKind::LetTuple(xs, f, args) => format!(
            ".letTuple {} {} {}",
            list(xs.iter().map(|x| string(x))),
            string(f),
            exprs(args)
        ),
        StmtKind::AssertEq(a, b) => format!(".assertEq {} {}", expr(a), expr(b)),
        StmtKind::AssertNe(a, b) => format!(".assertNe {} {}", expr(a), expr(b)),
        StmtKind::AssertLt(e, bound) => format!(
            ".assertLt {} {}",
            expr(e),
            match bound {
                LtBound::Const(k) => format!("(.const {k})"),
                LtBound::Runtime(b) => format!("(.runtime {})", expr(b)),
            }
        ),
        StmtKind::Call(f, args) => format!(".call {} {}", string(f), exprs(args)),
        StmtKind::HintWitness { dest, name } => format!(".hintWitness {} {}", expr(dest), string(name)),
        StmtKind::LetHintWitness { name, stream } => format!(".letHintWitness {} {}", string(name), string(stream)),
        StmtKind::Print { label, value } => format!(".print {} {}", string(label), expr(value)),
        StmtKind::If {
            eq,
            lhs,
            rhs,
            then,
            els,
            force_const,
        } => format!(
            ".ite {eq} {} {} {} {} {force_const}",
            expr(lhs),
            expr(rhs),
            block(then, inner),
            block(els, inner)
        ),
        // an arm a line: Lean's `.ilean` output finds a reference's position by walking its line from the start,
        // so a long line of references costs time quadratic in its length
        StmtKind::Match { targets, x, arms } => {
            let pad = " ".repeat(inner);
            let items: Vec<String> = arms.iter().map(|a| format!("{pad}{}", expr(a))).collect();
            let arms = format!("[\n{}]", items.join(",\n"));
            format!(".match_ {} {} {}", exprs(targets), expr(x), hoist_arms(arms, items.len()))
        }
        StmtKind::Store(a, i, v) => format!(".store {} {} {}", expr(a), expr(i), expr(v)),
        StmtKind::For { var, lo, hi, body } => format!(
            ".for_ {} {lo} {} {}",
            string(var),
            match hi {
                ForBound::Const(k) => format!("(.const {k})"),
                ForBound::Runtime(b) => format!("(.runtime {})", expr(b)),
            },
            block(body, inner)
        ),
        StmtKind::Unroll { var, lo, hi, body } => {
            format!(
                ".unroll {} {} {} {}",
                string(var),
                expr(lo),
                expr(hi),
                block(body, inner)
            )
        }
        StmtKind::Return(es) => format!(".ret {}", exprs(es)),
        StmtKind::CallIfNe(a, b, f, args) => {
            format!(".callIfNe {} {} {} {}", expr(a), expr(b), string(f), exprs(args))
        }
    };
    format!(".mk {} ({kind})", s.line)
}

fn shape(s: &Shape) -> String {
    match s {
        Shape::Scalar => ".scalar".into(),
        Shape::StackBuf(n) => format!("(.stackBuf {n})"),
    }
}

fn params(f: &Func) -> String {
    list(f.params.iter().map(|p| {
        let kind = match p.kind {
            ParamKind::Const => ".const".into(),
            ParamKind::Runtime(s) => format!("(.runtime {})", shape(&s)),
        };
        format!("⟨{}, {kind}⟩", string(&p.name))
    }))
}

/// A source function as a `data%` literal (`Source.lean`), its fields in `Func`'s order: `data%` reads no
/// structure instance.
fn func(f: &Func) -> String {
    format!(
        "data% ⟨{}, {}, {},\n    {},\n    {}⟩",
        string(&f.name),
        params(f),
        list(f.return_shapes.iter().map(shape)),
        block(&f.body, 6),
        f.inline
    )
}

fn func_at(f: &Func, indent: usize) -> String {
    let pad = " ".repeat(indent + 2);
    let params = params(f);
    format!(
        "{{ name := {}, params := {params}, returnShapes := {},\n{pad}inline := {},\n{pad}body := {} }}",
        string(&f.name),
        list(f.return_shapes.iter().map(shape)),
        f.inline,
        block(&f.body, indent + 4)
    )
}

fn render_consts(ast: &Ast, consts: &[(String, String)], kbc: usize) -> String {
    let mut out = String::new();
    writeln!(
        out,
        "/-\n  LeanVM.Guest.Data.Consts\n\n  Generated by `guest-export` \
         (Proofs/lean_vm/scripts/guest-export); do not\n  edit. The aggregation \
         guest's constants after `placeholder_map`.\n-/\n\nmodule\n\n{}\n\n\
         /-!\n# The aggregation guest's constants\n\nThe global constants of `guests/lean_ethereum.py`, \
         `const_NAME`, the literals the compiler substitutes for them\nwith the deployed placeholders \
         (`placeholder_map`, at the bytecode's log size `bytecodeLog`), and its constant\narrays, \
         `arr_NAME`. Apart from the source (`Data/Source.lean`), so that what reads only constants does not\nsee the functions' \
         bodies.\n-/\n\nnamespace LeanVM.Guest.Data\n\n@[expose] public section\n\n{PROOF_OPTIONS}/-- The log size of the \
         bytecode the placeholders are computed for. -/\ndef bytecodeLog : Nat := {kbc}\n",
        generated("meta import LeanVM.Guest.DataLit")
    )
    .unwrap();
    for (name, value) in consts {
        writeln!(out, "/-- The global constant `{name}`. -/\ndef const_{name} : Nat := {value}\n").unwrap();
    }
    for (name, values) in &ast.const_arrays {
        let items = list(values.iter().map(|&v| word(v)));
        writeln!(
            out,
            "/-- The constant array `{name}`. -/\ndef arr_{name} : List (Nat × Nat × Nat) :=\n  data% {items}\n"
        )
        .unwrap();
    }
    writeln!(out, "end\nend LeanVM.Guest.Data").unwrap();
    out
}

fn render(ast: &Ast) -> String {
    let mut out = String::new();
    writeln!(
        out,
        "/-\n  LeanVM.Guest.Data.Source\n\n  Generated by `guest-export` \
         (Proofs/lean_vm/scripts/guest-export); do not\n  edit. The aggregation \
         guest's source AST after `placeholder_map`.\n-/\n\nmodule\n\n{}\n\n\
         /-!\n# The aggregation guest's source\n\n`guests/lean_ethereum.py` as \
         `zkdsl_compiler::parse_with_replacements` returns it with\nthe deployed placeholders \
         (`placeholder_map`, at the bytecode's log size `bytecodeLog`): one definition\nper \
         function (`⟨name, params, returnShapes, body, inline⟩`), then the program over them and the constant arrays (`Data/Consts.lean`, with the global\nconstants).\n-/\n\nnamespace LeanVM.Guest.Data\n\n\
         open LeanVM.Guest.Source\n\n@[expose] public section\n\n{PROOF_OPTIONS}",
        generated("public import LeanVM.Guest.Source\npublic import LeanVM.Guest.Data.Consts\nmeta import LeanVM.Guest.DataLit")
    )
    .unwrap();
    for f in &ast.funcs {
        HOISTED.with(|h| *h.borrow_mut() = (f.name.clone(), Vec::new()));
        let body = func(f);
        for (name, arms) in HOISTED.with(|h| std::mem::take(&mut h.borrow_mut().1)) {
            writeln!(
                out,
                "/-- A `match`'s arms in `{}`. -/\ndef {name} : List Expr :=\n  data% {arms}\n",
                f.name
            )
            .unwrap();
        }
        writeln!(out, "/-- `{}`. -/\ndef fn_{} : Func :=\n  {}\n", f.name, f.name, body).unwrap();
    }
    let funcs = list(ast.funcs.iter().map(|f| format!("fn_{}", f.name)));
    let arrays = list(
        ast.const_arrays
            .iter()
            .map(|(name, _)| format!("({}, arr_{name})", string(name))),
    );
    writeln!(
        out,
        "/-- The guest. -/\ndef guest : Program :=\n  ⟨{funcs},\n   {arrays}⟩\n\nend\nend LeanVM.Guest.Data"
    )
    .unwrap();
    out
}

/// A word as its three limbs.
fn word(x: E) -> String {
    format!("({}, {}, {})", x.c0, x.c1, x.c2)
}

/// The compiler's test programs, read from the tree of `lean_vm` (the directory `root`), each with the public input and
/// the witness streams its annotations declare (`zkdsl_compiler/tests/suite/py_source.rs`).
fn render_programs(root: &Path) -> String {
    let dir = root.join("../../../crates/zkdsl_compiler/tests/programs");
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "py"))
        .collect();
    paths.sort();
    let mut out = String::from(
        "/-\n  LeanVMTests.Guest.Programs\n\n  Generated by `guest-export` \
         (Proofs/lean_vm/scripts/guest-export); do not\n  edit. The compiler's \
         test programs, `crates/zkdsl_compiler/tests/programs/*.py`.\n-/\n\nimport LeanVM.Guest.Source\n\n\
         namespace LeanVMTests.Guest.Programs\n\nopen LeanVM.Guest.Source\n\n/-- A test program: its AST, \
         the public input it publishes and its witness streams, each word as its limbs. -/\n\
         structure TestProgram where\n  name : String\n  program : Program\n  publicInput : List (Nat × Nat × Nat)\n  \
         streams : List (String × List (List (Nat × Nat × Nat)))\n\n",
    );
    let mut names = Vec::new();
    for path in paths {
        let file = path.file_stem().unwrap().to_string_lossy().into_owned();
        let src = std::fs::read_to_string(&path).unwrap();
        let ast = parse(&src).unwrap();
        let mut public = vec![E::new(0, 0, 0); 2];
        let mut streams: BTreeMap<String, Vec<Vec<E>>> = BTreeMap::new();
        for line in src.lines().map(str::trim) {
            if let Some(rest) = line.strip_prefix("# public_input:") {
                public = rest.split(',').map(|s| parse_const(s).unwrap()).collect();
            }
            if let Some(rest) = line.strip_prefix("# witness ") {
                let (name, vals) = rest.split_once(':').unwrap();
                let entry = vals.split(',').map(|s| parse_const(s).unwrap()).collect();
                streams.entry(name.trim().to_string()).or_default().push(entry);
            }
        }
        let funcs = list(ast.funcs.iter().map(|f| format!("\n    {}", func_at(f, 4))));
        let arrays = list(ast.const_arrays.iter().map(|(name, values)| {
            format!(
                "({}, {})",
                string(name),
                list(values.iter().map(|&v| word(v)))
            )
        }));
        let streams = list(streams.iter().map(|(k, es)| {
            format!(
                "({}, {})",
                string(k),
                list(es.iter().map(|e| list(e.iter().map(|&x| word(x)))))
            )
        }));
        writeln!(
            out,
            "/-- `{file}.py`. -/\ndef prog_{file} : TestProgram where\n  name := {}\n  program := ⟨{funcs},\n    {arrays}⟩\n  \
             publicInput := {}\n  streams := {streams}\n",
            string(&file),
            list(public.iter().map(|&x| word(x)))
        )
        .unwrap();
        names.push(format!("prog_{file}"));
    }
    writeln!(
        out,
        "/-- Every test program. -/\ndef all : List TestProgram := {}\n\nend LeanVMTests.Guest.Programs",
        list(names)
    )
    .unwrap();
    out
}


/// `Consts.lean`, `Source.lean` and `Programs.lean`, the test programs read from the tree of `lean_vm` (`root`).
pub fn files(root: &Path) -> Vec<File> {
    let kbc = guest().prog.len().trailing_zeros() as usize;
    let (ast, consts) = parse_with_constants(GUEST_SOURCE, &placeholder_map(kbc))
        .expect("the repository aggregation guest must parse");
    // The AST is the one the deployed bytecode was compiled from.
    let recompiled = compile(&ast);
    assert!(
        recompiled.prog.iter().map(bytecode::lean_op).eq(guest().prog.iter().map(bytecode::lean_op)),
        "the exported AST does not compile to the deployed guest"
    );
    vec![
        File {
            path: "LeanVM/Guest/Data/Consts.lean".into(),
            text: render_consts(&ast, &consts, kbc),
        },
        File {
            path: "LeanVM/Guest/Data/Source.lean".into(),
            text: render(&ast),
        },
        File {
            path: "tests/LeanVMTests/Guest/Programs.lean".into(),
            text: render_programs(root),
        },
    ]
}
