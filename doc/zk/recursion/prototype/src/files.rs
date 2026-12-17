//! Save and check a plain execution proof. The public descriptor only fixes
//! the program and input. A verifier never reads a child proof or sampler state.

use crate::{Bytecode, P, Value, bit_child, emit, opening, retain, walk, wide};
use isa::Prover;
use std::fs;
use std::io::{BufReader, Write};
use std::path::Path;

struct Statement {
    public: [u8; 32],
    shape: [u64; 8],
    stack: Vec<u64>,
}

fn shape(s: &verifier::Summary) -> [u64; 8] {
    let mut result = [0; 8];
    result[0] = s.log_memory as u64;
    result[1..7].copy_from_slice(&s.table_rows);
    result[7] = s.log_inv_rate as u64;
    result
}

fn cells(public: [u8; 32]) -> [Value; 2] {
    let (a, b) = verifier::Digest(public).halves();
    [a, b]
}

impl Statement {
    fn read(path: &Path) -> Self {
        let bytes = fs::read(path).expect("cannot read public statement");
        assert!(
            bytes.len() > 96 && bytes.len().is_multiple_of(8),
            "invalid public statement size"
        );
        let public = bytes[..32].try_into().unwrap();
        let mut limbs = bytes[32..].as_chunks::<8>().0.iter().copied().map(u64::from_le_bytes);
        let shape = std::array::from_fn(|_| limbs.next().unwrap());
        let stack = limbs.collect();
        Self { public, shape, stack }
    }

    fn write(&self, path: &Path) {
        let mut f = fs::File::create_new(path).unwrap();
        f.write_all(&self.public).unwrap();
        for word in self.shape.iter().chain(&self.stack) {
            f.write_all(&word.to_le_bytes()).unwrap();
        }
    }

    // All constants used by code generation come from the public descriptor.
    fn compile(&self) -> (wide::Large, crate::Read) {
        let child = Bytecode::new(&self.stack).expect("invalid child bytecode");
        emit::Builder::init(self.shape, cells(self.public));
        let read = walk(&child, &self.public, &[], true)
            .expect("unsupported child shape")
            .read;
        let g = emit::with(std::mem::take);
        assert!(g.pending.is_empty());
        assert!(g.next <= 260000, "child check does not fit the private area");
        (wide::place(g, 376), read)
    }

    fn prove(&self, child: &Path, out: &Path) {
        let code = verifier::Bytecode::new(&self.stack).expect("invalid child bytecode");
        let proof = fs::read(child).expect("cannot read private child proof");
        let verified = verifier::verify_execution(&code, &self.public, &proof).expect("invalid child proof");
        assert_eq!(shape(&verified), self.shape, "wrong child shape");
        let child_layout = verifier::layout::build_layout(&code, self.shape[0], &self.shape[1..7]).unwrap();
        let streams = opening::witness(&verified.read, child_layout.stack_lanes);
        let (schedule, read) = self.compile();
        assert_eq!(read.scalars, verified.read.scalars.len());
        assert_eq!(read.levels, verified.read.openings.len());
        let layout =
            verifier::layout::build_layout(schedule.program.bytecode(), 27, &wide::ROWS.map(|x| x as u64)).unwrap();
        assert_eq!((layout.stack_log, layout.stack_lanes), (30, 61));
        P::set_low_memory(true);
        #[cfg(not(feature = "bounded"))]
        eprintln!("ordinary build checks the nonce limit only after search, use bounded.py to cap the search");
        let source = std::env::var_os("WRAPPER_COINS").unwrap_or_else(|| "/dev/urandom".into());
        let mut rng = BufReader::with_capacity(1 << 20, fs::File::open(source).expect("private random stream"));
        let bytes = retain::sample(&schedule, &layout, &streams, cells(self.public), self.public, &mut rng)
            .expect("private retries exhausted");
        let mut f = fs::File::create_new(out).expect("cannot create output proof");
        f.write_all(&bytes).unwrap();
        println!("saved {} ordinary proof bytes", bytes.len());
    }

    fn check(&self, path: &Path) {
        let (schedule, _) = self.compile();
        let bytes = fs::read(path).expect("cannot read wrapper proof");
        verifier::verify_execution(schedule.program.bytecode(), &self.public, &bytes).expect("wrapper proof rejected");
        println!("verified {} ordinary proof bytes", bytes.len());
    }
}

fn example(dir: &Path) {
    fs::create_dir(dir).expect("choose a new example directory");
    let mut public = [0; 32];
    public[16] = 9;
    public[31] = 11;
    let child = bit_child();
    let mut previous = None;
    for bit in 0..2 {
        let input = [("bit".to_owned(), vec![vec![Value::new(bit, 0, 0)]])];
        let (proof, _) = P::prove(&child, &input, cells(public), 4).unwrap();
        let s = verifier::verify_execution(child.bytecode(), &public, &proof).unwrap();
        let sizes = shape(&s);
        if let Some(prior) = previous {
            assert_eq!(sizes, prior);
        } else {
            Statement {
                public,
                shape: sizes,
                stack: child.stacked_bytecode().to_vec(),
            }
            .write(&dir.join("statement.bin"));
            previous = Some(sizes);
        }
        fs::write(dir.join(format!("private-{bit}.proof")), proof).unwrap();
    }
}

pub fn run() {
    let mut args = std::env::args_os().skip(1);
    let mode = args.next().unwrap();
    let files: Vec<_> = args.map(std::path::PathBuf::from).collect();
    match (mode.to_str(), files.as_slice()) {
        (Some("--example"), [dir]) => example(dir),
        (Some("--wrap"), [statement, child, out]) => Statement::read(statement).prove(child, out),
        (Some("--check"), [statement, proof]) => Statement::read(statement).check(proof),
        _ => panic!("expected --example DIR, --wrap STATEMENT CHILD OUTPUT or --check STATEMENT PROOF"),
    }
}
