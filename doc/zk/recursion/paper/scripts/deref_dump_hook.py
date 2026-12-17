"""Section 35: adds the private DEREF_DUMP hook to a copy of the prototype (run in doc/zk/recursion/prototype of the copy).

Then `DEREF_DUMP=dump.txt hint-wrapper --wide-layout 376` writes the dump that deref_dump_check.py reads. Never apply to
the repository itself.
"""

p = "src/wide.rs"
s = open(p).read()
anchor = "    prog.resize(L, Op::Set { o: ZERO, k: E::ZERO });\n"
assert s.count(anchor) == 1 and "DEREF_DUMP" not in s
dump = """    if let Ok(path) = std::env::var("DEREF_DUMP") {
        use std::io::Write;
        let mut f = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
        for op in &prog {
            match op {
                Op::Xor { a, b, c } => writeln!(f, "X {a} {b} {c}"),
                Op::Mul { a, b, c } => writeln!(f, "M {a} {b} {c}"),
                Op::Set { o, .. } => writeln!(f, "S {o}"),
                Op::Deref { o1, o2, o3, .. } => writeln!(f, "D {o1} {o2} {o3}"),
                Op::Jump { oc, od, of } => writeln!(f, "J {oc} {od} {of}"),
                Op::Keccak { .. } => writeln!(f, "K"),
            }
            .unwrap();
        }
        let mut j = 0;
        while j < m.slots.len() {
            let k = m.slots[j];
            let i = j;
            while j < m.slots.len() && m.slots[j] == k {
                j += 1;
            }
            let code = match k {
                Kind::Free => "F".to_string(),
                Kind::Computed => "C".to_string(),
                Kind::Supplied => "P".to_string(),
                Kind::Uniform(n) => format!("U{n}"),
            };
            writeln!(f, "R {i} {} {code}", j - i).unwrap();
        }
        for o in &advice.orders {
            writeln!(f, "O {} {} {} {}", o.pointers[0], o.pointers[1], o.addresses[0], o.addresses[1]).unwrap();
        }
    }
"""
open(p, "w").write(s.replace(anchor, dump + anchor))


s = open(p).read()
old = '                Op::Keccak { .. } => writeln!(f, "K"),\n'
new = ('                Op::Keccak { m, tail, b8, cap, out, x, flags } => writeln!(\n'
       '                    f,\n'
       '                    "K {} {} {} {} {tail} {b8} {cap} {out} {} {} {}",\n'
       '                    m[0], m[1], m[2], m[3], x[0], x[1], u8::from(flags.state)\n'
       '                ),\n')
assert s.count(old) == 1
open(p, "w").write(s.replace(old, new))
