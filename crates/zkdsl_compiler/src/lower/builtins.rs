//! The precompile and the hints: the two places a value arrives without an
//! instruction computing it.
//!
//! `keccak` is a STATEMENT, not an expression: it writes the digest into a
//! run the caller names, so a pre-written destination checks the digest instead
//! of computing it, by the same write-once rule as any store.
//!
//! A hint writes values the prover chose and the circuit did not, so **the
//! program must constrain them**. A hint names its destination's PHYSICAL cells,
//! and since every store emits there is nothing for the compiler to prepare: a
//! later `s[k] = <checked value>` is a second write of that cell, which is the
//! assertion that pins the hinted value.

use super::*;

impl FnLower<'_> {
    /// `keccak(a, b, out, tail=, len=, trunc=, imm=)`: the Keccak-256 of a message of at most 128 bytes, one
    /// `KECCAK` instruction. The message cells are `a ‖ b ‖ tail` (two, two and four cells;
    /// `tail` omitted is none), and the message is their first `len` bytes (by default all of
    /// them, 64 bytes without `tail` and 128 with). A cell wholly past `len` must be a literal
    /// zero; the bytes past `len` in the cell where the message ends must be zero, unchecked.
    /// `imm=`, a compile-time 64-bit word, is added to the high limb of message cell 2.
    ///
    /// A 2-cell `out` receives the digest and a 1-cell `out` its first cell (write-once: a pre-written `out` asserts
    /// it). `trunc=1` writes the digest's first 18 bytes as a slot.
    ///
    /// `state=` is the Fiat-Shamir duplex step in overwrite mode instead, with no padding: the eight message cells
    /// are lanes `0..16`, and lanes `16..25` are the state's (its cells 8 to 12), `state` a 13-cell run or a pointer
    /// to one. `out` is a 13-cell run: the new state, its rate in the even layout.
    fn lower_keccak(&mut self, args: &[Expr]) {
        let kwargs = self.keccak_kwargs(
            args,
            "keccak",
            &["a", "b", "out"],
            &["tail", "len", "state", "trunc", "imm"],
        );
        let mut cells = self.keccak_operand(&args[0], 2);
        cells.extend(self.keccak_operand(&args[1], 2));
        if let Some(tail) = kwargs.get("tail") {
            cells.extend(self.keccak_operand(tail, 4));
        }
        let imm = self.keccak_int(&kwargs, "imm", u128::from(u64::MAX)).unwrap_or(0) as u64;
        if let Some(state) = kwargs.get("state") {
            if kwargs.contains_key("len") || kwargs.contains_key("trunc") {
                self.fail("keccak state= is a duplex step: it takes no len= or trunc=")
            }
            // The state's cells 8 to 12: `b8`, then the capacity.
            let kept = self.state_run(state, BLOCK_CELLS - 1);
            cells.resize(BLOCK_CELLS as usize - 1, SpongeCell::Zero);
            cells.push(SpongeCell::Cell(kept));
            let out = self.keccak_out(&args[2], false, true);
            let (m, run, b8) = self.block_operands(&cells);
            let flags = KeccakFlags {
                st: true,
                ..KeccakFlags::default()
            };
            self.emit_keccak(LOp::Keccak {
                m,
                run,
                b8,
                cap: kept + 1,
                c: out.run,
                imm,
                flags,
            });
            self.keccak_finish(out);
            return;
        }
        let len = self.keccak_len(&kwargs, cells.len());
        let trunc = self.keccak_int(&kwargs, "trunc", 1) == Some(1);
        let out = self.keccak_out(&args[2], trunc, false);
        self.emit_keccak_message(cells, Some(len), None, &out, imm);
        self.keccak_finish(out);
    }

    /// `keccak_row(cells, out, cap=, imm=, free=, <flags>)`: one `KECCAK` with every operand named, no padding added.
    /// `cells` is a list of the nine message cells (a literal `0` the shared zero cell), the 7th and 8th read as a run;
    /// `out` the stack run the flags write: 13 cells under `st`, 2 under `w1`, else 1; `cap` the four capacity cells, a
    /// run (the shared zero run by default); `imm` a compile-time element of K, in the field's arithmetic;
    /// `free="name"` the stream of the hinted value (`RHint::KeccakFree`). The flags are `isa::KeccakFlags`'s,
    /// compile-time keywords: `odd`, `w0`, `w1`, `trunc`, `st`, `out_odd`, `kp`, `start`, `chain`, `node_l`, `node_r`,
    /// `dig`, `enc` (0 or 1), `shift=s` and `sw=c` (0 to 7), and they must form a bytecode word the verifier accepts.
    fn lower_keccak_row(&mut self, args: &[Expr]) {
        const BITS: [&str; 13] = [
            "odd", "w0", "w1", "trunc", "st", "out_odd", "kp", "start", "chain", "node_l", "node_r", "dig", "enc",
        ];
        let allowed: Vec<&str> = ["cap", "imm", "free", "shift", "sw"].into_iter().chain(BITS).collect();
        let kwargs = self.keccak_kwargs(args, "keccak_row", &["cells", "out"], &allowed);
        let bit = |key: &str| self.keccak_int(&kwargs, key, 1) == Some(1);
        let small = |key: &str| self.keccak_int(&kwargs, key, 7).map(|v| v as u8);
        let flags = KeccakFlags {
            in_odd: bit("odd"),
            w0: bit("w0"),
            w1: bit("w1"),
            trunc: bit("trunc"),
            st: bit("st"),
            out_odd: bit("out_odd"),
            kp: bit("kp"),
            start: bit("start"),
            chain: bit("chain"),
            node_l: bit("node_l"),
            node_r: bit("node_r"),
            shift: small("shift"),
            dig: bit("dig"),
            sw: small("sw"),
            enc: bit("enc"),
        };
        // A compile-time element of K, in the field's arithmetic (`+` XOR, `*` the product).
        let imm = kwargs.get("imm").map_or(0, |e| match self.try_field_const(e) {
            Some(v) if v.c1 == 0 => v.c0,
            _ => self.fail(format!("keccak_row imm= is a compile-time element of K, got `{e:?}`")),
        });
        if flags.word().is_none() {
            self.fail(format!(
                "keccak_row's flags {flags:?} combine as no bytecode word may (`verifier::keccak_flags_are_valid`)"
            ))
        }
        let free = self.free_stream(&kwargs, "keccak_row");
        if free.is_some() != flags.free() {
            self.fail("keccak_row takes free= exactly when a flag hints a value (start, node_l, node_r, dig, enc)")
        }
        let cells = self.sponge_cells(&args[0]);
        if cells.len() != BLOCK_CELLS as usize {
            self.fail(format!(
                "keccak_row reads {BLOCK_CELLS} message cells, got {}",
                cells.len()
            ))
        }
        let (m, run, b8) = self.block_operands(&cells);
        let cap = match kwargs.get("cap") {
            Some(e) => match self.cell_run(e) {
                CellRun::Stack { base, len: CAP_CELLS } => base,
                CellRun::Heap {
                    ptr,
                    lo,
                    len: CAP_CELLS,
                } => self.heap_to_stack(ptr, lo, CAP_CELLS),
                _ => self.fail(format!("keccak_row cap= is a run of {CAP_CELLS} cells")),
            },
            None => self.keccak_pad_run() + 1,
        };
        let written = keccak_out_len(&flags);
        let c = match self.cell_run(&args[1]) {
            CellRun::Stack { base, len } if len == written => base,
            CellRun::Stack { len, .. } => self.fail(format!(
                "keccak_row's flags write a {written}-cell out, got {len} cells"
            )),
            CellRun::Heap { .. } => self.fail("keccak_row writes a stack run"),
        };
        // The hint fires right before the instruction, after any cell the operands needed.
        if let Some(name) = free {
            self.pending.push(Hint::Resolved(RHint::KeccakFree { name }));
        }
        self.emit_keccak(LOp::Keccak {
            m,
            run,
            b8,
            cap,
            c,
            imm,
            flags,
        });
    }

    /// The `free="name"` keyword's stream name, if given.
    fn free_stream(&self, kwargs: &HashMap<&str, &Expr>, f: &str) -> Option<String> {
        kwargs.get("free").map(|e| match e {
            Expr::Str(name) => name.clone(),
            _ => self.fail(format!("{f} free= is a stream name, a string literal")),
        })
    }

    /// The compile-time integer keyword `key`, at most `max`, if given.
    fn keccak_int(&self, kwargs: &HashMap<&str, &Expr>, key: &str, max: u128) -> Option<u128> {
        let e = kwargs.get(key)?;
        let v = self
            .try_const_int(e)
            .unwrap_or_else(|| self.fail(format!("keccak `{key}` must be a compile-time integer, got `{e:?}`")));
        if v > max {
            self.fail(format!("keccak `{key}` is at most {max}, got {v}"))
        }
        Some(v)
    }

    /// `keccak_cells(cells, out, state=, len=, final=, trunc=, imm=)`: the Keccak-256 of the message the
    /// cells hold, 136 bytes a `KECCAK` instruction, into `out` as for [`Self::lower_keccak`].
    /// `cells` is a run (a `StackBuf`, or a slice with compile-time bounds) or a list of words,
    /// and the message is their first `len` bytes (all of them by default; past `len`, as for
    /// [`Self::lower_keccak`]). Each block after the first is XORed into the state the block before it wrote.
    ///
    /// `state=`, a 13-cell run whose rate is in the even layout (a `final=0` call's `out`) or a pointer to one,
    /// continues a hash at a block boundary: the cells start a block. `final=0` absorbs the cells zero-extended to
    /// whole blocks, with no padding, and writes the state into the 13-cell `out`, its rate in the even layout: the
    /// start of a hash continued later, or a bare permutation.
    fn lower_keccak_cells(&mut self, args: &[Expr]) {
        let kwargs = self.keccak_kwargs(
            args,
            "keccak_cells",
            &["cells", "out"],
            &["state", "len", "final", "trunc", "imm"],
        );
        let comprehension;
        let list = match &args[0] {
            Expr::ListComp(body, var, lo, hi) => {
                let bound = |e: &Expr| {
                    self.try_const_int(e).unwrap_or_else(|| {
                        self.fail(format!(
                            "a list comprehension's bounds must be compile-time integers, got `{e:?}`"
                        ))
                    })
                };
                let (lo, hi) = (bound(lo), bound(hi));
                if hi.saturating_sub(lo) > MAX_COMPREHENSION_WORDS {
                    self.fail(format!(
                        "a list comprehension expands to at most {MAX_COMPREHENSION_WORDS} words"
                    ))
                }
                comprehension = Expr::ListLit(
                    (lo..hi)
                        .map(|i| crate::parser::subst_var(body, var, &Expr::Lit(i)))
                        .collect(),
                );
                &comprehension
            }
            e => e,
        };
        let cells = self.sponge_cells(list);
        if cells.is_empty() {
            self.fail("keccak_cells hashes at least one cell")
        }
        let is_final = self.keccak_int(&kwargs, "final", u128::MAX).is_none_or(|v| v != 0);
        let final_len = if is_final {
            Some(self.keccak_len(&kwargs, cells.len()))
        } else {
            if kwargs.contains_key("len") || kwargs.contains_key("trunc") {
                self.fail("keccak_cells final=0 absorbs whole cells: it takes no len= or trunc=")
            }
            None
        };
        let state = kwargs.get("state").map(|state| self.state_run(state, 0));
        let trunc = self.keccak_int(&kwargs, "trunc", 1) == Some(1);
        let imm = self.keccak_int(&kwargs, "imm", u128::from(u64::MAX)).unwrap_or(0) as u64;
        let out = self.keccak_out(&args[1], trunc, !is_final);
        self.emit_keccak_message(cells, final_len, state, &out, imm);
        self.keccak_finish(out);
    }

    /// The message length `len=` names, at most the `n` cells' bytes and all of them by default, and below `2^32`.
    fn keccak_len(&self, kwargs: &HashMap<&str, &Expr>, n: usize) -> u32 {
        let bytes = 16 * n as u128;
        let len = self.keccak_int(kwargs, "len", u128::MAX).unwrap_or(bytes);
        if len > bytes {
            self.fail(format!("keccak len= {len} is past the {bytes} bytes of its {n} cells"))
        };
        u32::try_from(len).unwrap_or_else(|_| self.fail(format!("a keccak message of {len} bytes is not below 2^32")))
    }

    /// The keywords after builtin `f`'s `positional` arguments, checked against `allowed`.
    fn keccak_kwargs<'e>(
        &self,
        args: &'e [Expr],
        f: &str,
        positional: &[&str],
        allowed: &[&str],
    ) -> HashMap<&'e str, &'e Expr> {
        let first_kw = args
            .iter()
            .position(|a| matches!(a, Expr::Call(name, _) if name.starts_with("__kw_")))
            .unwrap_or(args.len());
        if first_kw != positional.len() {
            self.fail(format!(
                "{f} takes {} positional arguments: ({})",
                positional.len(),
                positional.join(", ")
            ))
        };
        let kws = &args[first_kw..];
        if !(kws
            .iter()
            .all(|a| matches!(a, Expr::Call(name, v) if name.starts_with("__kw_") && v.len() == 1)))
        {
            self.fail("keyword arguments must follow the positional keccak arguments")
        };
        let mut kwargs: HashMap<&str, &Expr> = HashMap::new();
        for kw in kws {
            let Expr::Call(name, value) = kw else { unreachable!() };
            let key = name.strip_prefix("__kw_").unwrap();
            if kwargs.insert(key, &value[0]).is_some() {
                self.fail(format!("duplicate keccak keyword `{key}`"))
            };
        }
        if !(kwargs.keys().all(|k| allowed.contains(k))) {
            // Sorted: a `HashMap`'s order would make the same mistake report
            // differently between builds.
            let mut bad: Vec<&&str> = kwargs.keys().filter(|k| !allowed.contains(k)).collect();
            bad.sort_unstable();
            self.fail(format!("unknown keccak keyword {bad:?}; the keywords are {allowed:?}"))
        };
        kwargs
    }

    /// Where a `keccak` writes: the stack run the instruction targets, the output cells it writes there (the ones
    /// the destination holds), and what to copy out of it afterwards. `trunc`: the digest truncated to its first 18
    /// bytes, as a slot (a 2-cell destination). `state`: the 13-cell state.
    fn keccak_out(&mut self, e: &Expr, trunc: bool, state: bool) -> KeccakOut {
        let want = |len: u32| {
            if state {
                len == STATE_CELLS
            } else {
                len == 1 || len == 2
            }
        };
        let out = match self.cell_run(e) {
            CellRun::Stack { base, len } if want(len) => KeccakOut {
                run: base,
                cells: len,
                heap: None,
                trunc,
            },
            CellRun::Heap { ptr, lo, len } if want(len) => KeccakOut {
                run: self.alloc_stack(len),
                cells: len,
                heap: Some((ptr, lo)),
                trunc,
            },
            _ if state => self.fail(format!("a keccak state is written to a {STATE_CELLS}-cell run")),
            _ => self.fail("a keccak destination is a 2-cell run (the digest) or a 1-cell run (its first cell)"),
        };
        if trunc && out.cells != 2 {
            self.fail("keccak trunc=1 writes a slot: a 2-cell destination")
        }
        out
    }

    /// Copy the cells [`Self::keccak_out`] promised to a heap destination.
    fn keccak_finish(&mut self, out: KeccakOut) {
        if let Some((ptr, lo)) = out.heap {
            self.deref_run(ptr, lo, out.cells, out.run);
        }
    }

    /// The consecutive frame cells holding cells `from..13` of the state `e`: a 13-cell stack run's in place, a
    /// 13-cell heap run's, or those of the 13-cell heap run a scalar points to, through the stack (a `DEREF` a cell).
    fn state_run(&mut self, e: &Expr, from: u32) -> Off {
        let run = match e {
            Expr::Slice(..) => self.cell_run(e),
            Expr::Var(_) if self.stack_of(e).is_some() => self.cell_run(e),
            Expr::ListLit(_) | Expr::ListComp(..) | Expr::Str(_) => self.fail(format!(
                "a keccak state is a {STATE_CELLS}-cell run, or a pointer to one"
            )),
            pointer => self.cell_run(&Expr::Slice(
                Arc::new(pointer.clone()),
                Arc::new(Expr::Lit(0)),
                Arc::new(Expr::Lit(STATE_CELLS.into())),
            )),
        };
        match run {
            CellRun::Stack { base, len: STATE_CELLS } => base + from,
            CellRun::Heap {
                ptr,
                lo,
                len: STATE_CELLS,
            } => self.heap_to_stack(ptr, lo + from, STATE_CELLS - from),
            _ => self.fail(format!(
                "a keccak state is a {STATE_CELLS}-cell run, or a pointer to one"
            )),
        }
    }

    /// Emit the `KECCAK` blocks absorbing `cells`, the first into the 13-cell `state` if given (else the zero
    /// state), each later one into the state the block before it wrote; the last writes its cells of `out`. With
    /// `final_len` the message is the cells' first `final_len` bytes, padded; without, the cells zero-extended to
    /// whole blocks, and the last block writes the state. `imm` is added to the high limb of the first block's cell 2.
    fn emit_keccak_message(
        &mut self,
        mut cells: Vec<SpongeCell>,
        final_len: Option<u32>,
        mut state: Option<Off>,
        out: &KeccakOut,
        imm: u64,
    ) {
        let blocks = match final_len {
            Some(len) => keccak256::permutations(len as usize),
            None => (16 * cells.len()).div_ceil(RATE),
        };
        // Block `k` reads the nine cells from `17k / 2`.
        let read = 17 * (blocks - 1) / 2 + BLOCK_CELLS as usize;
        if cells.len() < read {
            cells.resize(read, SpongeCell::Zero);
        }
        if let Some(len) = final_len {
            // A cell wholly past the message would be absorbed (or, past the last block,
            // dropped) as if it were part of it.
            let past = (len as usize).div_ceil(16);
            if let Some(k) = (past..cells.len()).find(|&k| !matches!(cells[k], SpongeCell::Zero)) {
                self.fail(format!(
                    "keccak len= {len} ends before message cell {k}, which is not a literal 0"
                ))
            }
            self.xor_byte(&mut cells, len as usize, keccak256::PAD_FIRST);
            self.xor_byte(&mut cells, blocks * RATE - 1, keccak256::PAD_LAST);
        }
        // Block `k` is read in the layout of its parity, so each block but the last writes its state in the next
        // one's layout; a state the last block writes is in the even layout.
        for k in 0..blocks {
            let last = k + 1 == blocks;
            let block = &cells[17 * k / 2..][..BLOCK_CELLS as usize];
            let (m, run, b8) = match state {
                None => self.block_operands(block),
                Some(st) => self.block_operands_into(block, st),
            };
            let cap = state.map_or_else(|| self.keccak_pad_run() + 1, |st| st + BLOCK_CELLS);
            let mut flags = KeccakFlags {
                in_odd: k % 2 == 1,
                ..KeccakFlags::default()
            };
            let c = if !last {
                flags.st = true;
                flags.out_odd = k % 2 == 0;
                self.alloc_stack(STATE_CELLS)
            } else if final_len.is_none() {
                flags.st = true;
                out.run
            } else {
                flags.w0 = true;
                flags.w1 = out.cells == 2;
                flags.trunc = out.trunc;
                out.run
            };
            self.emit_keccak(LOp::Keccak {
                m,
                run,
                b8,
                cap,
                c,
                imm: if k == 0 { imm } else { 0 },
                flags,
            });
            state = Some(c);
        }
    }

    /// Emit a `KECCAK`, rejecting one that writes a cell it reads: its write would conflict with the value read.
    fn emit_keccak(&mut self, op: LOp) {
        let LOp::Keccak {
            m,
            run,
            b8,
            cap,
            c,
            flags,
            ..
        } = op
        else {
            unreachable!("a KECCAK")
        };
        let reads =
            |o: &Off| m.contains(o) || (run..run + 2).contains(o) || *o == b8 || (cap..cap + CAP_CELLS).contains(o);
        if keccak_written(c, &flags).iter().any(reads) {
            self.fail("a keccak writes a cell it reads: its out overlaps its message, state or cap")
        }
        self.emit(op);
    }

    /// XOR the byte `v` into byte `at` of the message cells.
    fn xor_byte(&mut self, cells: &mut [SpongeCell], at: usize, v: u8) {
        let (cell, byte) = (at / 16, at % 16);
        let w = u64::from(v) << (8 * (byte % 8));
        let v = if byte < 8 { F128::new(w, 0) } else { F128::new(0, w) };
        cells[cell] = match cells[cell] {
            SpongeCell::Zero => SpongeCell::Const(v),
            SpongeCell::Const(c) => SpongeCell::Const(c + v),
            SpongeCell::Cell(o) => {
                let (k, dst) = (self.const_cell(v), self.fresh());
                self.emit(LOp::Xor { a: o, b: k, c: dst });
                SpongeCell::Cell(dst)
            }
        };
    }

    /// A block's nine cells as a `KECCAK`'s operands: the six `m` cells, the `run` of cells 6 and 7, and `b8`.
    fn block_operands(&mut self, block: &[SpongeCell]) -> ([Off; 6], Off, Off) {
        let m = [0, 1, 2, 3, 4, 5].map(|i| self.sponge_cell(block[i]));
        let run = self.sponge_run(&block[6..8]);
        (m, run, self.sponge_cell(block[8]))
    }

    /// A block's nine cells XORed into the rate cells of the state `st` they line up with, as a `KECCAK`'s operands:
    /// a known-zero cell is the state cell itself.
    fn block_operands_into(&mut self, block: &[SpongeCell], st: Off) -> ([Off; 6], Off, Off) {
        let m = [0, 1, 2, 3, 4, 5].map(|i| self.sponge_xor(st + i, block[i as usize], None));
        let run = if block[6..8].iter().all(|c| matches!(c, SpongeCell::Zero)) {
            st + 6
        } else {
            let t = self.alloc_stack(2);
            for j in 0..2 {
                self.sponge_xor(st + 6 + j, block[6 + j as usize], Some(t + j));
            }
            t
        };
        (m, run, self.sponge_xor(st + 8, block[8], None))
    }

    /// `state ⊕ c`, into `dst` if given: a zero `c` is the state cell itself (or a copy of it into `dst`).
    fn sponge_xor(&mut self, state: Off, c: SpongeCell, dst: Option<Off>) -> Off {
        if let SpongeCell::Zero = c {
            return match dst {
                Some(d) => {
                    self.copy(state, d);
                    d
                }
                None => state,
            };
        }
        let other = self.sponge_cell(c);
        let d = dst.unwrap_or_else(|| self.fresh());
        self.emit(LOp::Xor {
            a: state,
            b: other,
            c: d,
        });
        d
    }

    /// Consecutive frame cells holding `cells` (a block's two `run` cells): where they already lie, a window of the
    /// padding run, or a fresh copy.
    fn sponge_run(&mut self, cells: &[SpongeCell]) -> Off {
        let at = |k: usize| match cells[k] {
            SpongeCell::Cell(o) => o.checked_sub(k as u32),
            _ => None,
        };
        if let Some(base) = at(0)
            && (1..cells.len()).all(|k| at(k) == Some(base))
        {
            return base;
        }
        let zero = |c: &SpongeCell| matches!(c, SpongeCell::Zero);
        if cells.iter().all(zero) {
            return self.keccak_pad_run() + 1;
        }
        if matches!(cells[0], SpongeCell::Const(v) if v == keccak_pad_value()) && cells[1..].iter().all(zero) {
            return self.keccak_pad_run();
        }
        let t = self.alloc_stack(cells.len() as u32);
        for (j, &c) in cells.iter().enumerate() {
            let dst = t + j as u32;
            match c {
                SpongeCell::Zero => self.set_const(dst, F128::ZERO),
                SpongeCell::Const(v) => self.set_const(dst, v),
                SpongeCell::Cell(o) => self.copy(o, dst),
            }
        }
        t
    }

    /// The statement-position builtins, `true` if `f` was one of them (else the
    /// caller emits an ordinary call). The `hint_*` ones queue prover-side
    /// advice, re-checked in-circuit by their caller: `hint_decompose_bits`
    /// writes a value's bits into a buffer, `hint_decompose_bits_exponent` the
    /// bits of `n` where the value is `g^n` (a bounded dlog at witness
    /// generation), `hint_f128_limbs` a value's coordinate limbs.
    pub(super) fn lower_builtin(&mut self, f: &str, args: &[Expr]) -> bool {
        match f {
            "hint_decompose_bits" | "hint_decompose_bits_exponent" => {
                let plain = f == "hint_decompose_bits";
                if args.len() != 3 {
                    self.fail(format!(
                        "{f} takes `(bits, value, nbits)`, got {} arguments",
                        args.len()
                    ))
                };
                let nbits = self.const_index(&args[2]);
                if !plain && nbits > MAX_EXPONENT_BITS {
                    self.fail(format!("{f} writes at most {MAX_EXPONENT_BITS} bits, got {nbits}"))
                }
                let bits = self.bits_dest(&args[0], nbits, f);
                let value = self.expr(&args[1]);
                self.pending.push(Hint::Resolved(if plain {
                    if nbits > 128 {
                        self.fail(format!("{f} reads {nbits} bits of a 128-bit word"))
                    };
                    RHint::BitDecompose { value, bits, nbits }
                } else {
                    RHint::BitDecomposeExp { value, bits, nbits }
                }));
            }
            "hint_windows_exponent" => {
                if !(5..=6).contains(&args.len()) {
                    self.fail(format!(
                        "{f} takes `(dest, value, start, width, count[, at])`, got {} arguments",
                        args.len()
                    ))
                };
                let start = self.const_index(&args[2]);
                let width = self.const_index(&args[3]);
                let count = self.const_index(&args[4]);
                if !(1..=16).contains(&width) || u64::from(start) + u64::from(width) * u64::from(count) > 128 {
                    self.fail(format!("{f}: windows of 1..=16 bits inside a 128-bit word"))
                };
                let at = args.get(5).map_or(0, |at| self.const_index(at));
                let dest = self.bits_dest(&args[0], at.saturating_add(count), f);
                let value = self.expr(&args[1]);
                self.pending.push(Hint::Resolved(RHint::WindowsExp {
                    value,
                    dest,
                    at,
                    start,
                    width,
                    count,
                }));
            }
            "hint_decompose_digits_exponent" => {
                // (dest, value, nbits, ndigits, digit_bits, start): g^digit for the
                // base-2^digit_bits digits of n >> start, value = g^n, n < 2^nbits; start
                // a compile-time integer or a runtime g-power g^start.
                if args.len() != 6 {
                    self.fail(format!(
                        "{f} takes `(dest, value, nbits, ndigits, digit_bits, start)`, got {} arguments",
                        args.len()
                    ))
                };
                let nbits = self.const_index(&args[2]);
                let ndigits = self.const_index(&args[3]);
                let digit_bits = self.const_index(&args[4]);
                if nbits > MAX_EXPONENT_BITS || !(1..=16).contains(&digit_bits) {
                    self.fail(format!("{f}: nbits <= {MAX_EXPONENT_BITS} and 1 <= digit_bits <= 16"))
                }
                let dst = self.bits_dest(&args[0], ndigits, f);
                let value = self.expr(&args[1]);
                // An integer start is a bit offset, refused past `u32` as every compile-time index is: only a
                // start with no integer reading is a runtime g-power.
                let (start, start_cell) = match self.try_const_int(&args[5]) {
                    Some(_) => (self.const_index(&args[5]), None),
                    None => (0, Some(self.expr(&args[5]))),
                };
                self.pending.push(Hint::Resolved(RHint::DigitDecomposeExp {
                    value,
                    dst,
                    nbits,
                    ndigits,
                    digit_bits,
                    start,
                    start_cell,
                }));
            }
            "keccak" => self.lower_keccak(args),
            "keccak_cells" => self.lower_keccak_cells(args),
            "keccak_row" => self.lower_keccak_row(args),
            "free_skip" => {
                // Pop the stream's next entry for no row: an iteration whose hinted values are not all used keeps its
                // stream's pops per iteration constant.
                let kwargs = self.keccak_kwargs(args, "free_skip", &[], &["free"]);
                let name = self
                    .free_stream(&kwargs, "free_skip")
                    .unwrap_or_else(|| self.fail("free_skip(free=\"name\") takes a stream name"));
                self.pending.push(Hint::Resolved(RHint::KeccakFree { name }));
            }
            "assert_in_k" => {
                if args.len() != 2 {
                    self.fail("assert_in_k(a, b) takes two scalar cells")
                };
                let a = self.expr(&args[0]);
                let b = self.expr(&args[1]);
                let zero = self.zero();
                self.emit(LOp::Jump { oc: zero, od: a, of: b });
            }
            "assert_gpow" => {
                // One `DEREF` through `x`: the memory bus then proves `x = g^e` with
                // `e < 2^h`, the lower half of a range check, its target a touch cell.
                if args.len() != 1 {
                    self.fail("assert_gpow(x) takes one scalar cell")
                };
                let x = self.expr(&args[0]);
                let t = self.fresh();
                self.deref(x, 0, t, DerefMode::Cell);
            }
            "hint_f128_limbs" => {
                if args.len() != 2 {
                    self.fail(format!(
                        "hint_f128_limbs takes two arguments, `(dest, value)`, got {}",
                        args.len()
                    ))
                };
                self.check_bound(&args[0]);
                let (base, len) = self.stack_of(&args[0]).unwrap_or_else(|| {
                    self.fail(format!(
                        "hint_f128_limbs writes 1..=2 frame cells, so its destination must be a \
                             StackBuf, got `{:?}`",
                        args[0]
                    ))
                });
                if !((1..=2).contains(&len)) {
                    self.fail("hint_f128_limbs destination must have 1..=2 cells")
                };
                let value = self.expr(&args[1]);
                // Names the physical cells, as the two consumers above do: whatever
                // the program stores into them afterwards is a second write, and so
                // the assertion that pins these limbs.
                self.pending
                    .push(Hint::Resolved(RHint::FieldLimbs { value, base, len }));
            }
            _ => return false,
        }
        true
    }

    /// The message cells `e` names: a list literal's words (a literal `0` known to be zero,
    /// which lets a constant window of the padding run stand in for it), or a run of cells, a
    /// heap run bridged through the stack since `KECCAK` addresses only frame cells.
    fn sponge_cells(&mut self, e: &Expr) -> Vec<SpongeCell> {
        if let Expr::ListLit(words) = e {
            return words
                .iter()
                .map(|w| match self.try_const_int(w) {
                    Some(0) => SpongeCell::Zero,
                    _ => SpongeCell::Cell(self.expr(w)),
                })
                .collect();
        }
        let (base, len) = match self.cell_run(e) {
            CellRun::Stack { base, len } => (base, len),
            CellRun::Heap { ptr, lo, len } => (self.heap_to_stack(ptr, lo, len), len),
        };
        (0..len).map(|k| SpongeCell::Cell(base + k)).collect()
    }

    /// A `keccak` operand: [`Self::sponge_cells`] of exactly `n` cells.
    fn keccak_operand(&mut self, e: &Expr, n: usize) -> Vec<SpongeCell> {
        let cells = self.sponge_cells(e);
        if cells.len() != n {
            match e {
                Expr::ListLit(_) => self.fail(format!(
                    "a keccak operand written as a list needs exactly {n} words, got {}",
                    cells.len()
                )),
                _ => self.fail(format!(
                    "this keccak operand spans exactly {n} cells; slice a larger buffer: `buf[lo:lo + {n}]`"
                )),
            }
        }
        cells
    }

    /// A frame cell holding `c`.
    fn sponge_cell(&mut self, c: SpongeCell) -> Off {
        match c {
            SpongeCell::Zero => self.keccak_pad_run() + 1,
            SpongeCell::Const(v) if v == keccak_pad_value() => self.keccak_pad_run(),
            SpongeCell::Const(v) => self.const_cell(v),
            SpongeCell::Cell(o) => o,
        }
    }

    /// The five cells `[pad, 0, 0, 0, 0]` every `keccak` in this scope shares
    /// ([`Scope::keccak_pad`]): a zero `run` and a zero `cap` start at `+1`, a padded `run`
    /// `[pad, 0]` at `+0`. Set, never left unwritten: an unwritten cell is the prover's.
    pub(super) fn keccak_pad_run(&mut self) -> Off {
        if let Some(o) = self.scope.keccak_pad {
            return o;
        }
        let o = self.alloc_stack(5);
        for k in 0..5 {
            let value = if k == 0 { keccak_pad_value() } else { F128::ZERO };
            self.set_const(o + k, value);
            self.scope.const_cells.entry(value).or_insert(o + k);
        }
        self.scope.keccak_pad = Some(o);
        o
    }

    /// A computed-advice bit buffer's destination ([`BitsDest`]). Not
    /// [`Self::cell_run`]: these builtins take a bare `HeapBuf` and carry the
    /// length in `nbits`, where a cell run would demand a slice.
    pub(super) fn bits_dest(&mut self, e: &Expr, nbits: u32, what: &str) -> BitsDest {
        match self.stack_of(e) {
            Some((base, len)) => {
                if len < nbits {
                    self.fail(format!(
                        "{what} needs {nbits} cells, its StackBuf destination has {len}"
                    ))
                };
                // The hint names the physical cells, as `hint_f128_limbs` does.
                BitsDest::Stack(base)
            }
            None => {
                // Bounds-checked like the `StackBuf` arm above, and like every
                // other heap consumer. Without this a `HeapBuf` destination wrote
                // `nbits` cells with nothing checking the buffer held them, so the
                // bits ran on into the next buffer while the same call with a
                // `StackBuf` destination was rejected.
                self.check_heap_bound(e, 0, u128::from(nbits));
                BitsDest::Heap(self.expr(e))
            }
        }
    }

    /// `hint_witness(dest, "name")`: resolve `dest` to a run of cells and
    /// queue the witness-fill hint (no instructions: the values are written
    /// by the runner before the next instruction executes, unconstrained).
    pub(super) fn lower_hint_witness(&mut self, dest: &Expr, name: &str) {
        let name = name.to_string();
        let hint = match self.cell_run(dest) {
            CellRun::Stack { base, len } => RHint::WitnessStack { name, base, len },
            CellRun::Heap { ptr, lo, len } => RHint::WitnessHeap { name, ptr, lo, len },
        };
        self.pending.push(Hint::Resolved(hint));
    }
}

/// Cap on the words a `keccak_cells` list comprehension expands to, far above the guest's.
const MAX_COMPREHENSION_WORDS: u128 = 1 << 20;
/// Cells a state occupies: its nine rate cells, then its four capacity cells.
const STATE_CELLS: u32 = isa::STATE_CELLS as u32;
/// A state's capacity cells, lanes 17..25.
const CAP_CELLS: u32 = isa::CAP_CELLS as u32;
/// The rate cells of a state, the nine a block covers.
const BLOCK_CELLS: u32 = isa::RATE_CELLS as u32;
/// Bytes a block absorbs.
const RATE: usize = keccak256::RATE;
/// The largest `nbits` a `hint_decompose_*_exponent` accepts. The prover finds the exponent by a baby-step giant-step
/// search, whose giant steps double with every bit past its table's, so this bounds the witness generation.
const MAX_EXPONENT_BITS: u32 = 40;

/// The last rate lane of a 64-byte message's one block: the padding's closing `0x80` byte.
pub(super) fn two_to_one_close() -> F128 {
    F128::new(0x80 << 56, 0)
}

/// A cell holding the padding's first byte at its start: `0x01` in the low lane.
fn keccak_pad_value() -> F128 {
    F128::new(u64::from(keccak256::PAD_FIRST), 0)
}

/// Where a `keccak` writes: the stack run its instruction targets, the output cells it writes there, and a heap
/// run to copy them to afterwards.
struct KeccakOut {
    /// The output run's first cell, where the instruction writes.
    run: Off,
    /// The cells the destination holds: one or two of the digest's, or a state's thirteen.
    cells: u32,
    /// The digest truncated to 18 bytes, as a slot: the destination's second cell holds its bytes 16 and 17.
    trunc: bool,
    /// Where the cells are copied to, `(ptr, lo)`, for a heap destination.
    heap: Option<(Off, u32)>,
}

/// One message cell of a `keccak` block, as the lowering knows it.
#[derive(Clone, Copy, Debug)]
enum SpongeCell {
    Zero,
    Const(F128),
    Cell(Off),
}
