//! The precompile and the hints: the two places a value arrives without an
//! instruction computing it.
//!
//! `keccak` is a STATEMENT, not an expression: it writes the sponge state into a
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
    /// `keccak(a, b, out, tail=, len=)`: the Keccak-256 of a message of at most 128 bytes, one
    /// `KECCAK` instruction. The message cells are `a ‖ b ‖ tail` (two, two and four cells;
    /// `tail` omitted is none), and the message is their first `len` bytes (by default all of
    /// them, 64 bytes without `tail` and 128 with). A cell wholly past `len` must be a literal
    /// zero; the bytes past `len` in the cell where the message ends must be zero, unchecked.
    /// `pad_tail=1` is the exception: `tail` a `StackBuf` slice and `len` ending one of its
    /// cells, the compiler sets the slice's cells from `len` on to the padding, so the message
    /// is read in place; the program leaves those cells unwritten (`pad_tail_in_place`).
    /// `padded=1`, with `len` inside a cell, is the other: that cell already holds the
    /// padding's first byte at `len`, as a `pad=1` window does.
    ///
    /// The output is the 13-cell state, its first two cells the digest. A 13-cell
    /// `out` receives it (a heap run through the stack), a 2-cell `out` just the
    /// digest, and a 1-cell `out` its first cell (write-once: a pre-written `out` asserts
    /// it). The instruction writes only the cells `out` holds. `window=s`, `s` even and at
    /// most 14, writes a 2-cell `out` with the digest's first 18 bytes from byte `s` on and
    /// zeros around them (`OutCells::Window`).
    ///
    /// `cap=` is the Fiat-Shamir duplex step in overwrite mode instead, with no padding: the
    /// eight message cells overwrite lanes `0..16`, and lanes `16..25`, the transcript's
    /// capacity, are `cap`'s, the five cells a previous output ends with (`cap` that 13-cell
    /// output or those five cells). Lane 16 is in Keccak-256's 17-lane rate, but the
    /// transcript keeps it.
    fn lower_keccak(&mut self, args: &[Expr]) {
        let kwargs = self.keccak_kwargs(
            args,
            "keccak",
            &["a", "b", "out"],
            &["tail", "len", "cap", "pad_tail", "window", "pad", "padded"],
        );
        let mut cells = self.keccak_operand(&args[0], 2);
        cells.extend(self.keccak_operand(&args[1], 2));
        if let Some(tail) = kwargs.get("tail") {
            cells.extend(self.keccak_operand(tail, 4));
        }
        if let Some(cap) = kwargs.get("cap") {
            if ["len", "pad_tail", "padded"].iter().any(|k| kwargs.contains_key(k)) {
                self.fail("keccak cap= is an overwrite duplex step: it takes no len=, pad_tail= or padded=")
            }
            let cap = self.prev_state(cap, 5).unwrap_or_else(|| {
                self.fail(format!(
                    "keccak cap= must be a previous {STATE_CELLS}-cell output or its last five cells"
                ))
            });
            cells.resize(8, SpongeCell::Zero);
            let out = self.keccak_out(&args[2], &kwargs);
            let (m, tail) = self.keccak_rate(&cells, None);
            self.emit(LOp::Keccak {
                m,
                tail,
                b8: cap,
                cap: cap + 1,
                c: out.state,
                in_odd: false,
                out_odd: false,
                out_cells: out.cells,
                read_out: false,
            });
            self.keccak_finish(out);
            return;
        }
        let len = self.keccak_len(&kwargs, cells.len());
        let pad_tail = kwargs.contains_key("pad_tail");
        if pad_tail {
            self.pad_tail_in_place(&kwargs, &cells, len);
        }
        // `padded=1`: the message's last cell already holds the padding's first byte at `len`, as a `pad=1` window
        // does, so the cells past it are literal zeros.
        let padded = match kwargs.get("padded").map(|e| self.try_const_int(e)) {
            None | Some(Some(0)) => false,
            Some(Some(1)) if !pad_tail && !len.is_multiple_of(16) => true,
            _ => self.fail("keccak padded= is 0, or 1 with len= inside a cell and no pad_tail="),
        };
        if padded {
            self.zeros_past(&cells, len);
        }
        let out = self.keccak_out(&args[2], &kwargs);
        self.emit_keccak_message(cells, Some(len), None, &out, padded || pad_tail);
        self.keccak_finish(out);
    }

    /// `pad_tail=1`: set the cells of the `tail` slice from `len` on to the padding (its first
    /// byte, then zeros), so the message is read in place instead of copied into a padded run.
    /// The slice must be a `StackBuf`'s, `len` must end one of its cells, and `a` and `b` must
    /// not read the cells it sets.
    fn pad_tail_in_place(&mut self, kwargs: &HashMap<&str, &Expr>, cells: &[SpongeCell], len: u32) {
        const TAIL: usize = 4;
        if kwargs.get("pad_tail").and_then(|e| self.try_const_int(e)) != Some(1) {
            self.fail("keccak pad_tail= takes 1")
        }
        let base = match kwargs.get("tail").map(|tail| self.try_cell_run(tail)) {
            Some(Ok(CellRun::Stack { base, .. })) => base,
            _ => self.fail("keccak pad_tail=1 needs tail= a StackBuf slice"),
        };
        let past = len as usize / 16;
        if !len.is_multiple_of(16) || !(TAIL..cells.len()).contains(&past) {
            self.fail(format!(
                "keccak pad_tail=1 needs len= ending a tail cell (64, 80, 96 or 112), got {len}"
            ))
        }
        let set = base + (past - TAIL) as u32..base + (cells.len() - TAIL) as u32;
        if cells[..TAIL]
            .iter()
            .any(|cell| matches!(cell, SpongeCell::Cell(o) if set.contains(o)))
        {
            self.fail("keccak pad_tail=1: a or b reads a cell past len, which the padding sets")
        }
        for (k, o) in set.enumerate() {
            self.set_const(o, if k == 0 { keccak_pad_value() } else { F128::ZERO });
        }
    }

    /// `keccak_cells(cells, out, state=, len=, final=, window=, pad=)`: the Keccak-256 of the message the
    /// cells hold, 136 bytes a `KECCAK` instruction, into `out` as for [`Self::lower_keccak`].
    /// `cells` is a run (a `StackBuf`, or a slice with compile-time bounds) or a list of words,
    /// and the message is their first `len` bytes (all of them by default; past `len`, as for
    /// [`Self::lower_keccak`]).
    ///
    /// `state=`, a previous 13-cell output, continues a hash whose message so far is a whole
    /// number of block pairs, 272 bytes or 17 cells each, so that the cells start a block at
    /// a cell boundary. `final=0` absorbs the cells zero-extended to whole blocks, with no
    /// padding: the start of a hash continued later, or a bare permutation.
    fn lower_keccak_cells(&mut self, args: &[Expr]) {
        let kwargs = self.keccak_kwargs(
            args,
            "keccak_cells",
            &["cells", "out"],
            &["state", "len", "final", "window", "pad"],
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
        let is_final = match kwargs.get("final") {
            Some(e) => {
                self.try_const_int(e)
                    .unwrap_or_else(|| self.fail(format!("keccak `final` must be a compile-time integer, got `{e:?}`")))
                    != 0
            }
            None => true,
        };
        let final_len = if is_final {
            Some(self.keccak_len(&kwargs, cells.len()))
        } else {
            if kwargs.contains_key("len") {
                self.fail("keccak_cells final=0 absorbs whole cells: it takes no len=")
            }
            None
        };
        let state = kwargs.get("state").map(|state| {
            self.prev_state(state, STATE_CELLS).unwrap_or_else(|| {
                self.fail(format!(
                    "keccak_cells state= must be the {STATE_CELLS}-cell run a previous keccak wrote"
                ))
            })
        });
        let out = self.keccak_out(&args[1], &kwargs);
        self.emit_keccak_message(cells, final_len, state, &out, false);
        self.keccak_finish(out);
    }

    /// `keccak_place(cells, out, window=s)`: one `KECCAK` in place mode. The cells, at most thirteen (a run or a
    /// list of words, zero-extended), are a permutation's output in the even layout, and `out`, two cells, receives
    /// their first 18 bytes from byte `s` on and zeros around them: the value of the first 18 bytes, pinned to them.
    /// A 13-cell `out` places six values: the first 18 bytes of each cell pair `(0, 1)`, `(2, 3)`, `(4, 5)`, `(6, 7)`,
    /// `(9, 10)` and `(11, 12)` go to the same pair of `out`, cell 8 holding the output's lane 16.
    fn lower_keccak_place(&mut self, args: &[Expr]) {
        let kwargs = self.keccak_kwargs(args, "keccak_place", &["cells", "out"], &["window", "pad"]);
        if !kwargs.contains_key("window") {
            self.fail("keccak_place takes window=, the byte its value starts at")
        }
        let mut cells = self.sponge_cells(&args[0]);
        if cells.len() > STATE_CELLS as usize {
            self.fail(format!(
                "keccak_place reads at most {STATE_CELLS} cells, got {}",
                cells.len()
            ))
        }
        cells.resize(STATE_CELLS as usize, SpongeCell::Zero);
        let out = self.keccak_out(&args[1], &kwargs);
        let (m, tail) = self.keccak_rate(&cells, None);
        let (b8, cap) = (self.sponge_cell(cells[8]), self.sponge_run(&cells[9..]));
        self.emit(LOp::Keccak {
            m,
            tail,
            b8,
            cap,
            c: out.state,
            in_odd: false,
            out_odd: false,
            out_cells: out.cells,
            read_out: true,
        });
        self.keccak_finish(out);
    }

    /// The message length `len=` names, at most the `n` cells' bytes and all of them by default, and below `2^32`.
    fn keccak_len(&self, kwargs: &HashMap<&str, &Expr>, n: usize) -> u32 {
        let bytes = 16 * n as u128;
        let len = match kwargs.get("len") {
            None => bytes,
            Some(e) => self
                .try_const_int(e)
                .unwrap_or_else(|| self.fail(format!("keccak `len` must be a compile-time integer, got `{e:?}`"))),
        };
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
    /// the destination holds, or the window `window=` names: one value's to a 2-cell run, six to a 13-cell run), and
    /// what to copy out of it afterwards.
    fn keccak_out(&mut self, e: &Expr, kwargs: &HashMap<&str, &Expr>) -> KeccakOut {
        let window = kwargs.get("window").map(|s| match self.try_const_int(s) {
            Some(s @ 0..=14) if s % 2 == 0 => s as u8,
            _ => self.fail(format!(
                "keccak window= is an even compile-time integer below 16, got `{s:?}`"
            )),
        });
        let cells = |len: u32| match len {
            1 => OutCells::One,
            2 => OutCells::Two,
            _ => OutCells::All,
        };
        let mut out = match self.cell_run(e) {
            CellRun::Stack {
                base,
                len: len @ (1 | 2 | STATE_CELLS..),
            } => KeccakOut {
                state: base,
                cells: cells(len),
                heap: None,
            },
            CellRun::Heap {
                ptr,
                lo,
                len: len @ (1 | 2 | STATE_CELLS),
            } => KeccakOut {
                state: self.alloc_stack(len),
                cells: cells(len),
                heap: Some((ptr, lo)),
            },
            _ => self.fail(format!(
                "a keccak destination is a {STATE_CELLS}-cell run (the state), a 2-cell run (the digest) or a 1-cell run (its first cell)"
            )),
        };
        let pad = match kwargs.get("pad").map(|e| self.try_const_int(e)) {
            None | Some(Some(0)) => false,
            Some(Some(1)) if window.is_some_and(|s| s <= 12) => true,
            _ => self.fail("keccak pad=1 takes a window= at byte 12 at most, and pad= is 0 or 1"),
        };
        if let Some(s) = window {
            out.cells = match out.cells {
                OutCells::Two => OutCells::Window(s, pad),
                OutCells::All => OutCells::Wide(s, pad),
                _ => self.fail(format!(
                    "a keccak window= is written to a 2-cell run (one value) or a {STATE_CELLS}-cell run (six)"
                )),
            };
        }
        out
    }

    /// Copy what [`Self::keccak_out`] promised out of the state it wrote.
    fn keccak_finish(&mut self, out: KeccakOut) {
        if let Some((ptr, lo)) = out.heap {
            self.deref_run(ptr, lo, out.cells.cells() as u32, out.state);
        }
    }

    /// Emit the `KECCAK` blocks absorbing `cells` into `state` (the zero state if `None`), the
    /// last writing its cells of `out`, each earlier one a whole 13-cell state the next one reads. With `final_len`
    /// the message is the cells' first `final_len` bytes, padded; without, the cells zero-extended to whole blocks.
    /// `padded`: the cells past `final_len` already hold the padding's first byte and zeros
    /// (`pad_tail_in_place`).
    fn emit_keccak_message(
        &mut self,
        mut cells: Vec<SpongeCell>,
        final_len: Option<u32>,
        state: Option<Off>,
        out: &KeccakOut,
        padded: bool,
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
            if !padded {
                self.zeros_past(&cells, len);
                self.xor_byte(&mut cells, len as usize, keccak256::PAD_FIRST);
            }
            self.xor_byte(&mut cells, blocks * RATE - 1, keccak256::PAD_LAST);
        }
        // Block `k` is read in the layout of its parity, so each block's output is written in
        // the next one's, the last's in the even layout, where the digest is the first two cells.
        let mut state = state;
        for k in 0..blocks {
            let last = k + 1 == blocks;
            let (c, out_cells) = if last {
                (out.state, out.cells)
            } else {
                (self.alloc_stack(STATE_CELLS), OutCells::All)
            };
            let block = &cells[17 * k / 2..][..BLOCK_CELLS as usize];
            let (m, tail) = self.keccak_rate(block, state);
            let b8 = match state {
                None => self.sponge_cell(block[8]),
                Some(st) => self.sponge_xor(st + 8, block[8], None),
            };
            let cap = state.map_or_else(|| self.keccak_pad_run() + 1, |st| st + 9);
            self.emit(LOp::Keccak {
                m,
                tail,
                b8,
                cap,
                c,
                in_odd: k % 2 == 1,
                out_odd: !last && k % 2 == 0,
                out_cells,
                read_out: false,
            });
            state = Some(c);
        }
    }

    /// Refuse a message cell wholly past `len` bytes that is not a literal 0: it would be absorbed (or, past the last
    /// block, dropped) as if it were part of the message.
    fn zeros_past(&self, cells: &[SpongeCell], len: u32) {
        let past = (len as usize).div_ceil(16);
        if let Some(k) = (past..cells.len()).find(|&k| !matches!(cells[k], SpongeCell::Zero)) {
            self.fail(format!(
                "keccak len= {len} ends before message cell {k}, which is not a literal 0"
            ))
        }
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

    /// The `m` and `tail` cells of a `KECCAK` reading the block's first eight cells: themselves
    /// from the zero state, or XORed into the cells of the previous output `st` they line up with.
    fn keccak_rate(&mut self, block: &[SpongeCell], st: Option<Off>) -> ([Off; 4], Off) {
        let Some(st) = st else {
            return (
                [0, 1, 2, 3].map(|i| self.sponge_cell(block[i])),
                self.sponge_run(&block[4..8]),
            );
        };
        let m = [0, 1, 2, 3].map(|i| self.sponge_xor(st + i, block[i as usize], None));
        if block[4..8].iter().all(|c| matches!(c, SpongeCell::Zero)) {
            return (m, st + 4);
        }
        let tail = self.alloc_stack(4);
        for j in 0..4 {
            self.sponge_xor(st + 4 + j, block[4 + j as usize], Some(tail + j));
        }
        (m, tail)
    }

    /// `state ⊕ c`, into `dst` if given: a zero `c` is the state cell itself (or a copy of it
    /// into `dst`).
    fn sponge_xor(&mut self, state: Off, c: SpongeCell, dst: Option<Off>) -> Off {
        let other = match c {
            SpongeCell::Zero => {
                return match dst {
                    Some(d) => {
                        self.copy(state, d);
                        d
                    }
                    None => state,
                };
            }
            c => self.sponge_cell(c),
        };
        let d = dst.unwrap_or_else(|| self.fresh());
        self.emit(LOp::Xor {
            a: state,
            b: other,
            c: d,
        });
        d
    }

    /// Four consecutive frame cells holding `cells`: where they already lie, a window of the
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
            "keccak_place" => self.lower_keccak_place(args),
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

    /// The frame cells holding the last `n` cells of a previous 13-cell output `e`, or `e` as
    /// those `n` cells alone: a stack run in place, a heap run bridged through the stack.
    fn prev_state(&mut self, e: &Expr, n: u32) -> Option<Off> {
        match self.try_cell_run(e).ok()? {
            CellRun::Stack { base, len } if len >= STATE_CELLS => Some(base + STATE_CELLS - n),
            CellRun::Stack { base, len } if len == n => Some(base),
            CellRun::Heap { ptr, lo, len } if len == STATE_CELLS || len == n => {
                Some(self.heap_to_stack(ptr, lo + len - n, n))
            }
            _ => None,
        }
    }

    /// [`Self::cell_run`], or the reason it is not one, without failing.
    fn try_cell_run(&mut self, e: &Expr) -> Result<CellRun, ()> {
        match e {
            Expr::Var(_) | Expr::Slice(..) => Ok(self.cell_run(e)),
            _ => Err(()),
        }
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
    /// ([`Scope::keccak_pad`]): the zero `tail` and `cap` start at `+1`, a 64-byte message's
    /// `tail` at `+0`. Set, never left unwritten: an unwritten cell is the prover's.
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
/// Cells a sponge state occupies.
const STATE_CELLS: u32 = isa::STATE_CELLS as u32;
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
    state: Off,
    cells: OutCells,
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
