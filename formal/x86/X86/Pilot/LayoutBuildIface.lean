module

public import X86.Pilot.LayoutBuildCuts

/-!
# `cpu::layout::build`: the interface

The body (`Layout_build`, 152 blocks) in eight parts, each a hypothesis to prove apart, joined by `spec_of`:

- the first phase, one part per call (`LayoutBuildCuts`): `MallocOk` (entry to block 6: the checks on `g_powers`'
  count, `malloc`), `GpOk` (block 6 to 7: `dispatch` of `g_powers`' task, `New_call_40`), `QAllocOk` (block 7 to 13:
  `committed_len` and its check, `__rust_alloc`), `QFillOk` (block 13 to 14: `dispatch` of `filled`'s, `New_call_21`);
- `MidOk` (block 14 to block 61 at table 0): `split_stack` (`__rust_alloc`, the carving loops 26 to 32), `virt`
  (`from_elem`), the output lanes' and spare slots' windows (loops 36, 42), the inputs (`__rust_alloc`, `dispatch` of
  `New_call_19`), the outputs (`__rust_alloc`, `memcpy`, `dispatch` of `New_call_9`), `FillCtx`;
- `TurnOk` (block 61 to 61, or past the last table to block 102, one table): `Table::padding`, the row counts (loop 65,
  a `DIV` a table), the tasks' vectors (`__rust_alloc`, a `__rust_alloc` per task, loop 72), each column's chunks
  pushed (loops 81 and 88, `grow_one`), `dispatch` of `New_call_10`, the tasks' `free`s (loop 94), `free` of the
  padding row;
- `SharedOk` (block 102 to 127): `free` of the outputs, the memory columns' windows checked (loops 105 to 117), their
  chunks (loops 119 to 124, a `DIV` a column), `dispatch` of `New_call_16`, of `New_call_11`;
- `FinOk` (block 127 to the return): `keccak::place` (`malloc`, `dispatch` of `New_call_7` and of `New_call_8`, the
  blocks' `free`s, loop 139), the `free`s of the inputs and the windows, the result (`memcpy` of the layout), `free`
  of `g_powers`' buffer, the pops.

From block 14 on, the cuts carry the temporary buffers (`Bufs`: `g_powers`', `q`, the windows, `virt`, the inputs,
the outputs) and which columns are written (`ColsP`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Keccak
open X86.Code.F.Layout_build (code b61Offset b102Offset b127Offset)

@[expose] public section

/-- The temporary buffers. -/
structure Bufs where
  G : BitVec 64
  Q : BitVec 64
  Wp : BitVec 64
  P : BitVec 64
  I : BitVec 64
  O : BitVec 64
  /-- `virt`'s capacity (`from_elem` gives one of at least its length). -/
  Pc : Nat

section
variable [AllocModel] [XHost]

/-- Each buffer's size. -/
def Bufs.list (B : Bufs) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(B.G, 8 * gpn m), (B.Q, 8 * qn m), (B.Wp, 16 * ncol m), (B.P, 8 * B.Pc), (B.I, 200 * nrows m),
    (B.O, 200 * nrows m)]

/-- The windows' vector at `Wp`: each column's `(pointer, length)` its final window's (the pointer of an empty one
aside). -/
def WinsAt (m : MachineData) (d : DataMem) (B : Bufs) : Prop :=
  ∀ c < ncol m, word d (B.Wp + BitVec.ofNat 64 (16 * c + 8)) = BitVec.ofNat 64 (wl m c) ∧
    (wl m c ≠ 0 → word d (B.Wp + BitVec.ofNat 64 (16 * c)) =
      match winOf m c with
      | .q pos _ => B.Q + BitVec.ofNat 64 (8 * pos)
      | .virt l => B.P + BitVec.ofNat 64 (8 * (l * steps m)))

/-- The inputs' and the outputs' words. -/
def InAt (V : Vals) (m : MachineData) (d : DataMem) (I : BitVec 64) : Prop :=
  ∀ x < nrows m, ∀ l < lanes, word d (I + BitVec.ofNat 64 (200 * x + 8 * l)) = V.inp x l
def OutAt (V : Vals) (m : MachineData) (d : DataMem) (O : BitVec 64) : Prop :=
  ∀ x < nrows m, ∀ l < lanes,
    word d (O + BitVec.ofNat 64 (200 * x + 8 * l)) = (lane (keccakF1600 (stOf (V.inp x))) l).toBitVec

/-- A table's columns, the skipped lanes (`KECCAK`'s inputs, which have no window here) aside. -/
def TCol (t c : Nat) : Prop := 5 ≤ c ∧ tableOf c = t ∧ ¬(skipS t ≤ localOf c ∧ localOf c < skipE t)

/-- The columns of the tables before `t`, and to `t`. -/
def DoneB (t c : Nat) : Prop := ∃ t' < t, TCol t' c
def DoneT (t c : Nat) : Prop := ∃ t' ≤ t, TCol t' c

/-- **The columns `done` written**, every other word of `q` and `virt` zero. -/
def ColsP (done : Nat → Prop) (V : Vals) (m : MachineData) (d : DataMem) (B : Bufs) : Prop :=
  (∀ c < ncol m, done c → ∀ pos n, winOf m c = .q pos n → ∀ i < n,
    word d (B.Q + BitVec.ofNat 64 (8 * (pos + i))) = cv V m c i) ∧
  (∀ j < qn m, (∀ c < ncol m, done c → ∀ pos n, winOf m c = .q pos n → ¬(pos ≤ j ∧ j < pos + n)) →
    word d (B.Q + BitVec.ofNat 64 (8 * j)) = 0) ∧
  ∀ l < lanes, ∀ x < steps m, (done (outCol + l) →
    word d (B.P + BitVec.ofNat 64 (8 * (l * steps m + x))) = cv V m (outCol + l) x) ∧
    (¬done (outCol + l) → word d (B.P + BitVec.ofNat 64 (8 * (l * steps m + x))) = 0)

/-- The frame's words from block 61 on: the column count, the KECCAK rows, the outputs and the inputs with their
capacities, the windows, the execution and its trace, the layout, `q`, `g_powers`' vector, the result, `virt`, the
`FillCtx` (656: trace, image, `gpow`, program), the cells, the table order's last two bytes (584). -/
def fws (m : MachineData) (B : Bufs) : List (Nat × BitVec 64) :=
  [(24, BitVec.ofNat 64 (ncol m)), (32, BitVec.ofNat 64 (nrows m)), (40, B.O), (56, B.Wp), (64, execP m),
    (88, B.I), (184, BitVec.ofNat 64 (nrows m)), (192, BitVec.ofNat 64 (nrows m)), (200, layP m),
    (208, execP m + 56#64), (232, BitVec.ofNat 64 (qn m)), (368, BitVec.ofNat 64 (gpn m)), (376, B.G),
    (384, BitVec.ofNat 64 (gpn m)), (552, BitVec.ofNat 64 (ncol m)), (560, B.Q), (568, BitVec.ofNat 64 (qn m)),
    (576, outOf m), (584, 1284#64), (592, BitVec.ofNat 64 (cells m)), (600, BitVec.ofNat 64 B.Pc),
    (608, B.P), (616, BitVec.ofNat 64 (lanes * steps m)), (656, execP m + 56#64), (664, execP m), (672, B.G),
    (680, BitVec.ofNat 64 (gpn m)), (688, progP m)]

/-- **What every cut from block 61 on keeps**: the frame, the buffers owned and apart, `g_powers`' words, the
windows, the inputs, `Keep`, `virt`'s capacity. -/
structure Body (D : Nat) (V : Vals) (m : MachineData) (B : Bufs) (d : MachineData) : Prop where
  cf : CallFrame m (F m) (ws m) d
  own : ∀ b ∈ B.list m, Own m d.dmem b.1 b.2
  dj : Disj (B.list m)
  gV : GpAt m d.dmem B.G
  wins : WinsAt m d.dmem B
  inp : InAt V m d.dmem B.I
  kp : Keep D m d.dmem
  pc : lanes * steps m ≤ B.Pc ∧ B.Pc * 8 < 2 ^ 63

/-- **The tables' loop head** (block 61) at table `t`, the tables below it written: RAX `t`, RDI 1, R8 15, R9 40
(the skipped columns' range), R13 the layout; the table order's bytes at 152 (and 132), `t` at 160, 6 at 144; the
outputs' words. -/
structure AtL (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b61Offset)
  t6 : t < 6
  rsp : rspOf st.data = F m
  rax : reg st.data .rax = BitVec.ofNat 64 t
  rdi : reg st.data .rdi = 1#64
  r8 : reg st.data .r8 = 15#64
  r9 : reg st.data .r9 = 40#64
  r13 : reg st.data .r13 = layP m
  fw : WordsAt st.data.dmem (F m) (fws m B ++ [(144, 6#64), (160, BitVec.ofNat 64 t)])
  order : (∀ i < 6, st.data.dmem.get? (F m + BitVec.ofNat 64 (152 + i)) = some (UInt8.ofNat i)) ∧
    ∀ i < 4, st.data.dmem.get? (F m + BitVec.ofNat 64 (132 + i)) = some (UInt8.ofNat i)
  out : OutAt V m st.data.dmem B.O
  cols : ColsP (DoneB t) V m st.data.dmem B
  bd : Body D V m B st.data

/-- **Past the tables** (block 102): every table's columns (the skipped lanes aside). -/
structure At102 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b102Offset)
  rsp : rspOf st.data = F m
  fw : WordsAt st.data.dmem (F m) (fws m B)
  cols : ColsP (DoneB 6) V m st.data.dmem B
  bd : Body D V m B st.data

/-- The buffers but the outputs. -/
def Bufs.listF (B : Bufs) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(B.G, 8 * gpn m), (B.Q, 8 * qn m), (B.Wp, 16 * ncol m), (B.P, 8 * B.Pc), (B.I, 200 * nrows m)]

/-- **`Body` with the outputs freed**: their buffer left out. -/
structure BodyF (D : Nat) (V : Vals) (m : MachineData) (B : Bufs) (d : MachineData) : Prop where
  cf : CallFrame m (F m) (ws m) d
  own : ∀ b ∈ B.listF m, Own m d.dmem b.1 b.2
  dj : Disj (B.listF m)
  gV : GpAt m d.dmem B.G
  wins : WinsAt m d.dmem B
  inp : InAt V m d.dmem B.I
  kp : Keep D m d.dmem
  pc : lanes * steps m ≤ B.Pc ∧ B.Pc * 8 < 2 ^ 63

/-- **The shared columns written** (block 127): the memory and bytecode columns too; the outputs freed; R12
1, R15 the windows. -/
structure At127 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b127Offset)
  rsp : rspOf st.data = F m
  r12 : reg st.data .r12 = 1#64
  r15 : reg st.data .r15 = B.Wp
  fw : WordsAt st.data.dmem (F m) (fws m B)
  cols : ColsP (fun c => c < 4 ∨ DoneB 6 c) V m st.data.dmem B
  bd : BodyF D V m B st.data

/-! ## The parts -/

variable (D : Nat) (TP : MachineData → Prop) (V : Vals) (k : Nat)

/-- **`malloc` of `g_powers`' buffer** (entry to block 6). -/
def MallocOk : Prop :=
  ∀ m, Pre D TP m → Eventually stepX (fun st => ∃ G, At6 D k m G st) ⟨m, Host.addrOf k⟩

/-- **`g_powers`' dispatch** (block 6 to 7). -/
def GpOk : Prop := ∀ m G st, Pre D TP m → At6 D k m G st → Eventually stepX (At7 D k m G) st

/-- **`q`'s allocation** (block 7 to 13). -/
def QAllocOk : Prop :=
  ∀ m G st, Pre D TP m → At7 D k m G st → Eventually stepX (fun st' => ∃ Q, At13 D k m G Q st') st

/-- **`q`'s fill** (block 13 to 14). -/
def QFillOk : Prop := ∀ m G Q st, Pre D TP m → At13 D k m G Q st → Eventually stepX (At14 D k m G Q) st

/-- **The windows, `virt`, the inputs and the outputs** (block 14 to the tables' loop). -/
def MidOk : Prop :=
  ∀ m G Q st, Pre D TP m → At14 D k m G Q st →
    Eventually stepX (fun st' => ∃ B : Bufs, B.G = G ∧ B.Q = Q ∧ AtL D V k m B 0 st') st

/-- **One table** (block 61 to 61, or past the last table to block 102). -/
def TurnOk : Prop :=
  ∀ m B t st, Pre D TP m → AtL D V k m B t st →
    Eventually stepX (fun st' => (t + 1 < 6 ∧ AtL D V k m B (t + 1) st') ∨ (t + 1 = 6 ∧ At102 D V k m B st')) st

/-- **The shared columns** (block 102 to 127). -/
def SharedOk : Prop := ∀ m B st, Pre D TP m → At102 D V k m B st → Eventually stepX (At127 D V k m B) st

/-- **The committed states, the frees and the result** (block 127 to the return). -/
def FinOk : Prop := ∀ m B st, Pre D TP m → At127 D V k m B st → Eventually stepX (Ret D V m) st

variable {D TP V k}

/-- The tables' loop, from table `t` with `n` tables left. -/
theorem loop (ht : TurnOk D TP V k) {m : MachineData} (hpre : Pre D TP m) {B : Bufs} :
    ∀ n t st, t + n = 6 → AtL D V k m B t st → Eventually stepX (At102 D V k m B) st
  | 0, t, _, hn, h => absurd h.t6 (by omega)
  | n + 1, t, st, hn, h => (ht m B t st hpre h).bind fun st' h' => by
    rcases h' with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact loop ht hpre n (t + 1) st' (by omega) h'
    · exact .done _ h'

/-- **The contract** of `cpu::layout::build`, from its eight parts. -/
theorem spec_of (h1 : MallocOk D TP k) (h2 : GpOk D TP k) (h3 : QAllocOk D TP k) (h4 : QFillOk D TP k)
    (h5 : MidOk D TP V k) (h6 : TurnOk D TP V k) (h7 : SharedOk D TP V k) (h8 : FinOk D TP V k) :
    Spec (Host.addrOf k) (Pre D TP) (Post D V) := fun m hpre =>
  (h1 m hpre).bind fun st ⟨G, h⟩ => (h2 m G st hpre h).bind fun st h =>
    (h3 m G st hpre h).bind fun st ⟨Q, h⟩ => (h4 m G Q st hpre h).bind fun st h =>
      (h5 m G Q st hpre h).bind fun st ⟨B, _, _, h⟩ => (loop h6 hpre 6 0 st rfl h).bind fun st h =>
        (h7 m B st hpre h).bind fun st h => h8 m B st hpre h

end

end

end X86.Pilot.LayoutBuild
