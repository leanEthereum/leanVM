module

public import X86.Pilot.LayoutBuildIface
public import X86.Pilot.PaddingDefs

/-!
# `cpu::layout::build`: `TurnOk`'s interface

One table `t` (`FillCtx::fill` inlined, from the tables' loop head at directive 314 back to it, or on to 558), one part
per phase, joined by `turnOk_of`:

- `PadOk` (314 to 347): the table's base and width (`GLOBAL_COLUMN_BASES`, `TABLE_WIDTHS`), the window slice's
  bounds, the height `1 << taus[t]`, `skip`, `Table::padding` into the frame's vector at 392;
- `CountOk` (347 to 402): `row_counts()` (a `DIV` a table), `n_rows <= height`, `width`, the split's bound,
  `__rust_alloc(24 nT, 8)` for the tasks' vectors (`nT = ceil(height / 4096)`);
- `VecOk` (402 to 402, or on to 449): task `j`'s `Vec::with_capacity(width)`;
- `ColOk` (449 to 449): filled column `c`'s window (head, then past `skip`) checked to be `height` long and its
  chunks pushed, one a task (`grow_one` never taken: a task's length stays below its capacity `width`);
- `FillOk` (449 to 529): `dispatch(nT, New_call_10, &closure)`, the table's columns written;
- `FreeOk` (529 to 314 or 558): the tasks' vectors, their vector and the padding row freed.

Every cut from 347 on keeps `TS`: the frame's words (`fws`, the turn's `LT` and a cut's own), the order bytes and
the table's byte at 120, the outputs, the columns `done`, `Body`, the padding row's words, the turn's buffers
(the padding row first) owned and apart from `Body`'s.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Keccak
open X86.Code.F.Layout_build (code b61Offset b102Offset)

@[expose] public section

/-! ## The table's sizes -/

/-- Table `t`'s first global column, its width, its skipped lanes' count, its filled columns' count. -/
def tbase (t : Nat) : Nat := bases.getD t 0
def twid (t : Nat) : Nat := widths.getD t 0
def skl (t : Nat) : Nat := skipE t - skipS t
def tw (t : Nat) : Nat := twid t - skl t

/-- The fill's tasks: `height.div_ceil(4096)`. -/
def nT (m : MachineData) (t : Nat) : Nat := nChunks (ht m t)

/-- Filled column `c`'s local column (past `skip` from `skipS` on). -/
def lcol (t c : Nat) : Nat := if c < skipS t then c else c + skl t

/-- Global column `g`'s window's first word. -/
noncomputable def wptr (m : MachineData) (B : Bufs) (g : Nat) : BitVec 64 :=
  match winOf m g with
  | .q pos _ => B.Q + BitVec.ofNat 64 (8 * pos)
  | .virt l => B.P + BitVec.ofNat 64 (8 * (l * steps m))

/-- `padding()`'s word `i` for table `t`: Keccak-f of the zero state's lanes from column 40 for `KECCAK`, else 0. -/
def padRow (t i : Nat) : BitVec 64 :=
  if t = 5 ∧ 40 ≤ i ∧ i < 65 then (lane (keccakF1600 Padding.zs) (i - 40)).toBitVec else 0

/-- The tasks' vectors of `w` columns. -/
def vecs (vp : Nat → BitVec 64) (n w : Nat) : List (BitVec 64 × Nat) := (List.range n).map fun i => (vp i, 16 * w)

/-- The turn's frame words: the loop's 6, `t + 1` (160, 544), the height, `skip`, the padding vector. -/
def LT (m : MachineData) (t : Nat) (Pd : BitVec 64) (pcap : Nat) : List (Nat × BitVec 64) :=
  [(144, 6#64), (160, BitVec.ofNat 64 (t + 1)), (544, BitVec.ofNat 64 (t + 1)), (96, BitVec.ofNat 64 (ht m t)),
    (240, BitVec.ofNat 64 (skipS t)), (248, BitVec.ofNat 64 (skipE t)), (392, BitVec.ofNat 64 pcap), (400, Pd),
    (408, BitVec.ofNat 64 (twid t))]

section
variable [AllocModel] [XHost]

/-- **What every cut of the turn keeps**: the frame's words `fws ++ LT ++ L`, the order bytes, the table's byte at
120, the outputs, the columns `done`, `Body`, the padding row (capacity `pcap`, its words), the turn's buffers
`(Pd, 8 pcap) :: xs` owned and apart from `Body`'s. -/
structure TS (D : Nat) (V : Vals) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (xs : List (BitVec 64 × Nat)) (L : List (Nat × BitVec 64)) (done : Nat → Prop) (d : MachineData) : Prop where
  t6 : t < 6
  fw : WordsAt d.dmem (F m) (fws m B ++ LT m t Pd pcap ++ L)
  order : (∀ i < 6, d.dmem.get? (F m + BitVec.ofNat 64 (152 + i)) = some (UInt8.ofNat i)) ∧
    ∀ i < 4, d.dmem.get? (F m + BitVec.ofNat 64 (132 + i)) = some (UInt8.ofNat i)
  tb : d.dmem.get? (F m + BitVec.ofNat 64 120) = some (UInt8.ofNat t)
  out : OutAt V m d.dmem B.O
  cols : ColsP done V m d.dmem B
  bd : Body D V m B d
  pcB : twid t ≤ pcap ∧ pcap * 8 < 2 ^ 63
  pad : ∀ i < twid t, word d.dmem (Pd + BitVec.ofNat 64 (8 * i)) = padRow t i
  xo : ∀ b ∈ (Pd, 8 * pcap) :: xs, Own m d.dmem b.1 b.2
  xd : Disj (B.list m ++ (Pd, 8 * pcap) :: xs)

/-- **The padding row made** (directive 347): RBX `t`, RBP and R12 `skip`, R13 the layout, R14 0; the window slice
at 48, the width at 72. -/
structure At347 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 347)
  rsp : rspOf st.data = F m
  rbx : reg st.data .rbx = BitVec.ofNat 64 t
  rbp : reg st.data .rbp = BitVec.ofNat 64 (skipS t)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (skipE t)
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = 0#64
  ts : TS D V m B t Pd pcap []
    [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (72, BitVec.ofNat 64 (twid t))] (DoneB t) st.data

/-- The words of the count phase on: the window slice, the width, the filled columns, the table's rows, the
split's bound, the slice past `skip`'s start, the tasks' vector. -/
def LCt (m : MachineData) (B : Bufs) (t : Nat) (T : BitVec 64) : List (Nat × BitVec 64) :=
  [(432, BitVec.ofNat 64 (tw t)), (104, BitVec.ofNat 64 (nRows m t)),
    (224, B.Wp + BitVec.ofNat 64 (16 * (tbase t + skipS t))), (216, T)]

/-- **Task `j`'s vector next** (directive 402): RAX `j + 1`, R15 `j`, R12 its slot's length, RBX `nT`, R14 `skip`'s
length, R13 the layout; the tasks before `j` `(tw, vp i, 0)`. -/
structure AtT (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (T : BitVec 64) (vp : Nat → BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 402)
  jlt : j < nT m t
  rsp : rspOf st.data = F m
  rax : reg st.data .rax = BitVec.ofNat 64 (j + 1)
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = T + BitVec.ofNat 64 (24 * j + 16)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nT m t)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (skl t)
  r13 : reg st.data .r13 = layP m
  ts : TS D V m B t Pd pcap ((T, 24 * nT m t) :: vecs vp j (tw t))
    (LCt m B t T ++ [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (72, BitVec.ofNat 64 (twid t)),
      (80, BitVec.ofNat 64 (twid t - skipS t))]) (DoneB t) st.data
  tasks : ∀ i < j, word st.data.dmem (T + BitVec.ofNat 64 (24 * i)) = BitVec.ofNat 64 (tw t) ∧
    word st.data.dmem (T + BitVec.ofNat 64 (24 * i + 8)) = vp i ∧
    word st.data.dmem (T + BitVec.ofNat 64 (24 * i + 16)) = 0#64

/-- The column loop's cursors: the head's (to `skip`'s start, then null), past `skip`. -/
def hd (B : Bufs) (t c : Nat) : BitVec 64 :=
  if c ≤ skipS t then B.Wp + BitVec.ofNat 64 (16 * (tbase t + c)) else 0#64
def rs (B : Bufs) (t c : Nat) : BitVec 64 := B.Wp + BitVec.ofNat 64 (16 * (tbase t + skipE t + (c - skipS t)))

/-- Filled column `c`'s chunk for task `i`: its pointer and length. -/
noncomputable def chunkP (m : MachineData) (B : Bufs) (t c i : Nat) : BitVec 64 :=
  wptr m B (tbase t + lcol t c) + BitVec.ofNat 64 (32768 * i)
def chunkN (m : MachineData) (t i : Nat) : Nat := min 4096 (ht m t - 4096 * i)

/-- The tasks' vectors with `c` columns: `(tw, vp i, c)`, column `c'`'s chunk at `16 c'`. -/
def TasksAt (m : MachineData) (B : Bufs) (t : Nat) (T : BitVec 64) (vp : Nat → BitVec 64) (c : Nat) (d : DataMem) :
    Prop :=
  ∀ i < nT m t, word d (T + BitVec.ofNat 64 (24 * i)) = BitVec.ofNat 64 (tw t) ∧
    word d (T + BitVec.ofNat 64 (24 * i + 8)) = vp i ∧ word d (T + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 c ∧
    ∀ c' < c, word d (vp i + BitVec.ofNat 64 (16 * c')) = chunkP m B t c' i ∧
      word d (vp i + BitVec.ofNat 64 (16 * c' + 8)) = BitVec.ofNat 64 (chunkN m t i)

/-- **Filled column `c` next** (directive 449): RDX and R14 the cursors, RCX the head's end, RBX the height, R12
the tasks' vector, R13 the layout, R15 `nrows`; the slice's end at 72, `nT` at 16 and 536. -/
structure AtC (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (T : BitVec 64) (vp : Nat → BitVec 64) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 449)
  cle : c ≤ tw t
  rsp : rspOf st.data = F m
  rdx : reg st.data .rdx = hd B t c
  rcx : reg st.data .rcx = B.Wp + BitVec.ofNat 64 (16 * (tbase t + skipS t))
  r14 : reg st.data .r14 = rs B t c
  rbx : reg st.data .rbx = BitVec.ofNat 64 (ht m t)
  r12 : reg st.data .r12 = T
  r13 : reg st.data .r13 = layP m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nrows m)
  ts : TS D V m B t Pd pcap ((T, 24 * nT m t) :: vecs vp (nT m t) (tw t))
    (LCt m B t T ++ [(72, B.Wp + BitVec.ofNat 64 (16 * (tbase t + twid t))), (16, BitVec.ofNat 64 (nT m t)),
      (536, BitVec.ofNat 64 (nT m t))]) (DoneB t) st.data
  tasks : TasksAt m B t T vp c st.data.dmem

/-- **The table filled** (directive 529): R12 the tasks' vector, R13 the layout; its words. -/
structure At529 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (T : BitVec 64) (vp : Nat → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 529)
  rsp : rspOf st.data = F m
  r12 : reg st.data .r12 = T
  r13 : reg st.data .r13 = layP m
  ts : TS D V m B t Pd pcap ((T, 24 * nT m t) :: vecs vp (nT m t) (tw t))
    [(16, BitVec.ofNat 64 (nT m t))] (DoneT t) st.data
  tasks : ∀ i < nT m t, word st.data.dmem (T + BitVec.ofNat 64 (24 * i)) = BitVec.ofNat 64 (tw t) ∧
    word st.data.dmem (T + BitVec.ofNat 64 (24 * i + 8)) = vp i

omit [AllocModel] [XHost] in
/-- The columns of the tables to `t` are those before `t + 1`. -/
theorem doneT_eq (t : Nat) : DoneT t = DoneB (t + 1) := by
  funext c
  exact propext ⟨fun ⟨t', h1, h2⟩ => ⟨t', by omega, h2⟩, fun ⟨t', h1, h2⟩ => ⟨t', by omega, h2⟩⟩

/-! ## The parts -/

variable (D : Nat) (TP : MachineData → Prop) (V : Vals) (k : Nat)

/-- **The padding row** (314 to 347). -/
def PadOk : Prop :=
  ∀ m B t st, Pre D TP m → AtL D V k m B t st →
    Eventually stepX (fun st' => ∃ Pd pcap, At347 D V k m B t Pd pcap st') st

/-- **The counts and the tasks' vector** (347 to 402). -/
def CountOk : Prop :=
  ∀ m B t Pd pcap st, Pre D TP m → At347 D V k m B t Pd pcap st →
    Eventually stepX (fun st' => ∃ T vp, AtT D V k m B t Pd pcap T vp 0 st') st

/-- **Task `j`'s vector** (402 to 402 or 449). -/
def VecOk : Prop :=
  ∀ m B t Pd pcap T vp j st, Pre D TP m → AtT D V k m B t Pd pcap T vp j st →
    Eventually stepX (fun st' => ∃ v, (j + 1 < nT m t ∧
      AtT D V k m B t Pd pcap T (fun i => if i = j then v else vp i) (j + 1) st') ∨
      (j + 1 = nT m t ∧ AtC D V k m B t Pd pcap T (fun i => if i = j then v else vp i) 0 st')) st

/-- **Filled column `c`'s chunks** (449 to 449). -/
def ColOk : Prop :=
  ∀ m B t Pd pcap T vp c st, Pre D TP m → AtC D V k m B t Pd pcap T vp c st → c < tw t →
    Eventually stepX (AtC D V k m B t Pd pcap T vp (c + 1)) st

/-- **The fill's dispatch** (449 to 529). -/
def FillOk : Prop :=
  ∀ m B t Pd pcap T vp st, Pre D TP m → AtC D V k m B t Pd pcap T vp (tw t) st →
    Eventually stepX (At529 D V k m B t Pd pcap T vp) st

/-- **The frees** (529 to the next table or 558). -/
def FreeOk : Prop :=
  ∀ m B t Pd pcap T vp st, Pre D TP m → At529 D V k m B t Pd pcap T vp st →
    Eventually stepX (fun st' => (t + 1 < 6 ∧ AtL D V k m B (t + 1) st') ∨ (t + 1 = 6 ∧ At102 D V k m B st')) st

variable {D TP V k}

/-- The tasks' vectors' loop, from task `j` with `n` left. -/
theorem vecLoop (hv : VecOk D TP V k) {m : MachineData} (hpre : Pre D TP m) {B : Bufs} {t : Nat} {Pd : BitVec 64}
    {pcap : Nat} {T : BitVec 64} :
    ∀ n j vp st, j + n = nT m t → AtT D V k m B t Pd pcap T vp j st →
      Eventually stepX (fun st' => ∃ vp, AtC D V k m B t Pd pcap T vp 0 st') st
  | 0, j, _, _, hn, h => absurd h.jlt (by omega)
  | n + 1, j, vp, st, hn, h => (hv m B t Pd pcap T vp j st hpre h).bind fun st' ⟨v, h'⟩ => by
    rcases h' with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact vecLoop hv hpre n (j + 1) _ st' (by omega) h'
    · exact .done _ ⟨_, h'⟩

/-- The columns' loop, from filled column `c` with `n` left. -/
theorem colLoop (hc : ColOk D TP V k) {m : MachineData} (hpre : Pre D TP m) {B : Bufs} {t : Nat} {Pd : BitVec 64}
    {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} :
    ∀ n c st, c + n = tw t → AtC D V k m B t Pd pcap T vp c st →
      Eventually stepX (AtC D V k m B t Pd pcap T vp (tw t)) st
  | 0, c, st, hn, h => by
    rw [show c = tw t by omega] at h
    exact .done _ h
  | n + 1, c, st, hn, h => (hc m B t Pd pcap T vp c st hpre h (by omega)).bind fun st' h' =>
    colLoop hc hpre n (c + 1) st' (by omega) h'

/-- **`TurnOk`** from its parts. -/
theorem turnOk_of (h1 : PadOk D TP V k) (h2 : CountOk D TP V k)
    (h3 : VecOk D TP V k) (h4 : ColOk D TP V k) (h5 : FillOk D TP V k) (h6 : FreeOk D TP V k) :
    TurnOk D TP V k := fun m B t st hpre h =>
  (h1 m B t st hpre h).bind fun st ⟨Pd, pcap, h⟩ => (h2 m B t Pd pcap st hpre h).bind fun st ⟨T, vp, h⟩ =>
    (vecLoop h3 hpre (nT m t) 0 vp st (by omega) h).bind fun st ⟨vp, h⟩ =>
      (colLoop h4 hpre (tw t) 0 st (by omega) h).bind fun st h => (h5 m B t Pd pcap T vp st hpre h).bind
        fun st h => h6 m B t Pd pcap T vp st hpre h

end

end

end X86.Pilot.LayoutBuild
