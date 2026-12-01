module

public import X86.Pilot.ExecScalarsKModel
public import X86.Pilot.ExecScalarsMemAt
public import X86.Pilot.ExecScalarsPutLink
public import X86.Pilot.ExecScalarsReadPre

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm's cuts

`KECCAK` (`k`, `n = k.outN` outputs, `W = 13 + n` cells): the cells' addresses at frame offset 960, the thirteen
reads (`KR i`, at 583 after read `i`, its word at 1480 + 16 i), `memcpy` of the words to 1072 (`KM`, at 600),
`lanes_of_cells` to 1280 (`KL`, at 605), `keccak_f` (`KF`, at 607), the outputs `memcpy`d to 1072 (`KO`, at 643), the
`put` loop's head (`KP j`, at 645, `j` outputs `put`), `bump_access_counts` of the `W` cells into the row's counts at
520 (`KB`, at 730), then the row (869). `KK`: what every cut keeps (the turn's frame words, the cells, the row's
counts past `W` zero, the model's success facts); `KK.mv` through a change keeping the frame ranges `kkR`.
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt
open X86.Pilot.ExecScalarsCongr

@[expose] public section

/-- The frame ranges `KK` reads. -/
def kkR : List (Nat × Nat) := [(8, 8), (16, 8), (48, 8), (60, 4), (424, 8), (504, 8), (520, 104), (960, 104)]

/-- The thirteen words read. -/
def kVs {S : Sem} (k : KOp) (s : StW S.G) : List W2 := (readsW ((k.cells s.fp).take 13) s.mem).1
/-- The memory after the reads. -/
def kM13 {S : Sem} (k : KOp) (s : StW S.G) : MemW := (readsW ((k.cells s.fp).take 13) s.mem).2
/-- The `put`s: output cell `j` gets output `j`. -/
def kPs {S : Sem} (k : KOp) (s : StW S.G) : List (Nat × W2) := ((k.cells s.fp).drop 13).zip (kOut k (kVs k s))

variable [AllocModel] [XHostV] {S : Sem} (GR : GRep S)

/-- What every `KECCAK` cut keeps. -/
structure KK (m : MachineData) (s : StW S.G) (k : KOp) (st : MachineState) : Prop where
  op : (ctx m).op s.pc = .keccak k
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  w48 : word st.data.dmem (at' (Fr m) 48) = BitVec.ofNat 64 (s.tr.bc s.pc)
  w60 : u32 st.data.dmem (at' (Fr m) 60) = s.pc + 1
  sv : Saved2 m s st.data.dmem
  ok : OkW s
  pc1 : s.pc + 1 < 2 ^ 32
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 k.outOdd
  w16 : word st.data.dmem (at' (Fr m) 16) = BitVec.ofNat 64 k.written
  cells : ∀ c < k.written, u32 st.data.dmem (at' (Fr m) (960 + 4 * c)) = k.cell s.fp c
  z : ∀ i < 26, k.written ≤ i → u32 st.data.dmem (at' (Fr m) (520 + 4 * i)) = 0
  okc : ∀ c < k.written, k.cellOk s.fp c
  bytes : k.inOdd < 2 ∧ k.outOdd < 2 ∧ k.oc < 3
  rok : readsOk ((k.cells s.fp).take 13) s.mem = true
  jt : JtOk m

omit [AllocModel] [XHostV] in
theorem at_at (F : BitVec 64) (a b : Nat) : at' (at' F a) b = at' F (a + b) := by
  unfold at'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [AllocModel] [XHostV] in
/-- A `u32` inside an agreeing range. -/
theorem agree_u32 {d d' : DataMem} {F : BitVec 64} {o n : Nat} (h : Agree d d' (at' F o) n) {j : Nat}
    (hj : j + 4 ≤ n) : u32 d' (at' F (o + j)) = u32 d (at' F (o + j)) := by
  unfold u32
  rw [← at_at F o j]
  exact congrArg BitVec.toNat ((h.sub (o := j) (k := 4) hj).wdN (Nat.le_refl 4))

/-- **`KK` through a change** keeping `kkR`, R14 and R15's low byte. -/
theorem KK.mv {m : MachineData} {s : StW S.G} {k : KOp} {st st' : MachineState} (h : KK m s k st)
    (hA : ∀ p ∈ kkR, Agree st.data.dmem st'.data.dmem (at' (Fr m) p.1) p.2)
    (h14 : reg st'.data .r14 = reg st.data .r14) : KK m s k st' := by
  have a8 := hA (8, 8) (by simp [kkR])
  have a16 := hA (16, 8) (by simp [kkR])
  have a48 := hA (48, 8) (by simp [kkR])
  have a60 := hA (60, 4) (by simp [kkR])
  have a424 := hA (424, 8) (by simp [kkR])
  have a504 := hA (504, 8) (by simp [kkR])
  have a520 := hA (520, 104) (by simp [kkR])
  have a960 := hA (960, 104) (by simp [kkR])
  have hw := (written_ge k).2
  refine ⟨h.op, h14.trans h.r14, (a48.wd (Nat.le_refl 8)).trans h.w48, ?_, ⟨(a424.wd (Nat.le_refl 8)).trans h.sv.1,
    (a504.wd (Nat.le_refl 8)).trans h.sv.2⟩, h.ok, h.pc1, (a8.wd (Nat.le_refl 8)).trans h.w8,
    (a16.wd (Nat.le_refl 8)).trans h.w16, fun c hc => ?_, fun i hi hw' => ?_, h.okc, h.bytes, h.rok,
    h.jt⟩
  · exact (congrArg BitVec.toNat (a60.wdN (Nat.le_refl 4))).trans h.w60
  · rw [agree_u32 a960 (by omega)]
    exact h.cells c hc
  · rw [agree_u32 a520 (by omega)]
    exact h.z i hi hw'

/-- **After read `i`** (583): its word in RAX:RDX, the words before it at 1480, RBP `4 i`. -/
structure KR (kk : Nat) (m : MachineData) (s : StW S.G) (k : KOp) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 583)
  bd : Body GR m st
  kp : KK m s k st
  lt : i < 13
  dec : DecAt GR m st.data.dmem ((readsW ((k.cells s.fp).take (i + 1)) s.mem).2, s.g, s.adv) (trCounted s)
  rax : reg st.data .rax = ((readsW ((k.cells s.fp).take (i + 1)) s.mem).1.getD i (0, 0)).1
  rdx : reg st.data .rdx = ((readsW ((k.cells s.fp).take (i + 1)) s.mem).1.getD i (0, 0)).2
  rbp : reg st.data .rbp = BitVec.ofNat 64 (4 * i)
  r12 : reg st.data .r12 = at' (Fr m) 272
  rbx : reg st.data .rbx = BitVec.ofNat 64 k.outN
  r15 : low .W8 (reg st.data .r15) = low .W8 (BitVec.ofNat 64 k.inOdd)
  vals : ∀ j < i, word st.data.dmem (at' (Fr m) (1480 + 16 * j)) =
      ((readsW ((k.cells s.fp).take (i + 1)) s.mem).1.getD j (0, 0)).1 ∧
    word st.data.dmem (at' (Fr m) (1488 + 16 * j)) = ((readsW ((k.cells s.fp).take (i + 1)) s.mem).1.getD j (0, 0)).2

/-- **The words copied** (600): the thirteen words read at 1072, R12 there. -/
structure KM (kk : Nat) (m : MachineData) (s : StW S.G) (k : KOp) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 600)
  bd : Body GR m st
  kp : KK m s k st
  dec : DecAt GR m st.data.dmem (kM13 k s, s.g, s.adv) (trCounted s)
  r12 : reg st.data .r12 = at' (Fr m) 1072
  rbx : reg st.data .rbx = BitVec.ofNat 64 k.outN
  r15 : low .W8 (reg st.data .r15) = low .W8 (BitVec.ofNat 64 k.inOdd)
  ins : ∀ c < 13, word st.data.dmem (at' (Fr m) (1072 + 16 * c)) = ((kVs k s).getD c (0, 0)).1 ∧
    word st.data.dmem (at' (Fr m) (1080 + 16 * c)) = ((kVs k s).getD c (0, 0)).2

/-- **The lanes** (605): `lanes_of_cells`' 25 at 1280, R13 there. -/
structure KL (kk : Nat) (m : MachineData) (s : StW S.G) (k : KOp) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 605)
  bd : Body GR m st
  kp : KK m s k st
  dec : DecAt GR m st.data.dmem (kM13 k s, s.g, s.adv) (trCounted s)
  r13 : reg st.data .r13 = at' (Fr m) 1280
  rbx : reg st.data .rbx = BitVec.ofNat 64 k.outN
  lanes : ∀ l < 25, word st.data.dmem (at' (Fr m) (1280 + 8 * l)) = laneOf (k.inOdd == 1) (kVs k s) l

/-- **Permuted** (607): Keccak-f's 25 lanes at 1280. -/
structure KF (kk : Nat) (m : MachineData) (s : StW S.G) (k : KOp) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 607)
  bd : Body GR m st
  kp : KK m s k st
  dec : DecAt GR m st.data.dmem (kM13 k s, s.g, s.adv) (trCounted s)
  rbx : reg st.data .rbx = BitVec.ofNat 64 k.outN
  lanes : ∀ l < 25, word st.data.dmem (at' (Fr m) (1280 + 8 * l)) =
    (X86.Model.Keccak.lane (X86.Model.Keccak.keccakF1600 (stateOf (k.inOdd == 1) (kVs k s))) l).toBitVec

/-- **The outputs copied** (643): the thirteen output cells' words at 1072. -/
structure KO (kk : Nat) (m : MachineData) (s : StW S.G) (k : KOp) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 643)
  bd : Body GR m st
  kp : KK m s k st
  dec : DecAt GR m st.data.dmem (kM13 k s, s.g, s.adv) (trCounted s)
  rbx : reg st.data .rbx = BitVec.ofNat 64 k.outN
  outs : ∀ c < 13, word st.data.dmem (at' (Fr m) (1072 + 16 * c)) = ((kOut k (kVs k s)).getD c (0, 0)).1 ∧
    word st.data.dmem (at' (Fr m) (1080 + 16 * c)) = ((kOut k (kVs k s)).getD c (0, 0)).2

/-- **The `put` loop's head** (645) with `j` outputs `put`, the `Mem` at `mj`: R15 `4 j`, RBX `4 n`. -/
structure KP (kk : Nat) (m : MachineData) (s : StW S.G) (k : KOp) (j : Nat) (mj : MemW) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (kk + 645)
  bd : Body GR m st
  kp : KK m s k st
  le : j ≤ k.outN
  puts : putsW ((kPs k s).take j) (kM13 k s) = .ok mj
  dec : DecAt GR m st.data.dmem (mj, s.g, s.adv) (trCounted s)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (4 * k.outN)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (4 * j)
  outs : ∀ c < 13, word st.data.dmem (at' (Fr m) (1072 + 16 * c)) = ((kOut k (kVs k s)).getD c (0, 0)).1 ∧
    word st.data.dmem (at' (Fr m) (1080 + 16 * c)) = ((kOut k (kVs k s)).getD c (0, 0)).2

/-- **Counted** (730): the `W` cells' counts before their bumps at 520, the `Mem` at the bumps' `mb`. -/
structure KB (kk : Nat) (m : MachineData) (s : StW S.G) (k : KOp) (mp : MemW) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 730)
  bd : Body GR m st
  kp : KK m s k st
  dec : DecAt GR m st.data.dmem ((MemW.bump (k.cells s.fp) mp).2, s.g, s.adv) (trCounted s)
  row : u32s st.data.dmem (at' (Fr m) 520) k.written = (MemW.bump (k.cells s.fp) mp).1

end

end X86.Pilot.ExecScalarsK
