module

public import X86.Cfg.SpecWFromElemF64
public import X86.Cfg.SpecWF64Inv
public import X86.Cfg.SpecWMemcpy
public import X86.Pilot.NC10Program

/-!
# `FillCtx::fill`'s pool task, every step's writes confined: the window, the covers, the steps' statements

`Wt m`: the frame and the callees' window below the return address, the bytes not data memory at the entry
(`staged`'s buffer), the tasks' columns. Covers: the frame (`covG`), a range of `staged`'s buffer (`covStg`), of a
column (`covCol`), of the window (`wtIn`). `CallFrame.freeWX`: `free`'s call with its window. The interfaces of the
pilot (`TaskOk`, `StageOk`, `RowOk`, the row's steps) over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Cfg

open X86.Sym

variable [XHostV]

/-- **A call to `free`, confined** (`CallFrame.free`): its window inside the caller's `W`. -/
theorem CallFrame.freeWX {R : BitVec 64 → Prop} {k i : Nat} {l : Label} {env : Env} {st : MachineState}
    {P : MachineData → Prop} {Wc : MachineData → BitVec 64 → Prop} {Q : MachineData → MachineData → Prop}
    {W : BitVec 64 → Prop} {G : MachineState → Prop} {m0 : MachineData} {B : BitVec 64}
    {ws : List (Nat × BitVec 64)} (hcf : CallFrame m0 B ws st.data) (hpc : Stop.Ok env k st (.call l i))
    (hspec : SpecWX R (Labels.label l) P Wc Q) (hP : P st.data) (hW : ∀ p, Wc st.data p → W p)
    {X Rf : BitVec 64 → Prop}
    (hQ : ∀ d', Q st.data d' → SameOutside st.data.dmem d'.dmem X ∧ Alloc.SavedOut st.data d' Rf)
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬X (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j))
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      CallFrameOut m0 B ws Rf st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (wstepX R W) G st') : Eventually (wstepX R W) G st :=
  call_leafWX hpc hspec hP hW fun st' hpc' hsp hq => by
    obtain ⟨hf, hcs, hko, hdf⟩ := hQ _ hq
    exact cont st' hpc' hsp hq ⟨hcf.words.keep hf hX, hdf.trans hcf.df,
      fun q hq hm => hko q hq (hcf.kept q hm)⟩ hcs

end X86.Cfg

namespace X86.Pilot.NC10Model

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Entry

section
variable [AllocModel]

/-- What every step may write: the frame and the callees' window below the return address, the bytes not data memory
at the entry, the tasks' columns. -/
def Wt (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (WB m) (WIN + 384) q ∨ m.dmem.get? q = none ∨ ∃ t, InT m t ∧ Col m t q

/-- The frame below the return address. -/
theorem covG {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (G m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (G m).toNat + 384) : Wt m a := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  exact .inl (inRange_of_nat (by omega_only [g1, g2]) (by omega_only [g1, h1]) (by omega_only [g1, h2]))

/-- A range inside the window and the frame below the return address. -/
theorem wtIn {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (h1 : (WB m).toNat ≤ a.toNat) (h2 : a.toNat + n ≤ (G m).toNat + 384) {q : BitVec 64} (h : InRange a n q) :
    Wt m q := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  rw [inRange_iff hnw] at h
  exact .inl (inRange_of_nat (by omega_only [g1, g2]) (by omega_only [h, h1]) (by omega_only [g1, h, h2]))

/-- A range of `staged`'s buffer: not data memory at the entry. -/
theorem covStg {m : MachineData} {d : DataMem} {c p : BitVec 64} (hs : Stg m d c p) (hc : c ≠ 0) {b : BitVec 64}
    {n : Nat} (h1 : p.toNat ≤ b.toNat) (h2 : b.toNat + n ≤ p.toNat + 8 * c.toNat) (a : BitVec 64)
    (ha1 : b.toNat + 0 ≤ a.toNat) (ha2 : a.toNat < b.toNat + n) : Wt m a := by
  obtain ⟨-, hnw, -, -, hnone, -⟩ := hs.blk hc
  unfold NoWrap at hnw
  have hle : p ≤ a := BitVec.le_def.mpr (by omega)
  have h := hnone (a - p).toNat (by rw [BitVec.toNat_sub_of_le hle]; omega)
  rw [off_eq] at h
  exact .inr (.inl h)

/-- A range of `staged`'s buffer, as a range. -/
theorem stgIn {m : MachineData} {d : DataMem} {c p : BitVec 64} (hs : Stg m d c p) (hc : c ≠ 0) {b : BitVec 64}
    {n : Nat} (h1 : p.toNat ≤ b.toNat) (h2 : b.toNat + n ≤ p.toNat + 8 * c.toNat) {x : BitVec 64}
    (h : InRange b n x) : Wt m x := by
  obtain ⟨-, hnw, -, -, -, -⟩ := hs.blk hc
  unfold NoWrap at hnw
  rw [inRange_iff (show NoWrap b n by unfold NoWrap; omega)] at h
  exact covStg hs hc h1 h2 x (by omega) h.2

/-- A range of task `t`'s column `k`. -/
theorem covCol {m : MachineData} (hpre : Pre m) {t k : Nat} (ht : InT m t) (hk : k < nch m t) {b : BitVec 64}
    {n : Nat} (h1 : (colP m t k).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (colP m t k).toNat + 8 * colN m t k)
    (a : BitVec 64) (ha1 : b.toNat + 0 ≤ a.toNat) (ha2 : a.toNat < b.toNat + n) : Wt m a := by
  have hnw := hpre.colNw t ht k hk
  unfold NoWrap at hnw
  exact .inr (.inr ⟨t, ht, k, hk, inRange_of_nat hnw (by omega) (by omega)⟩)

/-- A byte not data memory at a later point was not at the entry. -/
theorem wtNone {m : MachineData} {d : DataMem} (hk : Kept m.dmem d) {q : BitVec 64} (h : d.get? q = none) : Wt m q :=
  .inr (.inl (FromElemF64.noneBack hk h))

end

end X86.Pilot.NC10Model

namespace X86.Pilot.NC10Model

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Entry

section
variable [AllocModel]

/-- `free`'s window: its stack (`hwin`) and `staged`'s buffer, not data memory at the entry. -/
theorem freeWin {m d : MachineData} {c p : BitVec 64} (hrdi : reg d .rdi = p)
    (hlv : live d.dmem (reg d .rdi) = some (8 * c.toNat))
    (pnone : ∀ i < 8 * c.toNat, m.dmem.get? (p + BitVec.ofNat 64 i) = none)
    (hwin : ∀ q, InRange (Alloc.win d) stack q → Wt m q) : ∀ q, Alloc.OldWin d q → Wt m q := by
  rintro q (h | h)
  · exact hwin q h
  · unfold Alloc.oldOf at h
    rw [hlv, Option.getD_some, hrdi] at h
    refine .inr (.inl ?_)
    rw [← off_eq p q]
    exact pnone _ h

end

end X86.Pilot.NC10Model

namespace X86.Pilot.NC10Model

open X86.Sym

/-- Two ranges' writes, each region's cover. -/
theorem cov2 {env : Env} {o : Option (List Leaf)} {lv : List Leaf} (hw : o = some lv) {r lo hi lo' hi' : Nat}
    (h : allWithin o [(0, lo, hi), (r, lo', hi')] = true) {b0 b1 : BitVec 64} {sz0 sz1 : Nat}
    (hb0 : env.regions[0]? = some (b0, sz0)) (hb1 : env.regions[r]? = some (b1, sz1)) {W : BitVec 64 → Prop}
    (hW0 : ∀ a : BitVec 64, b0.toNat + lo ≤ a.toNat → a.toNat < b0.toNat + hi → W a)
    (hW1 : ∀ a : BitVec 64, b1.toNat + lo' ≤ a.toNat → a.toNat < b1.toNat + hi' → W a) :
    AllOf (fun lf => ∀ a, Written env lf.S a → W a) lv :=
  allWithin_cov hw h fun p hp b sz hb a h1 h2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [hb0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hW0 a h1 h2
    · rw [hb1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hW1 a h1 h2

/-- A `div`'s writes: none, its state's memory the walk's. -/
theorem div_wr {env : Env} {w : Width} {r : Reg64} {S S' : SState} (h : divState w r S = some S')
    (hw : writesWithin S' [] = true) {W : BitVec 64 → Prop} : ∀ a, Written env S a → W a := fun a ha =>
  written_cov hw (fun p hp => absurd hp List.not_mem_nil) a (by unfold Written at ha ⊢; rwa [divState_mem h])

end X86.Pilot.NC10Model


namespace X86.Pilot.NC10Model

open X86.Sym X86.Alloc X86.AllocModel

section
variable [AllocModel] [XHostV]

/-- **One stage** (the hypothesis the task's proof takes): from stage `j`'s head, its rows computed into `staged`
and copied to the columns, to the next stage's head or, after the last, the task's tail. -/
def StageOkW (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p st, At86 k cv m t j c p st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At86 k cv m t (j + 1) c p st' ∨ At464 k cv m t c p st') st

/-- **One task**: from its head, its rows written, to the next task's head or the return. -/
def TaskOkW (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t st, At39 k cv m t st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At39 k cv m (t + 1) st' ∨ AtRet cv m st') st

end

end X86.Pilot.NC10Model

namespace X86.Pilot.NC10StageModel

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model

section
variable [AllocModel] [XHostV]

/-- **One row** (the hypothesis `stageOk` takes): from row `i`'s head, its values staged, to the next row's head or,
after the last, the rows' end. -/
def RowOkW (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At116 k cv m t j c p i st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At116 k cv m t j c p (i + 1) st' ∨ At404 k cv m t j c p st') st

end

end X86.Pilot.NC10StageModel

namespace X86.Pilot.NC10RowCuts

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10RowModel

section
variable [AllocModel] [XHostV]

/-- A trace row's head to the operands loop. -/
def Row116W (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At116 k cv m t j c p i st → rowOf t j i < nRows m →
    Eventually (wstepX Alloc.Reg (Wt m)) (At170 k cv m t j c p i 0) st

/-- A padding row, to the row's tail. -/
def Pad116W (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At116 k cv m t j c p i st → nRows m ≤ rowOf t j i →
    Eventually (wstepX Alloc.Reg (Wt m)) (At393 k cv m t j c p i) st

/-- One operand. -/
def Op170W (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i n st, At170 k cv m t j c p i n st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At170 k cv m t j c p i (n + 1) st' ∨ At208 k cv m t j c p i 0 st')
        st

/-- One count. -/
def Cnt208W (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i q st, At208 k cv m t j c p i q st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At208 k cv m t j c p i (q + 1) st' ∨ At217 k cv m t j c p i st') st

/-- The dispatch but `KECCAK`: `SET` to the tail, the others to their reads. -/
def Disp217W (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At217 k cv m t j c p i st → tabOf m ≠ 5 →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At393 k cv m t j c p i st' ∨ At335 k cv m t j c p i 0 st') st

/-- `KECCAK`: its free limb and outputs, to the tail. -/
def Kec217W (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At217 k cv m t j c p i st → tabOf m = 5 →
    Eventually (wstepX Alloc.Reg (Wt m)) (At393 k cv m t j c p i) st

/-- One read, but `JUMP`'s last. -/
def Rd335W (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i e st, At335 k cv m t j c p i e st → ¬(tabOf m = 4 ∧ e = 2) →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At335 k cv m t j c p i (e + 1) st' ∨ At393 k cv m t j c p i st') st

/-- `JUMP`'s last read, `w = c⁻¹` and `b = [c ≠ 0]`, to the tail. -/
def Jmp335W (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At335 k cv m t j c p i 2 st → tabOf m = 4 →
    Eventually (wstepX Alloc.Reg (Wt m)) (At393 k cv m t j c p i) st

/-- The row's tail to the next row's head or the rows' end. -/
def Tail393W (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At393 k cv m t j c p i st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At116 k cv m t j c p (i + 1) st' ∨ At404 k cv m t j c p st') st

end

end X86.Pilot.NC10RowCuts

namespace X86.Pilot.NC10Row

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts

section
variable [AllocModel] [XHostV]

/-- The steps of a row. -/
structure StepsW (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop where
  row : Row116W k cv BP
  pad : Pad116W k cv BP
  s170 : Op170W k cv BP
  s208 : Cnt208W k cv BP
  s217 : Disp217W k cv BP
  kec : Kec217W k cv BP
  s335 : Rd335W k cv BP
  jmp : Jmp335W k cv BP
  s393 : Tail393W k cv BP

end

end X86.Pilot.NC10Row

end
