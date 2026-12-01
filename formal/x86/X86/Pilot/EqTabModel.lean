module

public import X86.Pilot.EqTabWalks
public import X86.Pilot.EqTableSerialOuter
public import X86.Pilot.NC38Model
public import X86.Pilot.DispatchKit
public import X86.Cfg.Tac2
public import X86.Cfg.Rec

/-!
# `multilinear::eq_table`: the model and the contract

`eq_table(r)` (`crates/stable_prover/primitives/src/multilinear.rs`): below 16 variables a tail jump to
`eq_table_serial(r)`; otherwise `low = eq_table_serial(&r[..10])` inline (`calloc(16384, 1)`, ten levels, the binary's
own copy of the serial loop), `high = eq_table(&r[10..])` (the recursive call), and `out[i] = high[i >> 10] *
low[i % 1024]` over `1 << n` entries by `parallel::map_collect` (`malloc`, `dispatch` over `New_call_38`), then
`high` and `low` freed. The model `eqTab r n` is that recursion over `EqTableSerial.eqT` (`mulEl`, the high entry
first). LTO passes the output `Vec` in RDI, `r` in RSI:RDX, as for `eq_table_serial`.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- **The table**: `eqT` below 16 variables, else `high[j >> 10] * low[j % 1024]` with `high = eqTab(r[10..])` and
`low = eqT(r[..10])`. -/
def eqTab (r : Nat → El) (n : Nat) (j : Nat) : El :=
  if n < 16 then eqT r n j else mulEl (eqTab (fun k => r (k + 10)) (n - 10) (j / 1024)) (eqT r 10 (j % 1024))
termination_by n
decreasing_by omega

theorem eqTab_lt (r : Nat → El) {n : Nat} (h : n < 16) (j : Nat) : eqTab r n j = eqT r n j := by
  rw [eqTab]
  exact ite_eq_left_iff.mpr fun h' => absurd h h'

theorem eqTab_ge (r : Nat → El) {n : Nat} (h : ¬n < 16) (j : Nat) :
    eqTab r n j = mulEl (eqTab (fun k => r (k + 10)) (n - 10) (j / 1024)) (eqT r 10 (j % 1024)) := by
  rw [eqTab]
  exact ite_eq_right_iff.mpr fun h' => absurd h' h

theorem eqT_congr {r r' : Nat → El} : ∀ {n : Nat}, (∀ i < n, r i = r' i) → ∀ j, eqT r n j = eqT r' n j
  | 0, _, _ => rfl
  | n + 1, h, j => by
    have e := eqT_congr (n := n) (fun i hi => h i (by omega))
    simp only [eqT, e, h n (by omega)]

theorem eqTab_congr (n : Nat) {r r' : Nat → El} (h : ∀ i < n, r i = r' i) (j : Nat) : eqTab r n j = eqTab r' n j := by
  by_cases hn : n < 16
  · rw [eqTab_lt _ hn, eqTab_lt _ hn]
    exact eqT_congr h j
  · rw [eqTab_ge _ hn, eqTab_ge _ hn, eqTab_congr (n - 10) (r := fun k => r (k + 10))
      (r' := fun k => r' (k + 10)) (fun i hi => h _ (by omega)), eqT_congr (n := 10) (fun i hi => h i (by omega))]
termination_by n
decreasing_by omega

/-- The frame's base: the callees' return slot, 112 below the return address. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 112


/-- The caller's words: the pushes of RBX, R12, R14, R15, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(80, reg m .rbx), (88, reg m .r12), (96, reg m .r14), (104, reg m .r15), (112, word m.dmem (rspOf m))]

/-- The pushed registers' slots. -/
def pops : List (Reg64 × Nat) := [(.rbx, 80), (.r12, 88), (.r14, 96), (.r15, 104)]

section
variable [AllocModel]

/-- The stack below the return address: a frame of 112 per level of recursion, the callees' below. -/
def Z (D n : Nat) : Nat := 112 * (n / 10) + stack + D + 176
def K (D : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (Z D (nOf m))

/-- A reduction table: 16-byte aligned data memory holding `G_SPILL`, apart from the stack, the registry and the
output. -/
structure Tbl (D : Nat) (m : MachineData) (t : BitVec 64) : Prop where
  map : Mapped m.dmem t 16
  nw : NoWrap t 16
  al : t.toNat % 16 = 0
  w0 : word m.dmem t = BitVec.ofNat 64 G0
  w1 : word m.dmem (t + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  win : Apart t 16 (K D m) (Z D (nOf m) + 8)
  g : Apart t 16 base size
  o : Apart t 16 (outOf m) 24

/-- What a step keeps: every byte outside the stack, the registry and what was not data memory. -/
def Fr (D : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (K D m) (Z D (nOf m)) q ∨ InRange base size q ∨ m.dmem.get? q = none

end

section
variable [XHostV] [AllocModel]

/-- The reduction tables: `eq_table_serial`'s, this function's, the task's. -/
def T1 : BitVec 64 := (Labels.label EqTableSerial.tblL).toBitVec
def T2 : BitVec 64 := (Labels.label EqTabWalks.tblL).toBitVec
def T3 : BitVec 64 := (Labels.label NC38Walks.tblL).toBitVec

/-- The precondition: the stack (`Z D n` bytes below the return address, `D` for `dispatch`'s frames) data memory, not
wrapping, apart from the registry, aligned as at a call; `r.len() ≤ 58` (the allocations' size checks pass); the
output's 24 bytes and `r` data memory, not wrapping, apart from the stack, the registry and each other; the three
reduction tables; DF clear; the task's label below `2 ^ 32` (`movl`). -/
structure Pre (D : Nat) (m : MachineData) : Prop where
  sp : Z D (nOf m) ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (K D m) (Z D (nOf m) + 8)
  wNw : NoWrap (K D m) (Z D (nOf m) + 8)
  wG : Apart (K D m) (Z D (nOf m) + 8) base size
  n58 : nOf m ≤ 58
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (K D m) (Z D (nOf m) + 8)
  oG : Apart (outOf m) 24 base size
  rMap : Mapped m.dmem (rP m) (16 * nOf m)
  rNw : NoWrap (rP m) (16 * nOf m)
  rW : Apart (rP m) (16 * nOf m) (K D m) (Z D (nOf m) + 8)
  rG : Apart (rP m) (16 * nOf m) base size
  rO : Apart (rP m) (16 * nOf m) (outOf m) 24
  t1 : Tbl D m T1
  t2 : Tbl D m T2
  t3 : Tbl D m T3
  df : m.df = false
  z32 : (Labels.label taskL).toBitVec.toNat < 2 ^ 32

/-- The postcondition: the output is `Vec { cap: 2^n, ptr, len: 2^n }`, `ptr` a fresh 16-byte aligned live block of
`16 · 2^n` bytes holding `eqTab r n`; every other entry of the registry at an address that was data memory kept; every
byte outside the output, the stack, the registry and what was not data memory as it was; `Saved`. -/
def Post (D : Nat) (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (lenOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m) ∧
    blk m m' ≠ 0 ∧ (blk m m').toNat % 16 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') (szOf m) ∧
    live m'.dmem (blk m m') = some (szOf m) ∧
    (∀ p, p ≠ blk m m' → (m.dmem.get? p).isSome → live m'.dmem p = live m.dmem p) ∧
    TblAt m'.dmem (blk m m') (eqTab (rV m) (nOf m)) (lenOf m) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ Fr D m q) ∧ Saved m m'

def Ret (D : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post D m st.data

end

/-! ## Numbers -/

theorem b_add (m : MachineData) : B m + BitVec.ofNat 64 112 = rspOf m := below_add _ _

theorem z_rec [AllocModel] (D : Nat) {n : Nat} (h : 16 ≤ n) : Z D n = 112 + Z D (n - 10) := by
  unfold Z
  have : n / 10 = (n - 10) / 10 + 1 := by omega
  omega

section
variable [XHostV] [AllocModel]

/-- The numbers the precondition bounds. -/
structure Nums (D : Nat) (m : MachineData) : Prop where
  zR : Z D (nOf m) ≤ (rspOf m).toNat
  r8 : (rspOf m).toNat + 8 ≤ 2 ^ 64
  kN : (K D m).toNat = (rspOf m).toNat - Z D (nOf m)
  zS : stack + D + 176 ≤ Z D (nOf m)
  n58 : nOf m ≤ 58

theorem nums {D : Nat} {m : MachineData} (h : Pre D m) : Nums D m := by
  have hz := h.sp
  have hw := h.wNw
  unfold NoWrap at hw
  have kN : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hz
  refine ⟨hz, by rw [kN] at hw; omega, kN, by unfold Z; omega, h.n58⟩

/-- A range within the stack: data memory, not wrapping, apart from the registry, the output and `r`. -/
theorem sub {D : Nat} {m : MachineData} (h : Pre D m) {b : BitVec 64} {n : Nat} (h1 : (K D m).toNat ≤ b.toNat)
    (h2 : b.toNat + n ≤ (K D m).toNat + (Z D (nOf m) + 8)) :
    Mapped m.dmem b n ∧ NoWrap b n ∧ Apart b n base size ∧ Apart b n (outOf m) 24 ∧
      Apart b n (rP m) (16 * nOf m) := by
  have hw := h.wNw
  have hg := h.wG
  have ho := h.oW
  have hr := h.rW
  unfold NoWrap at hw ⊢
  unfold Apart at hg ho hr ⊢
  exact ⟨mapped_sub h.wMap h.wNw h1 h2, by omega, by omega, by omega, by omega⟩

omit [XHostV] in
/-- A table apart from a range within the stack. -/
theorem Tbl.sub {D : Nat} {m : MachineData} {t : BitVec 64} (h : Tbl D m t) {b : BitVec 64} {n : Nat}
    (h1 : (K D m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (K D m).toNat + (Z D (nOf m) + 8)) : Apart t 16 b n := by
  have hw := h.win
  unfold Apart at hw ⊢
  omega

/-- The frame, 120 bytes from `B`. -/
theorem frame {D : Nat} {m : MachineData} (h : Pre D m) :
    (B m).toNat = (rspOf m).toNat - 112 ∧ Mapped m.dmem (B m) 120 ∧ NoWrap (B m) 120 ∧ Apart (B m) 120 base size ∧
      Apart (B m) 120 (outOf m) 24 ∧ Apart (B m) 120 (rP m) (16 * nOf m) := by
  have hN := nums h
  have zR := hN.zR
  have kN := hN.kN
  have bN : (B m).toNat = (rspOf m).toNat - 112 := toNat_below (by unfold Z at zR; omega)
  exact ⟨bN, sub h (by unfold Z at zR kN; omega) (by unfold Z at zR kN ⊢; omega)⟩

end

end

end X86.Pilot.EqTab
