module

public import X86.Pilot.TWPArith
public import X86.Pilot.MallocKit
public import X86.Pilot.RustAlloc
public import X86.Pilot.TransposeProgDisp
public import X86.Pilot.TransposeProgPre
public import X86.Spec.CallStep

/-!
# `write_pairs`: the numbers, the frame and the cuts

`nums` (the stack, `out`, the counts), `reg0` (region 0, the frame from `B0`), `inK` (a byte below the return address
is the stack's), `stk` (`malloc`'s and `free`'s stack). The cuts: `A38` after `malloc`, `A45` the join before the
closure, `H78 j` the XOR loop's head at slot `j`, `A104` before the reduction.
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)

@[expose] public section

/-! ## The frame's words -/

/-- The caller's words at offsets from `B0`: the result's pointer, the pushes, the return address. -/
def wsS (m : MachineData) : List (Nat × BitVec 64) :=
  [(112, resP m), (288, reg m .rbx), (296, reg m .r12), (304, reg m .r13), (312, reg m .r14), (320, reg m .r15),
    (328, reg m .rbp), (336, word m.dmem (rspOf m))]

/-- With the entry's stores the task reads. -/
def wsA (m : MachineData) : List (Nat × BitVec 64) :=
  wsS m ++ [(120, BitVec.ofNat 64 (nC m)), (128, BitVec.ofNat 64 (nT m)), (136, reg m .rsi), (144, reg m .rdx),
    (152, reg m .r9), (160, eqN m), (168, outP m), (176, BitVec.ofNat 64 3200), (184, reg m .r8),
    (192, BitVec.ofNat 64 (nC m)), (200, B0 m + BitVec.ofNat 64 168), (208, B0 m + BitVec.ofNat 64 136)]

/-- After the join: the capacity at 24. -/
def wsJ (m : MachineData) : List (Nat × BitVec 64) := (24, BitVec.ofNat 64 (nT m)) :: wsA m

/-- In the loop: the caller's words, the capacity, the slots. -/
def wsC (m : MachineData) (q : BitVec 64) : List (Nat × BitVec 64) :=
  wsS m ++ [(24, BitVec.ofNat 64 (nT m)), (32, q)]

theorem wsJ_le {m : MachineData} : ∀ w ∈ wsJ m, 24 ≤ w.1 ∧ w.1 + 8 ≤ 352 := by
  have h : (wsJ m).all (fun w => decide (24 ≤ w.1 ∧ w.1 + 8 ≤ 352)) = true := rfl
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

theorem wsC_le {m : MachineData} {q : BitVec 64} : ∀ w ∈ wsC m q, 24 ≤ w.1 ∧ w.1 + 8 ≤ 352 := by
  have h : (wsC m q).all (fun w => decide (24 ≤ w.1 ∧ w.1 + 8 ≤ 352)) = true := rfl
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

theorem wsS_le {m : MachineData} : ∀ w ∈ wsS m, 112 ≤ w.1 ∧ w.1 + 8 ≤ 352 := by
  have h : (wsS m).all (fun w => decide (112 ≤ w.1 ∧ w.1 + 8 ≤ 352)) = true := rfl
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

theorem b336 (m : MachineData) : B0 m + BitVec.ofNat 64 336 = rspOf m := below_add _ _

section
variable [AllocModel] [XHostV]

/-! ## Numbers -/

structure Nums (D : Nat) (X : Ix) (m : MachineData) : Prop where
  zR : Z D X ≤ (rspOf m).toNat
  r16 : (rspOf m).toNat + 16 ≤ 2 ^ 64
  kN : (K D X m).toNat = (rspOf m).toNat - Z D X
  bN : (B0 m).toNat = (rspOf m).toNat - 336
  z336 : Z D X = stack + D + X.S + 336
  l60 : len m ≤ 2 ^ 60
  oN : (outP m).toNat + 16 * len m ≤ 2 ^ 64
  c1 : len m ≤ 3200 * nC m
  c2 : 3200 * nC m < len m + 3200
  c57 : nC m < 2 ^ 57
  t128 : nT m ≤ 128
  tc : nT m ≤ nC m
  t0 : len m = 0 → nT m = 0
  t1 : 0 < len m → 0 < nT m
  rN : (resP m).toNat + 32 ≤ 2 ^ 64

theorem nums {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) : Nums D X m := by
  have hz := h.sp
  have hw := h.wNw
  have ho := h.oNw
  have hr := h.rNw
  unfold NoWrap at hw ho hr
  have kN : (K D X m).toNat = (rspOf m).toNat - Z D X := toNat_below hz
  have z336 : Z D X = stack + D + X.S + 336 := rfl
  have bN : (B0 m).toNat = (rspOf m).toNat - 336 := toNat_below (by omega)
  have hl : len m ≤ 2 ^ 60 := by
    have := (outP m).isLt
    omega
  have c1 : len m ≤ 3200 * nC m := by unfold nC; omega
  have c2 : 3200 * nC m < len m + 3200 := by unfold nC; omega
  refine ⟨hz, by rw [kN] at hw; omega, kN, bN, z336, hl, ho, c1, c2, by omega, by unfold nT; omega,
    by unfold nT; omega, fun h0 => ?_, fun h0 => ?_, hr⟩
  · unfold nT nC
    rw [h0]
    rfl
  · unfold nT
    omega

theorem b0add {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {o : Nat} (ho : o < 352) :
    (B0 m + BitVec.ofNat 64 o).toNat = (B0 m).toNat + o := by
  have hN := nums h
  have := hN.r16
  have := hN.bN
  have := hN.zR
  have := hN.z336
  exact toNat_add_ofNat _ _ (by omega)

/-- A range within the stack: data memory, not wrapping, apart from the registry, the result and `out`. -/
theorem sub {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {b : BitVec 64} {n : Nat}
    (h1 : (K D X m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (K D X m).toNat + (Z D X + 16)) :
    Mapped m.dmem b n ∧ NoWrap b n ∧ Apart b n base size ∧ Apart b n (resP m) 32 ∧
      Apart b n (outP m) (16 * len m) := by
  have hw := h.wNw
  have hg := h.wG
  have hr := h.rK
  have ho := h.oK
  unfold NoWrap at hw ⊢
  unfold Apart at hg hr ho ⊢
  exact ⟨mapped_sub h.wMap h.wNw h1 h2, by omega, by omega, by omega, by omega⟩

/-- Region 0, the frame from `B0` to `eq.len`'s end. -/
theorem reg0 {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) :
    Mapped m.dmem (B0 m) 352 ∧ NoWrap (B0 m) 352 ∧ Apart (B0 m) 352 base size ∧ Apart (B0 m) 352 (resP m) 32 ∧
      Apart (B0 m) 352 (outP m) (16 * len m) := by
  have hN := nums h
  have := hN.zR
  have := hN.r16
  have := hN.kN
  have := hN.bN
  have := hN.z336
  exact sub h (by omega) (by omega)

/-- A byte of the frame below the return address is the stack's. -/
theorem inK {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {p : BitVec 64} (hp : InRange (B0 m) 336 p) :
    InRange (K D X m) (Z D X) p := by
  have hN := nums h
  have := hN.zR
  have := hN.r16
  have kN := hN.kN
  have bN := hN.bN
  have := hN.z336
  have := inN (by omega) hp
  refine (inRange_iff (x := K D X m) (n := Z D X) (by omega)).mpr ?_
  omega

/-- `malloc`'s and `free`'s stack, called with RSP `B0`. -/
theorem stk {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) : Stk 336 m := by
  have hN := nums h
  have hz := hN.zR
  have kN := hN.kN
  have r16 := hN.r16
  have := hN.z336
  have hW : (W 336 m).toNat = (rspOf m).toNat - (stack + 336) := toNat_below (by omega)
  obtain ⟨m1, n1, g1, -⟩ := sub h (b := W 336 m) (n := stack + 336 + 8) (by omega) (by omega)
  exact ⟨by omega, m1, n1, g1, h.df⟩

omit [AllocModel] [XHostV] in
theorem r336 (m : MachineData) : R 336 m = B0 m := rfl

/-- A byte the stack keeps, as at the entry outside what may change. -/
theorem keepOut {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {d : DataMem}
    (hf : SameOutside m.dmem d (Fr D X m))
    {p : BitVec 64} (hp : InRange (resP m) 32 p ∨ InRange (outP m) (16 * len m) p) : d.get? p = m.dmem.get? p := by
  refine hf p fun hr => ?_
  have hw := h.wNw
  have bg := base_nw (self := ‹AllocModel›)
  have hN := nums h
  have := hN.rN
  have := hN.oN
  have rK := h.rK
  have rG := h.rG
  have oK := h.oK
  have oG := h.oG
  unfold NoWrap at hw bg
  unfold Apart at rK rG oK oG
  rcases hp with hp | hp
  · have := (inRange_iff (by omega)).mp hp
    rcases hr with hr | hr | hr
    · have := (inRange_iff (x := K D X m) (n := Z D X) (by omega)).mp hr
      omega
    · have := (inRange_iff bg).mp hr
      omega
    · have := mapped_in h.rMap hp
      rw [hr] at this
      exact absurd this (by decide)
  · have := (inRange_iff (by omega)).mp hp
    rcases hr with hr | hr | hr
    · have := (inRange_iff (x := K D X m) (n := Z D X) (by omega)).mp hr
      omega
    · have := (inRange_iff bg).mp hr
      omega
    · have := mapped_in h.oMap hp
      rw [hr] at this
      exact absurd this (by decide)

/-! ## The cuts -/

/-- **After `malloc`** (38): the slots at RAX, fresh and live. -/
structure A38 (D k : Nat) (X : Ix) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 38)
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  pos : 0 < len m
  rax : reg st.data .rax ≠ 0
  own : Fresh m.dmem st.data.dmem (reg st.data .rax) (64 * nT m)
  lvp : live st.data.dmem (reg st.data .rax) = some (64 * nT m)
  lv : ∀ p, (m.dmem.get? p).isSome → live st.data.dmem p = live m.dmem p
  rbp : reg st.data .rbp = BitVec.ofNat 64 (nT m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (64 * nT m)
  r13 : reg st.data .r13 = reg m .r8
  rbx : reg st.data .rbx = B0 m + BitVec.ofNat 64 168
  r15 : reg st.data .r15 = B0 m + BitVec.ofNat 64 136
  cf : CallFrame m (B0 m) (wsA m) st.data
  f : SameOutside m.dmem st.data.dmem (Fr D X m)

/-- **At the join** (45): the slots at RAX (fresh and live when `out` is not empty), the capacity stored. -/
structure A45 (D k : Nat) (X : Ix) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 45)
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  sl : 0 < nT m → reg st.data .rax ≠ 0 ∧ Fresh m.dmem st.data.dmem (reg st.data .rax) (64 * nT m) ∧
    live st.data.dmem (reg st.data .rax) = some (64 * nT m)
  lv : ∀ p, (m.dmem.get? p).isSome → live st.data.dmem p = live m.dmem p
  rbp : reg st.data .rbp = BitVec.ofNat 64 (nT m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (64 * nT m)
  r13 : reg st.data .r13 = reg m .r8
  rbx : reg st.data .rbx = B0 m + BitVec.ofNat 64 168
  r15 : reg st.data .r15 = B0 m + BitVec.ofNat 64 136
  cf : CallFrame m (B0 m) (wsJ m) st.data
  f : SameOutside m.dmem st.data.dmem (Fr D X m)

/-- What may change once the tasks ran: `out` too. -/
def FrO (D : Nat) (X : Ix) (m : MachineData) (p : BitVec 64) : Prop := InRange (outP m) (16 * len m) p ∨ Fr D X m p

/-- **At the XOR loop's head** (78), slot `j` next: the slots below `j` XORed in the accumulators' registers. -/
structure H78 (D k : Nat) (X : Ix) (m : MachineData) (q : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 78)
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  lt : j < nT m
  r11 : reg st.data .r11 = q + BitVec.ofNat 64 (64 * j)
  r12 : reg st.data .r12 = q + BitVec.ofNat 64 (64 * nT m)
  acc : ∀ p ∈ accR, reg st.data p.1 = accJ X m p.2 j
  sl : ∀ b < nT m, SlotOk X m q b st.data.dmem
  rows : ∀ i < nC m, X.rows m i st.data.dmem
  rbx : reg st.data .rbx = B0 m + BitVec.ofNat 64 168
  r15 : reg st.data .r15 = B0 m + BitVec.ofNat 64 136
  r14 : reg st.data .r14 = B0 m + BitVec.ofNat 64 216
  cf : CallFrame m (B0 m) (wsC m q) st.data
  q0 : q ≠ 0
  own : Fresh m.dmem st.data.dmem q (64 * nT m)
  lvq : live st.data.dmem q = some (64 * nT m)
  lv : ∀ p, (m.dmem.get? p).isSome → live st.data.dmem p = live m.dmem p
  f : SameOutside m.dmem st.data.dmem (FrO D X m)

/-- **Before the reduction** (104): the accumulators' words at 40. -/
structure A104 (D k : Nat) (X : Ix) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 104)
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  acc : ∀ w < 8, word st.data.dmem (B0 m + BitVec.ofNat 64 (40 + 8 * w)) = accV X m w
  rows : ∀ i < nC m, X.rows m i st.data.dmem
  rbx : reg st.data .rbx = B0 m + BitVec.ofNat 64 168
  r15 : reg st.data .r15 = B0 m + BitVec.ofNat 64 136
  r14 : reg st.data .r14 = B0 m + BitVec.ofNat 64 216
  cf : CallFrame m (B0 m) (wsS m) st.data
  lv : ∀ p, (m.dmem.get? p).isSome → live st.data.dmem p = live m.dmem p
  f : SameOutside m.dmem st.data.dmem (FrO D X m)

end

end

end X86.Pilot.TWP
