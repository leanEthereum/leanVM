module

public import X86.Pilot.ProjArith
public import X86.Pilot.MallocKit
public import X86.Pilot.RustAlloc
public import X86.Pilot.TransposeProgDisp
public import X86.Pilot.TransposeProgPre
public import X86.Spec.CallStep

/-!
# `Terms::project`: the numbers, the frame and the entry's cuts

`nums` (the stack), `reg0` (region 0, the frame from `B`: 168 bytes to the return address's end), `inK` (a byte below
the return address is the stack's), `stk` (the allocator's stack, called with RSP `B`). The frame's words (`wsS`, then
the stores of each step: `ws0` to `ws3`), what each point keeps (`Fx`: RSP, the `CallFrame`, the frame, the registry),
the registers the entry keeps (`Rg`), and the cuts at the three divisions (`Dv` before, `Dq` after).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)

@[expose] public section

/-! ## The frame's words -/

/-- The caller's words at offsets from `B`: the pushes, the return address. -/
def wsS (m : MachineData) : List (Nat × BitVec 64) :=
  [(112, reg m .rbx), (120, reg m .r12), (128, reg m .r13), (136, reg m .r14), (144, reg m .r15), (152, reg m .rbp),
    (160, word m.dmem (rspOf m))]

/-- With `s` and `n_blocks`. -/
def ws0 (m : MachineData) : List (Nat × BitVec 64) := wsS m ++ [(32, reg m .rcx), (40, BitVec.ofNat 64 (nB m))]
/-- With the result's pointer. -/
def ws1 (m : MachineData) : List (Nat × BitVec 64) := (16, resP m) :: ws0 m
/-- With `per`. -/
def ws2 (m : MachineData) : List (Nat × BitVec 64) := (48, BitVec.ofNat 64 (per m)) :: ws1 m
/-- With `n_ranges`. -/
def ws3 (m : MachineData) : List (Nat × BitVec 64) := (24, BitVec.ofNat 64 (nR m)) :: ws2 m
/-- With the parts' capacity. -/
def ws4 (m : MachineData) : List (Nat × BitVec 64) := (8, BitVec.ofNat 64 (tot m)) :: ws3 m

theorem ws4_le {m : MachineData} : ∀ w ∈ ws4 m, 8 ≤ w.1 ∧ w.1 + 8 ≤ 168 := by
  have h : (ws4 m).all (fun w => decide (8 ≤ w.1 ∧ w.1 + 8 ≤ 168)) = true := rfl
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

theorem ws3_sub {m : MachineData} : ∀ w ∈ ws3 m, w ∈ ws4 m := fun _ h => List.mem_cons_of_mem _ h
theorem ws2_sub {m : MachineData} : ∀ w ∈ ws2 m, w ∈ ws4 m := fun _ h => ws3_sub _ (List.mem_cons_of_mem _ h)
theorem ws1_sub {m : MachineData} : ∀ w ∈ ws1 m, w ∈ ws4 m := fun _ h => ws2_sub _ (List.mem_cons_of_mem _ h)
theorem ws0_sub {m : MachineData} : ∀ w ∈ ws0 m, w ∈ ws4 m := fun _ h => ws1_sub _ (List.mem_cons_of_mem _ h)

theorem b160 (m : MachineData) : B m + BitVec.ofNat 64 160 = rspOf m := below_add _ _

section
variable [AllocModel] [XHostV]

/-! ## Numbers -/

structure Nums (D : Nat) (X : PIx) (m : MachineData) : Prop where
  zR : Z D X ≤ (rspOf m).toNat
  r8 : (rspOf m).toNat + 8 ≤ 2 ^ 64
  kN : (K D X m).toNat = (rspOf m).toNat - Z D X
  bN : (B m).toNat = (rspOf m).toNat - 160
  z456 : Z D X = stack + D + X.S + 456

theorem nums {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) : Nums D X m := by
  have hz := h.sp
  have hw := h.wNw
  unfold NoWrap at hw
  have kN : (K D X m).toNat = (rspOf m).toNat - Z D X := toNat_below hz
  have z456 : Z D X = stack + D + X.S + 456 := rfl
  have bN : (B m).toNat = (rspOf m).toNat - 160 := toNat_below (by omega)
  exact ⟨hz, by rw [kN] at hw; omega, kN, bN, z456⟩

theorem badd {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) {o : Nat} (ho : o < 168) :
    (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := by
  have hN := nums h
  have := hN.r8
  have := hN.bN
  have := hN.zR
  have := hN.z456
  exact toNat_add_ofNat _ _ (by omega)

/-- A range within the stack: data memory, not wrapping, apart from the registry, the result and `Terms`. -/
theorem sub {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) {b : BitVec 64} {n : Nat}
    (h1 : (K D X m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (K D X m).toNat + (Z D X + 8)) :
    Mapped m.dmem b n ∧ NoWrap b n ∧ Apart b n base size ∧ Apart b n (resP m) 24 ∧ Apart b n (tmP m) 73 := by
  have hw := h.wNw
  have hg := h.wG
  have hr := h.rK
  have ht := h.tK
  unfold NoWrap at hw ⊢
  unfold Apart at hg hr ht ⊢
  exact ⟨mapped_sub h.wMap h.wNw h1 h2, by omega, by omega, by omega, by omega⟩

/-- Region 0, the frame from `B` to the return address's end. -/
theorem reg0 {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) :
    Mapped m.dmem (B m) 168 ∧ NoWrap (B m) 168 ∧ Apart (B m) 168 base size ∧ Apart (B m) 168 (resP m) 24 ∧
      Apart (B m) 168 (tmP m) 73 := by
  have hN := nums h
  have := hN.zR
  have := hN.r8
  have := hN.kN
  have := hN.bN
  have := hN.z456
  exact sub h (by omega) (by omega)

/-- A byte of the frame below the return address is the stack's. -/
theorem inK {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) {p : BitVec 64} (hp : InRange (B m) 160 p) :
    InRange (K D X m) (Z D X) p := by
  have hN := nums h
  have := hN.zR
  have := hN.r8
  have kN := hN.kN
  have bN := hN.bN
  have := hN.z456
  have := inN (by omega) hp
  refine (inRange_iff (x := K D X m) (n := Z D X) (by omega)).mpr ?_
  omega

/-- A walk's writes in region 0 below the return address: the stack's. -/
theorem inK0 {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) {lo hi : Nat} (hh : hi ≤ 160) {p : BitVec 64}
    (hp : InRange (B m + BitVec.ofNat 64 lo) (hi - lo) p) : InRange (K D X m) (Z D X) p := by
  have n0 := (reg0 h).2.1
  unfold NoWrap at n0
  refine inK h ((inRange_iff (by omega)).mpr ?_)
  by_cases hl : lo ≤ hi
  · have := inN (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hp
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  · rw [show hi - lo = 0 by omega] at hp
    exact absurd hp (Nat.not_lt_zero _)

/-- The allocator's stack, called with RSP `B`. -/
theorem stk {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) : Stk 160 m := by
  have hN := nums h
  have hz := hN.zR
  have kN := hN.kN
  have r8 := hN.r8
  have := hN.z456
  have hW : (W 160 m).toNat = (rspOf m).toNat - (stack + 160) := toNat_below (by omega)
  obtain ⟨m1, n1, g1, -⟩ := sub h (b := W 160 m) (n := stack + 160 + 8) (by omega) (by omega)
  exact ⟨by omega, m1, n1, g1, h.df⟩

omit [AllocModel] [XHostV] in
theorem r160 (m : MachineData) : R 160 m = B m := rfl

/-! ## The points -/

/-- **What every point keeps**: RSP, the frame's words, the frame, the registry's entries. -/
structure Fx (D : Nat) (X : PIx) (m : MachineData) (ws : List (Nat × BitVec 64)) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) ws d
  f : SameOutside m.dmem d.dmem (Fr D X m)
  lv : ∀ p, (m.dmem.get? p).isSome → live d.dmem p = live m.dmem p

/-- **The registers the entry keeps**: `Terms`, `row`, `n_sequences`, `Sequences`, `n_blocks`, the result. -/
structure Rg (m : MachineData) (d : MachineData) : Prop where
  rbx : d.regs.get64 .rbx = tmP m
  rbp : d.regs.get64 .rbp = rowW m
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (nSeq m)
  r8 : d.regs.get64 .r8 = sqP m
  rsi : d.regs.get64 .rsi = BitVec.ofNat 64 (nB m)
  rdi : d.regs.get64 .rdi = resP m

/-- **Before a division** at `i`: RAX `a`, RCX `b` (nonzero), RDX zero. -/
structure Dv (D k : Nat) (X : PIx) (m : MachineData) (ws : List (Nat × BitVec 64)) (i a b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  fx : Fx D X m ws st.data
  rg : Rg m st.data
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 a
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 b
  rdx : st.data.regs.get64 .rdx = 0
  a64 : a < 2 ^ 64
  b0 : 0 < b
  b64 : b < 2 ^ 64

/-- **After a division** at `i`: RAX the quotient, RDX the remainder. -/
structure Dq (D k : Nat) (X : PIx) (m : MachineData) (ws : List (Nat × BitVec 64)) (i a b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + (i + 1))
  fx : Fx D X m ws st.data
  rg : Rg m st.data
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (a / b)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 b
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (a % b)
  b0 : 0 < b
  b64 : b < 2 ^ 64

end

end

end X86.Pilot.Proj
