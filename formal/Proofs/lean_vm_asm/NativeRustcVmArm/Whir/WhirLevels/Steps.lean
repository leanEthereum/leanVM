module

public import NativeRustcVmArm.Whir.WhirLevels.Final

/-! Register and memory geometry shared by the unrolled rungs. -/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Layout.Ladder
open NativeRustcVmArm.Vm.WhirLevels

@[expose] public section

/-- The prologue's steady-state registers, including the frame's untouched X29. -/
def keepR (S₀ S : SState) : Bool :=
  [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X29].all fun r ↦
    (S₀.reg r).isSome && S.reg r == S₀.reg r

/-- `fold_rounds(t, fold, w)` with the old alpha count saved in X26. -/
def FoldOk (k n : Nat) (S : SState) : Bool :=
  S.mem.isEmpty && S.sp == .sp && keepR (foldS n .X23 .X19) S &&
    S.reg .X27 == (if k < 5 then some (.reg .X27) else some (.ptr 0 120)) &&
    S.reg .X26 == some (.load 1 24 8) && S.reg .X0 == some (.reg .X20) &&
    S.reg .X1 == some (.load 0 (24 * k) 8) && S.reg .X2 == some (.ptr 1 0)

/-- The actual subtraction in X7. The ladder ensures the count does not exceed X25. -/
def muSym : Sym := .bin .sub .W64 (.reg .X25) (.load 0 24 8)

def WOk (S : SState) : Bool :=
  S.mem.isEmpty && S.sp == .sp && keepR wS S && S.reg .X26 == some (.reg .X26) &&
    S.reg .X27 == some (.reg .X27) && S.reg .X7 == some muSym

/-- The sole write before either level call supplies its ninth argument. -/
def ArgWrite (S : SState) : Bool :=
  S.mem == [⟨0, 0, 8, .reg .X19⟩] && S.sp == .ptr 0 0 && S.reg .X29 == some (.reg .X29)

def NextOk (k n : Nat) (S : SState) : Bool :=
  ArgWrite S && keepR (argS n) S && S.reg .X26 == some (.reg .X26) &&
    S.reg .X27 == some (.reg .X27) && S.reg .X0 == some (.reg .X20) &&
    S.reg .X1 == some (.lit k) && S.reg .X2 == some (.load 1 (24 * k + 8) 8) &&
    S.reg .X3 == some (.load 1 (24 * k + 16) 8) && S.reg .X4 == some (.load 1 (24 * (k + 1)) 8) &&
    S.reg .X5 == some (.load 1 (24 * (k + 1) + 8) 8) &&
    S.reg .X6 == some (.reg .X26) && S.reg .X7 == some (.reg .X7)

def FinalOk (S : SState) : Bool :=
  ArgWrite S && S.reg .X0 == some (.reg .X20) && S.reg .X1 == some (.reg .X24) &&
    S.reg .X2 == some (.load 1 8 8) && S.reg .X3 == some (.load 1 16 8) &&
    S.reg .X4 == some (.reg .X26) && S.reg .X5 == some (.reg .X7) &&
    S.reg .X6 == some (.reg .X22) && S.reg .X7 == some (.reg .X21)

def RegsOk (S : SState) : Bool :=
  S.mem.isEmpty && S.sp == .sp && keepR regsS S && S.reg .X0 == some (.reg .X0) &&
    S.reg .X27 == some (.reg .X27)

def JumpOk (v : Sym) (S : SState) : Bool :=
  S.mem.isEmpty && S.sp == .sp && S.reg .X23 == some v &&
    [XReg.X7, .X19, .X20, .X21, .X22, .X24, .X26, .X29].all fun r ↦ S.reg r == some (.reg r)

end

public section

section
variable [Kraken.Labels] {env : Env} {S₀ S : SState} {m m' : MachineData}

theorem keepR_reg (hm₀ : Match env S₀ m) (hm : Match env S m') (h : keepR S₀ S = true)
    {r : XReg} (hr : r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X29]) :
    m'.regs.getXReg r = m.regs.getXReg r := by
  simp only [keepR, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
  obtain ⟨⟨v, hv⟩, hS⟩ := h r hr
  exact Match.reg_eq hm₀ hm hv (hS.trans hv)

omit [Kraken.Labels] in
theorem keepR_x29 (h : keepR S₀ S = true) (h0 : S₀.reg .X29 = some (.reg .X29)) :
    S.reg .X29 = some (.reg .X29) := by
  simp only [keepR, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact (h .X29 (by simp)).2.trans h0

omit [Kraken.Labels] in
theorem Regs.congr' {m0 : MachineData} {len : Nat} {st st' : MachineData} (h : Regs m0 len st)
    (he : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X29],
      st'.regs.getXReg r = st.regs.getXReg r) : Regs m0 len st' where
  x19 := (he .X19 (by simp)).trans h.x19
  x20 := (he .X20 (by simp)).trans h.x20
  x21 := (he .X21 (by simp)).trans h.x21
  x22 := (he .X22 (by simp)).trans h.x22
  x23 := (he .X23 (by simp)).trans h.x23
  x24 := by rw [he .X24 (by simp)]; exact h.x24
  x25 := (he .X25 (by simp)).trans h.x25

theorem Regs.ofKeep {m0 : MachineData} {len : Nat} (h : Regs m0 len m) (hm₀ : Match env S₀ m)
    (hm : Match env S m') (hk : keepR S₀ S = true) : Regs m0 len m' :=
  h.congr' fun _ hr ↦ keepR_reg hm₀ hm hk hr

theorem eval_cmp_eq (env : Env) (r : XReg) {c : Nat} (hc : c < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.reg r) (.lit c)).eval env = decide ((env.regs r).toNat = c) := by
  sym_simp
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

omit [Kraken.Labels] in
theorem load_nat {m : MachineData} {rs : List (BitVec 64 × Nat)} {r n o v : Nat} {p : BitVec 64}
    (hb : rs[r]? = some (p, n)) (hw : NativeRustcVm.WordAt m.dmem (off p o) v.toUInt64)
    (hv : v < 2 ^ 64) : ((Env.ofMachine m rs).load r o 8).toNat = v := by
  rw [NativeRustcVmArm.Transcript.load_ofMachine hb hw]
  change v.toUInt64.toNat = v
  exact Nat.mod_eq_of_lt hv

theorem eval_ptr {m : MachineData} {rs : List (BitVec 64 × Nat)} {r n : Nat} {p : BitVec 64}
    (hb : rs[r]? = some (p, n)) (o : Nat) :
    (Sym.ptr r (o : Int)).eval (Env.ofMachine m rs) = off p o := by
  simp only [Sym.eval, Env.base_ofMachine_eq, hb, Option.map_some, Option.getD_some,
    BitVec.ofInt_natCast, off]

end

section
variable [Kraken.Labels] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat}

theorem load_level (c : Ctx a s0 levels ba b claim m0 rate) {st : MachineData} (hf : WFr m0 st)
    {k r n : Nat} {regions : List (BitVec 64 × Nat)} (hr : regions[r]? = some (lvA m0, n))
    (hk : k < levels.length) :
    ((Env.ofMachine st regions).load r (24 * k) 8).toNat = foldAt k ∧
    ((Env.ofMachine st regions).load r (24 * k + 8) 8).toNat = rate + 3 * k ∧
    ((Env.ofMachine st regions).load r (24 * k + 16) 8).toNat = qAt (logN m0) rate k := by
  obtain ⟨h0, h1, h2, hw⟩ := c.levelAt hf hk
  have hw0 := hw.getElem (i := 0) (by simp)
  have hw1 := hw.getElem (i := 1) (by simp)
  have hw2 := hw.getElem (i := 2) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.mul_one,
    NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_zero, levelBytes] at hw0 hw1 hw2
  exact ⟨load_nat hr hw0 h0, load_nat hr hw1 h1, load_nat hr hw2 h2⟩

omit [Kraken.Labels] in
theorem load_alphas {st : MachineData} {w : WhirStateW} (hw : WhirAt st.dmem (pA m0) w)
    {r n : Nat} {regions : List (BitVec 64 × Nat)} (hr : regions[r]? = some (pA m0, n)) :
    ((Env.ofMachine st regions).load r 24 8).toNat = w.alphas.size := by
  obtain ⟨hle, hlen, -⟩ := hw.alphas
  rw [Array.length_toList] at hle hlen
  exact load_nat hr hlen (by unfold stackCap at hle; omega)

end

end

end NativeRustcVmArm.Whir.WhirLevels
