module

public import X86.Spec.Kit
public import X86.Sym.LaneSimp
public import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: `chi[m] = r` and the binds' setup, cut at 638 and 642

`w634` reaches the `nA = 0` branch's two `free`s (different return addresses) and writes the frame and `chi`'s block
in one walk. With 638 (`chi[m]`'s store) and 642 (the airs' test) also cut: `w634v` stores `u` and checks `m <
chi.len` (the panic leaf), `w638` writes `chi[m]` (region 1), `w642` reaches 742 (`.L…_60`, no airs) or the binds'
head 656 with `r`'s splat at 736.
-/

namespace X86.Pilot.ConstraintsProveWalksV

open X86.Sym X86.Code.F.Constraints_prove_cc680035

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S634v : SState := (init [832] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]).withAlign 0 5
def S638 : SState := ((init [832, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias
  (.bin .add .W64 (.load 0 624 8) (.load 0 712 8)) 1 0
def S642 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

/-- `r`'s two words. -/
def pairR : VSym := .bin (.unpack 64 false) .W128 (.lanes4 (.reg .rbx) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.reg .r12) (.lit 0) (.lit 0) (.lit 0))
/-- `r`'s splat, word `j`. -/
def splR (j : Nat) : Sym := .vlane (.un .low .W256 (.bin (.insert128 1) .W256 pairR pairR)) (j % 4)

theorem ext_ext128 {n : Nat} (x : BitVec n) {s : Nat} (hs : s + 64 ≤ 128) :
    (x.extractLsb' 0 128).extractLsb' s 64 = x.extractLsb' s 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and]
  simp [show s + i < 128 by omega]

theorem splR_eval [Labels] (E : Env) (j : Nat) :
    (splR j).eval E = if j % 2 = 0 then E.regs .rbx else E.regs .r12 := by
  have h2 : j % 2 = j % 4 % 2 := (Nat.mod_mod_of_dvd j (by decide)).symm
  rw [h2]
  unfold splR
  simp only [Sym.eval]
  have hj := Nat.mod_lt j (show 0 < 4 by decide)
  generalize j % 4 = i at hj ⊢
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals simp only [pairR, VSym.eval, VBin.apply, VUn.apply]
  all_goals lane_simp
  all_goals first
    | rfl
    | (rw [ext_ext128 _ (by decide)]; lane_simp; try rfl)

theorem splR_ev [Labels] (E : Env) {j : Nat} (h : j % 2 = 0) : (splR j).eval E = E.regs .rbx := by
  rw [splR_eval]; simp [h]

theorem splR_od [Labels] (E : Env) {j : Nat} (h : j % 2 = 1) : (splR j).eval E = E.regs .r12 := by
  rw [splR_eval]; simp [h]

end

end X86.Pilot.ConstraintsProveWalksV
