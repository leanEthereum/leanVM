module

public import X86.Spec.Kit
public import X86.Sym.LaneSimp
public import X86.Code.F.Constraints_prove
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: `chi[m] = r` and the binds' setup, cut at 638 and 642

`w634` reaches the `nA = 0` branch's two `free`s (different return addresses) and writes the frame and `chi`'s block
in one walk. With 638 (`chi[m]`'s store) and 642 (the airs' test) also cut: `w634v` stores `u` and checks `m <
chi.len` (the panic leaf), `w638` writes `chi[m]` (region 1), `w642` reaches 742 (`.L…_60`, no airs) or the binds'
head 656 with `r`'s splat at 736.
-/

namespace X86.Pilot.ConstraintsProveWalksV

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S634v : SState := (init [832] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]).withAlign 0 5
def S638 : SState := ((init [832, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias
  (.bin .add .W64 (.load 0 624 8) (.load 0 712 8)) 1 0
def S642 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w634v := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 638, 642, 656, 686, 742,
  766, 819, 834] 634 S634v
sym_walk w638 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 638, 642, 656, 686, 742,
  766, 819, 834] 638 S638
sym_walk w642 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 638, 642, 656, 686, 742,
  766, 819, 834] 642 S642

/-- `r`'s two words. -/
def pairR : VSym := .bin (.unpack 64 false) .W128 (.lanes4 (.reg .rbx) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.reg .r12) (.lit 0) (.lit 0) (.lit 0))
/-- `r`'s splat, word `j`. -/
def splR (j : Nat) : Sym := .vlane (.un .low .W256 (.bin (.insert128 1) .W256 pairR pairR)) (j % 4)

theorem w634v_ok : (keeps w634v.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15]
    && w634v.S0.reg .rsp == some (.ptr 0 32) && loadSym w634v.S0.mem 0 64 8 == .reg .rdx &&
    loadSym w634v.S0.mem 0 72 8 == .reg .rax && writesWithin w634v.S0 [(0, 64, 80)] &&
    w634v.S0.regions == [832]) = true := by
  decide +kernel

theorem w638_ok : (keeps w638.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w638.S0.reg .rsp == some (.ptr 0 32) && loadSym w638.S0.mem 1 0 8 == .reg .rbx &&
    loadSym w638.S0.mem 1 8 8 == .reg .r12 && writesWithin w638.S0 [(1, 0, 16)] &&
    w638.S0.regions == [832, 16]) = true := by
  decide +kernel

theorem w642_ok : (keeps w642.S1 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w642.S1.reg .rbx == some (.load 0 208 8) && w642.S1.reg .rcx == some (.reg .r12) &&
    w642.S1.reg .rdx == some (.reg .rbx) &&
    w642.S1.reg .r13 == some (.load 0 216 8) && w642.S1.reg .rsp == some (.ptr 0 32) &&
    loadSym w642.S1.mem 0 48 8 == .reg .rbx &&
    loadSym w642.S1.mem 0 56 8 == .bin .xor .W64 (.load 0 56 8) (.reg .r12) &&
    loadSym w642.S1.mem 0 96 8 == .bin .xor .W64 (.load 0 96 8) (.reg .rbx) &&
    loadSym w642.S1.mem 0 768 8 == splR 0 && loadSym w642.S1.mem 0 776 8 == splR 1 &&
    loadSym w642.S1.mem 0 784 8 == splR 2 && loadSym w642.S1.mem 0 792 8 == splR 3 &&
    writesWithin w642.S1 [(0, 48, 64), (0, 96, 104), (0, 768, 800)] && w642.S1.regions == [832]) = true := by
  decide +kernel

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
