module

public import X86.Auto.ADSOc447
public import X86.Auto.Leaf
public import X86.Auto.VcL
public import X86.Auto.ViewFn
public import X86.Auto.ViewLoop
public meta import X86.Auto.ADSTpl
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`: step `c447` (directives 447 to 457)

After the weights: `vars - 10` high rounds (RBP), into their loop (`c458` at round 0); the path with fewer than
eleven variables is refuted by `vars ≥ 17`. No call, no store: the memory is the source's.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Cfg X86.Auto X86.Auto.V X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

auto_walk w447 := run code jumps sk2.stops t447.i t447.toCut2.S

section
variable [XHostV] [AllocModel]

omit [AllocModel] in
/-- A ghost an edge solves, as the term `infer` gives it. -/
theorem edgeG_val {σ0 : List (Nat × Sym)} {A B : Cut2H} {S : SState} {env : Env} {j : Nat} {v : Sym}
    (h : (infer (solveσ σ0 A.toCut B.toCut S) [] A.toCut B.toCut
      (relinE (solveσ σ0 A.toCut B.toCut S) A.toCut B.toCut S)).lookup j = some v) :
    edgeG σ0 A B S env j = v.eval env :=
  At2H.g'_eq h

omit [XHostV] [AllocModel] in
/-- `v - 10` as the binary computes it. -/
theorem sub10 {v : Nat} (h : 10 ≤ v) (h' : v < 2 ^ 64) :
    18446744073709551606#64 + BitVec.ofNat 64 v = BitVec.ofNat 64 (v - 10) := by
  have key : ∀ N : Nat, v < N → ((N - 10) + v % N) % N = (v - 10) % N := by
    intro N h2
    rw [Nat.mod_eq_of_lt h2, show N - 10 + v = (v - 10) + N by omega, Nat.add_mod_right]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    (by decide : (18446744073709551606 : Nat) % 2 ^ 64 = 2 ^ 64 - 10)]
  exact key _ h'

theorem sc447 {k : Nat} (K Kc : Nat) : Sc447 k K Kc := by
  intro hp m hpre
  unfold StepOk
  intro n st h
  obtain ⟨J, hJ, g, hA⟩ := h
  obtain ⟨hvw, hrl, hhi⟩ := hA.p
  have v17 := hpre.v17
  have v40 := hpre.v40
  refine hA.walk hp w447 (by walk_ret) ?_
  auto_leaves cut (
    cut_to [t458 => (
      auto_toL hA t458 (I458 K m n 0) [I458] with (Skel.idσ [57]) pre (
        conds hc [hvw]
        have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq hA.wf (by decide +kernel))
      case inv =>
        refine ⟨?_, by omega, ?_, hd ▸ hhi⟩
        · rw [edgeG_kept (σ0 := Skel.idσ [57]) (A := t447) (B := t458) (S := w447.S1) (js := [57]) (by decide +kernel)
            (by simp), vars_envAt]
          exact hvw
        · rw [edgeG_val (v := .bin .add .W64 (.lit 18446744073709551606) (.var 57)) (by decide +kernel), ev_bin,
            ev_lit, ev_var, vars_envAt, hvw]
          exact sub10 (by omega) (by omega)
      case cont =>
        refine .inr (.inr (.inl ⟨(n, 0), ?_, J, hJ, _, hB⟩))
        show 2 * 2 ^ 40 + (X86.Pilot.ADDefs.vars m - 10 - 0) < 3 * 2 ^ 40
        omega),
      t468 => (
        auto_no [hvw])])

end

end

end X86.Auto.ADS
