module

public import X86.Pilot.PSumStep
public meta import X86.Code.F.Sumcheck_product_sumcheck_79cce789
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# `sumcheck::product_sumcheck`: the chunks' count (32 to 62, or to 142)

`a.len / (2 width)` and `b.len / (2 width)` by two `DIV`s (`w32`, the first at 38, `w39`, the second at 42, `w43`),
their minimum `nch` to frame 96; no chunk: the sums zero, at 142; else the cursors at chunk 0, at 62. One environment
for the three walks: the stack, `a`'s header (1), `b`'s (2).
-/

namespace X86.Pilot.PSumHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumChunk X86.Pilot.PSumStep X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck_79cce789
open X86.Pilot.ADCallees (blkR)

@[expose] public section

/-- Two ranges of a separated list, the first before the second. -/
theorem sep_at {l : List (BitVec 64 × Nat)} (h : X86.Pilot.ADCallees.Sep l) {i j : Nat} (hij : i < j)
    {a b : BitVec 64 × Nat} (ha : l[i]? = some a) (hb : l[j]? = some b) :
    a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2 := by
  unfold X86.Pilot.ADCallees.Sep at h
  rw [List.pairwise_iff_getElem] at h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact h i j hi hj hij

theorem add_ev (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- `DIV` at 64 bits. -/
theorem udiv_eval (x y : BitVec 64) : BinOp.apply .udiv .W64 x y = x / y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- The smaller quotient. -/
theorem qmin {x y d : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hd : d < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 x / BitVec.ofNat 64 d) (BitVec.ofNat 64 y / BitVec.ofNat 64 d)
      then BitVec.ofNat 64 x / BitVec.ofNat 64 d else BitVec.ofNat 64 y / BitVec.ofNat 64 d) =
      BitVec.ofNat 64 (min (x / d) (y / d)) := by
  have ha : (BitVec.ofNat 64 x / BitVec.ofNat 64 d).toNat = x / d := by
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hd]
  have hb : (BitVec.ofNat 64 y / BitVec.ofNat 64 d).toNat = y / d := by
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hd]
  have hxd : x / d ≤ x := Nat.div_le_self _ _
  have hyd : y / d ≤ y := Nat.div_le_self _ _
  have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 x / BitVec.ofNat 64 d) (BitVec.ofNat 64 y / BitVec.ofNat 64 d) =
      decide (x / d < y / d) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, ha, hb]
  rw [hc]
  apply BitVec.eq_of_toNat_eq
  by_cases h : x / d < y / d
  · simp only [h, decide_true, ite_true, ha, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, hb, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

section
variable [AllocModel] [XHostV]

/-- The head's environment: the stack, `a`'s header, `b`'s. -/
abbrev EH (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(r0 m, 232), (aV m, 24), (bV m, 24)] (fun _ => 0) 0

/-- The stack, the two headers: apart. -/
theorem sep3 {m : MachineData} (hpre : Pre m) :
    Apart (Stack m).1 (Stack m).2 (aV m) 24 ∧ Apart (Stack m).1 (Stack m).2 (bV m) 24 ∧ Apart (aV m) 24 (bV m) 24 := by
  have hs := hpre.sep
  have hn : (Stack m).2 ≠ 0 := by simp [Stack]
  have h24 : (24 : Nat) ≠ 0 := by decide
  exact ⟨sep_at hs (i := 0) (j := 3) (by decide) rfl rfl hn h24, sep_at hs (i := 0) (j := 4) (by decide) rfl rfl hn h24,
    sep_at hs (i := 3) (j := 4) (by decide) rfl rfl h24 h24⟩

theorem eh_wf {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) : (EH m st).WF := by
  obtain ⟨hsp, hhi, -, hr, hs, hsz, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  obtain ⟨a1, a2, a3⟩ := sep3 hpre
  unfold Apart at a1 a2 a3
  rw [hs, hsz] at a1 a2
  have hw := hpre.wMap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
  obtain ⟨-, -, ⟨aM, aN⟩, ⟨bM, bN⟩⟩ := hw
  refine Env.wf_of ⟨r0_ok hpre bd, ⟨mapped_wr hpre bd (r := (aV m, 24)) (by simp [wrL]) aM, aN⟩,
    ⟨mapped_wr hpre bd (r := (bV m, 24)) (by simp [wrL]) bM, bN⟩, trivial⟩ ?_
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · show Apart (r0 m) 232 (aV m) 24; unfold Apart; rw [hr]; omega
    · show Apart (r0 m) 232 (bV m) 24; unfold Apart; rw [hr]; omega
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact a3
  · intro e he
    cases he

end

end

end X86.Pilot.PSumHead
