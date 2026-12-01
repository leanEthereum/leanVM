module

public import X86.Pilot.LeafBalanceL779b

/-!
# `prove_balance`: the tops in the walk's environment

Each tree's top (`topA`) inside its levels' block: mapped, apart from the frame and from the other tops (the blocks
apart in `Own`), the walk's loads of the levels' headers as the header's words.
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- A range inside another, apart from a third (the first argument). -/
theorem apart_in1 {a a' b : BitVec 64} {n n' k : Nat} (h : Apart a n b k) (h1 : a.toNat ≤ a'.toNat)
    (h2 : a'.toNat + n' ≤ a.toNat + n) : Apart a' n' b k := by
  unfold Apart at *; omega

/-- **The tops' addresses** the walk builds, both orders. -/
theorem el_eval [Labels] (E : Env) (t : Nat) {p : BitVec 64} {len : Nat}
    (hp : E.load 0 (1768 + 24 * t) 8 = p) (hl : E.load 0 (1776 + 24 * t) 8 = BitVec.ofNat 64 len) (h1 : 1 ≤ len)
    (h2 : 48 * len < 2 ^ 64) :
    (LeafBalanceLW.elA t).eval E = at' p (48 * (len - 1)) ∧
      (LeafBalanceLW.elB t).eval E = at' p (48 * (len - 1)) := by
  have ho := offS_eval E t hl h1 h2
  constructor
  · show BinOp.apply .add .W64 (E.load 0 (1768 + 24 * t) 8) ((LeafBalanceLW.offS t).eval E) = _
    rw [hp, ho]; simp only [BinOp.apply, low_W64, ext_W64]
  · show BinOp.apply .add .W64 ((LeafBalanceLW.offS t).eval E) (E.load 0 (1768 + 24 * t) 8) = _
    rw [hp, ho]; simp only [BinOp.apply, low_W64, ext_W64]; exact BitVec.add_comm _ _

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat}

omit [XHostV] in
/-- Two trees' levels' blocks are apart. -/
theorem cg_sep {m : MachineData} {d : DataMem} {c : BitVec 64} (h : Own K m d (cgBlks d m c)) {t t' : Nat}
    (htt : t < t') (ht' : t' < 3) {a b : BitVec 64 × Nat} (ha : a ∈ levBlks d (fa m (1728 + 24 * t)))
    (hb : b ∈ levBlks d (fa m (1728 + 24 * t'))) (h0 : a.2 ≠ 0) (h0' : b.2 ≠ 0) : Apart a.1 a.2 b.1 b.2 := by
  have hp := (List.pairwise_append.mp h.sep).1
  unfold cgBlks at hp
  rw [flat3] at hp
  have h1 := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).2
  have h2 := List.pairwise_append.mp h1
  have h3 := List.pairwise_append.mp h2.2.1
  rcases (by omega : (t = 0 ∧ t' = 1) ∨ (t = 0 ∧ t' = 2) ∨ (t = 1 ∧ t' = 2)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2.2.2 a ha b (List.mem_append_left _ hb) h0 h0'
  · exact h2.2.2 a ha b (List.mem_append_right _ hb) h0 h0'
  · exact h3.2.2 a ha b hb h0 h0'

/-- **A tree's top in its block.** -/
theorem topFacts {m : MachineData} {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {st : MachineState} (a : CG C I k K m al be point ls st) {t : Nat}
    (ht : t < 3) : ∃ n, (ls.getD t []).length = n + 1 ∧ lenAt st.data.dmem (fa m (1728 + 24 * t)) = n + 1 ∧
      n + 1 ≤ capAt st.data.dmem (fa m (1728 + 24 * t)) ∧
      capAt st.data.dmem (fa m (1728 + 24 * t)) * 48 < 2 ^ 63 ∧
      (topA st.data.dmem m t).toNat = (ptrAt st.data.dmem (fa m (1728 + 24 * t))).toNat + 48 * n ∧
      Mapped st.data.dmem (topA st.data.dmem m t) 48 ∧ NoWrap (topA st.data.dmem m t) 48 ∧
      Apart (topA st.data.dmem m t) 48 (Stack K m).1 (Stack K m).2 := by
  have h1 := a.eqn t ht
  have h2 : (ls.getD 0 []).length ≠ 0 := fun h0 => a.ne (List.eq_nil_of_length_eq_zero h0)
  obtain ⟨n, hn⟩ : ∃ n, (ls.getD t []).length = n + 1 := ⟨(ls.getD t []).length - 1, by omega⟩
  have hL := a.lvs t ht
  have hln : lenAt st.data.dmem (fa m (1728 + 24 * t)) = n + 1 := hL.2.1.trans hn
  have hv := hL.1
  have hcap : n + 1 ≤ capAt st.data.dmem (fa m (1728 + 24 * t)) := hln ▸ hv.le
  have hc0 : capAt st.data.dmem (fa m (1728 + 24 * t)) ≠ 0 := by omega
  obtain ⟨-, -, bM, bN, -, -⟩ := hv.own hc0
  have hown : Own K m st.data.dmem (cgBlks st.data.dmem m (reg st.data .r13)) := a.own
  have hmem :
      blkR st.data.dmem (fa m (1728 + 24 * t)) 48 ∈ cgBlks st.data.dmem m (reg st.data .r13) :=
    mem_cg_lev ht (mem_lev_blk _ _)
  have hb : blkR st.data.dmem (fa m (1728 + 24 * t)) 48 =
      (ptrAt st.data.dmem (fa m (1728 + 24 * t)), capAt st.data.dmem (fa m (1728 + 24 * t)) * 48) := by
    simp only [blkR, blkAt_eq]
  have hS := Own.apart hown hmem (by rw [hb]; simp only []; omega) (b := Stack K m) (by simp)
    (by simp only [Stack]; omega)
  rw [hb] at hS
  dsimp only at hS
  have bN' := bN
  unfold NoWrap at bN'
  have e : (topA st.data.dmem m t).toNat = (ptrAt st.data.dmem (fa m (1728 + 24 * t))).toNat + 48 * n := by
    unfold topA; rw [hln, Nat.add_sub_cancel]; exact X86.Sym.toNat_add_ofNat _ _ (by omega)
  obtain ⟨tM, tN⟩ := part_ok bM bN (Kept.refl _) (b := topA st.data.dmem m t) (n := 48) (by omega) (by omega)
  exact ⟨n, hn, hln, hcap, hv.capOk, e, tM, tN, apart_in1 hS (by omega) (by omega)⟩

/-- Two trees' tops are apart. -/
theorem tops_apart {m : MachineData} {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {st : MachineState} (a : CG C I k K m al be point ls st) {t t' : Nat}
    (htt : t < t') (ht' : t' < 3) : Apart (topA st.data.dmem m t) 48 (topA st.data.dmem m t') 48 := by
  obtain ⟨n, -, hln, hcap, -, e, -⟩ := topFacts a (t := t) (by omega)
  obtain ⟨n', -, hln', hcap', -, e', -⟩ := topFacts a (t := t') ht'
  have hown : Own K m st.data.dmem (cgBlks st.data.dmem m (reg st.data .r13)) := a.own
  have hA := cg_sep hown htt ht' (mem_lev_blk _ _) (mem_lev_blk _ _) (by simp only [blkR, blkAt_eq]; omega)
    (by simp only [blkR, blkAt_eq]; omega)
  simp only [blkR, blkAt_eq] at hA
  exact apart_in (apart_in1 hA (by omega) (by omega)) (by omega) (by omega)

end

end

end X86.Pilot.LeafBalanceLayer
