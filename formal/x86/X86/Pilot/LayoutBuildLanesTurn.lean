module

public import X86.Pilot.LayoutBuildLanesWin

/-!
# `cpu::layout::build`: one output lane's window

`wL1` from `At173 i`: entry `106 + i` set to lane `i`'s run of `virt` (the column bound never reached); the next
lane, or past the last one `q_keccak`'s window cut to the committed states (the length check passes by
`Checks.k4`) and the spare runs' loop (`At200 0`) or, with none, the windows final (`AtV`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildLWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- The windows' buffer apart from `g_powers`', `q` and `virt`. -/
theorem wpGQP {D : Nat} {m : MachineData} {G Q Wp P : BitVec 64} {cap : Nat} {d : MachineData}
    (kk : MK D m G Q (bs3 m G Q Wp ++ [(P, 8 * cap)]) d) :
    (16 * ncol m ≠ 0 → 8 * gpn m ≠ 0 → Apart Wp (16 * ncol m) G (8 * gpn m)) ∧
      (16 * ncol m ≠ 0 → 8 * qn m ≠ 0 → Apart Wp (16 * ncol m) Q (8 * qn m)) ∧
      (16 * ncol m ≠ 0 → 8 * cap ≠ 0 → Apart Wp (16 * ncol m) P (8 * cap)) := by
  have dj := kk.dj
  simp only [Disj, bs3, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at dj
  exact ⟨fun a b => (dj.1.2.1 b a).symm, fun a b => (dj.2.1.1 b a).symm, fun a b => dj.2.2.1 a b⟩

omit [XHost] in
/-- A word of `virt` through writes in the windows' buffer. -/
theorem pKeep {m : MachineData} {Wp P : BitVec 64} {cap : Nat} {d d' : DataMem} (pO : Own m d P (8 * cap))
    (hA : 16 * ncol m ≠ 0 → 8 * cap ≠ 0 → Apart Wp (16 * ncol m) P (8 * cap)) (wnw : NoWrap Wp (16 * ncol m))
    (hn : 16 * ncol m ≠ 0) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ a, X a → InRange Wp (16 * ncol m) a) :
    ∀ t, 8 * t + 8 ≤ 8 * cap → word d' (P + BitVec.ofNat 64 (8 * t)) = word d (P + BitVec.ofNat 64 (8 * t)) :=
  fun t ht => hf.word fun j hj hx => by
    obtain ⟨-, -, -, pnw, -, -⟩ := pO.2 (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact not_inRange_of_apart (hA hn (by omega)).symm pnw wnw (by omega) (hX _ hx)

omit [AllocModel] [XHost] in
/-- **The windows past the last output lane**: entry 130 its lane's run, `q_keccak`'s length the committed states'. -/
theorem exitWin {m : MachineData} {Q Wp P : BitVec 64} {d d' : DataMem}
    (hw : WinsW d Wp (winV m Q P 24 false 0) (ncol m)) (nc : ncol m = 158) (wnw : NoWrap Wp (16 * ncol m))
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ a, X a → InRange (Wp + BitVec.ofNat 64 (16 * (outCol + 24))) 16 a ∨ InRange (Wp + BitVec.ofNat 64 72) 8 a)
    (w0 : word d' (Wp + BitVec.ofNat 64 (16 * (outCol + 24))) = P + BitVec.ofNat 64 (8 * (24 * steps m)))
    (w8 : word d' (Wp + BitVec.ofNat 64 (16 * (outCol + 24) + 8)) = BitVec.ofNat 64 (steps m))
    (w72 : word d' (Wp + BitVec.ofNat 64 72) = BitVec.ofNat 64 (slots * steps m))
    (h4 : word d (Wp + BitVec.ofNat 64 64) = Q + BitVec.ofNat 64 (8 * wpos0 (nv m) (ncol m) 4)) :
    WinsW d' Wp (winV m Q P lanes true 0) (ncol m) := fun c hc => by
  have wnw' := wnw
  unfold NoWrap at wnw'
  -- A byte of entry `c` other than the written ones is kept.
  have keepB : ∀ o, o < 16 → (c ≠ outCol + 24) → (c ≠ 4 ∨ o < 8) →
      ¬X (Wp + BitVec.ofNat 64 (16 * c + o)) := by
    intro o ho h1 h2 hx
    rcases hX _ hx with hx | hx
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by unfold outCol; omega)]; unfold outCol; omega),
        toNat_add_ofNat _ _ (by unfold outCol; omega), toNat_add_ofNat _ _ (by omega)] at hx
      unfold outCol at hx h1
      omega
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
  have k0 : c ≠ outCol + 24 → word d' (Wp + BitVec.ofNat 64 (16 * c)) = word d (Wp + BitVec.ofNat 64 (16 * c)) :=
    fun h1 => hf.word fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact keepB _ (by omega) h1 (.inr hj)
  by_cases h130 : c = outCol + 24
  · subst h130
    rw [winV_cut130]
    exact ⟨w0, w8⟩
  · by_cases h4' : c = 4
    · subst h4'
      rw [winV_cut4]
      exact ⟨(k0 h130).trans h4, w72⟩
    · rw [winV_cut h4' h130]
      refine ⟨(k0 h130).trans (hw c hc).1, ?_⟩
      rw [hf.word fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]; exact keepB _ (by omega) h130 (.inl h4')]
      exact (hw c hc).2

end

end

end X86.Pilot.LayoutBuild
