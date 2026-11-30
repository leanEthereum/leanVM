module

public import X86.Pilot.LeafBalanceRedKit

/-!
# `prove_balance`: the reduce's shared facts through the partials' `free`

`Sh.keepAg`: `Sh` through writes below the frame or outside the stack, its blocks kept one by one (a `free` changes
the registry, so the blocks' live entries are given per block), the block list's tail `Z` replaced by `Z'`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE eAt)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- **The shared facts through writes below the frame or outside the stack**, each block of the new list kept. -/
theorem Sh.keepAg (hpre : Pre C I K m) {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))}
    {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {Z Z' : List (BitVec 64 × Nat)}
    {st st' : MachineState} (h : Sh C I K m al be point ls lam j r L chi Z st) (hb : Body K m st')
    (hag : ∀ x ∈ rcBlks st.data.dmem m ++ (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ Z'),
      Ag st.data.dmem st'.data.dmem x.1 x.2)
    (hlB : ∀ x ∈ rcBlks st.data.dmem m ++ (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ Z'),
      x.2 ≠ 0 → live st'.data.dmem x.1 = live st.data.dmem x.1)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → q.toNat < (B m).toNat ∨ ¬InRange (Stack K m).1 (Stack K m).2 q)
    (hps : psOf st'.data.dmem (psR m) = psOf st.data.dmem (psR m))
    (hown : Own K m st'.data.dmem (rcBlks st.data.dmem m ++
      (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ Z')))
    (hrsp : rspOf st'.data = B m) : Sh C I K m al be point ls lam j r L chi Z' st' := by
  have hno : ∀ o n, o + n ≤ 2400 → ∀ q, InRange (fa m o) n q → ¬X q := fun o n ho q hq hx => by
    rw [inF_iff hpre ho] at hq
    rcases hX q hx with h' | h'
    · omega
    · exact h' (fr_stack hpre (by omega) (by omega))
  have hAgF : ∀ o n, o + n ≤ 2400 → Ag st.data.dmem st'.data.dmem (fa m o) n :=
    fun o n ho q hq => hf q (hno o n ho q hq)
  have hF : ∀ q, X q → ¬InRange (fa m 24) 16 q ∧ ¬InRange (fa m 64) 8 q ∧ ¬InRange (fa m 80) 40 q ∧
      ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 376) 168 q ∧ ¬InRange (fa m 1728) 72 q ∧
      ¬InRange (fa m 2080) 264 q := fun q hx =>
    ⟨fun hq => hno _ _ (by decide) q hq hx, fun hq => hno _ _ (by decide) q hq hx,
      fun hq => hno _ _ (by decide) q hq hx, fun hq => hno _ _ (by decide) q hq hx,
      fun hq => hno _ _ (by decide) q hq hx, fun hq => hno _ _ (by decide) q hq hx,
      fun hq => hno _ _ (by decide) q hq hx⟩
  obtain ⟨hrn, hrcE, -⟩ := RN.keepAg (Z := spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ Z')
    h.rn hb hag hlB hf hF hps
  have hQ : QAg m st.data.dmem st'.data.dmem := ⟨hAgF _ _ (by decide), hAgF _ _ (by decide),
    hAgF _ _ (by decide), hAgF _ _ (by decide), hAgF _ _ (by decide), hAgF _ _ (by decide)⟩
  have hspZ : ∀ t < 3, blkR st.data.dmem (fa m (544 + 24 * t)) 16 ∈
      spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ Z' := fun t ht =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))
  obtain ⟨hws, heq, heqB, hsp⟩ := keepQ hQ (Z := spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ Z')
    (fun x hx => ⟨hag x (List.mem_append_right _ hx), hlB x (List.mem_append_right _ hx)⟩) h.ws h.eq
    (fun x hx => List.mem_append_left _ (List.mem_append_right _ hx)) (fun t ht => (h.sp t ht).1) hspZ
  have hspB : spBlks st'.data.dmem m = spBlks st.data.dmem m := by
    unfold spBlks
    exact List.map_congr_left fun t ht => (hsp t (List.mem_range.mp ht)).2.2
  refine ⟨hrsp, hrn, hws, (hAgF 1408 1 (by decide) _ (inF m (Nat.le_refl _) (by omega))).trans h.tag, heq,
    fun t ht => ⟨(hsp t ht).1, (hsp t ht).2.1.trans (h.sp t ht).2⟩, fun x hx t ht => ?_, ?_⟩
  · have hm := List.mem_append_right (rcBlks st.data.dmem m) (hspZ t ht)
    have hh : Ag st.data.dmem st'.data.dmem (fa m (544 + 24 * t)) 24 := hAgF _ _ (by omega)
    rw [(vec16_keep (h.sp t ht).1 hh (hag _ hm) (hlB _ hm)).2.1]
    exact h.fold x hx t ht
  · rw [hrcE, hspB, heqB]
    exact hown

end

end

end X86.Pilot.LeafBalanceRound
