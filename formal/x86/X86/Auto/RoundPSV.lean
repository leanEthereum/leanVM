module

public import X86.Auto.PSVKit
public import X86.Auto.ViewMatch

/-!
# Prover-state views for a caller whose callee reads its own frame (generic; meant for X86/Auto)

- `PSV.sub2`: a callee's views from the caller's, where the callee's read-only cells may lie in the caller's owned
  cells (a frame array the caller wrote and the callee reads: `add_round_poly`'s coefficients), those owned cells
  among none the callee's owned cells lie in. `PSV.sub` takes read-only cells from read-only ones only.
- `PSV.congr`: the same views for a transcript alike where `TAt` looks (`TEq`) and an equal stream.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Pilot.ProverTr

@[expose] public section

section
variable [AllocModel] {d : DataMem} {own ro : List Rng} {s : BitVec 64} {t t' : T} {xs xs' : List (List (BitVec 64))}

theorem PSAt.congr (h : PSAt d s t xs) (ht : TEq t t') (hx : xs = xs') : PSAt d s t' xs' := by
  subst hx
  exact ⟨h.ground, TAt.teq h.tr ht, by rw [← ht.2]; exact h.n4, h.vec, h.it⟩

theorem PSV.congr (h : PSV d own ro s t xs) (ht : TEq t t') (hx : xs = xs') : PSV d own ro s t' xs' :=
  ⟨h.sep, h.ps.congr ht hx⟩

/-- **A callee's views from the caller's**, its read-only cells `ro1` inside owned cells `Jo` of the caller (none
among the owned cells `I` its own lie in) and `ro2` inside read-only cells `Jr`. -/
theorem PSV.sub2 (hV : PSV d own ro s t xs) {own' ro1 ro2 : List Rng} {I Jo Jr : List Nat} (hI : I.Nodup)
    (ho : All2 (WIn own) I own') (hjo : All2 (WIn own) Jo ro1) (hr : All2 (WIn ro) Jr ro2)
    (hd : ∀ j ∈ Jo, j ∉ I) : PSV d own' (ro1 ++ ro2) s t xs := by
  have hlt := All2.idx_lt ho
  have hjl := All2.idx_lt hjo
  let B := blkCells d (vS s) 16
  refine ⟨hV.sep.sub (I := I ++ (List.range B.length).map (own.length + ·))
    (J := Jo ++ Jr.map ((own ++ B).length + ·)) ?_ (All2.append (All2.wInApp ho) (all2_suffix _ _))
    ?_ ?_, hV.ps⟩
  · refine List.nodup_append.mpr ⟨hI, List.pairwise_map.mpr (List.nodup_range.imp fun h e =>
      h (Nat.add_left_cancel e)), fun a ha b hb e => ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hb
    have := hlt a ha
    omega
  · exact All2.append hjo.wInApp.wInApp (All2.shift hr)
  · intro j hj hI'
    rcases List.mem_append.mp hj with hj | hj
    · rcases List.mem_append.mp hI' with h | h
      · exact hd j hj h
      · obtain ⟨k', -, e⟩ := List.mem_map.mp h
        have := hjl j hj
        omega
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hj
      rcases List.mem_append.mp hI' with h | h
      · have := hlt _ h
        simp only [List.length_append] at this
        omega
      · obtain ⟨k', hk', e⟩ := List.mem_map.mp h
        have := List.mem_range.mp hk'
        simp only [List.length_append] at e
        omega

/-- **A byte of the state's last 232 bytes or of the block at a call is not data memory or in `J`** (`At2H.callOJ`'s
outer ranges), for cuts over the entry `m0` erased by `X` (which holds those bytes and the entry's block): the cut's
frame `R` and its outer ranges `O` lie in other cells or the registry, the leaf before the call writes other owned
cells `G`. -/
theorem PSV.inJc {m0 : MachineData} {X R : BitVec 64 → Prop} {O J : List (BitVec 64 × Nat)} {d0 : DataMem}
    {iS : Nat} {Fm G : List Rng} {c0 : Rng} (hc0 : Wi c0 (s, 256)) (hV : PSV d own ro s t xs) (hT : own[iS]? = some
        (s, 256))
    (hm : VecMov m0.dmem d (vS s) 16 Fm)
    (hX : ∀ a, In c0 a ∨ InBlk m0.dmem (vS s) 16 a → X a)
    (hf : SameOutside (eraseM m0 X).dmem d0 fun a => R a ∨ InOuter (O ++ J) a)
    (hs : SameOutside d0 d fun a => ∃ c ∈ G, In c a) {I : List Nat} (hG : All2 (WIn own) I G) (hI : iS ∉ I)
    (hRO : ∀ a, R a ∨ InOuter O a →
      (∃ c, ((∃ i, own[i]? = some c ∧ i ≠ iS) ∨ c ∈ ro) ∧ In c a) ∨ InRange base size a)
    {a : BitVec 64} (ha : InBlk d (vS s) 16 a ∨ ∃ c ∈ [c0], In c a) :
    d.get? a = none ∨ InOuter J a := by
  have cS := hV.cell (c := (s, 256)) (List.mem_append_left _ (List.mem_of_getElem? hT))
  have hs0 : NoWrap s 256 := cS.2.1
  have h24 : In c0 a → In (s, 256) a := in_wi hc0 hs0
  have hout : ∀ {c}, ((∃ i, own[i]? = some c ∧ i ≠ iS) ∨ c ∈ ro) → ¬In c a := fun hc hin => by
    have := hV.outX hT hc hin
    rcases ha with h | ⟨c', hc', h⟩
    · exact this.2 h
    · rw [List.mem_singleton.mp hc'] at h
      exact this.1 (h24 h)
  have hg : ¬InRange base size a := by
    rcases ha with ⟨b, hb, h⟩ | ⟨c', hc', h⟩
    · unfold blkCells at hb
      split at hb
      · cases hb
      · rename_i h0
        rw [List.mem_singleton.mp hb] at h
        obtain ⟨-, -, -, o4, o5, -⟩ := hV.ps.vec.own h0
        exact not_in_apart o4 base_nw o5 h
    · rw [List.mem_singleton.mp hc'] at h
      exact not_in_apart hs0 base_nw cS.2.2 (h24 h)
  have he : X a ∨ m0.dmem.get? a = none := by
    rcases ha with h | ⟨c', hc', h⟩
    · exact (hm.new a h).imp_left fun h => hX a (.inr h)
    · rw [List.mem_singleton.mp hc'] at h
      exact .inl (hX a (.inl h))
  rw [hs a fun ⟨c, hc, h⟩ => by
    obtain ⟨i, hi, ⟨Y, hY, hw⟩⟩ := forall₂_mem hG hc
    have hYn := (hV.cell (c := Y) (List.mem_append_left _ (List.mem_of_getElem? hY))).2.1
    exact hout (.inl ⟨i, hY, fun e => hI (e ▸ hi)⟩) (in_wi hw hYn h)]
  by_cases h : (d0.get? a).isSome
  · refine .inr (inJ_of_frame hf he h (fun hR => ?_) fun hO => ?_)
    all_goals
      rcases hRO a (by first | exact .inl hR | exact .inr hO) with ⟨c, hc, h'⟩ | h'
      · exact hout hc h'
      · exact hg h'
  · exact .inl (by simpa using h)

end

end

end X86.Auto.V
