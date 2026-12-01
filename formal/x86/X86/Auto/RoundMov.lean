module

public import X86.Auto.RoundVec

/-!
# `Sumcheck::round`: two vectors' move (`Mov2`)
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)

@[expose] public section

section
variable [AllocModel] {d d' d'' : DataMem} {v w : BitVec 64} {F : List Rng}

/-- **The stream's move with `point`'s header untouched** is a move of the two. -/
theorem Mov2.ofStream (hm : VecMov d d' v 16 F) (hw : SameOn d d' (w, 24)) : Mov2 d d' v w F := by
  have hb : blkCells d' w 16 = blkCells d w 16 := blkCells_same hw
  refine ⟨hm.same.mono fun a h => ?_, hm.new, fun a h => ?_, fun a hv _ hs => hm.kept a hv hs,
    fun a hs hv _ => hm.live a hs hv⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  · left
    unfold InBlk at h ⊢
    rwa [hb] at h

/-- `Mov2` as the movement model's `Mov` over both blocks. -/
theorem Mov2.mov (h : Mov2 d d' v w F) :
    Mov d d' (blkCells d v 16 ++ blkCells d w 16) (blkCells d' v 16 ++ blkCells d' w 16) F := by
  refine ⟨fun a ha => h.same a fun h' => ha ?_, fun a ha => ?_,
    fun a hc hs => h.kept a (fun h' => hc (inC_append.mpr (.inl h'))) (fun h' => hc (inC_append.mpr (.inr h'))) hs,
    fun a hs hc => h.live a hs (fun h' => hc (inC_append.mpr (.inl h'))) fun h' => hc (inC_append.mpr (.inr h'))⟩
  · rcases h' with h' | h' | h' | h' | h'
    · exact .inl (inC_append.mpr (.inl h'))
    · exact .inl (inC_append.mpr (.inr h'))
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
  · rcases inC_append.mp ha with h' | h'
    · exact (h.newV a h').imp_left fun h => inC_append.mpr (.inl h)
    · exact (h.newW a h').imp_left fun h => inC_append.mpr (.inr h)

/-- **A store into `point`'s block and the `Sumcheck`** after a move: still a move of the two. -/
theorem Mov2.store (h : Mov2 d d' v w F) (hs : SameOutside d' d'' fun a => InBlk d' w 16 a ∨ ∃ c ∈ F, In c a)
    (hbv : blkCells d'' v 16 = blkCells d' v 16) (hbw : blkCells d'' w 16 = blkCells d' w 16)
    (hk : ∀ a, (d'.get? a).isSome → (d''.get? a).isSome) (hl : ∀ q, AllocModel.live d'' q = AllocModel.live d' q) :
    Mov2 d d'' v w F := by
  refine ⟨fun a ha => ?_, fun a hx => ?_, fun a hx => ?_, fun a hv hw hsome => hk a (h.kept a hv hw hsome),
    fun a hsome hv hw => (hl a).trans (h.live a hsome hv hw)⟩
  · have hn : ¬(InBlk d' w 16 a ∨ ∃ c ∈ F, In c a) := by
      rintro (hb | hF)
      · rcases h.newW a hb with hb | hb
        · exact ha (.inr (.inl hb))
        · exact ha (.inr (.inr (.inr (.inr hb))))
      · exact ha (.inr (.inr (.inl hF)))
    exact (hs a hn).trans (h.same a ha)
  · unfold InBlk at hx
    rw [hbv] at hx
    exact h.newV a hx
  · unfold InBlk at hx
    rw [hbw] at hx
    exact h.newW a hx

end

end

end X86.Auto.Rnd
