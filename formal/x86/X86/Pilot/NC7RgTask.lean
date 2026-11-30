module

public import X86.Pilot.NC7RgSteps2
public import X86.Pilot.NC7RgSnapC
public import X86.Pilot.NC7Steps22

/-!
# `New_call_7`: a task with the registry's effect

The steps without an allocator call run at `RegSnap.snap` (`inputsS`, `o285S`, `roundS`, `t44S`: the registry
kept), the others are `NC7RgSteps*`'s. A task from its head with memory `d` (its entry's memory) ends with every
entry at a byte of `d` kept and every other entry its output block's (`taskRg`).
-/

namespace X86.Pilot.NC7Rg

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.RegSnap X86.Code.F.New_call_7 X86.Pilot.NC7Inv1
  X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps6 X86.Pilot.NC7Steps8
  X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps15 X86.Pilot.NC7Steps16 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps21
  X86.Pilot.NC7Steps22 X86.Pilot.NC7Round1

@[expose] public section

variable [XHost] [AllocModel] {k : Nat} {M : MachineData} {g : Nat} {sP uP oP : BitVec 64}

/-! ## The steps without an allocator call keep the registry -/

theorem inputsS (hp : Placed code k) (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post)
    (hM : PreA M) (st : MachineState) (h : A80 k M g sP uP st) :
    Eventually (stepX) (fun st' => A238 k M g sP uP st' ∧ ∀ q, live st'.data.dmem q = live st.data.dmem q) st :=
  Eventually.mono (@inputs _ (snap st.data.dmem) _ hp htr _ (preA_snap hM _) _ _ _ st (a80_snap h))
    fun _ h => have r := a238_back h; ⟨r.1, congrFun r.2.live⟩

theorem o285S (hp : Placed code k) (hM : PreA M) (st : MachineState) (h : A285 k M g sP uP oP st) :
    Eventually (stepX) (fun st' => H314 k M g sP uP oP 0 st' ∧ ∀ q, live st'.data.dmem q = live st.data.dmem q)
      st :=
  Eventually.mono (@o285 _ (snap st.data.dmem) _ hp _ (preA_snap hM _) _ _ _ _ st (a285_snap h))
    fun _ h => have r := h314_back h; ⟨r.1, congrFun r.2.live⟩

theorem t44S (hp : Placed code k) (hM : PreA M) (st : MachineState) (h : F44 k M g sP uP oP st) :
    Eventually (stepX) (fun st' => (TH k M (g + 1) st' ∨ X593 k M st') ∧
      ∀ q, live st'.data.dmem q = live st.data.dmem q) st :=
  have hlo := h.pf.lo
  have hhi := h.pf.hi
  Eventually.mono (@t44 _ (snap st.data.dmem) _ hp _ (preA_snap hM _) _ _ _ _ st (f44_snap h))
    fun _ h => h.elim (fun h => have r := th_backS h hlo; ⟨.inl r.1, congrFun r.2.live⟩)
      fun h => have r := x593_backS h (by omega); ⟨.inr r.1, congrFun r.2.live⟩

/-- One round's body at every instance. -/
def RoundAll (k : Nat) : Prop := ∀ (I : AllocModel) (m : MachineData), @PreR _ I m → @RoundOk _ I k m

theorem roundS (hR : RoundAll k) (hM : PreR M) {r : Nat} (st : MachineState) (h : H314 k M g sP uP oP r st) :
    Eventually (stepX) (fun st' => N306 k M g sP uP oP r st' ∧ ∀ q, live st'.data.dmem q = live st.data.dmem q)
      st :=
  Eventually.mono (hR (snap st.data.dmem) M (preR_snap hM _) g sP uP oP r st (h314_snap h))
    fun _ h => have r := n306_back h; ⟨r.1, congrFun r.2.live⟩

/-- **The rounds**: to 44, `sP`'s and `uP`'s entries gone, every other kept. -/
theorem roundsRg (hp : Placed code k) (hR : RoundAll k) (hM : PreR M)
    (hfr : Spec (Labels.label "free") FreePre FreePost) {r : Nat} (st : MachineState)
    (hH : H314 k M g sP uP oP r st) :
    Eventually (stepX) (fun st' => F44 k M g sP uP oP st' ∧
      (∀ q, q ≠ sP → q ≠ uP → live st'.data.dmem q = live st.data.dmem q) ∧
      live st'.data.dmem sP = none ∧ live st'.data.dmem uP = none) st :=
  Sym.loop (Q := fun st' => F44 k M g sP uP oP st' ∧
      (∀ q, q ≠ sP → q ≠ uP → live st'.data.dmem q = live st.data.dmem q) ∧
      live st'.data.dmem sP = none ∧ live st'.data.dmem uP = none)
    (fun n s => ∃ r, (H314 k M g sP uP oP r s ∧ ∀ q, live s.data.dmem q = live st.data.dmem q) ∧
      n = lastOf M + 1 - r)
    (fun _ s ⟨r, ⟨hH, hl⟩, hn⟩ => Eventually.bind (roundS hR hM s hH) fun s1 ⟨h1, l1⟩ =>
      Eventually.mono (n306Rg hp hM.toPreA s1 h1 hfr) fun _ h => h.elim
        (fun ⟨h', l'⟩ => .inr ⟨lastOf M + 1 - (r + 1), by have := h'.rl; omega, r + 1,
          ⟨h', fun q => ((l' q).trans (l1 q)).trans (hl q)⟩, rfl⟩)
        fun ⟨h', l', ns, nu⟩ => .inl ⟨h', fun q hs hu => ((l' q hs hu).trans (l1 q)).trans (hl q), ns, nu⟩)
    ⟨r, ⟨hH, fun _ => rfl⟩, rfl⟩

omit [XHost] in
/-- A block fresh at the entry is not at a byte of the entry's memory. -/
theorem blk_ne {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n) (hn : 0 < n)
    {q : BitVec 64} (hq : (m.dmem.get? q).isSome) : q ≠ p := fun e => by
  have := hb.fresh 0 hn
  rw [BitVec.add_zero, ← e] at this
  rw [this] at hq
  exact absurd hq (by decide)

/-- **A task** with the registry's effect: from its head, with the entry's memory, to the next head or the exit,
every entry at a byte of the head's memory kept, every other entry the output's block `oP`. -/
theorem taskRg (hp : Placed code k) (hR : RoundAll k) (hM : PreR M)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost))
    (hfr : Spec (Labels.label "free") FreePre FreePost)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) (st : MachineState) (hdm : M.dmem = st.data.dmem)
    (hT : TH k M g st) :
    Eventually (stepX) (fun st' => (TH k M (g + 1) st' ∨ X593 k M st') ∧
      (∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q) ∧
      ∃ oP, ∀ q n, live st'.data.dmem q = some n → live st.data.dmem q = some n ∨ q = oP) st := by
  have hlp := len_pos hM.toPre
  refine Eventually.bind (t58Rg hp hM.toPreA st hT hca) fun s1 ⟨sP, l1, h1⟩ => ?_
  refine Eventually.bind (t74Rg hp hM.toPreA s1 h1 hca) fun s2 ⟨uP, l2, h2⟩ => ?_
  refine Eventually.bind (inputsS hp htr hM.toPreA s2 h2) fun s3 ⟨h3, l3⟩ => ?_
  refine Eventually.bind (o238Rg hp hM.toPreA s3 h3 hca) fun s4 ⟨oP, l4, h4⟩ => ?_
  refine Eventually.bind (o285S hp hM.toPreA s4 h4) fun s5 ⟨h5, l5⟩ => ?_
  refine Eventually.bind (roundsRg hp hR hM hfr s5 h5) fun s6 ⟨h6, l6, ns, nu⟩ => ?_
  refine Eventually.mono (t44S hp hM.toPreA s6 h6) fun s7 ⟨h7, l7⟩ => ⟨h7, ?_, oP, ?_⟩
  · have e : ∀ q, q ≠ sP → q ≠ uP → q ≠ oP → live s7.data.dmem q = live st.data.dmem q :=
      fun q hs hu ho =>
        (l7 q).trans ((l6 q hs hu).trans ((l5 q).trans ((l4 q ho).trans ((l3 q).trans ((l2 q hu).trans (l1 q hs))))))
    intro q hq
    rw [← hdm] at hq
    exact e q (blk_ne h2.sB (by decide) hq) (blk_ne h2.uB (by decide) hq) (blk_ne h4.oB (by omega) hq)
  · intro q n hq
    by_cases ho : q = oP
    · exact .inr ho
    · have hs : q ≠ sP := fun e => by rw [e, (l7 sP).trans ns] at hq; exact absurd hq (by simp)
      have hu : q ≠ uP := fun e => by rw [e, (l7 uP).trans nu] at hq; exact absurd hq (by simp)
      left
      rw [← (l7 q).trans ((l6 q hs hu).trans ((l5 q).trans ((l4 q ho).trans ((l3 q).trans ((l2 q hu).trans
        (l1 q hs))))))]
      exact hq

end

end X86.Pilot.NC7Rg
