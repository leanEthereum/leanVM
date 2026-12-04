/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PInputs

  **Part I of `verify_keccak`** (labels 823 to 901), composed from its head (`PInputsHead`: the pack's `sumcheck`,
  `segments()`) and middle (`PInputsOpen`: the inputs' `open`, the row, `next_scalars(64)`, the `checked` byte), with
  `multilinear_eval(&claim.mu, &low)` from the frozen cut `C892` (892): its `Ok` to 1174 and its `Err` (to 902) ruled
  out by the layers' shape.

  ## Main results

  * `kept_of`, `mle_w`, `In.keepM`: what `multilinear_eval` keeps
  * `b892`: labels 892 to 901
  * `inputs_proof`: `InputsGoal`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PInputsOpen

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-- The registers' file after a run, read back. -/
local macro "rfs" : tactic => `(tactic| simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])

/-! ## Labels 892 to 901: `multilinear_eval(&claim.mu, &low)` -/

/-- **A `Vec<E>`'s elements, its block in use, are no step's write set**: `multilinear_eval`'s `KeptH`. -/
theorem kept_of {X : Ctx} (G : Geo X) {M : MachineState} {g : LHeap} {lv : List Hole} {cap ptr len : Word}
    {es : List E} {b : List Hole} (hat : AllocAt X.env.alloc M g lv) (h : EVecW M cap ptr len es b)
    (hb : ∀ c ∈ b, c ∈ lv) : KeptH X.env lv [] X.sp ptr (GenF.Layouts.E.byteSize * es.length) := by
  intro x h1 h2
  obtain ⟨-, hle, -, hB, -⟩ := h
  simp only [GenF.Layouts.E.byteSize] at h2
  rcases hB with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
  · omega
  have hc := hb c (List.mem_singleton_self c)
  obtain ⟨hb1, hb2, -⟩ := block_heap hat hc
  have hsz := le_alignSize (16 * cap.toNat)
  rw [← hcs] at hsz
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rintro (⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩)
  · omega
  · exact h.elim
  · omega
  · exact h5 ⟨c, hc, List.not_mem_nil, by omega, by simp only [Hole.stop]; omega⟩

/-- **`multilinear_eval`'s write set**: a step's and its result's slot `[sp + 0x5c0, sp + 0x5d8)`. -/
theorem mle_w {X : Ctx} (G : Geo X) {lv : List Hole} {regs : Reg → Word} {m : MachineState} {a : Word}
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x5c0)
    (h : HeapW X.env lv [] (SlotOut GenF.Layouts.ResultE.byteSize) regs m a) :
    StepW X.env lv X.sp a ∨ (X.sp.toNat + 0x5c0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x5d8) := by
  have t := G.at (o := 0x5c0) (by norm_num)
  rcases h with h | ⟨h1, h3⟩ | h | h
  · exact .inl (.inl (by rw [h2] at h; exact h))
  · rw [h10, t] at h1 h3
    exact .inr ⟨h1, by simp only [GenF.Layouts.ResultE.byteSize] at h3; omega⟩
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **`In` kept** by `multilinear_eval`: a step's write set and the slot, the live set as it was. -/
theorem In.keepM {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {V : Vals} {bs : List Hole} {δ : Nat}
    {t10 : Model.TState} {r r' : Reg → Word} {M M' : MachineState} {h' : LHeap} {live' : List Hole}
    (h : In X V bs δ t10 r M)
    (hk : FrameW (fun a => StepW X.env (bs ++ X.live) X.sp a ∨
      (X.sp.toNat + 0x5c0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x5d8)) M M')
    (hc : M'.code = M.code) (hA' : AllocAt X.env.alloc M' h' live')
    (hr : PostRel (bs ++ X.live) [] (X.τ + δ) 0 live') (hlv : live' = bs ++ X.live)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9)
    (e18 : r' .x18 = r .x18) (e19 : r' .x19 = r .x19) (e20 : r' .x20 = r .x20) (e21 : r' .x21 = r .x21)
    (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24) (e27 : r' .x27 = r .x27) : In X V bs δ t10 r' M' := by
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl, rfl, hH, hR, hT, hO, h40, h38, hLow, hIs, hRow, hSl, h10⟩ := h
  have hsp := G.sp
  have hlo := G.lo
  have hk' : FrameW (OW X (bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) M M' :=
    hk.mono fun a h => h.elim .inl fun h => .inr (.inl ⟨h.1, by omega⟩)
  obtain ⟨hFr', sk, nB⟩ := ow_keep G hTl.1 hH hk' hc e2
  have hTl' := hTl.keepO G hFr' (fun o _ h _ _ _ => sk o (by omega))
    (fun c hc => nB c (by
      simp only [List.mem_append] at hc ⊢
      rcases hc with ((h | h) | h) | h <;> simp only [h, true_or, or_true])) e9 e20 e23 e27
  have hl := (RunI.is_length (Ctx.depth12 hTl.1.1) hR.choose_spec.1).2
  have hRow' : ES M' (X.at_ 0x1c0) V.is.2.1 := by
    refine elist_frame hRow hk' fun w h1 h2 => ow_not G ?_ ?_
    · rw [G.at (by norm_num)] at h1; omega
    · rw [G.at (by norm_num), List.length_map, hl] at h2; omega
  have hH' := heap_open G hH hA' hr (bufs := []) (by rw [hlv]; simp) (by simp) hk'
  refine ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl', rfl, by simpa using hH', hR,
    tr_keepS G DG (fun b hb => List.mem_append_right _ hb) hT hk fun a h =>
      h.elim .inl fun h => .inr ⟨by omega, by omega⟩, ?_, (sk _ (by norm_num)).trans h40,
    (sk _ (by norm_num)).trans h38, ?_, ?_, hRow', ?_, (sk _ (by norm_num)).trans h10⟩
  · rw [sk 0x50 (by norm_num), sk 0x30 (by norm_num), sk 0x28 (by norm_num)]
    exact evecW_move hO fun c hc => nB c (by simp [hc])
  · rw [e18, e21, sk 0x80 (by norm_num)]
    exact evecW_move hLow fun c hc => nB c (by simp [hc])
  · rw [e19, e8, sk 0x88 (by norm_num)]
    exact evecW_move hIs fun c hc => nB c (by simp [hc])
  · rw [e24, sk 0x20 (by norm_num), sk 0x18 (by norm_num)]
    exact evecW_move hSl fun c hc => nB c (by simp [hc])

set_option rv_sym.heap true in
/-- **Labels 892 to 901**: `multilinear_eval(&claim.mu, &low)`, its result's test; to 1174 (its `Err`, forwarded
to 902, is ruled out by the layers' shape). -/
theorem b892 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t10 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : C892 X V t10 L.s40.hi r M) (k74 : ∀ r' M', C1174 X V t10 r' M' → AtO p i Q ret X.top rest 2348 r' M') :
    AtO p i Q ret X.top rest 1784 r M := by
  have G := Geo.of he F hE
  obtain ⟨⟨bs, hIn⟩, hck, hCF, h1, s8, h10, h11, h12, h25, h13, h14, hA1, hA2⟩ := hC
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl, hbs, hH, hRN, -, -, -, -, hLow, -⟩ := id hIn
  have DG := Drops.Geo.of he F hTl.1.1
  subst he
  obtain ⟨⟨g, hat, hhp⟩, -, -, -⟩ := id hH
  obtain ⟨-, -, -, -, -, -, -, ⟨bm, bp, bw, -, hmu, -, -, hbC⟩, hSz, -, e9, e23, -⟩ := id hTl
  have hmuW := evecW_of hmu
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.KeccakClaim.mu,
    Drops.at_add, Nat.add_zero, Nat.reduceAdd] at hmuW
  have hlw : V.low.length = 4 := by
    obtain ⟨t9, ⟨t8, hRS, -⟩, -⟩ := hRN
    exact RunS.low_length hRS
  have hmul : V.cl.mu.length = 16 := hSz.2.1
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (mle_isSome hmul hlw)
  have hbm : ∀ c ∈ bm, c ∈ bs ++ X.live := fun c hc => by subst hbs hbC; simp [hc]
  have hbl : ∀ c ∈ bLow, c ∈ bs ++ X.live := fun c hc => by subst hbs; simp [hc]
  have hp := F.hp
  have hL := F.hL
  have hMl := F.hMl
  have hFr := hTl.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.mle ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have hl := X.env.layout
  have hal := F.al
  obtain ⟨t9, ⟨t8, ⟨t7, ⟨t5, t6, hRL, -⟩, -⟩, -⟩, -⟩ := id hRN
  have hq := RunL.req G hRL
  have h11' : r .x11 = M.getMem (X.at_ 0x130) := h11.trans e9
  have h12' : r .x12 = M.getMem (X.at_ 0x138) := h12.trans h25
  have hsm := ESliceH.of_evecW (sp := X.sp) hmuW F.hae fun c hc => block_heap hat (hbm c hc)
  have hsl := ESliceH.of_evecW (sp := X.sp) hLow F.hae fun c hc => block_heap hat (hbl c hc)
  have hkm := kept_of G hat hmuW hbm
  have hkl := kept_of G hat hLow hbl
  have hA1' : Apart (X.at_ 0x5c0) GenF.Layouts.ResultE.byteSize (M.getMem (X.at_ 0x130))
      (GenF.Layouts.E.byteSize * V.cl.mu.length) := h11' ▸ hA1
  have hA2' : Apart (X.at_ 0x5c0) GenF.Layouts.ResultE.byteSize (M.getMem (X.at_ 0x80))
      (GenF.Layouts.E.byteSize * V.low.length) := h13 ▸ hA2
  have t0 := G.at (o := 0x5c0) (by norm_num)
  have hhi := G.hi
  have hR := And.intro h2 (And.intro h1 (And.intro h10 (And.intro h11' (And.intro h12' (And.intro h13 h14)))))
  replace G : True → Geo X := fun _ => G
  replace hIn : True → _ := fun _ => hIn
  replace hTl : True → _ := fun _ => hTl
  replace hH : True → _ := fun _ => hH
  replace hat : True → _ := fun _ => hat
  replace hmuW : True → _ := fun _ => hmuW
  replace hLow : True → _ := fun _ => hLow
  replace hA1 : True → _ := fun _ => hA1
  replace hA2 : True → _ := fun _ => hA2
  replace hsm : True → _ := fun _ => hsm
  replace hsl : True → _ := fun _ => hsl
  replace hkm : True → _ := fun _ => hkm
  replace hkl : True → _ := fun _ => hkl
  clear hFr
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2348, 1804] with [hL] using [hMl V.cl.mu V.low (bs ++ X.live) [] (X.τ + vkS 24 X.ls)]
  · exact (hTl trivial).1.2.2.2.2.1
  · rw [t0]; simp only [GenF.Layouts.ResultE.byteSize]; exact .inl ⟨by omega, by omega⟩
  · rfs; exact (hsm trivial).1
  · exact (hsm trivial).2.1.1
  · rfs; exact (hsm trivial).2.1.2
  · exact (hsm trivial).2.2
  · exact hkm trivial
  · rfs; exact (hsl trivial).1
  · exact (hsl trivial).2.1.1
  · rfs; exact (hsl trivial).2.1.2
  · exact (hsl trivial).2.2
  · exact hkl trivial
  · exact .inr hA1'
  · exact .inr hA2'
  · exact ⟨g, hat trivial, by simp, hhp⟩
  · intro fr st r' m' hs hacc
    rw [hmul, hlw] at hs
    exact hst fr st r' m' ⟨hs.1, .inl (noRoom_k (G trivial) hq (vkS25_eq X.ls) hs.2)⟩ hacc
  · obtain ⟨h', live', hA', hr, hlv, hres, -, -⟩ := hret1_16
    rw [ha] at hres
    have hv1 : m1.getMem (X.sp + 1480#64) = (Model.limbs a).1 := by
      rw [show X.sp + 1480#64 = X.at_ 1472 + BitVec.ofNat 64 GenF.Layouts.ResultE.Ok.f0 from
        (Drops.at_add 1472 8).symm]
      exact hres.2.1
    have hv2 : m1.getMem (X.sp + 1488#64) = (Model.limbs a).2 := by
      rw [show X.sp + 1488#64 = X.at_ 1472 + BitVec.ofNat 64 (GenF.Layouts.ResultE.Ok.f0 + 8) from
        (Drops.at_add 1472 16).symm]
      exact hres.2.2
    have hk : FrameW (fun a => StepW X.env (bs ++ X.live) X.sp a ∨
        (X.sp.toNat + 0x5c0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x5d8)) M m1 :=
      fun x hx => hret1_14 x fun hw => hx (mle_w (G trivial) (by rfs) (by rfs) hw)
    have h8 : m1.getMem (X.at_ 0x8) = M.getMem (X.at_ 0x8) :=
      hk _ fun h => ow_slot (G trivial) (lv := bs ++ X.live) (by norm_num) (.inl (by norm_num))
        (h.elim .inl fun h => .inr (.inl ⟨h.1, by omega⟩))
    refine k74 _ _ ⟨⟨bs, (In.keepM (G trivial) DG (hIn trivial) hk hret1_17 hA' hr hlv (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x27 ..)).mono (vkS892_le_1174 X.ls)⟩, hck, hCF, h8.trans s8,
      ⟨a, ha, (Tactic.rf_get_x25 ..).trans hv1, (Tactic.rf_get_x22 ..).trans hv2⟩, (Tactic.rf_get_x26 ..).trans ?_⟩
    rw [e23]; rfl
  all_goals (obtain ⟨h', live', hA', hr, hlv, hres, -, -⟩ := hret1_16
             rw [ha] at hres
             exact absurd hres.1 hc)

/-- **I**: from label 823 (the outputs done) to label 1174 (the inputs' `mle` done) or an exit. -/
theorem inputs_proof : InputsGoal env p i L n need := by
  intro X Q ret rest V t7 r M he F hE hst hC k94 k74 _k02 k34 k42 k51
  refine b823 he F hE hst hC fun r1 M1 hP => ?_
  cases hrun : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 with
  | none =>
    have G := Geo.of he F hE
    obtain ⟨_, _, _, _, _, hKa, -⟩ := id hP
    subst he
    exact b833n G (F.win.after hKa.1.1.2.2.2.2.2) hP hrun F.hp k34
  | some res =>
    obtain ⟨⟨low, v⟩, t8⟩ := res
    exact b833 he F hE hP hrun fun _ _ h2 => b845 he F hE hst h2 fun _ _ h3 => b856 he F hE h3 k42 fun _ _ h4 =>
      b866 he F hE hst h4 fun _ _ h5 => b876 he F hE h5 k94 (fun _ _ _ _ h6 => b892 he F hE hst h6 (k74 _ _)) k51

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.inputs_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.inputs_proof

end Rv64mc.ProofF.Keccak.VerifyKeccak
