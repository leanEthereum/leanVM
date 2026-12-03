/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.POutHead

  **Part H of `verify_keccak`, labels 682 to 763**: at `depth = 12` the outputs' `open(.., &first, 1, 1,
  committed)` (label 733), its niche test (to 917), and the word read by the inlined `next_scalar` (its bound test to
  925). `POut` goes on from label 764.

  `absorb`'s assertion (the panic at 1210) is unreachable: it would be `nextScalarFail` after the `open`, inside
  `vkTailFail`, and `verify_keccak` never panics at `depth = 12` (`not_vkFail`).

  ## Main definitions

  * `Ho`: what part H keeps of label 682's facts
  * `P734`, `P764`: the cuts inside part H

  ## Main results

  * `kTail_run`, `mnone_open`, `stop_open`, `mnone_word`, `mnone_out`, `out_ok`: the Model's side
  * `b682`, `b734`: labels 682 to 763, cut to cut
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.POk
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Proof.Transcript.SpongeMem

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-! ## The Model's side -/

/-- **`kTail` with two segments**: the outputs' `open`, the word, its check, then the inputs. -/
theorem kTail_run {shape : Model.KeccakShape} {inst : List E} {first claim : KeccakClaim} {c : E}
    (hs : 1 < shape.segments) :
    kTail shape inst first claim c = (Model.openRust shape first 1 (shape.segments - 1) c >>= fun r =>
      Model.TM.nextScalar >>= fun w =>
        Model.TM.whenChecked (Model.TM.require (r.2.1.getD 0 0 * w = r.2.2)) >>= fun _ =>
          kInputs shape claim (some (inst ++ r.1, w))) := by
  simp only [kTail, hs, ↓reduceIte, pure_bind]

/-- `verify_keccak` never panics at the cuts' shape. -/
theorem not_vkFail' {X : Ctx} (hd : X.regs .x13 = 12#64) : ¬ vkFail X.shape X.inst X.output X.t :=
  not_vkFail (by rw [shape_eq hd])

/-- **The outputs' `open` failed**: the whole run fails, without a panic. -/
theorem mnone_open {X : Ctx} {V : Vals} {t5 : Model.TState} (hd : X.regs .x13 = 12#64)
    (hK : Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5)
    (h : (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 = none) : MNone X :=
  ⟨hK.1.trans (by rw [kTail_run (by rw [segments_eq hd]; decide)]; exact bind_none h), not_vkFail' hd⟩

/-- **The outputs' `open` stopped**: no room at label 682's top, or its panic, inside `vkTailFail`. -/
theorem stop_open {X : Ctx} (G : Geo X) {V : Vals} {t5 : Model.TState} (hq : ReqOk X) (hd : X.regs .x13 = 12#64)
    (hK : Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5)
    (h : ¬ Room X.env.alloc (X.τ + vkSL 12 X.ls) vkOpenP ∨ vkOpenFail X.shape V.c t5) :
    ¬ Room X.env.alloc X.τ (vkPR X.regs X.m) ∨ vkFail X.shape X.inst X.output X.t := by
  rcases h with h | h
  · refine .inl fun hr => h ?_
    have e : vkS 20 X.ls = vkSL 12 X.ls + vkOpenP := by
      rw [vkS_succ]; simp [charges]
    have hl := vkS_le 20 X.ls
    unfold Room at hr ⊢
    rw [vkPR_eq G hq] at hr
    omega
  · refine .inr (hK.2.2 ?_)
    unfold vkTailFail
    simp only [show 1 < X.shape.segments by rw [segments_eq hd]; decide, ↓reduceIte]
    exact .inl h

/-- **After the outputs' `open`, no `absorb` panic** at the word's `next_scalar`. -/
theorem not_nsFail {X : Ctx} {V : Vals} {t5 t6 : Model.TState} {os : List E × List E × E}
    (hd : X.regs .x13 = 12#64)
    (hK : Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5)
    (ho : (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 = some (os, t6)) :
    ¬ nextScalarFail t6 := fun hf => by
  refine not_vkFail' hd (hK.2.2 ?_)
  unfold vkTailFail
  simp only [show 1 < X.shape.segments by rw [segments_eq hd]; decide, ↓reduceIte]
  exact .inr ⟨os, t6, ho, .inl hf⟩

/-- **The word's `next_scalar` ran out**: the whole run fails, without a panic. -/
theorem mnone_word {X : Ctx} {V : Vals} {t5 t6 : Model.TState} {os : List E × List E × E}
    (hd : X.regs .x13 = 12#64)
    (hK : Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5)
    (ho : (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 = some (os, t6))
    (h : Model.TM.nextScalar.run t6 = none) : MNone X :=
  ⟨hK.1.trans (by rw [kTail_run (by rw [segments_eq hd]; decide)]; exact bind_some ho (bind_none h)),
    not_vkFail' hd⟩

/-- **The check failed** on a checked transcript: the whole run fails, without a panic. -/
theorem mnone_out {X : Ctx} {V : Vals} {t5 t6 t7 : Model.TState} {os : List E × List E × E} {w : E}
    (hd : X.regs .x13 = 12#64)
    (hK : Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5)
    (ho : (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 = some (os, t6))
    (hw : Model.TM.nextScalar.run t6 = some (w, t7)) (hc : t7.checked) (hne : os.2.1.getD 0 0 * w ≠ os.2.2) :
    MNone X := by
  refine ⟨hK.1.trans ?_, not_vkFail' hd⟩
  rw [kTail_run (by rw [segments_eq hd]; decide)]
  refine bind_some ho (bind_some hw (bind_none ?_))
  simp only [List.getD_eq_getElem?_getD] at hne
  simp [Model.TM.whenChecked, Model.TM.checked, Model.TM.require, StateT.run, bind, StateT.bind, hc, hne]

/-- **The outputs done**: `RunO` with the slot, the row, the value and the word, and the continuation from the
inputs on. -/
theorem out_ok {X : Ctx} {V : Vals} {t5 t6 t7 : Model.TState} {os : List E × List E × E} {w : E}
    (hd : X.regs .x13 = 12#64) (hRL : RunL X V 12 t5)
    (hK : Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5)
    (ho : (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 = some (os, t6))
    (hw : Model.TM.nextScalar.run t6 = some (w, t7))
    (hc : (Model.TM.whenChecked (Model.TM.require (os.2.1.getD 0 0 * w = os.2.2))).run t7 = some ((), t7)) :
    RunO X { V with os := os, w := w } t7 ∧
      Cont X (kInputs X.shape V.cl (({ V with os := os, w := w } : Vals).outs X)) (vkInputsFail X.shape V.cl) t7 := by
  refine ⟨⟨t5, t6, hRL, ho, hw, hc⟩, hK.1.trans ?_, ⟨fun h => absurd h (not_vkFail' hd), fun h => ?_⟩⟩
  · rw [kTail_run (by rw [segments_eq hd]; decide), run_bind_eq ho, run_bind_eq hw, run_bind_eq hc]
    rfl
  · refine hK.2.2 ?_
    unfold vkTailFail
    simp only [show 1 < X.shape.segments by rw [segments_eq hd]; decide, ↓reduceIte]
    exact .inr ⟨os, t6, ho, .inr ⟨w, t7, hw, t7, hc, h⟩⟩

/-! ## The outputs' `open`'s write set: a step's, its 1,064-byte slot, the transcript -/

/-- **What the outputs' `open` entered at `sp` writes**: a step's (the blocks `lv` in use), its result's slot
`[sp + 0x5c0, sp + 0x9e8)`, the transcript. -/
def OW (X : Ctx) (lv : List Hole) (a : Word) : Prop :=
  StepW X.env lv X.sp a ∨ (X.sp.toNat + 0x5c0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x9e8) ∨ TrOut X.tr a

theorem ow_of {X : Ctx} (G : Geo X) {lv : List Hole} {regs : Reg → Word} {m : MachineState} {a : Word}
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x5c0) (h11 : regs .x11 = X.tr)
    (h : HeapW X.env lv [] Open.OpenOut regs m a) : OW X lv a := by
  have t := G.at (o := 0x5c0) (by norm_num)
  rcases h with h | (⟨h1, h3⟩ | h) | h | h
  · exact .inl (.inl (by rw [h2] at h; exact h))
  · rw [h10, t] at h1 h3; exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.ResultLayerOut.byteSize] at h3; omega⟩)
  · rw [h11] at h; exact .inr (.inr h)
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

theorem ow_fr {X : Ctx} (G : Geo X) {lv : List Hole} (hlv : ∀ b ∈ X.live, b ∈ lv) {r r' : Reg → Word}
    {M M' : MachineState} (hFr : Fr X r M) (hk : FrameW (OW X lv) M M') (hc : M'.code = M.code)
    (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have htr := tr_ge G
  refine Fr.keep_gen G hFr hk (fun a ha => ?_) hc h2
  rcases ha with h | ⟨h1, h3⟩ | ⟨h1, h3⟩
  · exact stepW_fr G (h.mono hlv (le_refl _))
  · exact ⟨.inl ⟨by omega, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
      .inr (by omega)⟩
  · simp only [GenF.Layouts.Transcript.byteSize] at h3
    exact ⟨.inr (.inl (.inr ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; exact h3⟩)), .inr (by omega),
      .inr (by omega)⟩

theorem ow_slot {X : Ctx} (G : Geo X) {lv : List Hole} {o : Nat} (ho : o < 0xa50) (h : o + 8 ≤ 0x5c0 ∨ 0x9e8 ≤ o) :
    ¬ OW X lv (X.at_ o) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  have t := G.at (o := o) ho
  rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · omega
    · exact h.elim
    · omega
    · omega
  · omega
  · simp only [GenF.Layouts.Transcript.byteSize] at h2; omega

theorem ow_blk {X : Ctx} (G : Geo X) {lv : List Hole} {c : Hole} (hc : c ∈ lv)
    (hb : X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top) (x : Word) (h1 : c.addr ≤ x.toNat)
    (h2 : x.toNat < c.addr + c.size) : ¬ OW X lv x := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  rintro (h | ⟨h3, h4⟩ | ⟨h3, h4⟩)
  · rcases h with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
    · omega
    · exact h.elim
    · omega
    · exact h5 ⟨c, hc, List.not_mem_nil, h1, by simp only [Hole.stop]; omega⟩
  · omega
  · simp only [GenF.Layouts.Transcript.byteSize] at h4; omega

/-- **The heap after the `open`**: its new blocks `bufs` first, the bound raised by its drift. -/
theorem heap_open {X : Ctx} (G : Geo X) {bs bufs : List Hole} {δ D : Nat} {M m1 : MachineState} {h' : LHeap}
    {live' : List Hole} (hH : Heap X bs δ M) (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bs ++ X.live) [] (X.τ + δ) D live') (hp : live'.Perm (bufs ++ (bs ++ X.live)))
    (hfr : ∀ b ∈ bufs, b ∉ bs ++ X.live) (hk : FrameW (OW X (bs ++ X.live)) M m1) :
    Heap X (bufs ++ bs) (δ + D) m1 := by
  obtain ⟨⟨g, hat, hhi⟩, hnd, hown, hlv⟩ := hH
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by have := X.env.alloc_ok; unfold AllocEnv.Ok at this; omega
  have hhi2 : h'.list.hi ≤ X.τ + δ + D := by
    by_cases hroom : X.τ + δ + D ≤ X.env.alloc.top
    · exact PostRel.hi_le hat.1 hhi hA'.1 hr hroom
        (le_trans (by have := GhostOk.bottom_le_hi hat.1 hbt; have := hat.1.1; omega) hhi)
    · have h1 := hA'.1.2.2.1.hi_le_top
      have h2 := hA'.1.2.1
      omega
  have hp' : live'.Perm (bufs ++ bs ++ X.live) := by simpa only [List.append_assoc] using hp
  have hnd' := hp'.nodup_iff.1 (canon_nodup hA'.1.2.2.1)
  refine ⟨⟨h', BytecodeNew.AllocAt.perm hA' hp', by omega⟩, (List.nodup_append.1 hnd').1, fun c hc => ?_,
    fun b hb a ha => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · have hc' : c ∈ live' := hp.mem_iff.2 (List.mem_append_left _ hc)
      have hnl := hfr c hc
      exact ⟨fun h => hnl (List.mem_append_right _ h), by have := hr.2 c hc' hnl; omega,
        (block_heap hA' hc').2.2⟩
    · obtain ⟨h1, h2, h3⟩ := hown c hc
      exact ⟨h1, by omega, h3⟩
  · have hbl : b ∈ bs ++ X.live := List.mem_append_right _ hb
    have hbh := block_heap hat hbl
    unfold Hole.Mem at ha
    simp only [Hole.stop] at ha
    rw [hk a (ow_blk G hbl ⟨hbh.1, hbh.2.1⟩ a ha.1 ha.2)]
    exact hlv b hb a (by unfold Hole.Mem; simp only [Hole.stop]; exact ha)

/-- `open`'s `Err` niche is `verify_keccak`'s. -/
theorem errTagO : (BitVec.ofNat 64 GenF.Layouts.ResultLayerOut.Err.tag : Word) = 18446744073709551615#64 := by
  simp only [GenF.Layouts.ResultLayerOut.Err.tag]

/-- `open`'s drift at `depth = 12` is within its charge. -/
theorem openD_le {regs : Reg → Word} {m : MachineState} (h : (Open.shapeOf regs).slotBits = 6) :
    Open.openD regs m ≤ vkOpenP := by
  simp only [Open.openD, h, vkOpenP, scD, scP, sumcheckP]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  omega

/-- The charges up to the outputs' `open`. -/
theorem vkS20_eq (ls : Nat) : vkS 20 ls = vkSL 12 ls + vkOpenP := by
  rw [vkS_succ]; simp [charges]

/-! ## Labels 682 to 733: the outputs' `open` -/

/-- **Label 734, the outputs' `open` returned**: label 682's facts but the heap and the transcript; where the Model
has a value, the slot's `Vec` at `0x5c0` (`bOs`, new), the row at `0x5d8`, the value at `0x9d8`, the transcript at
its state; where it has none, the niche at `0x5c0`. -/
def P734 (X : Ctx) (V : Vals) (t5 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC, Lp X V bS bL bF r M ∧ RunL X V 12 t5 ∧
    Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5 ∧
    KeccakClaimAtH M (X.at_ 0x128) V.cl bC ∧ r .x26 = M.getMem (X.at_ 0x128) ∧
    r .x9 = M.getMem (X.at_ 0x130) ∧ r .x25 = M.getMem (X.at_ 0x138) ∧
    match (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 with
    | some (os, t6) => ∃ bOs, Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M ∧ Tr X t6 M ∧
        M.getMem (X.at_ 0x5c0) ≠ 18446744073709551615#64 ∧ EVecAtH M (X.at_ 0x5c0) (os.1.map Model.limbs) bOs ∧
        EListAtH M (X.at_ 0x5c0 + 0x18#64) (os.2.1.map Model.limbs) ∧
        EAtH M (X.at_ 0x5c0 + 0x418#64) (Model.limbs os.2.2)
    | none => Heap X (bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧ M.getMem (X.at_ 0x5c0) = 18446744073709551615#64

/-- **Label 734 from the `open`'s return.** -/
theorem post682 {X : Ctx} (G : Geo X) {V : Vals} {t5 : Model.TState} {r r' regs : Reg → Word}
    {M m1 : MachineState} {bS bL bF bC : List Hole} {h' : LHeap} {live' : List Hole}
    (hLp : Lp X V bS bL bF r M) (hH : Heap X (bC ++ bF ++ bL ++ bS) (vkSL 12 X.ls) M) (hRL : RunL X V 12 t5)
    (hTr : Tr X t5 M)
    (hK : Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5)
    (hcC : KeccakClaimAtH M (X.at_ 0x128) V.cl bC) (h20 : r .x20 = M.getMem (X.at_ 0x128))
    (h9 : r .x9 = M.getMem (X.at_ 0x130)) (h25 : r .x25 = M.getMem (X.at_ 0x138))
    (hk : FrameW (OW X (bC ++ bF ++ bL ++ bS ++ X.live)) M m1) (hc : m1.code = M.code)
    (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bC ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkSL 12 X.ls) (Open.openD regs M) live')
    (hm : Open.OpenPost X.env t5 X.bs (V.first X) V.c (bC ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkSL 12 X.ls)
      regs M r' m1 live')
    (hx10 : regs .x10 = X.at_ 0x5c0) (hx11 : regs .x11 = X.tr) (hsh : Open.shapeOf regs = X.shape)
    (h15 : (regs .x15).toNat = 1) (h16 : (regs .x16).toNat = X.shape.segments - 1)
    (e2 : r' .x2 = X.sp) (e9 : r' .x9 = r .x9) (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23)
    (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25) (e26 : r' .x26 = r .x20) (e27 : r' .x27 = r .x27) :
    P734 X V t5 r' m1 := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hFr' : Fr X r' m1 := ow_fr G (fun b hb => List.mem_append_right _ hb) hLp.1 hk hc e2
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have hbh : ∀ c ∈ bC ++ bF ++ bL ++ bS ++ X.live,
      X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top := fun c hc =>
    ⟨(block_heap hat hc).1, (block_heap hat hc).2.1⟩
  have sk : ∀ o, o < 0xa50 → o + 8 ≤ 0x5c0 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h => hk _ (ow_slot G ho (.inl h))
  have nB : ∀ c ∈ bC ++ bF ++ bL ++ bS ++ X.live, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop →
      m1.getMem x = M.getMem x :=
    fun c hc x h1 h2 => hk x (ow_blk G hc (hbh c hc) x h1 (by simpa only [Hole.stop] using h2))
  have hLp' := Lp.keep G hLp hFr' (fun o ho => sk o (by omega) (by omega))
    (fun c hc => nB c (by simp only [List.mem_append] at hc ⊢; rcases hc with h | h <;> simp [h])) e22 e23 e24 e27
  have hcC' : KeccakClaimAtH m1 (X.at_ 0x128) V.cl bC :=
    claim_keep' G hcC (by norm_num) hk (fun j hj => ow_slot G (by omega) (by omega))
      fun c hc x h1 h2 => ow_blk G (by simp [hc]) (hbh c (by simp [hc])) x h1 (by simpa only [Hole.stop] using h2)
  refine ⟨bS, bL, bF, bC, hLp', hRL, hK, hcC', by rw [e26, h20, sk 0x128 (by norm_num) (by norm_num)],
    by rw [e9, h9, sk 0x130 (by norm_num) (by norm_num)], by rw [e25, h25, sk 0x138 (by norm_num) (by norm_num)], ?_⟩
  have hD : Open.openD regs M ≤ vkOpenP := openD_le (by rw [hsh, slotBits_eq (Ctx.depth12 hLp.1.1)])
  have f2 := vkS_le 20 X.ls
  have f1 := vkS20_eq X.ls
  unfold Open.OpenPost at hm
  rw [hx10, hx11, hsh, h15, h16, errTagO] at hm
  rcases hrun : (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 with _ | ⟨⟨os, t6⟩⟩ <;>
    rw [hrun] at hm
  · obtain ⟨h0, hp, -⟩ := hm
    have hp' : live'.Perm ([] ++ (bC ++ bF ++ bL ++ bS ++ X.live)) := by simpa using hp
    have := heap_open G hH hA' (by simpa only [List.append_assoc] using hr)
      (by simpa only [List.append_assoc] using hp') (by simp) (by simpa only [List.append_assoc] using hk)
    exact ⟨(by simpa using this.mono (by omega)), h0⟩
  · obtain ⟨h0, ⟨bufs, hp, hfr, hev⟩, hrow, hval, hT', hq'⟩ := hm
    refine ⟨bufs, ?_, ⟨hT', hq'.trans hTr.2⟩, h0, hev, hrow, hval⟩
    have := heap_open G hH hA' (by simpa only [List.append_assoc] using hr)
      (by simpa only [List.append_assoc] using hp) (by simpa only [List.append_assoc] using hfr)
      (by simpa only [List.append_assoc] using hk)
    simpa only [List.append_assoc] using this.mono (by omega)

/-- **The first claim's buffers as `open` reads them** (its header at `0xd0`): the point's and the weights'
pointers (`BufRd`), the point's length. -/
theorem first_bufs {X : Ctx} (hae : X.env.alloc = AllocEnv.image) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hat : AllocAt X.env.alloc M g lv) {c : KeccakClaim} {bs : List Hole} (hb : ∀ x ∈ bs, x ∈ lv)
    (h : KeccakClaimAtH M (X.at_ 0xd0) c bs) :
    Open.BufRd (M.getMem (X.at_ 0xf0)) c.point.length ∧ Open.BufRd (M.getMem (X.at_ 0x108)) c.weights.length ∧
      M.getMem (X.at_ 0xf8) = BitVec.ofNat 64 c.point.length := by
  obtain ⟨bm, bp, bw, -, -, hpt, hwt, rfl⟩ := h
  have hp := evecW_of hpt
  have hw := evecW_of hwt
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.KeccakClaim.point,
    GenF.Layouts.KeccakClaim.weights, Drops.at_add] at hp hw
  have br : ∀ {cap ptr len : Word} {es : List E} {b : List Hole}, EVecW M cap ptr len es b → (∀ x ∈ b, x ∈ lv) →
      Open.BufRd ptr es.length := fun he hb' => by
    have hs := ESliceH.of_evecW (sp := 0) he hae fun x hx => block_heap hat (hb' x hx)
    rcases hs.2.2 with h0 | ⟨h8, hw', -⟩
    · exact .inl (by simp [h0])
    · exact .inr ⟨h8, hw'⟩
  exact ⟨br hp fun x hx => hb x (by simp [hx]), br hw fun x hx => hb x (by simp [hx]), hp.1⟩

/-- A field of the claim at `0xd0`, as the code addresses it. -/
theorem sp208 (X : Ctx) (k : Nat) : X.sp + 208#64 + BitVec.ofNat 64 k = X.at_ (208 + k) := Drops.at_add 208 k

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

set_option maxHeartbeats 4000000 in
set_option rv_sym.heap true in
/-- **Labels 682 to 733**: the `depth` dispatch, the outputs' `open`; to its return (`P734`). -/
theorem b682 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t5 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : C682 X V t5 r M) (k : ∀ r' M', P734 X V t5 r' M' → AtO p i Q ret X.top rest 1468 r' M') :
    AtO p i Q ret X.top rest 1364 r M := by
  have G := Geo.of he F hE
  subst he
  obtain ⟨bS, bL, bF, bC, hLp, hH, hRL, hTr, hK, hcC, h20, h9, h25⟩ := hC
  obtain ⟨hFr, -, -, ⟨-, h88⟩, -, -, s80, s40, -, hcF, -, -, hSz, h22, h23, h24, h27⟩ := id hLp
  have hH0 := hH
  obtain ⟨⟨g, hat, hhi⟩, -, hown, -⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hO := F.hO
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.open ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have hl := X.env.layout
  have hal := F.al
  have hq := RunL.req G hRL
  have hlsb := ls_le G hq
  have h4 := hq.2.2
  have hd12 := Ctx.depth12 hFr.1
  have hd : X.shape = ⟨X.ls, 12⟩ := shape_eq hd12
  have hseg : X.shape.segments = 2 := segments_eq hd12
  obtain ⟨t4, hR4, -⟩ := id hRL
  have hszF : Sized X.ls (V.first X) := (Run4.facts G hR4).2
  have hsub : ∀ c ∈ bF, c ∈ bC ++ bF ++ bL ++ bS ++ X.live := fun c hc => by simp [hc]
  have hts : True → TranscSlotPre X.env (bC ++ bF ++ bL ++ bS ++ X.live) X.bs X.sp X.tr (X.sp + 1472#64) 1064
      t5 M := fun _ => tslotK G hTr
    (live := bC ++ bF ++ bL ++ bS ++ X.live) (fun b hb => List.mem_append_right _ hb) (off := 0x5c0) (n := 1064)
    (by norm_num) (by norm_num) (by norm_num)
  have hro := fun (_ : True) => readOk_frame G (o := 0xd0) (k := 88) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hwin
  have e88 : (M.getMem (X.sp + 136#64)).toNat = X.ls := by
    rw [show X.sp + 136#64 = X.at_ 0x88 from rfl, h88, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfb := fun (_ : True) => first_bufs F.hae hat hsub hcF
  have hPR : ∀ regs : Reg → Word, regs .x12 = M.getMem (X.sp + 136#64) → regs .x13 = 12#64 →
      regs .x14 = X.sp + 208#64 → Open.openP regs M = vkOpenP ∧ Open.shapeOf regs = X.shape := by
    intro regs h12 h13 h14
    have hs : Open.shapeOf regs = X.shape := by
      rw [hd]; unfold Open.shapeOf; rw [h12, h13, e88]; rfl
    refine ⟨?_, hs⟩
    unfold Open.openP Open.pointLenAt
    rw [hs, slotBits_eq hd12, h14, h12, e88, sp208]
    simp only [GenF.Layouts.KeccakClaim.point, GenF.Layouts.Vec.len, Nat.reduceAdd]
    rw [(first_bufs F.hae hat hsub hcF).2.2, BitVec.toNat_ofNat, hszF.1, Nat.mod_eq_of_lt (by omega),
      show X.ls - 3 - (X.ls - 4) = 1 by omega]
    rfl
  have hR := And.intro h2 (And.intro h20 (And.intro h22 (And.intro h24 (And.intro h9 (And.intro h23 h27)))))
  replace G : True → Geo X := fun _ => G
  replace hLp : True → Lp X V bS bL bF r M := fun _ => hLp
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X t5 M := fun _ => hTr
  replace hat : True → AllocAt X.env.alloc M g (bC ++ bF ++ bL ++ bS ++ X.live) := fun _ => hat
  replace hH0 : True → Heap X (bC ++ bF ++ bL ++ bS) (vkSL 12 X.ls) M := fun _ => hH0
  replace hcC : True → KeccakClaimAtH M (X.at_ 0x128) V.cl bC := fun _ => hcC
  replace hcF : True → KeccakClaimAtH M (X.at_ 0xd0) (V.first X) bF := fun _ => hcF
  replace hown := fun (_ : True) => hown
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1468] with [hL] using [hO t5 X.bs (V.first X) bF V.c
    (bC ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkSL 12 X.ls)]
  · exact (hFr trivial).2.2.2.2.1
  · exact (hts trivial).1
  · have h := (hts trivial).2.1.1
    with_reducible exact h
  · simpa only [ReadOk, proofAddr, GenF.Layouts.Transcript.proof] using (hts trivial).2.1.2.2.1
  · have h := (hts trivial).2.1.2.2.2
    with_reducible exact h
  · exact (hts trivial).2.2.1
  · have h := (hts trivial).2.2.2.1
    unfold proofAddr at h
    exact h
  · exact (hts trivial).2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.1
  · have h := (hts trivial).2.2.2.2.2.2.2.2.2
    with_reducible exact h
  · have h := hcF trivial
    unfold KeccakClaimAtH Ctx.at_ at h
    with_reducible exact h
  · have t : (X.sp + 208#64).toNat = X.sp.toNat + 208 := (G trivial).at (by omega)
    have := (G trivial).hi
    have := (G trivial).sp
    simp only [GenF.Layouts.KeccakClaim.byteSize]
    exact .inl ⟨by omega, by omega⟩
  · exact hro trivial
  · intro b hb
    obtain ⟨h1, h2, -⟩ := allocAt_block (hat trivial) (hsub b hb)
    have hok := X.env.alloc_ok
    unfold AllocEnv.Ok at hok
    have hst := X.env.stat_le_stack
    have := tr_ge (G trivial)
    have := (G trivial).sp
    have := (G trivial).lo
    have := (G trivial).hi
    unfold ApartB
    simp only [GenF.Layouts.Transcript.byteSize]
    right
    omega
  · simp only [Open.vecPtrAt, updReg_apply, reduceCtorEq, ite_false, Tactic.rf, sp208,
      GenF.Layouts.KeccakClaim.point, GenF.Layouts.Vec.ptr]
    exact (hfb trivial).1
  · simp only [Open.vecPtrAt, updReg_apply, reduceCtorEq, ite_false, Tactic.rf, sp208,
      GenF.Layouts.KeccakClaim.weights, GenF.Layouts.Vec.ptr]
    exact (hfb trivial).2.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact s80
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact s40
  · rw [e88]; exact hq.2.2
  · rw [e88, hszF.1]; omega
  · unfold Open.tailOf; rw [e88, hszF.1]; omega
  · unfold Open.tailOf; rw [e88, hszF.1, show X.ls - 3 - (X.ls - 4) = 1 by omega]; decide
  · rw [(hPR _ (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])).2, slotBits_eq hd12]
    decide
  · exact hszF.2.2
  · obtain ⟨⟨h, ha, hh⟩, -⟩ := hH0 trivial
    refine ⟨h, ?_, fun b hb => absurd hb List.not_mem_nil, hh⟩
    with_reducible exact ha
  · intro fr st r' m' hs hacc
    rw [(hPR _ (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])).1] at hs
    unfold Open.openFail at hs
    rw [(hPR _ (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])).2] at hs
    exact hst fr st r' m' ⟨hs.1, stop_open (G trivial) hq hd12 hK hs.2⟩ hacc
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    exact k _ _ (post682 (G trivial) (hLp trivial) (hH0 trivial) hRL (hTr trivial) hK (hcC trivial) h20 h9 h25
      (fun x hx => hret1_14 x fun hw => hx (ow_of (G trivial)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hw))
      hret1_17 hA' hr hm (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (hPR _ (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])).2
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hseg]; rfl)
      (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans h9.symm) ((Tactic.rf_get_x22 ..).trans h22.symm)
      ((Tactic.rf_get_x23 ..).trans h23.symm) ((Tactic.rf_get_x24 ..).trans h24.symm) (Tactic.rf_get_x25 ..)
      ((Tactic.rf_get_x26 ..).trans h20.symm) ((Tactic.rf_get_x27 ..).trans h27.symm))

/-! ## The inlined `next_scalar`: the Model and the transcript's words -/

/-- **The sponge `absorb` pushes onto**: permuted first where four scalars wait. -/
def nsBase (s : Model.SpongeRust) : Model.SpongeRust := if s.nPending = 4 then s.duplex else s

theorem nsBase_lt {s : Model.SpongeRust} (h : s.Inv) : (nsBase s).nPending < 4 := by
  unfold nsBase; have := h.2.2; split <;> simp_all; omega

/-- **`next_scalar` where a scalar is left and no ground challenge waits.** -/
theorem ns_run_some {t : Model.TState} {v : E} (ht : t.proof.stream[t.streamOffset]? = some v)
    (hg : t.sponge.ground = none) :
    Model.TM.nextScalar.run t =
      some (v, { t with streamOffset := t.streamOffset + 1, sponge := (nsBase t.sponge).push (v, 1#64) }) := by
  simp only [StateT.run, Model.TM.nextScalar, ht, Model.SpongeRust.observe, Model.SpongeRust.absorb, hg,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_some, nsBase, Model.dsObserveR]

/-- **`next_scalar` where the stream is exhausted.** -/
theorem ns_run_none {t : Model.TState} (ht : t.proof.stream[t.streamOffset]? = none) :
    Model.TM.nextScalar.run t = none := by
  simp only [StateT.run, Model.TM.nextScalar, ht]

/-- **The ground challenge's tag word**: zero where none waits. -/
theorem ns_ground_word {M : MachineState} {a : Word} {r : Model.SpongeRust} (h : Spec.Transcript.SpongeAt M a r)
    (hr : r.ground = none) : M.getMem a = 0#64 := by
  have hg := h.ground
  rw [hr] at hg
  simp only [Spec.Transcript.OptionEAt, Layouts.Sponge.ground, Layouts.OptionE.tagOffset,
    Layouts.OptionE.None.tag] at hg
  simpa using hg

/-- **The stream's scalar at the offset**, where the offset is below the length: its limbs at the element's
address as the code computes it. -/
theorem ns_elem {env : EnvH} {M : MachineState} {a : Word} {t : Model.TState} {bs : List Hole}
    (hT : TranscriptAtH env M a t bs)
    (hc : M.getMem (a + 336#64) < M.getMem (M.getMem (a + 328#64) + 16#64)) :
    ∃ v, t.proof.stream[t.streamOffset]? = some v ∧
      (M.getMem (M.getMem (a + 328#64) + 8#64) + M.getMem (a + 336#64) <<< 4).toNat =
        (M.getMem (M.getMem (a + 328#64) + 8#64)).toNat + 16 * t.streamOffset ∧
      (M.getMem (M.getMem (a + 328#64) + 8#64)).toNat % 8 = 0 ∧
      env.alloc.bottom ≤ (M.getMem (M.getMem (a + 328#64) + 8#64)).toNat ∧
      (M.getMem (M.getMem (a + 328#64) + 8#64)).toNat + 16 * t.proof.stream.length ≤ env.alloc.top ∧
      M.getMem (M.getMem (M.getMem (a + 328#64) + 8#64) + M.getMem (a + 336#64) <<< 4) = (Model.limbs v).1 ∧
      M.getMem (M.getMem (M.getMem (a + 328#64) + 8#64) + M.getMem (a + 336#64) <<< 4 + 8#64) =
        (Model.limbs v).2 := by
  obtain ⟨-, -, ⟨bst, bop, hs, -, hbs⟩, hh, -⟩ := hT.proof
  have hoff := hT.streamOffset
  simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.stream_offset,
    GenF.Layouts.Proof.stream] at hs hoff hh
  rw [BitVec.add_zero] at hs
  obtain ⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, rfl⟩ := hs
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.length_map] at hptr hlen hle hw he
  rw [hoff, hlen] at hc
  have hlen64 : t.proof.stream.length < 2 ^ 64 := by omega
  have hoff' : t.streamOffset < t.proof.stream.length :=
    (Proof.Transcript.ofNat_lt_iff (by have := hT.stream_le; omega) hlen64).1 hc
  refine ⟨t.proof.stream[t.streamOffset], by simp [hoff'], ?_⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbsz⟩
  · have : GenF.Layouts.E.byteSize = 16 := rfl
    rw [this] at h0; omega
  obtain ⟨hb1, hb2, hb3⟩ := hh b (by rw [hbs]; simp)
  have hsz : 16 * cap ≤ b.size := by rw [hbsz]; exact le_alignSize _
  have hw' : ptr.toNat + 16 * cap < 2 ^ 64 := hw
  have hk := (he t.streamOffset (by simpa using hoff') (by rw [hebl]; simpa using hoff')).1
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, List.getElem_map] at hk
  rw [hptr, hoff, Proof.Transcript.shl4]
  rw [BitVec.add_zero] at hk
  exact ⟨toNat_add_ofNat (by omega), by omega, by omega, by omega, hk.1, hk.2⟩

/-- **The stream exhausted**, where the offset is at least the length. -/
theorem ns_stream_none {env : EnvH} {M : MachineState} {a : Word} {t : Model.TState} {bs : List Hole}
    (hT : TranscriptAtH env M a t bs)
    (hc : M.getMem (M.getMem (a + 328#64) + 16#64) ≤ M.getMem (a + 336#64)) :
    t.proof.stream[t.streamOffset]? = none := by
  obtain ⟨-, -, ⟨bst, bop, hs, -, -⟩, -, -⟩ := hT.proof
  have hoff := hT.streamOffset
  simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.stream_offset,
    GenF.Layouts.Proof.stream] at hs hoff
  rw [BitVec.add_zero] at hs
  obtain ⟨cap, ptr, buf, ebs, -, -, hlen, hle, hlt, -⟩ := hs
  simp only [GenF.Layouts.Vec.len, List.length_map] at hlen hle
  rw [hoff, hlen, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
  have := hT.stream_le
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
  exact List.getElem?_eq_none (by omega)

/-! ## What part H keeps -/

/-- **What labels 734 to 822 keep**: `Lp` but the two slots of `committed` and `instance`'s slice, the claim at
`0x128` with its `mu` in `x26`, `x9`, and `x25`. -/
def Ho (X : Ctx) (V : Vals) (bS bL bF bC : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Sh X M ∧ Sres X M ∧ Sin X M ∧ SegB X M bS ∧ EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bL ∧
    KeccakClaimAtH M (X.at_ 0xd0) (V.first X) bF ∧ M.getMem (X.at_ 0x70) = M.getMem (X.at_ 0x108) ∧
    M.getMem (X.at_ 0x100) = 1600#64 ∧ KeccakClaimAtH M (X.at_ 0x128) V.cl bC ∧ Sized X.ls V.cl ∧
    r .x26 = M.getMem (X.at_ 0x128) ∧ r .x9 = M.getMem (X.at_ 0x130) ∧ r .x25 = M.getMem (X.at_ 0x138) ∧
    r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧ r .x27 = M.getMem (X.at_ 0xc0)

theorem ho_of {X : Ctx} {V : Vals} {bS bL bF bC : List Hole} {r : Reg → Word} {M : MachineState}
    (hLp : Lp X V bS bL bF r M) (hcC : KeccakClaimAtH M (X.at_ 0x128) V.cl bC)
    (h26 : r .x26 = M.getMem (X.at_ 0x128)) (h9 : r .x9 = M.getMem (X.at_ 0x130))
    (h25 : r .x25 = M.getMem (X.at_ 0x138)) : Ho X V bS bL bF bC r M := by
  obtain ⟨hFr, hSh, hSr, hSi, hSB, -, -, -, hEVL, hcF, s70, s100, hSz, e22, e23, e24, e27⟩ := hLp
  exact ⟨hFr, hSh, hSr, hSi, hSB, hEVL, hcF, s70, s100, hcC, hSz, h26, h9, h25, e22, e23, e24, e27⟩

theorem Ho.keep {X : Ctx} (G : Geo X) {V : Vals} {bS bL bF bC : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} (h : Ho X V bS bL bF bC r M) (hFr : Fr X r' M')
    (sk : ∀ o, 0x48 ≤ o → o + 8 ≤ 0x180 → (o + 8 ≤ 0x80 ∨ 0x88 ≤ o) → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (nB : ∀ c ∈ bC ++ bF ++ bL ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop → M'.getMem x = M.getMem x)
    (h9 : r' .x9 = r .x9) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24)
    (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26) (h27 : r' .x27 = r .x27) : Ho X V bS bL bF bC r' M' := by
  obtain ⟨-, ⟨sh0, sh1⟩, ⟨s60, s48⟩, ⟨s50, s88⟩, ⟨hBS, s58, s78⟩, hEVL, hcF, s70, s100, hcC, hSz, e26, e9, e25,
    e22, e23, e24, e27⟩ := h
  have hsp := G.sp
  have hEVL' : EVecAtH M' (X.at_ 0xb8) (V.lanes.map Model.limbs) bL := by
    refine EVecAtH.move hEVL (fun o ho => ?_) fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at ho
    rcases ho with rfl | rfl | rfl <;> rw [Drops.at_add] <;> exact sk _ (by norm_num) (by norm_num) (by norm_num)
  have hcF' := claim_move (a' := X.at_ 0xd0) hcF (by have := G.at (o := 0xd0) (by omega); have := G.hi; omega)
    (by have := G.at (o := 0xd0) (by omega); have := G.hi; omega)
    (fun j hj => by rw [Drops.at_add, sk _ (by omega) (by omega) (by omega)])
    fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
  have hcC' := claim_move (a' := X.at_ 0x128) hcC (by have := G.at (o := 0x128) (by omega); have := G.hi; omega)
    (by have := G.at (o := 0x128) (by omega); have := G.hi; omega)
    (fun j hj => by rw [Drops.at_add, sk _ (by omega) (by omega) (by omega)])
    fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
  have s : ∀ o, 0x48 ≤ o → o + 8 ≤ 0x180 → (o + 8 ≤ 0x80 ∨ 0x88 ≤ o) → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    sk
  exact ⟨hFr, ⟨(s 0x90 (by norm_num) (by norm_num) (by norm_num)).trans sh0,
      (s 0x98 (by norm_num) (by norm_num) (by norm_num)).trans sh1⟩,
    ⟨(s 0x60 (by norm_num) (by norm_num) (by norm_num)).trans s60,
      (s 0x48 (by norm_num) (by norm_num) (by norm_num)).trans s48⟩,
    ⟨(s 0x50 (by norm_num) (by norm_num) (by norm_num)).trans s50,
      (s 0x88 (by norm_num) (by norm_num) (by norm_num)).trans s88⟩,
    ⟨by rw [s 0x68 (by norm_num) (by norm_num) (by norm_num)]; exact hBS,
      (s 0x58 (by norm_num) (by norm_num) (by norm_num)).trans s58,
      (s 0x78 (by norm_num) (by norm_num) (by norm_num)).trans s78⟩, hEVL', hcF',
    by rw [s 0x70 (by norm_num) (by norm_num) (by norm_num), s 0x108 (by norm_num) (by norm_num) (by norm_num)]
       exact s70,
    (s 0x100 (by norm_num) (by norm_num) (by norm_num)).trans s100, hcC', hSz,
    by rw [h26, e26, s 0x128 (by norm_num) (by norm_num) (by norm_num)],
    by rw [h9, e9, s 0x130 (by norm_num) (by norm_num) (by norm_num)],
    by rw [h25, e25, s 0x138 (by norm_num) (by norm_num) (by norm_num)],
    h22.trans e22, h23.trans e23, h24.trans e24, by rw [h27, e27, s 0xc0 (by norm_num) (by norm_num) (by norm_num)]⟩

theorem Ho.drops {X : Ctx} {V : Vals} {bS bL bF bC : List Hole} {r : Reg → Word} {M : MachineState}
    (h : Ho X V bS bL bF bC r M) : Drops X M bC bF bL bS :=
  ⟨⟨_, h.2.2.2.2.2.2.2.2.2.1⟩, ⟨⟨_, h.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩, ⟨_, h.2.2.2.2.2.1⟩,
    h.2.2.2.2.1⟩

/-! ## The stores of labels 734 to 822: four slots and the stream's offset -/

/-- **What the word's stores write**: the slots `0x28` to `0x40` and `0x80`, the transcript's stream offset. -/
def HW (X : Ctx) (a : Word) : Prop :=
  ((X.sp.toNat + 0x28 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x48) ∨
    (X.sp.toNat + 0x80 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x88)) ∨
    (X.tr.toNat + 336 ≤ a.toNat ∧ a.toNat < X.tr.toNat + 344)

theorem hw_wr {X : Ctx} (G : Geo X) {a : Word} (h : HW X a) : X.Wr a ∧
    (a.toNat < X.sp.toNat + 0x9e8 ∨ X.top.toNat ≤ a.toNat) ∧
    (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have htr := tr_ge G
  have e : (X.regs .x11).toNat = X.tr.toNat := rfl
  rcases h with (⟨h1, h3⟩ | ⟨h1, h3⟩) | ⟨h1, h3⟩
  · exact ⟨.inl ⟨by omega, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
      .inr (by omega)⟩
  · exact ⟨.inl ⟨by omega, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
      .inr (by omega)⟩
  · exact ⟨.inr (.inl (.inr ⟨by omega, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)), .inr (by omega),
      .inr (by omega)⟩

theorem hw_slot {X : Ctx} (G : Geo X) {o : Nat} (ho : o < 0xa50) (h : o + 8 ≤ 0x28 ∨ (0x48 ≤ o ∧ o + 8 ≤ 0x80) ∨
    0x88 ≤ o) : ¬ HW X (X.at_ o) := by
  have htr := tr_ge G
  have hsp := G.sp
  have hlo := G.lo
  have t := G.at (o := o) ho
  unfold HW; omega

theorem hw_blk {X : Ctx} (G : Geo X) {x : Word} (h : x.toNat < X.env.alloc.top) : ¬ HW X x := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  unfold HW; omega

theorem heap_keep {X : Ctx} {W : Word → Prop} (hW : ∀ a, W a → X.env.stackLimit.toNat ≤ a.toNat)
    {bs : List Hole} {δ : Nat} {M M' : MachineState} (hH : Heap X bs δ M) (hk : FrameW W M M') : Heap X bs δ M' := by
  obtain ⟨⟨g, hat, hhi⟩, hnd, hown, hlv⟩ := hH
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  refine ⟨⟨g, allocAt_frame hat hk fun a ha => keepA_out hat.1 ?_, hhi⟩, hnd, hown, fun b hb a ha => ?_⟩
  · have := hW a ha; constructor <;> right <;> omega
  have hbh := block_heap hat (List.mem_append_right _ hb)
  unfold Hole.Mem at ha
  simp only [Hole.stop] at ha
  rw [hk a fun h => by have := hW a h; omega]
  exact hlv b hb a (by unfold Hole.Mem; simp only [Hole.stop]; exact ha)

theorem hw_heap {X : Ctx} (G : Geo X) {bs : List Hole} {δ : Nat} {M M' : MachineState} (hH : Heap X bs δ M)
    (hk : FrameW (HW X) M M') : Heap X bs δ M' := by
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  exact heap_keep (fun a ha => by unfold HW at ha; omega) hH hk

/-- **The transcript's words as numbers**: aligned, the proof at its reference 8-aligned, in a window, off this
frame and off the transcript. -/
theorem trq {X : Ctx} (G : Geo X) {t : Model.TState} {M : MachineState} (hT : Tr X t M) :
    X.tr.toNat % 8 = 0 ∧ (M.getMem (X.tr + 328#64)).toNat % 8 = 0 ∧
    ((0x10000000 ≤ (M.getMem (X.tr + 328#64)).toNat ∧ (M.getMem (X.tr + 328#64)).toNat + 48 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (M.getMem (X.tr + 328#64)).toNat ∧ (M.getMem (X.tr + 328#64)).toNat + 48 ≤ 0xc0000000)) ∧
    ((M.getMem (X.tr + 328#64)).toNat + 48 ≤ X.env.stackLimit.toNat ∨
      X.top.toNat ≤ (M.getMem (X.tr + 328#64)).toNat) ∧
    ((M.getMem (X.tr + 328#64)).toNat + 48 ≤ X.tr.toNat ∨ X.tr.toNat + 360 ≤ (M.getMem (X.tr + 328#64)).toNat) := by
  obtain ⟨-, -, ⟨-, ⟨-, -, hrq, -⟩, -⟩, -, -⟩ := G.pre
  rw [G.x2] at hrq
  obtain ⟨hT, hq⟩ := hT
  unfold Ctx.tr at hT hq ⊢
  have ha8 := hT.aligned
  have hq8 := hT.proof.aligned
  have hpa := hT.proof_apart
  rw [← hq] at hrq
  unfold ReadOk at hrq
  simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize] at hrq hpa
  rcases hrq with h0 | ⟨hqw, hqs⟩
  · simp at h0
  rw [inWindow_iff, BitVec.toNat_ofNat] at hqw
  unfold proofAddr at hqw hqs hq8 hpa
  simp only [GenF.Layouts.Transcript.proof] at hqw hqs hq8 hpa
  have hqw' := hqw
  rw [Nat.mod_eq_of_lt (by omega)] at hqw'
  exact ⟨ha8, hq8, by omega, by omega, hpa⟩

/-! ## Labels 734 to 763: the niche test, the word read -/

/-- **Label 764, the word read**: what part H keeps, the Model's `open` and the stream's scalar `w` with no ground
challenge, the offset past it; the slot's `Vec` in `x18`, `x21`, `x20` (`bOs`), the value's limbs at `0x80`,
`0x30`, the word's at `0x40`, `0x38` and in `x12`, `x13`, the row's first in `x16`, `x19`, the count in `x10`. -/
def P764 (X : Ctx) (V : Vals) (os : List E × List E × E) (t6 : Model.TState) (w : E) (r : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ bS bL bF bC bOs t5, Ho X V bS bL bF bC r M ∧ RunL X V 12 t5 ∧
    Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5 ∧
    (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 = some (os, t6) ∧
    t6.proof.stream[t6.streamOffset]? = some w ∧ t6.sponge.ground = none ∧
    Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M ∧
    Tr X { t6 with streamOffset := t6.streamOffset + 1 } M ∧ EVecW M (r .x18) (r .x21) (r .x20) os.1 bOs ∧
    M.getMem (X.at_ 0x80) = (Model.limbs os.2.2).1 ∧ M.getMem (X.at_ 0x30) = (Model.limbs os.2.2).2 ∧
    M.getMem (X.at_ 0x40) = (Model.limbs w).1 ∧ M.getMem (X.at_ 0x38) = (Model.limbs w).2 ∧
    r .x8 = 4#64 ∧ r .x10 = BitVec.ofNat 64 t6.sponge.nPending ∧ r .x12 = (Model.limbs w).1 ∧
    r .x13 = (Model.limbs w).2 ∧ r .x16 = (Model.limbs (os.2.1.getD 0 0)).1 ∧
    r .x19 = (Model.limbs (os.2.1.getD 0 0)).2

/-- **The transcript after a store off its sponge and proof**: the sponge `s` and the offset `o` the memory holds. -/
theorem tr_upd {X : Ctx} (G : Geo X) {t : Model.TState} {M M' : MachineState} (hT : Tr X t M)
    {W : Word → Prop} (hk : FrameW W M M') (hW : ∀ a, W a → X.env.alloc.top ≤ a.toNat ∧
      (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat ∨
        X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 360) ∧
      a ≠ X.tr + 328#64 ∧ a ≠ X.tr + 344#64 ∧ a ≠ X.tr + 352#64)
    {s : Model.SpongeRust} {o : Nat} (hs : Spec.Transcript.SpongeAt M' X.tr s) (ho : o ≤ t.proof.stream.length)
    (hso : M'.getMem (X.tr + 336#64) = BitVec.ofNat 64 o) :
    Tr X { t with sponge := s, streamOffset := o } M' := by
  obtain ⟨h8, hq8, -, hqs, hqa⟩ := trq G hT
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hpr : M'.getMem (X.tr + 328#64) = M.getMem (X.tr + 328#64) := hk _ fun h => (hW _ h).2.2.1 rfl
  obtain ⟨hT, hq⟩ := hT
  refine ⟨TranscriptAtH.update hT (by simpa only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] using hs) ho
    hso hpr (hk _ fun h => (hW _ h).2.2.2.1 rfl) (hk _ fun h => (hW _ h).2.2.2.2 rfl) (fun x h1 h3 => ?_)
    (fun b hb x h1 h3 => ?_), ?_⟩
  · refine hk x fun h => ?_
    have := hW x h
    unfold proofAddr at h1 h3
    simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Proof.byteSize] at h1 h3
    omega
  · refine hk x fun h => ?_
    have := hW x h
    have := hT.proof.heap b hb
    unfold InHeapB at this
    omega
  · unfold proofAddr at hq ⊢
    rw [← hq]
    exact hpr

/-- **Label 764 from the stores of labels 734 to 763.** -/
theorem post734 {X : Ctx} (G : Geo X) {V : Vals} {t5 t6 : Model.TState} {os : List E × List E × E} {w : E}
    {r r' : Reg → Word} {M M' : MachineState} {bS bL bF bC bOs : List Hole}
    (hHo : Ho X V bS bL bF bC r M) (hRL : RunL X V 12 t5)
    (hK : Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5)
    (hrun : (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 = some (os, t6))
    (hw : t6.proof.stream[t6.streamOffset]? = some w) (hg : t6.sponge.ground = none)
    (hH : Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M) (hTr : Tr X t6 M)
    (hEV : EVecAtH M (X.at_ 0x5c0) (os.1.map Model.limbs) bOs)
    (hrow : EListAtH M (X.at_ 0x5c0 + 0x18#64) (os.2.1.map Model.limbs))
    (hval : EAtH M (X.at_ 0x5c0 + 0x418#64) (Model.limbs os.2.2))
    (hk : FrameW (HW X) M M') (hc : M'.code = M.code)
    (h336 : M'.getMem (X.tr + 336#64) = M.getMem (X.tr + 336#64) + 1#64)
    (h80 : M'.getMem (X.at_ 0x80) = M.getMem (X.at_ 0x9d8)) (h30 : M'.getMem (X.at_ 0x30) = M.getMem (X.at_ 0x9e0))
    (h40 : M'.getMem (X.at_ 0x40) = (Model.limbs w).1) (h38 : M'.getMem (X.at_ 0x38) = (Model.limbs w).2)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = 4#64) (e9 : r' .x9 = r .x9) (e10 : r' .x10 = M.getMem (X.tr + 320#64))
    (e12 : r' .x12 = (Model.limbs w).1) (e13 : r' .x13 = (Model.limbs w).2)
    (e16 : r' .x16 = M.getMem (X.at_ 0x5d8)) (e19 : r' .x19 = M.getMem (X.at_ 0x5e0))
    (e18 : r' .x18 = M.getMem (X.at_ 0x5c0)) (e21 : r' .x21 = M.getMem (X.at_ 0x5c8))
    (e20 : r' .x20 = M.getMem (X.at_ 0x5d0)) (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23)
    (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) :
    P764 X V os t6 w r' M' := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  have hFr' : Fr X r' M' := Fr.keep_gen G hHo.1 hk (fun a ha => hw_wr G ha) hc e2
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have nB : ∀ c ∈ bOs ++ bC ++ bF ++ bL ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop →
      M'.getMem x = M.getMem x := fun c hc x h1 h2 => by
    have := block_heap hat (List.mem_append_left _ hc)
    exact hk x (hw_blk G (by simp only [Hole.stop] at h2; omega))
  have sk : ∀ o, o < 0xa50 → (o + 8 ≤ 0x28 ∨ (0x48 ≤ o ∧ o + 8 ≤ 0x80) ∨ 0x88 ≤ o) →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho h => hk _ (hw_slot G ho h)
  have hHo' := Ho.keep G hHo hFr' (fun o h1 h2 h3 => sk o (by omega) (by omega))
    (fun c hc => nB c (by
      simp only [List.mem_append] at hc ⊢; rcases hc with ((h | h) | h) | h <;> simp only [h, true_or, or_true]))
    e9 e22 e23 e24 e25 e26 e27
  have hl64 := (open_length hrun).2
  have hlt := (List.getElem?_eq_some_iff.1 hw).1
  have hs0 := hTr.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hoff := hTr.1.streamOffset
  simp only [GenF.Layouts.Transcript.stream_offset] at hoff
  have hTr' := tr_upd G hTr hk (fun a ha => by
      have := hw_wr G ha
      unfold HW at ha
      refine ⟨by omega, by omega, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;>
        rw [toNat_add_ofNat (by omega)] at ha <;> omega)
    (s := t6.sponge) (o := t6.streamOffset + 1)
    (hs0.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun b hb => by
      unfold InRange at hb
      simp only [Layouts.Sponge.byteSize] at hb
      exact hk b fun h => by unfold HW at h; omega)
    (by omega) (by rw [h336, hoff, Proof.Transcript.ofNat_succ])
  have hEV' := evecW_move (evecW_of hEV) fun c hc => nB c (by simp [hc])
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Drops.at_add, Nat.reduceAdd]
    at hEV'
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, Drops.at_add, Nat.reduceAdd] at hval
  obtain ⟨-, hr0⟩ := hrow
  have hr00 := hr0 0 (by simp [hl64])
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, Drops.at_add, Nat.reduceAdd,
    Nat.mul_zero, List.getElem_map] at hr00
  have hgd : os.2.1.getD 0 0 = os.2.1[0]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  refine ⟨bS, bL, bF, bC, bOs, t5, hHo', hRL, hK, hrun, hw, hg, hw_heap G hH hk,
    by simpa using hTr', by rw [e18, e21, e20]; exact hEV', h80.trans hval.1, h30.trans hval.2, h40, h38, e8,
    by rw [e10]; exact hs0.nPending, e12, e13, by rw [e16, hgd]; exact hr00.1, by rw [e19, hgd]; exact hr00.2⟩

set_option hygiene false in
/-- An infeasible arm: a branch hypothesis `hc*` against `h`. -/
local macro "arm_absurd " h:term : tactic => `(tactic| first
  | with_reducible exact absurd hc $h | with_reducible exact absurd hc_1 $h
  | with_reducible exact absurd hc_2 $h | with_reducible exact absurd hc_3 $h
  | with_reducible exact absurd $h hc | with_reducible exact absurd $h hc_1
  | with_reducible exact absurd $h hc_2 | with_reducible exact absurd $h hc_3)

set_option maxHeartbeats 4000000 in
set_option rv_sym.heap true in
/-- **Labels 734 to 763**: the niche test (to 917), the word's bound test (to 925), its read; to label 764. -/
theorem b734 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t5 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hP : P734 X V t5 r M)
    (k : ∀ os t6 w r' M', P764 X V os t6 w r' M' → AtO p i Q ret X.top rest 1528 r' M')
    (k917 : ∀ r' M', E917 X r' M' → AtO p i Q ret X.top rest 1834 r' M')
    (k925 : ∀ r' M', E925 X r' M' → AtO p i Q ret X.top rest 1850 r' M') :
    AtO p i Q ret X.top rest 1468 r M := by
  have G := Geo.of he F hE
  subst he
  obtain ⟨bS, bL, bF, bC, hLp, hRL, hK, hcC, h26, h9, h25, hm⟩ := hP
  have hHo := ho_of hLp hcC h26 h9 h25
  obtain ⟨hFr, -, hSr, -, -, -, -, -, -, -, -, -, -, h22, h23, h24, h27⟩ := id hLp
  have hd12 := Ctx.depth12 hFr.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.2.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hR := And.intro h2 (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h26 (And.intro h9
    (And.intro h25 h27))))))
  rcases hrun : (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 with _ | ⟨⟨os, t6⟩⟩ <;>
    rw [hrun] at hm
  · obtain ⟨hH, h0⟩ := hm
    have hc0 : M.getMem (X.sp + 1472#64) = 18446744073709551615#64 := h0
    have hMN := mnone_open hd12 hK hrun
    replace hHo : True → Ho X V bS bL bF bC r M := fun _ => hHo
    replace hH : True → Heap X (bC ++ bF ++ bL ++ bS) (vkP X.ls) M := fun _ => hH
    replace G : True → Geo X := fun _ => G
    clear hLp hcC
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1834] with [hL, hc0]
    all_goals try arm_absurd hc0
    exact k917 _ _ ⟨bS, bL, bF, bC, ⟨⟨hFr.1, Tactic.rf_get_x2 .., hFr.2.2⟩, hMN, hSr.1, Tactic.rf_get_x23 ..⟩,
      hH trivial, (hHo trivial).drops, (Tactic.rf_get_x10 ..).trans errTag_eq.symm, Tactic.rf_get_x26 ..,
      Tactic.rf_get_x9 ..⟩
  · obtain ⟨bOs, hH, hTr, h0, hEV, hrow, hval⟩ := hm
    have hnz : ¬ M.getMem (X.sp + 1472#64) = 18446744073709551615#64 := h0
    have hns := not_nsFail hd12 hK hrun
    obtain ⟨h8, hq8, hqw, hqs, hqa⟩ := trq G hTr
    by_cases hb : M.getMem (X.tr + 336#64) < M.getMem (M.getMem (X.tr + 328#64) + 16#64)
    · obtain ⟨w, hw, hE, hp8, hpb, hpt, hw0, hw1⟩ := ns_elem hTr.1 hb
      have hlt := (List.getElem?_eq_some_iff.1 hw).1
      have hE8 : (M.getMem (M.getMem (X.tr + 328#64) + 8#64) + M.getMem (X.tr + 336#64) <<< 4 + 8#64).toNat =
          (M.getMem (M.getMem (X.tr + 328#64) + 8#64)).toNat + 16 * t6.streamOffset + 8 := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), hE]
      have hnle : ¬ M.getMem (M.getMem (X.tr + 328#64) + 16#64) ≤ M.getMem (X.tr + 336#64) := by
        rw [BitVec.le_def]; rw [BitVec.lt_def] at hb; omega
      have hg : t6.sponge.ground = none := by
        by_contra hg'
        exact hns ⟨by simp [hw], Option.isSome_iff_ne_none.2 hg'⟩
      have hs0 := hTr.1.sponge
      simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
      have hgw : M.getMem X.tr = 0#64 := ns_ground_word hs0 hg
      have hne : ∀ o, o < 0xa50 → (M.getMem (M.getMem (X.tr + 328#64) + 8#64) + M.getMem (X.tr + 336#64) <<< 4) ≠
          X.sp + BitVec.ofNat 64 o := fun o ho => ne_toNat (by rw [hE, G.fr ho]; omega)
      have hne8 : ∀ o, o < 0xa50 →
          (M.getMem (M.getMem (X.tr + 328#64) + 8#64) + M.getMem (X.tr + 336#64) <<< 4 + 8#64) ≠
          X.sp + BitVec.ofNat 64 o := fun o ho => ne_toNat (by rw [hE8, G.fr ho]; omega)
      replace hHo : True → Ho X V bS bL bF bC r M := fun _ => hHo
      replace hH : True → Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M := fun _ => hH
      replace hTr : True → Tr X t6 M := fun _ => hTr
      replace hEV : True → _ := fun _ => hEV
      replace hrow : True → _ := fun _ => hrow
      replace hval : True → _ := fun _ => hval
      replace G : True → Geo X := fun _ => G
      clear hLp hcC hs0
      unfold AtO
      rv_introT hR
      rv_symTH hp stop [1528, 1834, 1850, 2420] with [hL, hnz]
      all_goals try arm_absurd hnz
      all_goals try arm_absurd hnle
      all_goals try arm_absurd hgw
      all_goals try (first
        | omega
        | (rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega)
        | (rw [inWindow_iff, hE]; omega))
      refine k _ _ _ _ _ (post734 (G trivial) (hHo trivial) hRL hK hrun hw hg (hH trivial) (hTr trivial)
        (hEV trivial) (hrow trivial) (hval trivial) ?_ (by simp only [MachineState.code_setMem]) ?_ ?_ ?_ ?_ ?_
        (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x9 ..).trans h9.symm) (Tactic.rf_get_x10 ..)
        ((Tactic.rf_get_x12 ..).trans hw0) ((Tactic.rf_get_x13 ..).trans hw1) (Tactic.rf_get_x16 ..)
        (Tactic.rf_get_x19 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x20 ..)
        ((Tactic.rf_get_x22 ..).trans h22.symm) ((Tactic.rf_get_x23 ..).trans h23.symm)
        ((Tactic.rf_get_x24 ..).trans h24.symm) ((Tactic.rf_get_x25 ..).trans h25.symm)
        ((Tactic.rf_get_x26 ..).trans h26.symm) ((Tactic.rf_get_x27 ..).trans h27.symm))
      · refine (((((FrameW.refl _ _).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_ <;> unfold HW <;>
          first
          | (rw [(G trivial).fr (by norm_num)]; omega)
          | (rw [toNat_add_ofNat (by omega)]; omega)
      all_goals (try unfold Ctx.at_); rv_mem
      · rfl
      · rfl
      · rfl
      · exact hw0
      · exact hw1
    · have hnb : M.getMem (M.getMem (X.tr + 328#64) + 16#64) ≤ M.getMem (X.tr + 336#64) := by
        rw [BitVec.le_def]; rw [BitVec.lt_def] at hb; omega
      have hMN := mnone_word hd12 hK hrun (ns_run_none (ns_stream_none hTr.1 hnb))
      replace hHo : True → Ho X V bS bL bF bC r M := fun _ => hHo
      replace hH : True → Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkS 20 X.ls) M := fun _ => hH
      replace hEV : True → _ := fun _ => hEV
      replace G : True → Geo X := fun _ => G
      clear hLp hcC hTr
      unfold AtO
      rv_introT hR
      rv_symTH hp stop [1528, 1834, 1850, 2420] with [hL, hnz]
      all_goals try arm_absurd hnz
      all_goals try arm_absurd hb
      try omega
      exact k925 _ _ ⟨bS, bL, bF, bC, bOs, ⟨⟨hFr.1, Tactic.rf_get_x2 .., hFr.2.2⟩, hMN, hSr.1, Tactic.rf_get_x23 ..⟩,
        (hH trivial).mono (vkS_le 20 X.ls), (hHo trivial).drops,
        by rw [Tactic.rf_get_x21, Tactic.rf_get_x18]; exact evec_eb (hEV trivial), Tactic.rf_get_x26 ..,
        Tactic.rf_get_x9 ..⟩

end Rv64mc.ProofF.Keccak.VerifyKeccak
