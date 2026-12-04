/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PFirst

  **Part E of `verify_keccak`** (labels 336 to 488): `PFirstHead`'s labels 336 to 406, then `committed` as the
  inlined `next_scalar` (`b407`, to `P422`, or to the `Err` at 637 where the stream is exhausted; `b422`, `duplex`
  where four values wait; `b429`, `absorb`'s push), the first value `committed + kernel[1] * dot` reduced and
  `mu = eq_kernel(&instance[..4])` into `0xd0` (`b444`, to `C488`), composed into `first_proof`.

  `absorb`'s assertion at 1203 is `nextScalarFail`: where a ground challenge waits, the run goes to `panic_fmt` and
  `verify_keccak`'s exact stop (`fail_ns3`); its bounds check at 1235 never fails, fewer than four values waiting
  after the `duplex`; the stop without room is `eq_kernel`'s at 487.

  ## Main definitions

  * `NW`: what labels 407 to 443 write
  * `P422`, `P429`, `P444`: the cuts

  ## Main results

  * `first_proof`: `FirstGoal`
  * `b407`, `b422`, `b429`, `b444`: labels 407 to 487, cut to cut
  * `lanes_run`, `lanes_none`, `lanes_bodyFail`, `cont488`: `kLanes` past the dot and `committed`
  * `fail_ns3`: `committed`'s `absorb` panic, `verify_keccak`'s
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PFirstHead

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)
open Rv64mc.ProofF.Shared.TranscriptStep renaming base → nsBase, base_lt' → nsBase_lt', run_some → ns_run_some,
  run_none → ns_run_none, elem → ns_elem, stream_none → ns_stream_none
open Rv64mc.ProofF.Keccak.VerifyLayer (LimbsIn)
open Rv64mc.Spec.Field (lo128 hi128)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-! ## Labels 407 to 421: `committed`'s `next_scalar`, the read -/

set_option hygiene false in
/-- An infeasible arm: a branch hypothesis `hc*` against `h`. -/
local macro "arm_absurd " h:term : tactic => `(tactic| first
  | with_reducible exact absurd hc $h | with_reducible exact absurd hc_1 $h
  | with_reducible exact absurd hc_2 $h | with_reducible exact absurd hc_3 $h
  | with_reducible exact absurd $h hc | with_reducible exact absurd $h hc_1
  | with_reducible exact absurd $h hc_2 | with_reducible exact absurd $h hc_3)

theorem lanes_if {X : Ctx} (hd : X.regs .x13 = 12#64) {α : Sort _} (a b : α) :
    (if 1 < X.shape.segments then a else b) = a := by simp [segments_eq hd]

/-- **`kLanes` past the dot and `committed`**: the body from the first claim. -/
theorem lanes_run {X : Ctx} (hd : X.regs .x13 = 12#64) {seg lp : List E} {d c : E} {t3 t4 : Model.TState}
    (hdot : Model.dotRust ((Model.eqKernelRust lp).take 25) X.output = some d)
    (hns : Model.TM.nextScalar.run t3 = some (c, t4)) :
    (kLanes X.shape X.inst X.output seg lp).run t3 =
      (kBody X.shape X.inst (vkFirst X.shape X.inst seg lp c d) c).run t4 := by
  unfold kLanes
  rw [hdot, run_bind_eq (x := Model.TM.ofOption (some d)) rfl, lanes_if hd, run_bind_eq hns]

/-- **`committed`'s `next_scalar` ran out**: `kLanes` fails. -/
theorem lanes_none {X : Ctx} (hd : X.regs .x13 = 12#64) {seg lp : List E} {d : E} {t3 : Model.TState}
    (hdot : Model.dotRust ((Model.eqKernelRust lp).take 25) X.output = some d)
    (hns : Model.TM.nextScalar.run t3 = none) : (kLanes X.shape X.inst X.output seg lp).run t3 = none := by
  unfold kLanes
  rw [hdot]
  refine bind_some (x := Model.TM.ofOption (some d)) rfl ?_
  rw [lanes_if hd]
  exact bind_none hns

/-- **`committed`'s `absorb` panic** is `verify_keccak`'s. -/
theorem fail_ns3 {X : Ctx} {V : Vals} {t3 : Model.TState} {d : E} (hd : X.regs .x13 = 12#64)
    (hK : Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3)
    (hdot : Model.dotRust (V.lanes.take 25) X.output = some d) (hf : nextScalarFail t3) :
    vkFail X.shape X.inst X.output X.t :=
  hK.2.2 ⟨d, hdot, by rw [lanes_if hd]; exact .inl hf⟩

/-- **`kLanes`' panic past the dot and `committed`** is the body's. -/
theorem lanes_bodyFail {X : Ctx} {V : Vals} {t3 t4 : Model.TState} {d c : E} (hd : X.regs .x13 = 12#64)
    (hdot : Model.dotRust (V.lanes.take 25) X.output = some d) (hns : Model.TM.nextScalar.run t3 = some (c, t4))
    (h : kLanesFail X.shape X.inst X.output V.seg V.lp t3) :
    vkBodyFail X.shape (vkFirst X.shape X.inst V.seg V.lp c d) c t4 := by
  obtain ⟨d', hd', h⟩ := h
  have e : some d = some d' := hdot.symm.trans hd'
  cases e
  rw [lanes_if hd] at h
  rcases h with h | ⟨c', t', h1, h⟩
  · rw [nextScalarFail_none h] at hns; cases hns
  · rw [hns] at h1; cases h1
    exact h

/-- **The continuation from the first claim on.** -/
theorem cont488 {X : Ctx} {V : Vals} {t3 t4 : Model.TState} {d c : E} (hd : X.regs .x13 = 12#64)
    (hK : Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3)
    (hdot : Model.dotRust (V.lanes.take 25) X.output = some d) (hns : Model.TM.nextScalar.run t3 = some (c, t4)) :
    Cont X (kBody X.shape X.inst (vkFirst X.shape X.inst V.seg V.lp c d) c)
      (vkBodyFail X.shape (vkFirst X.shape X.inst V.seg V.lp c d) c) t4 :=
  ⟨hK.1.trans (lanes_run hd hdot hns), fun h => lanes_bodyFail hd hdot hns (hK.2.1 h),
    fun h => hK.2.2 ⟨d, hdot, by rw [lanes_if hd]; exact .inr ⟨c, t4, hns, h⟩⟩⟩

/-- **What labels 407 to 443 write**: the stack below `sp` (`duplex`'s), the sponge, the stream's offset. -/
def NW (X : Ctx) (a : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
    (X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 328) ∨ (X.tr.toNat + 336 ≤ a.toNat ∧ a.toNat < X.tr.toNat + 344)

theorem nw_of {X : Ctx} (G : Geo X) {a : Word} (h : NW X a) :
    X.env.stackLimit.toNat ≤ a.toNat ∧ (a.toNat < X.sp.toNat ∨ X.top.toNat ≤ a.toNat) := by
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hl := X.env.layout
  unfold NW at h
  omega

theorem nw_tr {X : Ctx} (G : Geo X) {a : Word} (h : NW X a) : X.env.alloc.top ≤ a.toNat ∧
    (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat ∨
      X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 360) ∧
    a ≠ X.tr + 328#64 ∧ a ≠ X.tr + 344#64 ∧ a ≠ X.tr + 352#64 := by
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  unfold NW at h
  refine ⟨by omega, by omega, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;>
    rw [toNat_add_ofNat (by omega)] at h <;> omega

/-- **`KE` kept** by a write of `NW`. -/
theorem KE.keep {X : Ctx} (G : Geo X) {V : Vals} {d : E} {bS bP bL bW : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} (h : KE X V d bS bP bL bW r M) (hseg : V.seg.length = 1) (hk : FrameW (NW X) M M')
    (hc : M'.code = M.code) (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e18 : r' .x18 = r .x18)
    (e19 : r' .x19 = r .x19) (e21 : r' .x21 = r .x21) (e25 : r' .x25 = r .x25) (e22 : r' .x22 = r .x22)
    (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24) (e27 : r' .x27 = r .x27) : KE X V d bS bP bL bW r' M' := by
  obtain ⟨hFr, hH, hEK, ⟨p80, p25, p18, p19, p21⟩, h8, h22, h23, h24, h27⟩ := h
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  have hFr' : Fr X r' M' := Fr.keep_gen G hFr hk (fun a ha => by
      have e : (X.regs .x11).toNat = X.tr.toNat := rfl
      unfold NW at ha
      rcases ha with h | h | h
      · exact ⟨.inl ⟨h.1, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
          .inr (by omega)⟩
      · exact ⟨.inr (.inl (.inr ⟨by omega, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)),
          .inr (by omega), .inr (by omega)⟩
      · exact ⟨.inr (.inl (.inr ⟨by omega, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)),
          .inr (by omega), .inr (by omega)⟩) hc e2
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have sk : ∀ o, o < 0xa50 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hk _ fun h' => by have := nw_of G h'; have := G.at (o := o) ho; omega
  refine ⟨hFr', heap_keep (fun a ha => (nw_of G ha).1) hH hk,
    EK.keep hEK hseg (fun o h1 h2 h3 => sk o (by omega)) fun c hc x h1 h2 => ?_,
    ⟨(sk 0x80 (by norm_num)).trans p80, e25.trans p25, e18.trans p18, e19.trans p19, e21.trans p21⟩,
    e8.trans h8, e22.trans h22, e23.trans h23, e24.trans h24, by rw [e27, h27, sk 0xc0 (by norm_num)]⟩
  have := block_heap hat (List.mem_append_left _ hc)
  exact hk x fun h => by have := nw_of G h; simp only [Hole.stop] at h2; omega

/-- **Label 422, `committed` read**: `KE`, the stream's scalar `c` with no ground challenge, the offset past it,
`c`'s limbs in `x26`, `x20`. -/
def P422 (X : Ctx) (V : Vals) (t3 : Model.TState) (d c : E) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bP bL bW, KE X V d bS bP bL bW r M ∧ Run3 X V t3 ∧
    Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3 ∧
    Model.dotRust (V.lanes.take 25) X.output = some d ∧ t3.proof.stream[t3.streamOffset]? = some c ∧
    t3.sponge.ground = none ∧ Tr X { t3 with streamOffset := t3.streamOffset + 1 } M ∧
    r .x26 = (Model.limbs c).1 ∧ r .x20 = (Model.limbs c).2

/-- **Label 422 from label 407** by the offset's store. -/
theorem post407 {X : Ctx} (G : Geo X) {V : Vals} {t3 : Model.TState} {d c : E} {bS bP bL bW : List Hole}
    {r r' : Reg → Word} {M M' : MachineState} (hKE : KE X V d bS bP bL bW r M) (hR3 : Run3 X V t3) (hTr : Tr X t3 M)
    (hK : Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3)
    (hdot : Model.dotRust (V.lanes.take 25) X.output = some d) (hw : t3.proof.stream[t3.streamOffset]? = some c)
    (hg : t3.sponge.ground = none) (hk : FrameW (fun a => a = X.tr + 336#64) M M') (hc : M'.code = M.code)
    (h336 : M'.getMem (X.tr + 336#64) = M.getMem (X.tr + 336#64) + 1#64)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e18 : r' .x18 = r .x18) (e19 : r' .x19 = r .x19)
    (e21 : r' .x21 = r .x21) (e25 : r' .x25 = r .x25) (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23)
    (e24 : r' .x24 = r .x24) (e27 : r' .x27 = r .x27) (e26 : r' .x26 = (Model.limbs c).1)
    (e20 : r' .x20 = (Model.limbs c).2) : P422 X V t3 d c r' M' := by
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 ⟨G.x2, G.pre⟩) hR3.choose_spec.1
  have hW : ∀ a, a = X.tr + 336#64 → NW X a := fun a e => by
    subst e; unfold NW; rw [toNat_add_ofNat (by omega)]; omega
  have hlt := (List.getElem?_eq_some_iff.1 hw).1
  have hs0 := hTr.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hoff := hTr.1.streamOffset
  simp only [GenF.Layouts.Transcript.stream_offset] at hoff
  have hTr' := tr_upd G hTr hk (fun a ha => nw_tr G (hW a ha)) (s := t3.sponge) (o := t3.streamOffset + 1)
    (hs0.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun b hb => by
      unfold InRange at hb
      simp only [Layouts.Sponge.byteSize] at hb
      exact hk b fun e => by subst e; rw [toNat_add_ofNat (by omega)] at hb; omega)
    (by omega) (by rw [h336, hoff, Proof.Transcript.ofNat_succ])
  exact ⟨bS, bP, bL, bW, KE.keep G hKE hseg (hk.mono hW) hc e2 e8 e18 e19 e21 e25 e22 e23 e24 e27, hR3, hK, hdot,
    hw, hg, by simpa using hTr', e26, e20⟩

set_option rv_sym.heap true in
/-- **Labels 407 to 421**: `next_scalar`'s bounds test (to the `Err` at 637), the read, the offset's store, the
ground test (its panic at 1203 to the stop); to label 422. -/
theorem b407 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t3 : Model.TState}
    {d : E} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : P407 X V t3 d r M)
    (k : ∀ c r' M', P422 X V t3 d c r' M' → AtO p i Q ret X.top rest 844 r' M')
    (k637 : ∀ r' M', E637 X r' M' → AtO p i Q ret X.top rest 1274 r' M') :
    AtO p i Q ret X.top rest 814 r M := by
  have G := Geo.of he F hE
  subst he
  obtain ⟨bS, bP, bL, bW, hKE, hR3, hTr, hK, hdot⟩ := hC
  obtain ⟨hFr, hH, hEK, -, -, h22, h23, h24, h27⟩ := id hKE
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
  obtain ⟨h8', hq8, hqw, hqs, hqa⟩ := trq G hTr
  have hR := And.intro h2 (And.intro h22 (And.intro h23 (And.intro h24 h27)))
  by_cases hb : M.getMem (X.tr + 336#64) < M.getMem (M.getMem (X.tr + 328#64) + 16#64)
  · obtain ⟨w, hw, hE, hp8, hpb, hpt, hw0, hw1⟩ := ns_elem hTr.1 hb
    have hlt := (List.getElem?_eq_some_iff.1 hw).1
    have hE8 : (M.getMem (M.getMem (X.tr + 328#64) + 8#64) + M.getMem (X.tr + 336#64) <<< 4 + 8#64).toNat =
        (M.getMem (M.getMem (X.tr + 328#64) + 8#64)).toNat + 16 * t3.streamOffset + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), hE]
    have hnle : ¬ M.getMem (M.getMem (X.tr + 328#64) + 16#64) ≤ M.getMem (X.tr + 336#64) := by
      rw [BitVec.le_def]; rw [BitVec.lt_def] at hb; omega
    have hs0 := hTr.1.sponge
    simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
    rcases TranscriptStep.ground_word hs0 with ⟨hg, hgw⟩ | ⟨hg, hgw⟩
    swap
    · -- a ground challenge waits: `absorb`'s assertion panics (1203), `verify_keccak`'s exact stop
      have hvk := fail_ns3 hd12 hK hdot ⟨by simp [hw], Option.isSome_iff_ne_none.2 hg⟩
      have hgw' : M.getMem X.tr ≠ 0#64 := by rw [hgw]; decide
      have hPF := F.hPF
      replace hKE : True → KE X V d bS bP bL bW r M := fun _ => hKE
      replace hTr : True → Tr X t3 M := fun _ => hTr
      replace hFr : True → Fr X r M := fun _ => hFr
      replace hH : True → Heap X (bW ++ bL ++ bP ++ bS) (vkS 6 X.ls) M := fun _ => hH
      replace hEK : True → EK X V bS bP bL bW M := fun _ => hEK
      replace G : True → Geo X := fun _ => G
      clear hs0
      unfold AtO
      rv_introT hR
      rv_symTH hp stop [844, 1274] with [hL] using [hPF]
      all_goals try arm_absurd hnle
      all_goals try arm_absurd hgw'
      all_goals try (first
        | omega
        | (rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega)
        | (rw [inWindow_iff, hE]; omega))
      all_goals first
        | exact fun fr st r' m' hs hacc => hst fr st r' m' ⟨hs, .inr hvk⟩ hacc
        | (refine X.env.static_frameW (W := fun a => a = X.tr + 336#64) (hFr trivial).2.2.2.2.1
            ((FrameW.refl _ _).setMem rfl) fun a ha => ?_
           subst ha; rw [toNat_add_ofNat (by omega)]; omega)
    replace hKE : True → KE X V d bS bP bL bW r M := fun _ => hKE
    replace hTr : True → Tr X t3 M := fun _ => hTr
    replace hFr : True → Fr X r M := fun _ => hFr
    replace hH : True → Heap X (bW ++ bL ++ bP ++ bS) (vkS 6 X.ls) M := fun _ => hH
    replace hEK : True → EK X V bS bP bL bW M := fun _ => hEK
    replace G : True → Geo X := fun _ => G
    clear hs0
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [844, 1274, 2406] with [hL]
    all_goals try arm_absurd hnle
    all_goals try arm_absurd hgw
    all_goals try (first
      | omega
      | (rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega)
      | (rw [inWindow_iff, hE]; omega))
    refine k _ _ _ (post407 (G trivial) (hKE trivial) hR3 (hTr trivial) hK hdot hw hg
      ((FrameW.refl _ _).setMem rfl) (by simp only [MachineState.code_setMem]) ?_ (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x22 ..).trans h22.symm) ((Tactic.rf_get_x23 ..).trans h23.symm)
      ((Tactic.rf_get_x24 ..).trans h24.symm) ((Tactic.rf_get_x27 ..).trans h27.symm)
      ((Tactic.rf_get_x26 ..).trans hw0) ((Tactic.rf_get_x20 ..).trans hw1))
    rv_mem
    rfl
  · have hnb : M.getMem (M.getMem (X.tr + 328#64) + 16#64) ≤ M.getMem (X.tr + 336#64) := by
      rw [BitVec.le_def]; rw [BitVec.lt_def] at hb; omega
    have hMN : MNone X :=
      ⟨hK.1.trans (lanes_none hd12 hdot (ns_run_none (ns_stream_none hTr.1 hnb))), not_vkFail' hd12⟩
    obtain ⟨-, ⟨s60, -⟩, -, hSB, -, hEVP, hEVL, hBW, -⟩ := hEK
    replace hKE : True → KE X V d bS bP bL bW r M := fun _ => hKE
    replace hH : True → Heap X (bW ++ bL ++ bP ++ bS) (vkS 6 X.ls) M := fun _ => hH
    replace hEVP : True → _ := fun _ => hEVP
    replace hEVL : True → _ := fun _ => hEVL
    replace G : True → Geo X := fun _ => G
    clear hTr
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [844, 1274, 2406] with [hL]
    all_goals try arm_absurd hb
    exact k637 _ _ ⟨bS, bL, bP, bW, ⟨⟨hFr.1, Tactic.rf_get_x2 .., hFr.2.2⟩, hMN, s60, Tactic.rf_get_x23 ..⟩,
      (hH trivial).mono (vkS_le 6 X.ls), hBW, ⟨_, hEVL trivial⟩, Tactic.rf_get_x27 .., ⟨_, hEVP trivial⟩, hSB⟩

/-! ## Labels 422 to 428: `duplex` where four values wait -/

/-- **Label 429, `absorb`'s queue**: label 422's facts, the transcript's sponge `nsBase` of the Model's, its count
in `x10`, `x9 = 4`. -/
def P429 (X : Ctx) (V : Vals) (t3 : Model.TState) (d c : E) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bP bL bW, KE X V d bS bP bL bW r M ∧ Run3 X V t3 ∧
    Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3 ∧
    Model.dotRust (V.lanes.take 25) X.output = some d ∧ t3.proof.stream[t3.streamOffset]? = some c ∧
    t3.sponge.ground = none ∧ Tr X { t3 with streamOffset := t3.streamOffset + 1, sponge := nsBase t3.sponge } M ∧
    r .x26 = (Model.limbs c).1 ∧ r .x20 = (Model.limbs c).2 ∧
    r .x10 = BitVec.ofNat 64 (nsBase t3.sponge).nPending ∧ r .x9 = 4#64

/-- **Label 429 from label 422** by a write of `duplex`'s leaving the sponge `nsBase` of the Model's. -/
theorem post422 {X : Ctx} (G : Geo X) {V : Vals} {t3 : Model.TState} {d c : E} {r r' : Reg → Word}
    {M M' : MachineState} (hP : P422 X V t3 d c r M)
    (hk : FrameW (StackW X.env X.sp (fun a => X.tr.toNat ≤ a.toNat ∧
      a.toNat < X.tr.toNat + GenF.Layouts.Sponge.byteSize)) M M')
    (hc : M'.code = M.code) (hs : Spec.Transcript.SpongeAt M' X.tr (nsBase t3.sponge))
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e18 : r' .x18 = r .x18) (e19 : r' .x19 = r .x19)
    (e21 : r' .x21 = r .x21) (e25 : r' .x25 = r .x25) (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23)
    (e24 : r' .x24 = r .x24) (e27 : r' .x27 = r .x27) (e26 : r' .x26 = r .x26) (e20 : r' .x20 = r .x20)
    (e10 : r' .x10 = BitVec.ofNat 64 (nsBase t3.sponge).nPending) (e9 : r' .x9 = 4#64) :
    P429 X V t3 d c r' M' := by
  obtain ⟨bS, bP, bL, bW, hKE, hR3, hK, hdot, hw, hg, hTr, f26, f20⟩ := hP
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 ⟨G.x2, G.pre⟩) hR3.choose_spec.1
  have hW : ∀ a, StackW X.env X.sp (fun a => X.tr.toNat ≤ a.toNat ∧
      a.toNat < X.tr.toNat + GenF.Layouts.Sponge.byteSize) a → NW X a := fun a ha => by
    unfold StackW at ha; simp only [GenF.Layouts.Sponge.byteSize] at ha; unfold NW; omega
  have hlt := (List.getElem?_eq_some_iff.1 hw).1
  have hoff := hTr.1.streamOffset
  simp only [GenF.Layouts.Transcript.stream_offset] at hoff
  have hTr' := tr_upd G hTr hk (fun a ha => nw_tr G (hW a ha)) (s := nsBase t3.sponge)
    (o := t3.streamOffset + 1) hs (by simpa using hlt)
    ((hk _ fun h => by
      unfold StackW at h; simp only [GenF.Layouts.Sponge.byteSize] at h
      rw [toNat_add_ofNat (by omega)] at h; omega).trans hoff)
  exact ⟨bS, bP, bL, bW, KE.keep G hKE hseg (hk.mono hW) hc e2 e8 e18 e19 e21 e25 e22 e23 e24 e27, hR3, hK, hdot,
    hw, hg, by simpa using hTr', e26.trans f26, e20.trans f20, e10, e9⟩

set_option rv_sym.heap true in
/-- **Labels 422 to 428**: `duplex` where four values wait; to label 429. -/
theorem b422 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t3 : Model.TState}
    {d c : E} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hC : P422 X V t3 d c r M)
    (k : ∀ r' M', P429 X V t3 d c r' M' → AtO p i Q ret X.top rest 858 r' M') :
    AtO p i Q ret X.top rest 844 r M := by
  have G := Geo.of he F hE
  subst he
  have hP0 := hC
  obtain ⟨bS, bP, bL, bW, hKE, hR3, hK, hdot, hw, hg, hTr, h26, h20⟩ := hC
  obtain ⟨hFr, -, -, -, h8, h22, h23, h24, h27⟩ := id hKE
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
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have h8' := (trq G hTr).1
  have hs0 := hTr.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hi4 := hs0.inv.2.2
  have hn : M.getMem (X.tr + 320#64) = BitVec.ofNat 64 t3.sponge.nPending := hs0.nPending
  have hR := And.intro h2 (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h27 (And.intro h26 h20)))))
  replace hKE : True → KE X V d bS bP bL bW r M := fun _ => hKE
  replace hTr : True → _ := fun _ => hTr
  replace G : True → Geo X := fun _ => G
  replace hP0 : True → P422 X V t3 d c r M := fun _ => hP0
  replace hFr : True → Fr X r M := fun _ => hFr
  by_cases h4 : t3.sponge.nPending = 4
  · have hnD : X.env.stackLimit.toNat + n.duplex + 0xa50 ≤ X.top.toNat := by
      have := F.room n.duplex (by simp [Needs.all]); omega
    have hDx := F.hDx
    have h4' : M.getMem (X.tr + 320#64) = 4#64 := by rw [hn, h4]
    have hb4 : nsBase t3.sponge = t3.sponge.duplex := by unfold nsBase; simp only [h4, ↓reduceIte]
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [858] with [hL, hnD, h4'] using [hDx t3.sponge]
    all_goals try arm_absurd h4'
    exact k _ _ (post422 (G trivial) (hP0 trivial) hret1_14 hret1_17 (by rw [hb4]; exact hret1_16)
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x22 ..).trans h22.symm)
      ((Tactic.rf_get_x23 ..).trans h23.symm) ((Tactic.rf_get_x24 ..).trans h24.symm)
      ((Tactic.rf_get_x27 ..).trans h27.symm) ((Tactic.rf_get_x26 ..).trans h26.symm)
      ((Tactic.rf_get_x20 ..).trans h20.symm) ((Tactic.rf_get_x10 ..).trans (by rw [hb4]; exact hret1_16.nPending))
      (Tactic.rf_get_x9 ..))
  · have h4' : ¬ M.getMem (X.tr + 320#64) = 4#64 := fun e => h4 (by
      rw [hn] at e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this)
    have hb4 : nsBase t3.sponge = t3.sponge := by unfold nsBase; simp only [h4, ↓reduceIte]
    replace hs0 : True → _ := fun _ => hs0
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [858] with [hL, h4']
    all_goals try arm_absurd h4'
    exact k _ _ (post422 (G trivial) (hP0 trivial) (FrameW.refl _ _) rfl (by rw [hb4]; exact hs0 trivial)
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x22 ..).trans h22.symm)
      ((Tactic.rf_get_x23 ..).trans h23.symm) ((Tactic.rf_get_x24 ..).trans h24.symm)
      ((Tactic.rf_get_x27 ..).trans h27.symm) ((Tactic.rf_get_x26 ..).trans h26.symm)
      ((Tactic.rf_get_x20 ..).trans h20.symm) ((Tactic.rf_get_x10 ..).trans (by rw [hb4, hn]))
      (Tactic.rf_get_x9 ..))

/-! ## Labels 429 to 443: `absorb`'s push -/

/-- **Label 444, `committed` taken**: `KE`, the Model's `next_scalar` from `t3` to `t4`, the transcript at `t4`,
`committed`'s limbs in `x26`, `x20`. -/
def P444 (X : Ctx) (V : Vals) (t3 : Model.TState) (d c : E) (t4 : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ bS bP bL bW, KE X V d bS bP bL bW r M ∧ Run3 X V t3 ∧
    Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3 ∧
    Model.dotRust (V.lanes.take 25) X.output = some d ∧ Model.TM.nextScalar.run t3 = some (c, t4) ∧ Tr X t4 M ∧
    r .x26 = (Model.limbs c).1 ∧ r .x20 = (Model.limbs c).2

/-- **Label 444 from label 429** by `absorb`'s push into slot `kk`. -/
theorem post429 {X : Ctx} (G : Geo X) {V : Vals} {t3 : Model.TState} {d c : E} {r r' : Reg → Word}
    {M M' : MachineState} {kk : Nat} (hP : P429 X V t3 d c r M) (hkk : (nsBase t3.sponge).nPending = kk)
    (hM : M' = Proof.Transcript.pushMem M X.tr kk (Model.limbs c).1 (Model.limbs c).2 1#64)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e18 : r' .x18 = r .x18) (e19 : r' .x19 = r .x19)
    (e21 : r' .x21 = r .x21) (e25 : r' .x25 = r .x25) (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23)
    (e24 : r' .x24 = r .x24) (e27 : r' .x27 = r .x27) (e26 : r' .x26 = r .x26) (e20 : r' .x20 = r .x20) :
    P444 X V t3 d c { t3 with streamOffset := t3.streamOffset + 1, sponge := (nsBase t3.sponge).push (c, 1#64) }
      r' M' := by
  subst hkk hM
  obtain ⟨bS, bP, bL, bW, hKE, hR3, hK, hdot, hw, hg, hTr, f26, f20, -, -⟩ := hP
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 ⟨G.x2, G.pre⟩) hR3.choose_spec.1
  have hs0 := hTr.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hk4 := nsBase_lt' hs0.inv
  have hak : ∀ j, j ≤ 360 → (X.tr + BitVec.ofNat 64 j).toNat = X.tr.toNat + j := fun j hj =>
    toNat_add_ofNat (by omega)
  have hk : FrameW (fun a => X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 328) M
      (Proof.Transcript.pushMem M X.tr (nsBase t3.sponge).nPending (Model.limbs c).1 (Model.limbs c).2 1#64) :=
    ((((FrameW.refl _ _).setMem (by rw [hak _ (by omega)]; omega)).setMem (by rw [hak _ (by omega)]; omega)).setMem
      (by rw [hak _ (by omega)]; omega)).setMem (by rw [hak 320 (by omega)]; omega)
  have hW : ∀ a, (X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 328) → NW X a := fun a ha => by unfold NW; omega
  have hlt := (List.getElem?_eq_some_iff.1 hw).1
  have hoff := hTr.1.streamOffset
  simp only [GenF.Layouts.Transcript.stream_offset] at hoff
  have hTr' := tr_upd G hTr hk (fun a ha => nw_tr G (hW a ha))
    (s := (nsBase t3.sponge).push (c, 1#64)) (o := t3.streamOffset + 1) (hs0.push (by omega) hk4 c 1#64)
    (by simpa using hlt) ((hk _ fun h => by beta_reduce at h; rw [hak 336 (by omega)] at h; omega).trans hoff)
  exact ⟨bS, bP, bL, bW, KE.keep G hKE hseg (hk.mono hW) (by simp only [MachineState.code_setMem]) e2 e8 e18 e19
    e21 e25 e22 e23 e24 e27, hR3, hK, hdot, ns_run_some hw hg, by simpa using hTr', e26.trans f26, e20.trans f20⟩

set_option rv_sym.heap true in
/-- **Labels 429 to 443**: `absorb`'s push (its bounds panic at 1235 unreachable); to label 444. -/
theorem b429 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t3 : Model.TState}
    {d c : E} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hC : P429 X V t3 d c r M)
    (k : ∀ t4 r' M', P444 X V t3 d c t4 r' M' → AtO p i Q ret X.top rest 888 r' M') :
    AtO p i Q ret X.top rest 858 r M := by
  have G := Geo.of he F hE
  subst he
  have hP0 := hC
  obtain ⟨bS, bP, bL, bW, hKE, hR3, hK, hdot, hw, hg, hTr, h26, h20, e10, e9⟩ := hC
  obtain ⟨hFr, -, -, -, h8, h22, h23, h24, h27⟩ := id hKE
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
  have h8' := (trq G hTr).1
  have hs0 := hTr.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hk4 := nsBase_lt' hs0.inv
  have hcnt : M.getMem (X.tr + 320#64) = BitVec.ofNat 64 (nsBase t3.sponge).nPending := hs0.nPending
  obtain ⟨kk, hkk⟩ : ∃ kk, (nsBase t3.sponge).nPending = kk := ⟨_, rfl⟩
  rw [hkk] at e10 hcnt hk4
  have hR := And.intro h2 (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h27 (And.intro h26
    (And.intro h20 (And.intro e10 e9)))))))
  replace hKE : True → KE X V d bS bP bL bW r M := fun _ => hKE
  replace hTr : True → _ := fun _ => hTr
  replace G : True → Geo X := fun _ => G
  replace hP0 : True → P429 X V t3 d c r M := fun _ => hP0
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hs0 : True → _ := fun _ => hs0
  interval_cases kk
  all_goals
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [888, 2470] with [hL]
  all_goals
    rw [hcnt]
    exact k _ _ _ (post429 (G trivial) (hP0 trivial) hkk (by simp only [Proof.Transcript.pushMem])
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x22 ..).trans h22.symm)
      ((Tactic.rf_get_x23 ..).trans h23.symm) ((Tactic.rf_get_x24 ..).trans h24.symm)
      ((Tactic.rf_get_x27 ..).trans h27.symm) ((Tactic.rf_get_x26 ..).trans h26.symm)
      ((Tactic.rf_get_x20 ..).trans h20.symm))

/-! ## Labels 444 to 487: the first value, `mu` -/

/-- A sum's limbs: `committed + k * d` as the code reduces it. -/
theorem limbs_cmul (c k d : E) : Model.limbs (c + k * d) =
    ((Model.limbs c).1 ^^^ (Model.eMul (Model.limbs k) (Model.limbs d)).1,
      (Model.limbs c).2 ^^^ (Model.eMul (Model.limbs k) (Model.limbs d)).2) := by
  rw [Model.eMul_eq, ← Model.eAdd_eq, Model.eAdd]

/-- **Label 488 from label 444**, through the store at `0x80` and `eq_kernel`'s frame and post. -/
theorem post444 {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t3 t4 : Model.TState}
    {d c : E} {bS bP bL bW : List Hole} {r r' : Reg → Word} {M M1 m1 : MachineState} {h' : LHeap}
    {live' : List Hole} (hKE : KE X V d bS bP bL bW r M) (hR3 : Run3 X V t3)
    (hK : Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3)
    (hdot : Model.dotRust (V.lanes.take 25) X.output = some d) (hns : Model.TM.nextScalar.run t3 = some (c, t4))
    (hTr : Tr X t4 M) (hk1 : FrameW (fun a => a = X.sp + 128#64) M M1) (hc1 : M1.code = M.code)
    (h80 : M1.getMem (X.sp + 128#64) = (Model.limbs c).1)
    (hk : FrameW (MayWriteH X.env.stackLimit X.env.alloc (bW ++ bL ++ bP ++ bS ++ X.live) [] X.sp
      (fun x => (X.sp + 208#64).toNat ≤ x.toNat ∧ x.toNat < (X.sp + 208#64).toNat + GenF.Layouts.Vec.byteSize))
      M1 m1)
    (hc : m1.code = M1.code) (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bW ++ bL ++ bP ++ bS ++ X.live) [] (X.τ + vkS 6 X.ls) (eqKernelD 4) live')
    (hm : ∃ bufs, FreshBufs (bW ++ bL ++ bP ++ bS ++ X.live) [] bufs live' ∧
      EVecAtH m1 (X.at_ 0xd0) ((Model.eqKernelRust (X.inst.take 4)).map Model.limbs) bufs)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = (Model.limbs (c + kLast V * d)).1)
    (e9 : r' .x9 = (Model.limbs (c + kLast V * d)).2) (e20 : r' .x20 = (Model.limbs c).2)
    (e22 : r' .x22 = X.tr) (e23 : r' .x23 = allocA) (e24 : r' .x24 = 12#64)
    (e27 : r' .x27 = M.getMem (X.at_ 0xc0)) :
    C488 X { V with d := d, c := c } t4 r' m1 := by
  obtain ⟨hFr, hH, hEK, -⟩ := hKE
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hd12 : X.regs .x13 = 12#64 := Ctx.depth12 ⟨G.x2, G.pre⟩
  have hseg : V.seg.length = 1 := seg_length hd12 hR3.choose_spec.1
  have t208 := G.fr (o := 208) (by norm_num)
  have t80 := G.fr (o := 128) (by norm_num)
  have hO : ∀ x : Word, (X.sp + 208#64).toNat ≤ x.toNat ∧
      x.toNat < (X.sp + 208#64).toNat + GenF.Layouts.Vec.byteSize →
      X.sp.toNat + 0xb8 ≤ x.toNat ∧ x.toNat < X.sp.toNat + 0x9e8 := fun x h => by
    rw [t208] at h; simp only [GenF.Layouts.Vec.byteSize] at h; omega
  have hW := fun a (h : MayWriteH X.env.stackLimit X.env.alloc (bW ++ bL ++ bP ++ bS ++ X.live) [] X.sp _ a) =>
    mw_lnw (bs := bW ++ bL ++ bP ++ bS) hO h
  have hW1 : ∀ a, a = X.sp + 128#64 → X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat := fun a e => by
    subst e; rw [t80]; omega
  have hFr1 : Fr X r' M1 := Fr.keep_gen G hFr hk1 (fun a e => by
    have h := hW1 a e
    have ha : a.toNat = X.sp.toNat + 128 := by rw [e]; exact t80
    exact ⟨.inl ⟨h.1, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
      .inr (by omega)⟩) hc1 e2
  have hFr' := lnw_fr G hFr1 hk hW hc e2
  have hTr' := lnw_tr G hae (tr_keep G hTr hk1 hW1) hk hW
  have hH1 := heap_keep (fun a ha => (hW1 a ha).1) hH hk1
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH1
  have hbh : ∀ c ∈ bW ++ bL ++ bP ++ bS ++ X.live,
      X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top := fun c hc =>
    ⟨(block_heap hat hc).1, (block_heap hat hc).2.1⟩
  have nW : ∀ c ∈ bW ++ bL ++ bP ++ bS ++ X.live, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size →
      ¬ MayWriteH X.env.stackLimit X.env.alloc (bW ++ bL ++ bP ++ bS ++ X.live) [] X.sp
        (fun x => (X.sp + 208#64).toNat ≤ x.toNat ∧
          x.toNat < (X.sp + 208#64).toNat + GenF.Layouts.Vec.byteSize) x :=
    fun c hc x h1 h2 => mw_blk G (fun x h => by have := hO x h; omega) hc (hbh c hc) x h1 h2
  have sk : ∀ o, o < 0xa50 → o ≠ 0x80 → (o + 8 ≤ 0xd0 ∨ 0xe8 ≤ o) →
      m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho h1 h2 =>
    (hk _ (mw_slot G ho fun h => by
      have := G.at (o := o) ho; rw [t208] at h; simp only [GenF.Layouts.Vec.byteSize] at h; omega)).trans
      (hk1 _ fun e => by have := congrArg BitVec.toNat e; rw [G.at ho, t80] at this; omega)
  have nB : ∀ c ∈ bW ++ bL ++ bP ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop →
      m1.getMem x = M.getMem x := fun c hc x h1 h2 => by
    have hb := hbh c (List.mem_append_left _ hc)
    simp only [Hole.stop] at h2
    exact (hk x (nW c (List.mem_append_left _ hc) x h1 h2)).trans
      (hk1 x fun e => by subst e; rw [t80] at h1 h2; omega)
  obtain ⟨hSh, hSr, hSi, hSB, -, hEVP, hEVL, hBW, hEW⟩ :=
    EK.keep hEK hseg (fun o h1 h2 h3 => sk o (by omega) (by omega) (by omega)) nB
  obtain ⟨bufs, hfb, hEVM⟩ := hm
  unfold Vals.lanes at hEW
  have hH' := heap_callG hH1 hA' hr hfb hk nW
  have hv : (({ V with d := d, c := c } : Vals).first X).value = c + kLast V * d := by
    show c + (Model.eqKernelRust V.seg).getD (X.shape.segments - 1) 0 * d = c + kLast V * d
    rw [segments_eq hd12]
  refine ⟨bS, bP, bL, bW, bufs, hFr', ?_, ⟨t3, hR3, hdot, hns⟩, hTr', cont488 hd12 hK hdot hns, hSh, hSr, hSi, hSB,
    instH_of G hFr'.2.2.2.1, ?_, e20, hEVP, hEVL, hBW, ?_, hEVM, ?_, e22, e23, e24,
    by rw [e27, sk 0xc0 (by norm_num) (by norm_num) (by norm_num)]⟩
  · show Heap X _ (vkS 7 X.ls) m1
    rw [vkS7_eq]
    have : eqKernelD 4 ≤ eqKernelP 4 := by unfold eqKernelP; omega
    simpa only [List.append_assoc] using hH'.mono (show vkS 6 X.ls + eqKernelD 4 ≤ vkS 6 X.ls + eqKernelP 4 by omega)
  · exact (hk _ (mw_slot G (o := 128) (by norm_num) fun h => by
      rw [G.at (by norm_num), t208] at h; simp only [GenF.Layouts.Vec.byteSize] at h; omega)).trans h80
  · simp only [Vals.first, vkFirst]
    exact hEW
  · unfold LimbsIn
    rw [hv]
    exact ⟨e8, e9⟩


set_option rv_sym.heap true in
/-- **Labels 444 to 487**: the first value `committed + kLast * d` reduced, `committed`'s low limb stored at `0x80`,
`mu = eq_kernel(&instance[..4])` into `0xd0`; to label 488. -/
theorem b444 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t3 : Model.TState}
    {d c : E} {t4 : Model.TState} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : P444 X V t3 d c t4 r M) (k : ∀ V' t4 r' M', C488 X V' t4 r' M' → AtO p i Q ret X.top rest 976 r' M') :
    AtO p i Q ret X.top rest 888 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨bS, bP, bL, bW, hKE, hR3, hK, hdot, hns, hTr, h26, h20⟩ := hC
  obtain ⟨hFr, hH, hEK, ⟨p80, p25, p18, p19, p21⟩, h8, h22, h23, h24, h27⟩ := id hKE
  have hH0 := hH
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hEKc := F.hE
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hWM
  have hsp := G.sp
  have hlo := G.lo
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.eqKernel ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have hl := X.env.layout
  have hal := F.al
  have hq : ReqOk X := hR3.choose_spec.1.choose_spec.1.1
  have hl4 : 4 ≤ X.inst.length := by have := hq.1; have := hq.2.2; omega
  have hIn : InstH X M := instH_of G hFr.2.2.2.1
  have hsl0 := eslice_take hIn (k := 4) hl4
  have p80' : M.getMem (X.sp + 128#64) = lo128 (Model.clmul (Model.limbs (kLast V)).1 (Model.limbs d).1) := p80
  have t80 := G.fr (o := 128) (by norm_num)
  have t208 := G.fr (o := 208) (by norm_num)
  have hhi' := G.hi
  obtain ⟨-, -, -, -, -, ⟨⟨-, -, hw⟩, hoff, -⟩, -⟩ := G.pre
  rw [G.x2] at hw
  rw [show X.regs .x14 = X.ip from rfl] at hw hoff
  have hw' : X.ip.toNat + 16 * X.inst.length ≤ X.env.stackLimit.toNat ∨ X.top.toNat ≤ X.ip.toNat := by
    obtain ⟨hlen, -, h4⟩ := hq
    rcases hw with h0 | ⟨-, -, h⟩
    · rw [h0] at hlen; simp at hlen; omega
    · simpa [GenF.Layouts.E.byteSize] using h
  have hel1 : EListAtH (M.setMem (X.sp + 128#64) (Model.limbs c).1) X.ip ((X.inst.take 4).map Model.limbs) :=
    elist_frame hsl0.2.1 ((FrameW.refl (fun a => a = X.sp + 128#64) _).setMem rfl) fun w h1 h2 e => by
      subst e
      simp only [List.length_map, List.length_take, Nat.min_eq_left hl4] at h2
      rw [t80] at h1 h2
      omega
  have hH1 := heap_keep (W := fun a => a = X.sp + 128#64) (fun a e => by subst e; rw [t80]; omega) hH0
    ((FrameW.refl _ _).setMem rfl) (M' := M.setMem (X.sp + 128#64) (Model.limbs c).1)
  have s50 : M.getMem (X.sp + 80#64) = X.ip := hEK.2.2.1.1
  have hR := And.intro h2 (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h27 (And.intro h26
    (And.intro h20 (And.intro h8 (And.intro p25 (And.intro p18 (And.intro p19 p21))))))))))
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X t4 M := fun _ => hTr
  replace hat : True → AllocAt X.env.alloc M g (bW ++ bL ++ bP ++ bS ++ X.live) := fun _ => hat
  replace hH0 : True → Heap X (bW ++ bL ++ bP ++ bS) (vkS 6 X.ls) M := fun _ => hH0
  replace hEK : True → EK X V bS bP bL bW M := fun _ => hEK
  replace hKE : True → KE X V d bS bP bL bW r M := fun _ => hKE
  replace hIn : True → InstH X M := fun _ => hIn
  replace hsl0 : True → _ := fun _ => hsl0
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [976] with [hL] using [hEKc (X.inst.take 4) (bW ++ bL ++ bP ++ bS ++ X.live) [] (X.τ + vkS 6 X.ls)]
  · left
    rw [t208]
    simp only [GenF.Layouts.Vec.byteSize]
    omega
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, List.length_take, Nat.min_eq_left hl4]
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [s50]; exact hel1.2
  · rw [s50]; exact (hsl0 trivial).2.2
  · intro x h1 h2
    rw [s50] at h1 h2
    simp only [GenF.Layouts.E.byteSize, List.length_take, Nat.min_eq_left hl4] at h2
    have hst' := X.env.stat_le_stack
    have hok := X.env.alloc_ok
    unfold AllocEnv.Ok at hok
    simp only [GenF.Layouts.E.byteSize] at hoff
    rcases hoff with h0 | ⟨h3, h4⟩ | ⟨b, hb, h3, h4⟩
    · omega
    · rintro (⟨w1, w2⟩ | w | ⟨w1, w2⟩ | ⟨w1, w2, -⟩)
      · omega
      · exact w
      · omega
      · omega
    · have := (G trivial).live hb
      exact mw_blk (G trivial) (fun x h => h.elim) (List.mem_append_right _ hb) ⟨this.1, this.2.1⟩ x
        (by omega) (by omega)
  · right
    rw [s50, t208]
    simp only [GenF.Layouts.Vec.byteSize, GenF.Layouts.E.byteSize, List.length_take, Nat.min_eq_left hl4]
    omega
  · simp only [List.length_take]; omega
  · obtain ⟨⟨g', hat', hhi'⟩, -⟩ := hH1
    exact ⟨g', hat', by simp, hhi'⟩
  · intro fr st r' m' hs hacc
    simp only [List.length_take, Nat.min_eq_left hl4] at hs
    exact hst fr st r' m' ⟨hs.1, .inl (noRoom487 (G trivial) hq hs.2)⟩ hacc
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    simp only [EqKernelPost, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hm
    simp only [List.length_take, Nat.min_eq_left hl4] at hr
    refine k _ _ _ _ (post444 (G trivial) hae (hKE trivial) hR3 hK hdot hns (hTr trivial)
      ((FrameW.refl _ _).setMem rfl) (by simp only [MachineState.code_setMem]) (by rv_mem; rfl)
      (fun x hx => hret1_14 x fun hw => hx (by
        simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw; exact hw))
      hret1_17 hA' hr hm.1 (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x8 ..).trans ?_) ((Tactic.rf_get_x9 ..).trans ?_)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x27 ..))
    all_goals
      rw [p80', limbs_cmul, eMul_eq_halves, BitVec.xor_comm (Model.limbs d).1 (Model.limbs d).2]
      simp only [hiMid]
      field_norm
      generalize Model.clmul (Model.limbs (kLast V)).1 (Model.limbs d).1 = P0
      generalize Model.clmul (Model.limbs (kLast V)).2 (Model.limbs d).2 = P1
      generalize Model.clmul _ _ = PM
      ac_rfl

/-! ## Part E -/

theorem first_proof : FirstGoal env p i L n need := by
  intro X Q ret rest V t3 r M he F hE hst hC k488 k637
  exact b336 he F hE hst hC fun _ _ h1 => b341 he F hE h1 fun _ _ _ h2 => b395 he F hE h2 fun _ _ h3 =>
    b407 he F hE hst h3 (fun _ _ _ h4 => b422 he F hE h4 fun _ _ h5 => b429 he F hE h5 fun _ _ _ h6 =>
      b444 he F hE hst h6 k488) k637

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.first_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.first_proof
