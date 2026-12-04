/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PInputsOpen

  **Part I of `verify_keccak`, its middle** (labels 845 to 891): the inputs' `open(.., &claim, 0, 2, value)` (855,
  its `Err` to 1042), the row copied to `0x1c0` (`memcpy`, 865), `next_scalars(64)` (875, its `Err` to 1051), the
  transcript's `checked` byte (884: unchecked to 1094), and on a checked transcript `multilinear_eval`'s arguments,
  to the frozen cut `C892`.

  ## Main definitions

  * `P856`, `P866`, `P876`: the cuts after the inputs' `open`, after `memcpy` and after `next_scalars(64)`

  ## Main results

  * `b845`, `b856`, `b866`, `b876`: labels 845 to 891, cut to cut
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PInputsHead

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-! ## Labels 845 to 855: the inputs' `open` -/

/-- **The current claim's buffers as `open` reads them** (its header at `0x128`), as `first_bufs` at `0xd0`. -/
theorem cur_bufs {X : Ctx} (hae : X.env.alloc = AllocEnv.image) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hat : AllocAt X.env.alloc M g lv) {c : KeccakClaim} {bs : List Hole} (hb : ∀ x ∈ bs, x ∈ lv)
    (h : KeccakClaimAtH M (X.at_ 0x128) c bs) :
    Open.BufRd (M.getMem (X.at_ 0x148)) c.point.length ∧ Open.BufRd (M.getMem (X.at_ 0x160)) c.weights.length ∧
      M.getMem (X.at_ 0x150) = BitVec.ofNat 64 c.point.length := by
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

/-- A field of the claim at `0x128`, as the code addresses it. -/
theorem sp296 (X : Ctx) (k : Nat) : X.sp + 296#64 + BitVec.ofNat 64 k = X.at_ (296 + k) := Drops.at_add 296 k

/-- The registers' file after a run, read back. -/
local macro "rfs" : tactic => `(tactic| simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])

/-- **Label 856, the inputs' `open` returned**: the outputs' `Vec` and word, `low`, `x25`, `x22`, `x24`, `x26` the
niche; where the Model has a value, the slot's `Vec` at `0x5c0` (`bIs`, new), the row at `0x5d8`, the value at
`0x9d8`, the transcript at its state; where it has none, the niche at `0x5c0`. -/
def P856 (X : Ctx) (V : Vals) (t7 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO bLow low v t8, Tl X V bS bL bF bC r M ∧ RunO X V t7 ∧
    Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7 ∧
    (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8) ∧
    EVecW M (M.getMem (X.at_ 0x50)) (M.getMem (X.at_ 0x30)) (M.getMem (X.at_ 0x28)) (X.inst ++ V.os.1) bO ∧
    M.getMem (X.at_ 0x40) = (Model.limbs V.w).1 ∧ M.getMem (X.at_ 0x38) = (Model.limbs V.w).2 ∧
    EVecW M (r .x18) (M.getMem (X.at_ 0x80)) (r .x21) low bLow ∧ r .x25 = M.getMem (X.at_ 0x138) ∧
    r .x22 = X.tr ∧ r .x24 = 12#64 ∧ r .x26 = 18446744073709551615#64 ∧
    match (Model.openRust X.shape V.cl 0 X.shape.segments v).run t8 with
    | some (is, t9) => ∃ bIs, Heap X (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkS 23 X.ls) M ∧ Tr X t9 M ∧
        M.getMem (X.at_ 0x5c0) ≠ 18446744073709551615#64 ∧ EVecAtH M (X.at_ 0x5c0) (is.1.map Model.limbs) bIs ∧
        EListAtH M (X.at_ 0x5d8) (is.2.1.map Model.limbs) ∧ EAtH M (X.at_ 0x9d8) (Model.limbs is.2.2)
    | none => Heap X (bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧
        M.getMem (X.at_ 0x5c0) = 18446744073709551615#64

/-- **Label 856 from the `open`'s return.** -/
theorem post845 {X : Ctx} (G : Geo X) {V : Vals} {t7 t8 : Model.TState} {low : List E} {v : E}
    {r r' regs : Reg → Word} {M m1 : MachineState} {bS bL bF bC bO bLow : List Hole} {h' : LHeap}
    {live' : List Hole} (hTl : Tl X V bS bL bF bC r M) (hRO : RunO X V t7)
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (hsc : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8))
    (hH : Heap X (bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkS 22 X.ls) M) (hTr : Tr X t8 M)
    (hEO : EVecW M (M.getMem (X.at_ 0x50)) (M.getMem (X.at_ 0x30)) (M.getMem (X.at_ 0x28)) (X.inst ++ V.os.1) bO)
    (s40 : M.getMem (X.at_ 0x40) = (Model.limbs V.w).1) (s38 : M.getMem (X.at_ 0x38) = (Model.limbs V.w).2)
    (hEL : EVecW M (r .x18) (M.getMem (X.at_ 0x80)) (r .x21) low bLow) (h25 : r .x25 = M.getMem (X.at_ 0x138))
    (hk : FrameW (OW X (bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) M m1) (hc : m1.code = M.code)
    (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkS 22 X.ls) (Open.openD regs M) live')
    (hm : Open.OpenPost X.env t8 X.bs V.cl v (bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) []
      (X.τ + vkS 22 X.ls) regs M r' m1 live')
    (hx10 : regs .x10 = X.at_ 0x5c0) (hx11 : regs .x11 = X.tr) (hsh : Open.shapeOf regs = X.shape)
    (h15 : (regs .x15).toNat = 0) (h16 : (regs .x16).toNat = X.shape.segments)
    (e2 : r' .x2 = X.sp) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = r .x18) (e20 : r' .x20 = r .x20)
    (e21 : r' .x21 = r .x21) (e22 : r' .x22 = X.tr) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = 12#64)
    (e25 : r' .x25 = r .x25) (e26 : r' .x26 = 18446744073709551615#64) (e27 : r' .x27 = r .x27) :
    P856 X V t7 r' m1 := by
  obtain ⟨hFr', sk, nB⟩ := ow_keep G hTl.1 hH hk hc e2
  have hTl' := hTl.keepO G hFr' (fun o _ h _ _ _ => sk o (by omega))
    (fun c hc => nB c (by simp only [List.mem_append] at hc ⊢; tauto)) e9 e20 e23 e27
  refine ⟨bS, bL, bF, bC, bO, bLow, low, v, t8, hTl', hRO, hK, hsc, ?_, (sk _ (by norm_num)).trans s40,
    (sk _ (by norm_num)).trans s38, ?_, by rw [e25, h25, sk _ (by norm_num)], e22, e24, e26, ?_⟩
  · rw [sk 0x50 (by norm_num), sk 0x30 (by norm_num), sk 0x28 (by norm_num)]
    exact evecW_move hEO fun c hc => nB c (by simp [hc])
  · rw [e18, e21, sk 0x80 (by norm_num)]
    exact evecW_move hEL fun c hc => nB c (by simp [hc])
  have hD : Open.openD regs M ≤ vkOpenP := openD_le (by rw [hsh, slotBits_eq (Ctx.depth12 hTl.1.1)])
  have f2 := vkS_le 23 X.ls
  have f1 := vkS23_eq X.ls
  unfold Open.OpenPost at hm
  rw [hx10, hx11, hsh, h15, h16, errTagO] at hm
  rcases hrun : (Model.openRust X.shape V.cl 0 X.shape.segments v).run t8 with _ | ⟨⟨is, t9⟩⟩ <;>
    rw [hrun] at hm
  · obtain ⟨h0, hp, -⟩ := hm
    have hp' : live'.Perm ([] ++ (bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) := by simpa using hp
    have := heap_open G hH hA' hr hp' (by simp) hk
    exact ⟨by simpa using this.mono (by omega), h0⟩
  · obtain ⟨h0, ⟨bufs, hp, hfr, hev⟩, hrow, hval, hT', hq'⟩ := hm
    refine ⟨bufs, ?_, ⟨hT', hq'.trans hTr.2⟩, h0, hev, ?_, ?_⟩
    · have := heap_open G hH hA' hr hp hfr hk
      simpa only [List.append_assoc] using this.mono (by omega)
    · rw [show X.at_ 0x5d8 = X.at_ 0x5c0 + 0x18#64 from (Drops.at_add 0x5c0 0x18).symm]
      exact hrow
    · rw [show X.at_ 0x9d8 = X.at_ 0x5c0 + 0x418#64 from (Drops.at_add 0x5c0 0x418).symm]
      exact hval

set_option rv_sym.heap true in
/-- **Labels 845 to 855**: the inputs' `open(.., &claim, 0, segments, value)`; to its return (`P856`). -/
theorem b845 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t7 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hP : P845 X V t7 r M) (k : ∀ r' M', P856 X V t7 r' M' → AtO p i Q ret X.top rest 1712 r' M') :
    AtO p i Q ret X.top rest 1690 r M := by
  have G := Geo.of he F hE
  subst he
  obtain ⟨bS, bL, bF, bC, bO, bLow, low, v, t8, hTl, hRO, hK, hsc, hH, hTr, h88, hEO, s40, s38, hEL, h8, h19, h10,
    h25, h22, h24, h26⟩ := hP
  have hFr := hTl.1
  have hcC := hTl.2.2.2.2.2.2.2.1
  have hSz := hTl.2.2.2.2.2.2.2.2.1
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
  obtain ⟨t5, t6, hRL, -⟩ := id hRO
  have hq := RunL.req G hRL
  have hlsb := ls_le G hq
  have h4 := hq.2.2
  have hd12 := Ctx.depth12 hFr.1
  have hd : X.shape = ⟨X.ls, 12⟩ := shape_eq hd12
  have hseg : X.shape.segments = 2 := segments_eq hd12
  have hsub : ∀ c ∈ bC, c ∈ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live := fun c hc => by simp [hc]
  have hts : True → TranscSlotPre X.env (bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) X.bs X.sp X.tr
      (X.sp + 1472#64) 1064 t8 M := fun _ => tslotK G hTr
    (live := bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) (fun b hb => List.mem_append_right _ hb) (off := 0x5c0)
    (n := 1064) (by norm_num) (by norm_num) (by norm_num)
  have hro := fun (_ : True) => readOk_frame G (o := 0x128) (k := 88) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hwin
  have e88 : (M.getMem (X.sp + 136#64)).toNat = X.ls := by
    rw [show X.sp + 136#64 = X.at_ 0x88 from rfl, h88, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfb := fun (_ : True) => cur_bufs F.hae hat hsub hcC
  have hPR : ∀ regs : Reg → Word, regs .x12 = M.getMem (X.sp + 136#64) → regs .x13 = 12#64 →
      regs .x14 = X.sp + 296#64 → Open.openP regs M = vkOpenP ∧ Open.shapeOf regs = X.shape := by
    intro regs h12 h13 h14
    have hs : Open.shapeOf regs = X.shape := by
      rw [hd]; unfold Open.shapeOf; rw [h12, h13, e88]; rfl
    refine ⟨?_, hs⟩
    unfold Open.openP Open.pointLenAt
    rw [hs, slotBits_eq hd12, h14, h12, e88, sp296]
    simp only [GenF.Layouts.KeccakClaim.point, GenF.Layouts.Vec.len, Nat.reduceAdd]
    rw [(cur_bufs F.hae hat hsub hcC).2.2, BitVec.toNat_ofNat, hSz.1, Nat.mod_eq_of_lt (by omega),
      show X.ls - 3 - (X.ls - 4) = 1 by omega]
    rfl
  have hR := And.intro h2 (And.intro h22 (And.intro h24 (And.intro h8 (And.intro h19 (And.intro h10 h26)))))
  replace G : True → Geo X := fun _ => G
  replace hTl : True → Tl X V bS bL bF bC r M := fun _ => hTl
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X t8 M := fun _ => hTr
  replace hat : True → AllocAt X.env.alloc M g (bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) := fun _ => hat
  replace hH0 : True → Heap X (bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkS 22 X.ls) M := fun _ => hH0
  replace hcC : True → KeccakClaimAtH M (X.at_ 0x128) V.cl bC := fun _ => hcC
  replace hEO : True → _ := fun _ => hEO
  replace hEL : True → _ := fun _ => hEL
  replace hK : True → _ := fun _ => hK
  replace hown := fun (_ : True) => hown
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1712] with [hL] using [hO t8 X.bs V.cl bC v
    (bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkS 22 X.ls)]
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
  · have h := hcC trivial
    unfold KeccakClaimAtH Ctx.at_ at h
    with_reducible exact h
  · have t : (X.sp + 296#64).toNat = X.sp.toNat + 296 := (G trivial).at (by omega)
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
  · simp only [Open.vecPtrAt, updReg_apply, reduceCtorEq, ite_false, Tactic.rf, sp296,
      GenF.Layouts.KeccakClaim.point, GenF.Layouts.Vec.ptr]
    exact (hfb trivial).1
  · simp only [Open.vecPtrAt, updReg_apply, reduceCtorEq, ite_false, Tactic.rf, sp296,
      GenF.Layouts.KeccakClaim.weights, GenF.Layouts.Vec.ptr]
    exact (hfb trivial).2.1
  · rw [e88]; exact hq.2.2
  · rw [e88, hSz.1]; omega
  · unfold Open.tailOf; rw [e88, hSz.1]; omega
  · unfold Open.tailOf; rw [e88, hSz.1, show X.ls - 3 - (X.ls - 4) = 1 by omega]; decide
  · rw [(hPR _ (by rfs) (by rfs) (by rfs)).2, slotBits_eq hd12]
    decide
  · obtain ⟨⟨h, ha, hh⟩, -⟩ := hH0 trivial
    refine ⟨h, ?_, fun b hb => absurd hb List.not_mem_nil, hh⟩
    with_reducible exact ha
  · intro fr st r' m' hs hacc
    rw [(hPR _ (by rfs) (by rfs) (by rfs)).1] at hs
    unfold Open.openFail at hs
    rw [(hPR _ (by rfs) (by rfs) (by rfs)).2] at hs
    refine hst fr st r' m' ⟨hs.1, ?_⟩ hacc
    rcases hs.2 with h | h
    · exact .inl (noRoom_k (G trivial) hq (vkS23_eq X.ls) h)
    · exact .inr (fail_is (hK trivial) hsc h)
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    exact k _ _ (post845 (G trivial) (hTl trivial) hRO (hK trivial) hsc (hH0 trivial) (hTr trivial) (hEO trivial)
      s40 s38 (hEL trivial) h25
      (fun x hx => hret1_14 x fun hw => hx (ow_of (G trivial) (by rfs) (by rfs; rfl) (by rfs) hw))
      hret1_17 hA' hr hm (by rfs; rfl) (by rfs) (hPR _ (by rfs) (by rfs) (by rfs)).2 (by rfs; rfl)
      (by rfs; rw [hseg]; rfl)
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))

/-! ## Labels 856 to 865: the niche test, the row copied -/

/-- **`E`s copied byte by byte**: the `16 n` bytes from `src` at `dst`, both aligned, hold the `E`s `src` held. -/
theorem es_copy {m m' : MachineState} {dst src : Word} {es : List (Word × Word)} (h : EListAtH m src es)
    (hd : dst.toNat % 8 = 0) (hs : src.toNat % 8 = 0) (hdn : dst.toNat + 16 * es.length < 2 ^ 64)
    (hc : ∀ k, k < 16 * es.length → m'.getByte (dst + BitVec.ofNat 64 k) = m.getByte (src + BitVec.ofNat 64 k)) :
    EListAtH m' dst es := by
  have hsn := h.1
  simp only [GenF.Layouts.E.byteSize] at hsn
  refine ⟨by simp only [GenF.Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  have w : ∀ o, o % 8 = 0 → o + 8 ≤ 16 →
      m'.getMem (dst + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) + BitVec.ofNat 64 o) =
        m.getMem (src + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) + BitVec.ofNat 64 o) := fun o h8 h16 => by
    simp only [GenF.Layouts.E.byteSize]
    refine Proof.Transcript.getMem_of_bytes ?_ ?_ fun t ht => ?_
    · rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)]; omega
    · rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)]; omega
    · simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact hc _ (by omega)
  obtain ⟨h0, h1⟩ := h.2 k hk
  exact ⟨(w _ (by decide) (by decide)).trans h0, (w _ (by decide) (by decide)).trans h1⟩

/-- **Label 866, the row copied**: the inputs' `open` passed, its slot's `Vec` in `x19`, `0x88`, `x8` (`bIs`), the
row at `0x1c0`, the value at `0x9d8`; the outputs' `Vec` and word, `low`, `x25`, `x22`, `x24`. -/
def P866 (X : Ctx) (V : Vals) (t7 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO bLow bIs low v t8 is t9, Tl X V bS bL bF bC r M ∧ RunO X V t7 ∧
    Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7 ∧
    (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8) ∧
    (Model.openRust X.shape V.cl 0 X.shape.segments v).run t8 = some (is, t9) ∧
    Heap X (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkS 23 X.ls) M ∧ Tr X t9 M ∧
    EVecW M (M.getMem (X.at_ 0x50)) (M.getMem (X.at_ 0x30)) (M.getMem (X.at_ 0x28)) (X.inst ++ V.os.1) bO ∧
    M.getMem (X.at_ 0x40) = (Model.limbs V.w).1 ∧ M.getMem (X.at_ 0x38) = (Model.limbs V.w).2 ∧
    EVecW M (r .x18) (M.getMem (X.at_ 0x80)) (r .x21) low bLow ∧
    EVecW M (r .x19) (M.getMem (X.at_ 0x88)) (r .x8) is.1 bIs ∧ ES M (X.at_ 0x1c0) is.2.1 ∧
    EAtH M (X.at_ 0x9d8) (Model.limbs is.2.2) ∧ r .x25 = M.getMem (X.at_ 0x138) ∧ r .x22 = X.tr ∧ r .x24 = 12#64

/-- A word of the frame at or above `lo'`, past the stores `os` and the range `[lo, hi)`, is not written. -/
theorem iw_not {X : Ctx} (G : Geo X) {os : List Nat} {lo hi lo' : Nat} (hos : ∀ o ∈ os, o + 8 ≤ lo')
    (hr : hi ≤ lo') {w : Word} (h1 : X.sp.toNat + lo' ≤ w.toNat) (h2 : w.toNat < X.sp.toNat + 0xa50) :
    ¬ IW X os lo hi w := by
  have hsp := G.sp
  have hlo := G.lo
  rintro (⟨o, ho, rfl⟩ | ⟨h3, h4⟩ | (⟨h3, h4⟩ | h))
  · have := hos o ho
    have := G.at (o := o) (by omega)
    omega
  · omega
  · omega
  · exact h

/-- `memcpy(sp + 0x1c0, sp + 0x5d8, 0x400)`'s write set. -/
theorem mc_iw {X : Ctx} (G : Geo X) {a : Word}
    (h : StackW X.env X.sp (fun a => (X.sp + 448#64).toNat / 8 * 8 ≤ a.toNat ∧
      a.toNat < (X.sp + 448#64).toNat + (1024#64).toNat) a) : IW X [] 0x1c0 0x5c0 a := by
  have t : (X.sp + 448#64).toNat = X.sp.toNat + 448 := G.at (by norm_num)
  have hal := G.al
  have hsp := G.sp
  rcases h with h | ⟨h1, h2⟩
  · exact .inr (.inr (.inl h))
  · rw [t] at h1 h2
    exact .inr (.inl ⟨by omega, by simp only [show (1024#64 : Word).toNat = 1024 from rfl] at h2; omega⟩)

/-- **Label 866 from `memcpy`'s return.** -/
theorem post856 {X : Ctx} (G : Geo X) {V : Vals} {t7 t8 t9 : Model.TState} {low : List E} {v : E}
    {is : List E × List E × E} {r r' : Reg → Word} {M M1 m1 : MachineState}
    {bS bL bF bC bO bLow bIs : List Hole} (hTl : Tl X V bS bL bF bC r M) (hRO : RunO X V t7)
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (hsc : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8))
    (hrun : (Model.openRust X.shape V.cl 0 X.shape.segments v).run t8 = some (is, t9))
    (hH : Heap X (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkS 23 X.ls) M) (hTr : Tr X t9 M)
    (hEO : EVecW M (M.getMem (X.at_ 0x50)) (M.getMem (X.at_ 0x30)) (M.getMem (X.at_ 0x28)) (X.inst ++ V.os.1) bO)
    (s40 : M.getMem (X.at_ 0x40) = (Model.limbs V.w).1) (s38 : M.getMem (X.at_ 0x38) = (Model.limbs V.w).2)
    (hEL : EVecW M (r .x18) (M.getMem (X.at_ 0x80)) (r .x21) low bLow) (h25 : r .x25 = M.getMem (X.at_ 0x138))
    (hEI : EVecAtH M (X.at_ 0x5c0) (is.1.map Model.limbs) bIs)
    (hrow : EListAtH M (X.at_ 0x5d8) (is.2.1.map Model.limbs))
    (hval : EAtH M (X.at_ 0x9d8) (Model.limbs is.2.2))
    (hk1 : FrameW (IW X [0x88] 0 0) M M1) (h88 : M1.getMem (X.at_ 0x88) = M.getMem (X.at_ 0x5c8))
    (hk2 : FrameW (IW X [] 0x1c0 0x5c0) M1 m1)
    (hby : ∀ k, k < 1024 → m1.getByte (X.at_ 0x1c0 + BitVec.ofNat 64 k) = M1.getByte (X.at_ 0x5d8 + BitVec.ofNat 64 k))
    (hc : m1.code = M.code) (e2 : r' .x2 = X.sp) (e8 : r' .x8 = M.getMem (X.at_ 0x5d0)) (e9 : r' .x9 = r .x9)
    (e18 : r' .x18 = r .x18) (e19 : r' .x19 = M.getMem (X.at_ 0x5c0)) (e20 : r' .x20 = r .x20)
    (e21 : r' .x21 = r .x21) (e22 : r' .x22 = X.tr) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = 12#64)
    (e25 : r' .x25 = r .x25) (e27 : r' .x27 = r .x27) : P866 X V t7 r' m1 := by
  have hsp := G.sp
  have hlo := G.lo
  have hal := G.al
  have hk : FrameW (IW X [0x88] 0x1c0 0x5c0) M m1 := by
    refine (hk1.mono fun a h => ?_).trans hk2 fun a h => ?_
    · rcases h with h | ⟨h1, h2⟩ | h
      · exact .inl h
      · omega
      · exact .inr (.inr h)
    · rcases h with ⟨o, ho, -⟩ | h | h
      · simp at ho
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  have sk : ∀ o, o < 0xa50 → o ≠ 0x88 → (o + 8 ≤ 0x1c0 ∨ 0x5c0 ≤ o) → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h1 h2 => hk _ (iw_slot G ho (by simp; omega) h2)
  have nB := iw_nB G (by simp) hH hk
  have hFr' : Fr X r' m1 := Fr.keep_gen G hTl.1 hk (fun a h => iw_wr G (by simp) (by norm_num) h) hc e2
  have hTl' := hTl.keepO G hFr' (fun o h1 h3 _ _ h88 => sk o (by omega) h88 (.inl (by omega)))
    (fun c hc => nB c (by
      simp only [List.mem_append] at hc ⊢
      rcases hc with ((h | h) | h) | h <;> simp only [h, true_or, or_true])) e9 e20 e23 e27
  have hl := (open_length hrun).2
  have hI := evecW_of hEI
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Drops.at_add, Nat.add_zero,
    Nat.reduceAdd] at hI
  have hrow1 : EListAtH M1 (X.at_ 0x5d8) (is.2.1.map Model.limbs) := by
    refine elist_frame hrow hk1 fun w h1 h2 => iw_not G (lo' := 0x5d8) (by simp) (by norm_num) ?_ ?_
    · rw [G.at (by norm_num)] at h1; omega
    · rw [G.at (by norm_num), List.length_map, hl] at h2; omega
  have t1 := G.at (o := 0x1c0) (by norm_num)
  have t2 := G.at (o := 0x5d8) (by norm_num)
  have hrow' : ES m1 (X.at_ 0x1c0) is.2.1 :=
    es_copy hrow1 (by omega) (by omega) (by rw [List.length_map, hl]; have := G.hi; omega)
      fun k hk => hby k (by rw [List.length_map, hl] at hk; omega)
  obtain ⟨hv0, hv1⟩ := hval
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, Drops.at_add, Nat.add_zero, Nat.reduceAdd] at hv0 hv1
  refine ⟨bS, bL, bF, bC, bO, bLow, bIs, low, v, t8, is, t9, hTl', hRO, hK, hsc, hrun, iw_heap G (by simp) hH hk,
    iw_tr G (by simp) (by norm_num) hTr hk, ?_, (sk _ (by norm_num) (by norm_num) (by omega)).trans s40,
    (sk _ (by norm_num) (by norm_num) (by omega)).trans s38, ?_, ?_, hrow', ?_,
    by rw [e25, h25, sk _ (by norm_num) (by norm_num) (by omega)], e22, e24⟩
  · rw [sk 0x50 (by norm_num) (by norm_num) (by omega), sk 0x30 (by norm_num) (by norm_num) (by omega),
      sk 0x28 (by norm_num) (by norm_num) (by omega)]
    exact evecW_move hEO fun c hc => nB c (by simp [hc])
  · rw [e18, e21, sk 0x80 (by norm_num) (by norm_num) (by omega)]
    exact evecW_move hEL fun c hc => nB c (by simp [hc])
  · rw [e19, e8, (hk2 _ (iw_slot G (by norm_num) (by simp) (.inl (by norm_num)))).trans h88]
    exact evecW_move hI fun c hc => nB c (by simp [hc])
  · refine ⟨?_, ?_⟩ <;>
      simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, Drops.at_add, Nat.add_zero, Nat.reduceAdd]
    · rw [sk _ (by norm_num) (by norm_num) (by omega)]; exact hv0
    · rw [sk _ (by norm_num) (by norm_num) (by omega)]; exact hv1

set_option maxHeartbeats 3530000 in -- one executor run over both arms of the niche test and a call
set_option rv_sym.heap true in
/-- **Labels 856 to 865**: the niche test (its `Err` to 1042), the slot's pointer to `0x88`, the row copied to
`0x1c0` (`memcpy`); to its return (`P866`). -/
theorem b856 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t7 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hP : P856 X V t7 r M) (k1 : ∀ r' M', E1042 X r' M' → AtO p i Q ret X.top rest 2084 r' M')
    (k : ∀ r' M', P866 X V t7 r' M' → AtO p i Q ret X.top rest 1732 r' M') :
    AtO p i Q ret X.top rest 1712 r M := by
  have G := Geo.of he F hE
  subst he
  obtain ⟨bS, bL, bF, bC, bO, bLow, low, v, t8, hTl, hRO, hK, hsc, hEO, s40, s38, hEL, h25, h22, h24, h26, hm⟩ := hP
  have hp := F.hp
  have hL := F.hL
  have hFr := hTl.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := F.win.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have h2 : r .x2 = X.sp := hFr.2.1
  have h2' := h2
  have hd := Ctx.depth12 hFr.1
  rcases hrun : (Model.openRust X.shape V.cl 0 X.shape.segments v).run t8 with _ | ⟨⟨is, t9⟩⟩ <;> rw [hrun] at hm
  · obtain ⟨hH, h0⟩ := hm
    have hMN := mnone_is hd hK hsc hrun
    have h0' : M.getMem (X.sp + 1472#64) = 18446744073709551615#64 := h0
    have hR := And.intro h2 h26
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [2084, 1720]
    · refine k1 _ _ ⟨bS, bL, bF, bC, bO, bLow, ebase_of (hTl.regs ((Tactic.rf_get_x2 ..).trans h2'.symm)
        (Tactic.rf_get_x9 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x27 ..)) hMN, hH,
        drops_of hTl, ?_, evecW_eb hEO, (Tactic.rf_get_x20 ..).trans hTl.2.2.2.2.2.2.2.2.2.1,
        (Tactic.rf_get_x9 ..).trans hTl.2.2.2.2.2.2.2.2.2.2.1⟩
      simp only [Tactic.rf_get_x18]; exact evecW_eb hEL
    · exact absurd h0' hc
  · obtain ⟨bIs, hH, hTr, h0, hEI, hrow, hval⟩ := hm
    have h0' : M.getMem (X.sp + 1472#64) ≠ 18446744073709551615#64 := h0
    have hMc := F.hMc
    have hroom : X.env.stackLimit.toNat + 0xa50 + n.memcpy ≤ X.top.toNat := F.room _ (by simp [Needs.all])
    have hR := And.intro h2 h26
    replace hTl : True → _ := fun _ => hTl
    replace hH : True → _ := fun _ => hH
    replace hTr : True → _ := fun _ => hTr
    replace hEO : True → _ := fun _ => hEO
    replace hEL : True → _ := fun _ => hEL
    replace hEI : True → _ := fun _ => hEI
    replace hrow : True → _ := fun _ => hrow
    replace hval : True → _ := fun _ => hval
    replace hK : True → _ := fun _ => hK
    replace G : True → Geo X := fun _ => G
    have hE' : True → Entry X need ret := fun _ => hE
    clear hE
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [2084, 1732] with [hL] using [hMc]
    · exact absurd hc h0'
    · have hk1 : FrameW (IW X [0x88] 0 0) M (M.setMem (X.sp + 136#64) (M.getMem (X.sp + 1480#64))) :=
        (FrameW.refl _ M).setMem (.inl ⟨0x88, by simp, rfl⟩)
      exact X.env.static_frame M _ (fun a h1 h2 => hk1 a fun h => by
        have := (iw_wr (G trivial) (by simp) (by norm_num) h).2.2; omega) (hTl trivial).1.2.2.2.2.1
    · have h := readOk_frame (G trivial) (o := 0x5d8) (k := 1024) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) F.win
      exact h
    · have hk1 : FrameW (IW X [0x88] 0 0) M (M.setMem (X.sp + 136#64) (M.getMem (X.sp + 1480#64))) :=
        (FrameW.refl _ M).setMem (.inl ⟨0x88, by simp, rfl⟩)
      have hk2 : FrameW (IW X [] 0x1c0 0x5c0) (M.setMem (X.sp + 136#64) (M.getMem (X.sp + 1480#64))) m1 :=
        fun a ha => hret1_14 a fun h => ha (mc_iw (G trivial) h)
      have hby : ∀ k, k < 1024 → m1.getByte (X.at_ 0x1c0 + BitVec.ofNat 64 k) =
          (M.setMem (X.sp + 136#64) (M.getMem (X.sp + 1480#64))).getByte (X.at_ 0x5d8 + BitVec.ofNat 64 k) :=
        fun k hk => hret1_16 k (by simp only [BitVec.toNat_ofNat]; omega)
      have hc1 : m1.code = M.code := by rw [hret1_18]; simp only [MachineState.code_setMem]
      refine k _ _ (post856 (G trivial) (hTl trivial) hRO (hK trivial) hsc hrun (hH trivial) (hTr trivial)
        (hEO trivial) s40 s38 (hEL trivial) h25 (hEI trivial) (hrow trivial) (hval trivial) hk1
        MachineState.getMem_setMem_eq hk2 hby hc1 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
        ((Tactic.rf_get_x22 ..).trans h22) (Tactic.rf_get_x23 ..) ((Tactic.rf_get_x24 ..).trans h24)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..))

/-! ## Labels 866 to 875: the value, `next_scalars(64)` -/

/-- **Label 876, `next_scalars(64)` returned**: label 866's facts but the heap and the transcript, the value's low
limb at `0x10` and its high limb in `x26`; where the Model has the slices, their `Vec` at `0x5c0` (`bSl`, new, its
capacity `collectCap 64`), the transcript at its state; where it has none, the niche at `0x5c0`. -/
def P876 (X : Ctx) (V : Vals) (t7 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO bLow bIs low v t8 is t9, Tl X V bS bL bF bC r M ∧ RunO X V t7 ∧
    Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7 ∧
    (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8) ∧
    (Model.openRust X.shape V.cl 0 X.shape.segments v).run t8 = some (is, t9) ∧
    EVecW M (M.getMem (X.at_ 0x50)) (M.getMem (X.at_ 0x30)) (M.getMem (X.at_ 0x28)) (X.inst ++ V.os.1) bO ∧
    M.getMem (X.at_ 0x40) = (Model.limbs V.w).1 ∧ M.getMem (X.at_ 0x38) = (Model.limbs V.w).2 ∧
    EVecW M (r .x18) (M.getMem (X.at_ 0x80)) (r .x21) low bLow ∧
    EVecW M (r .x19) (M.getMem (X.at_ 0x88)) (r .x8) is.1 bIs ∧ ES M (X.at_ 0x1c0) is.2.1 ∧
    M.getMem (X.at_ 0x10) = (Model.limbs is.2.2).1 ∧ r .x26 = (Model.limbs is.2.2).2 ∧
    r .x25 = M.getMem (X.at_ 0x138) ∧ r .x22 = X.tr ∧
    match (Model.TM.nextScalars 64).run t9 with
    | some (sl, t10) => ∃ bSl, Heap X (bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkS 24 X.ls) M ∧
        Tr X t10 M ∧ EVecAtH M (X.at_ 0x5c0) (sl.map Model.limbs) bSl ∧
        M.getMem (X.at_ 0x5c0) = BitVec.ofNat 64 (collectCap 64)
    | none => Heap X (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧
        M.getMem (X.at_ 0x5c0) = 18446744073709551615#64

/-- A word of the frame below the slot `sp + 0x5c0` is not in a transcript callee's write set. -/
theorem ow_not {X : Ctx} (G : Geo X) {lv : List Hole} {w : Word} (h1 : X.sp.toNat ≤ w.toNat)
    (h2 : w.toNat < X.sp.toNat + 0x5c0) : ¬ OW X lv w := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  have hhi := G.hi
  rintro (h | ⟨h3, h4⟩ | ⟨h3, h4⟩)
  · rcases h with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, -⟩
    · omega
    · exact h.elim
    · omega
    · omega
  · omega
  · simp only [GenF.Layouts.Transcript.byteSize] at h4; omega

/-- **Label 876 from `next_scalars`' return.** -/
theorem post866 {X : Ctx} (G : Geo X) {V : Vals} {t7 t8 t9 : Model.TState} {low : List E} {v : E}
    {is : List E × List E × E} {r r' : Reg → Word} {M M1 m1 : MachineState}
    {bS bL bF bC bO bLow bIs : List Hole} {h' : LHeap} {live' : List Hole} (hTl : Tl X V bS bL bF bC r M)
    (hRO : RunO X V t7) (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (hsc : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8))
    (hrun : (Model.openRust X.shape V.cl 0 X.shape.segments v).run t8 = some (is, t9))
    (hH : Heap X (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkS 23 X.ls) M) (hTr : Tr X t9 M)
    (hEO : EVecW M (M.getMem (X.at_ 0x50)) (M.getMem (X.at_ 0x30)) (M.getMem (X.at_ 0x28)) (X.inst ++ V.os.1) bO)
    (s40 : M.getMem (X.at_ 0x40) = (Model.limbs V.w).1) (s38 : M.getMem (X.at_ 0x38) = (Model.limbs V.w).2)
    (hEL : EVecW M (r .x18) (M.getMem (X.at_ 0x80)) (r .x21) low bLow)
    (hEI : EVecW M (r .x19) (M.getMem (X.at_ 0x88)) (r .x8) is.1 bIs) (hrow : ES M (X.at_ 0x1c0) is.2.1)
    (hval : EAtH M (X.at_ 0x9d8) (Model.limbs is.2.2)) (h25 : r .x25 = M.getMem (X.at_ 0x138))
    (hk1 : FrameW (IW X [0x10] 0 0) M M1) (h10 : M1.getMem (X.at_ 0x10) = M.getMem (X.at_ 0x9d8))
    (hc1 : M1.code = M.code)
    (hk : FrameW (OW X (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) M1 m1) (hc : m1.code = M1.code)
    (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkS 23 X.ls) (collectP 64) live')
    (hm : match (Model.TM.nextScalars 64).run t9 with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) ∧
          (∀ b ∈ bufs, b ∉ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) ∧
          ResultVecEAt m1 (X.at_ 0x5c0) (some (vs.map Model.limbs)) bufs ∧
          m1.getMem (X.at_ 0x5c0 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap 64) ∧
          TranscriptAtH X.env m1 X.tr t' X.bs ∧ proofAddr m1 X.tr = proofAddr M1 X.tr
      | none => live'.Perm (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) ∧
          ResultVecEAt m1 (X.at_ 0x5c0) none [] ∧
          m1.getMem (X.at_ 0x5c0 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
            BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧ ¬ nextScalarsFail 64 t9)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = r .x18)
    (e19 : r' .x19 = r .x19) (e20 : r' .x20 = r .x20) (e21 : r' .x21 = r .x21) (e22 : r' .x22 = X.tr)
    (e23 : r' .x23 = r .x23) (e25 : r' .x25 = r .x25) (e26 : r' .x26 = M.getMem (X.at_ 0x9e0))
    (e27 : r' .x27 = r .x27) : P876 X V t7 r' m1 := by
  have hsp := G.sp
  have hlo := G.lo
  have hH1 := iw_heap G (by simp) hH hk1
  have hTr1 := iw_tr G (by simp) (by norm_num) hTr hk1
  have hFr1 : Fr X r M1 := Fr.keep_gen G hTl.1 hk1 (fun a h => iw_wr G (by simp) (by norm_num) h) hc1 hTl.1.2.1
  obtain ⟨hFr', sk2, nB2⟩ := ow_keep G hFr1 hH1 hk hc e2
  have nB1 := iw_nB G (by simp) hH hk1
  have sk : ∀ o, o + 8 ≤ 0x5c0 → o ≠ 0x10 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h h' =>
    (sk2 o h).trans (hk1 _ (iw_slot G (by omega) (by simp; omega) (.inr (Nat.zero_le _))))
  have nB : ∀ c ∈ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live, ∀ x : Word, c.addr ≤ x.toNat →
      x.toNat < c.stop → m1.getMem x = M.getMem x := fun c hc x h1 h2 =>
    (nB2 c hc x h1 h2).trans (nB1 c hc x h1 h2)
  have hTl' := hTl.keepO G hFr' (fun o h1 h3 _ _ _ => sk o (by omega) (by omega))
    (fun c hc => nB c (by
      simp only [List.mem_append] at hc ⊢
      rcases hc with ((h | h) | h) | h <;> simp only [h, true_or, or_true])) e9 e20 e23 e27
  have hkk : FrameW (fun a => IW X [0x10] 0 0 a ∨ OW X (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) a)
      M m1 := fun a ha => (hk a fun h => ha (.inr h)).trans (hk1 a fun h => ha (.inl h))
  have hl := (open_length hrun).2
  have hrow' : ES m1 (X.at_ 0x1c0) is.2.1 := by
    refine elist_frame hrow hkk fun w h1 h2 => ?_
    rw [G.at (by norm_num)] at h1
    rw [G.at (by norm_num), List.length_map, hl] at h2
    rintro (h | h)
    · exact iw_not G (lo' := 0x1c0) (by simp) (by norm_num) (by omega) (by omega) h
    · exact ow_not G (by omega) (by omega) h
  obtain ⟨hv0, hv1⟩ := hval
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, Drops.at_add, Nat.add_zero, Nat.reduceAdd] at hv0 hv1
  refine ⟨bS, bL, bF, bC, bO, bLow, bIs, low, v, t8, is, t9, hTl', hRO, hK, hsc, hrun, ?_,
    (sk _ (by norm_num) (by norm_num)).trans s40, (sk _ (by norm_num) (by norm_num)).trans s38, ?_, ?_, hrow',
    by rw [sk2 _ (by norm_num), h10, hv0], e26.trans hv1, by rw [e25, h25, sk _ (by norm_num) (by norm_num)],
    e22, ?_⟩
  · rw [sk 0x50 (by norm_num) (by norm_num), sk 0x30 (by norm_num) (by norm_num),
      sk 0x28 (by norm_num) (by norm_num)]
    exact evecW_move hEO fun c hc => nB c (by simp [hc])
  · rw [e18, e21, sk 0x80 (by norm_num) (by norm_num)]
    exact evecW_move hEL fun c hc => nB c (by simp [hc])
  · rw [e19, e8, sk 0x88 (by norm_num) (by norm_num)]
    exact evecW_move hEI fun c hc => nB c (by simp [hc])
  have f1 := vkS24_eq X.ls
  have f2 := vkS_le 24 X.ls
  have f3 : nsP 64 = collectP 64 := rfl
  rcases hns : (Model.TM.nextScalars 64).run t9 with _ | ⟨⟨sl, t10⟩⟩ <;> rw [hns] at hm
  · obtain ⟨hp, ⟨-, h0⟩, -⟩ := hm
    have hp' : live'.Perm ([] ++ (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) := by simpa using hp
    have := heap_open G hH1 hA' hr hp' (by simp) hk
    refine ⟨by simpa using this.mono (by omega), ?_⟩
    simpa [GenF.Layouts.ResultVecE.tagOffset, GenF.Layouts.ResultVecE.Err.tag] using h0
  · obtain ⟨bufs, hp, hfr, hev, hcap, hT', hq'⟩ := hm
    refine ⟨bufs, ?_, ⟨hT', hq'.trans hTr1.2⟩, hev, by simpa [GenF.Layouts.Vec.cap] using hcap⟩
    have := heap_open G hH1 hA' hr hp hfr hk
    simpa only [List.append_assoc] using this.mono (by omega)

set_option rv_sym.heap true in
/-- **Labels 866 to 875**: the value's limbs (the low one to `0x10`), `next_scalars(64)`; to its return
(`P876`). -/
theorem b866 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t7 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hP : P866 X V t7 r M) (k : ∀ r' M', P876 X V t7 r' M' → AtO p i Q ret X.top rest 1752 r' M') :
    AtO p i Q ret X.top rest 1732 r M := by
  have G := Geo.of he F hE
  subst he
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, low, v, t8, is, t9, hTl, hRO, hK, hsc, hrun, hH, hTr, hEO, s40, s38, hEL,
    hEI, hrow, hval, h25, h22, h24⟩ := hP
  have hFr := hTl.1
  have hH0 := hH
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hN := F.hN
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := F.win.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.nextScalars ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have hl := X.env.layout
  have hal := F.al
  obtain ⟨t5, t6, hRL, -⟩ := id hRO
  have hq := RunL.req G hRL
  have hk1 : FrameW (IW X [0x10] 0 0) M (M.setMem (X.sp + 16#64) (M.getMem (X.sp + 2520#64))) :=
    (FrameW.refl _ M).setMem (.inl ⟨0x10, by simp, rfl⟩)
  have hH1 := iw_heap G (by simp) hH0 hk1
  have hTr1 := iw_tr G (by simp) (by norm_num) hTr hk1
  have hts : True → TranscSlotPre X.env (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) X.bs X.sp X.tr
      (X.sp + 1472#64) 24 t9 (M.setMem (X.sp + 16#64) (M.getMem (X.sp + 2520#64))) := fun _ => tslotK G hTr1
    (live := bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) (fun b hb => List.mem_append_right _ hb)
    (off := 0x5c0) (n := 24) (by norm_num) (by norm_num) (by norm_num)
  have hpa : proofAddr (M.setMem (X.sp + 16#64) (M.getMem (X.sp + 2520#64))) X.tr = M.getMem (X.tr + 328#64) := by
    unfold proofAddr
    simp only [GenF.Layouts.Transcript.proof]
    refine hk1 _ ?_
    have t : (X.tr + BitVec.ofNat 64 328).toNat = X.tr.toNat + 328 := toNat_add_lt (by have := tr_ge G; omega)
    have t0 := G.at (o := 0x10) (by norm_num)
    have := tr_ge G
    rintro (⟨o, ho, e⟩ | ⟨h1, h3⟩ | (⟨h1, h3⟩ | h))
    · simp only [List.mem_singleton] at ho
      subst ho
      have := congrArg BitVec.toNat e
      omega
    · omega
    · omega
    · exact h
  have hR := And.intro h2 h22
  replace G : True → Geo X := fun _ => G
  replace hTl : True → _ := fun _ => hTl
  replace hTr : True → _ := fun _ => hTr
  replace hH0 : True → _ := fun _ => hH0
  replace hH1 : True → _ := fun _ => hH1
  replace hk1 : True → _ := fun _ => hk1
  replace hat : True → _ := fun _ => hat
  replace hEO : True → _ := fun _ => hEO
  replace hEL : True → _ := fun _ => hEL
  replace hEI : True → _ := fun _ => hEI
  replace hrow : True → _ := fun _ => hrow
  replace hval : True → _ := fun _ => hval
  replace hK : True → _ := fun _ => hK
  clear hFr
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1752] with [hL] using [hN t9 X.bs (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) []
    (X.τ + vkS 23 X.ls)]
  · exact X.env.static_frame M _ (fun a h1 h2 => hk1 trivial a fun h => by
      have := (iw_wr (G trivial) (by simp) (by norm_num) h).2.2; omega) (hTl trivial).1.2.2.2.2.1
  · exact (hts trivial).1
  · exact (hts trivial).2.1.1
  · have h := (hts trivial).2.1.2.2.1
    rw [hpa] at h
    exact h
  · exact (hts trivial).2.1.2.2.2
  · exact (hts trivial).2.2.1
  · have h := (hts trivial).2.2.2.1
    rw [hpa] at h
    exact h
  · exact (hts trivial).2.2.2.2.2.2.1
  · have h := (hts trivial).2.2.2.2.2.2.2.2.1
    rw [hpa] at h
    exact h
  · exact (hts trivial).2.2.2.2.2.2.2.2.2
  · obtain ⟨⟨h, ha, hh⟩, -⟩ := hH1 trivial
    exact ⟨h, ha, by simp, hh⟩
  · intro fr st r' m' hs hacc
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, show (64#64 : Word).toNat = 64 from rfl] at hs
    refine hst fr st r' m' ⟨hs.1, ?_⟩ hacc
    rcases hs.2 with h | h
    · exact .inl (noRoom_k (G trivial) hq (vkS24_eq X.ls) h)
    · exact .inr (fail_ns (hK trivial) hsc hrun h)
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    simp only [show (64#64 : Word).toNat = 64 from rfl] at hr hm
    refine k _ _ (post866 (G trivial) (hTl trivial) hRO (hK trivial) hsc hrun (hH0 trivial) (hTr trivial)
      (hEO trivial) s40 s38 (hEL trivial) (hEI trivial) (hrow trivial) (hval trivial) h25 (hk1 trivial)
      MachineState.getMem_setMem_eq (by simp only [MachineState.code_setMem])
      (fun x hx => hret1_14 x fun hw => hx (ow_tr (G trivial) (k := GenF.Layouts.ResultVecE.byteSize) (by decide)
        (by rfs) (by rfs; rfl) (by rfs) hw))
      hret1_17 hA' hr hm (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))

/-! ## Labels 876 to 891: the niche test, the slices, the `checked` byte, `multilinear_eval`'s arguments -/

/-- **A nonempty `Vec<E>` whose buffer is a block in use lies below the frame**: apart from the slot at `0x5c0`. -/
theorem evecW_apart {X : Ctx} (G : Geo X) {M : MachineState} {g : LHeap} {lv : List Hole} {cap ptr len : Word}
    {es : List E} {b : List Hole} (hat : AllocAt X.env.alloc M g lv) (h : EVecW M cap ptr len es b)
    (hb : ∀ c ∈ b, c ∈ lv) (hne : 0 < es.length) :
    Apart (X.at_ 0x5c0) GenF.Layouts.ResultE.byteSize ptr (GenF.Layouts.E.byteSize * es.length) := by
  obtain ⟨-, hle, -, hB, -⟩ := h
  rcases hB with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
  · omega
  obtain ⟨-, hb2, -⟩ := block_heap hat (hb c (List.mem_singleton_self c))
  have hsz := le_alignSize (16 * cap.toNat)
  rw [← hcs] at hsz
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have t := G.at (o := 0x5c0) (by norm_num)
  unfold Apart
  simp only [GenF.Layouts.E.byteSize]
  right
  omega

/-- **`In` at label 892 or 1094**, from label 876's facts, the slices' `Vec` at `0x5c0`, the stores to `0x18`,
`0x20` (and `0x8`). -/
theorem in876 {X : Ctx} (G : Geo X) {V : Vals} {t7 t8 t9 t10 : Model.TState} {low : List E} {v : E}
    {is : List E × List E × E} {sl : List E} {r r' : Reg → Word} {M M' : MachineState}
    {bS bL bF bC bO bLow bIs bSl : List Hole} (hTl : Tl X V bS bL bF bC r M) (hRO : RunO X V t7)
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (hsc : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8))
    (hrun : (Model.openRust X.shape V.cl 0 X.shape.segments v).run t8 = some (is, t9))
    (hns : (Model.TM.nextScalars 64).run t9 = some (sl, t10))
    (hEO : EVecW M (M.getMem (X.at_ 0x50)) (M.getMem (X.at_ 0x30)) (M.getMem (X.at_ 0x28)) (X.inst ++ V.os.1) bO)
    (s40 : M.getMem (X.at_ 0x40) = (Model.limbs V.w).1) (s38 : M.getMem (X.at_ 0x38) = (Model.limbs V.w).2)
    (hEL : EVecW M (r .x18) (M.getMem (X.at_ 0x80)) (r .x21) low bLow)
    (hEI : EVecW M (r .x19) (M.getMem (X.at_ 0x88)) (r .x8) is.1 bIs) (hrow : ES M (X.at_ 0x1c0) is.2.1)
    (s10 : M.getMem (X.at_ 0x10) = (Model.limbs is.2.2).1)
    (hH : Heap X (bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkS 24 X.ls) M) (hTr : Tr X t10 M)
    (hES : EVecAtH M (X.at_ 0x5c0) (sl.map Model.limbs) bSl)
    (hk : FrameW (IW X [0x18, 0x20, 0x8] 0 0) M M') (hc : M'.code = M.code)
    (s18 : M'.getMem (X.at_ 0x18) = M.getMem (X.at_ 0x5d0)) (s20 : M'.getMem (X.at_ 0x20) = M.getMem (X.at_ 0x5c8))
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = r .x18)
    (e19 : r' .x19 = r .x19) (e20 : r' .x20 = r .x20) (e21 : r' .x21 = r .x21) (e23 : r' .x23 = r .x23)
    (e24 : r' .x24 = M.getMem (X.at_ 0x5c0)) (e27 : r' .x27 = r .x27) :
    In X { V with low := low, v := v, is := is, sl := sl } (bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS)
      (vkS892 X.ls) t10 r' M' := by
  have hsp := G.sp
  have hlo := G.lo
  have sk : ∀ o, o < 0xa50 → o ≠ 0x18 → o ≠ 0x20 → o ≠ 0x8 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h1 h2 h3 => hk _ (iw_slot G ho (by simp; omega) (.inr (Nat.zero_le _)))
  have nB := iw_nB G (by simp) hH hk
  have hFr' : Fr X r' M' := Fr.keep_gen G hTl.1 hk (fun a h => iw_wr G (by simp) (by norm_num) h) hc e2
  have hTl' := hTl.keepO G hFr' (fun o h1 h3 _ _ _ => sk o (by omega) (by omega) (by omega) (by omega))
    (fun c hc => nB c (by
      simp only [List.mem_append] at hc ⊢
      rcases hc with ((h | h) | h) | h <;> simp only [h, true_or, or_true])) e9 e20 e23 e27
  have hd := Ctx.depth12 hTl.1.1
  have hl := (open_length hrun).2
  have hrow' : ES M' (X.at_ 0x1c0) is.2.1 := by
    refine elist_frame hrow hk fun w h1 h2 => iw_not G (lo' := 0x1c0) (by simp) (by norm_num) ?_ ?_
    · rw [G.at (by norm_num)] at h1; omega
    · rw [G.at (by norm_num), List.length_map, hl] at h2; omega
  have hSl := evecW_of hES
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Drops.at_add, Nat.add_zero,
    Nat.reduceAdd] at hSl
  refine ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl', rfl, iw_heap G (by simp) hH hk,
    (inputs_ok hd hRO hK hsc hrun hns).1, iw_tr G (by simp) (by norm_num) hTr hk, ?_,
    (sk _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans s40,
    (sk _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans s38, ?_, ?_, hrow', ?_,
    (sk _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans s10⟩
  · rw [sk 0x50 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      sk 0x30 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      sk 0x28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact evecW_move hEO fun c hc => nB c (by simp [hc])
  · rw [e18, e21, sk 0x80 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact evecW_move hEL fun c hc => nB c (by simp [hc])
  · rw [e19, e8, sk 0x88 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact evecW_move hEI fun c hc => nB c (by simp [hc])
  · rw [e24, s20, s18]
    exact evecW_move hSl fun c hc => nB c (by simp [hc])

/-- **`multilinear_eval`'s two tables apart from the slot**: `mu` (16) and `low` (4), blocks in use. -/
theorem apart892 {X : Ctx} (G : Geo X) {V : Vals} {bs : List Hole} {δ : Nat} {t10 : Model.TState}
    {r : Reg → Word} {M : MachineState} (h : In X V bs δ t10 r M) (h11 : r .x11 = r .x9)
    (h13 : r .x13 = M.getMem (X.at_ 0x80)) (hlow : 0 < V.low.length) :
    Apart (X.at_ 0x5c0) GenF.Layouts.ResultE.byteSize (r .x11) (GenF.Layouts.E.byteSize * V.cl.mu.length) ∧
      Apart (X.at_ 0x5c0) GenF.Layouts.ResultE.byteSize (r .x13) (GenF.Layouts.E.byteSize * V.low.length) := by
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl, rfl, ⟨⟨g, hat, -⟩, -⟩, -, -, -, -, -, hLow, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, ⟨bm, bp, bw, -, hmu, -, -, rfl⟩, hSz, -, e9, -⟩ := hTl
  have hm := evecW_of hmu
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.KeccakClaim.mu,
    Drops.at_add, Nat.add_zero, Nat.reduceAdd] at hm
  refine ⟨?_, ?_⟩
  · rw [h11, e9]
    exact evecW_apart G hat hm (fun c hc => by simp [hc]) (by rw [hSz.2.1]; norm_num)
  · rw [h13]
    exact evecW_apart G hat hLow (fun c hc => by simp [hc]) hlow

/-- **Label 892's cut** from `In` and the call's arguments. -/
theorem c892_of {X : Ctx} (G : Geo X) {V : Vals} {bs : List Hole} {t10 : Model.TState} {hi : Word}
    {r : Reg → Word} {M : MachineState} (hIn : In X V bs (vkS892 X.ls) t10 r M) (hck : t10.checked)
    (hCF : ContF X V t10) (h1 : r .x1 = hi) (s8 : M.getMem (X.at_ 0x8) = (Model.limbs V.is.2.2).2)
    (h10 : r .x10 = X.at_ 0x5c0) (h11 : r .x11 = r .x9) (h12 : r .x12 = r .x25)
    (h25 : r .x25 = M.getMem (X.at_ 0x138)) (h13 : r .x13 = M.getMem (X.at_ 0x80)) (h14 : r .x14 = r .x21)
    (hlow : 0 < V.low.length) : C892 X V t10 hi r M :=
  ⟨⟨bs, hIn⟩, hck, hCF, h1, s8, h10, h11, h12, h25, h13, h14, apart892 G hIn h11 h13 hlow⟩

/-- **The stores of labels 881, 882**: the slices' length to `0x18`, their pointer to `0x20`. -/
abbrev st881 (X : Ctx) (M : MachineState) (a b : Word) : MachineState :=
  (M.setMem (X.sp + 24#64) a).setMem (X.sp + 32#64) b

theorem st881_rd {X : Ctx} (G : Geo X) (M : MachineState) (a b c : Word) :
    (st881 X M a b).getMem (X.at_ 0x18) = a ∧ (st881 X M a b).getMem (X.at_ 0x20) = b ∧
      ((st881 X M a b).setMem (X.sp + 8#64) c).getMem (X.at_ 0x18) = a ∧
      ((st881 X M a b).setMem (X.sp + 8#64) c).getMem (X.at_ 0x20) = b ∧
      ((st881 X M a b).setMem (X.sp + 8#64) c).getMem (X.at_ 0x8) = c := by
  have nf : ∀ o o', o < 0xa50 → o' < 0xa50 → o ≠ o' → X.at_ o ≠ X.at_ o' :=
    fun o o' h1 h2 h3 => ne_toNat (by rw [G.at h1, G.at h2]; omega)
  have r18 : (st881 X M a b).getMem (X.at_ 0x18) = a := by
    show ((M.setMem (X.at_ 0x18) a).setMem (X.at_ 0x20) b).getMem (X.at_ 0x18) = a
    rw [MachineState.getMem_setMem_ne (nf _ _ (by norm_num) (by norm_num) (by norm_num))]
    exact MachineState.getMem_setMem_eq
  have r20 : (st881 X M a b).getMem (X.at_ 0x20) = b := MachineState.getMem_setMem_eq
  refine ⟨r18, r20, ?_, ?_, MachineState.getMem_setMem_eq⟩
  · rw [show X.sp + 8#64 = X.at_ 0x8 from rfl,
      MachineState.getMem_setMem_ne (nf _ _ (by norm_num) (by norm_num) (by norm_num)), r18]
  · rw [show X.sp + 8#64 = X.at_ 0x8 from rfl,
      MachineState.getMem_setMem_ne (nf _ _ (by norm_num) (by norm_num) (by norm_num)), r20]

theorem fw881 (X : Ctx) (M : MachineState) (a b c : Word) :
    FrameW (IW X [0x18, 0x20, 0x8] 0 0) M (st881 X M a b) ∧
      FrameW (IW X [0x18, 0x20, 0x8] 0 0) M ((st881 X M a b).setMem (X.sp + 8#64) c) := by
  have h := ((FrameW.refl (IW X [0x18, 0x20, 0x8] 0 0) M).setMem (v := a) (.inl ⟨0x18, by simp, rfl⟩)).setMem
    (v := b) (.inl ⟨0x20, by simp, rfl⟩)
  exact ⟨h, h.setMem (.inl ⟨0x8, by simp, rfl⟩)⟩

/-- **The transcript's `checked` byte read past the stores**: the branch at 884. -/
theorem ck884 {X : Ctx} (G : Geo X) {M : MachineState} (a b : Word) :
    (st881 X M a b).getByte (X.tr + 352#64) = M.getByte (X.tr + 352#64) := by
  have htr := tr_ge G
  have hsp := G.sp
  have hlo := G.lo
  have t : (X.tr + 352#64).toNat = X.tr.toNat + 352 := toNat_add_lt (by omega)
  have ta := toNat_alignToDword' (X.tr + 352#64)
  unfold MachineState.getByte
  have t1 : (X.sp + 32#64).toNat = X.sp.toNat + 32 := G.at (by norm_num)
  have t2 : (X.sp + 24#64).toNat = X.sp.toNat + 24 := G.at (by norm_num)
  rw [MachineState.getMem_setMem_ne (ne_toNat (by rw [ta, t1]; omega)),
    MachineState.getMem_setMem_ne (ne_toNat (by rw [ta, t2]; omega))]

set_option maxHeartbeats 3890000 in -- one executor run over both arms of the niche test, the `checked` branch
set_option rv_sym.heap true in
/-- **Labels 876 to 891**: the niche test (its `Err` to 1051), the slices' pointer and length to `0x20`, `0x18`,
the `checked` byte (unchecked to 1094), the value's high limb to `0x8` and `multilinear_eval`'s arguments; to the
call (`C892`). -/
theorem b876 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t7 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hP : P876 X V t7 r M)
    (k94 : ∀ V' t10 r' M', C1094 X V' t10 r' M' → AtO p i Q ret X.top rest 2188 r' M')
    (k92 : ∀ V' t10 r' M', C892 X V' t10 L.s40.hi r' M' → AtO p i Q ret X.top rest 1784 r' M')
    (k51 : ∀ r' M', E1051 X r' M' → AtO p i Q ret X.top rest 2102 r' M') :
    AtO p i Q ret X.top rest 1752 r M := by
  have G := Geo.of he F hE
  subst he
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, low, v, t8, is, t9, hTl, hRO, hK, hsc, hrun, hEO, s40, s38, hEL, hEI,
    hrow, s10, h26, h25, h22, hm⟩ := hP
  have hp := F.hp
  have hL := F.hL
  have hFr := hTl.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := F.win.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have h2 : r .x2 = X.sp := hFr.2.1
  have h2' := h2
  have hd := Ctx.depth12 hFr.1
  rcases hns : (Model.TM.nextScalars 64).run t9 with _ | ⟨⟨sl, t10⟩⟩ <;> rw [hns] at hm
  · obtain ⟨hH, h0⟩ := hm
    have hMN := mnone_ns hd hK hsc hrun hns
    have h0' : M.getMem (X.sp + 1472#64) = 18446744073709551615#64 := h0
    unfold AtO
    rv_introT h2
    rv_symTH hp stop [2102, 1762]
    · refine k51 _ _ ⟨bS, bL, bF, bC, bO, bLow, bIs, ebase_of (hTl.regs ((Tactic.rf_get_x2 ..).trans h2'.symm)
        (Tactic.rf_get_x9 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x27 ..)) hMN, hH,
        drops_of hTl, ?_, ?_, evecW_eb hEO, ?_, (Tactic.rf_get_x20 ..).trans hTl.2.2.2.2.2.2.2.2.2.1,
        (Tactic.rf_get_x9 ..).trans hTl.2.2.2.2.2.2.2.2.2.2.1⟩
      · simp only [Tactic.rf_get_x19]; exact evecW_eb hEI
      · simp only [Tactic.rf_get_x18]; exact evecW_eb hEL
      · simp only [Tactic.rf_get_x10]
    · exact absurd h0' hc
  · obtain ⟨bSl, hH, hTr, hES, hcap⟩ := hm
    have h0' : M.getMem (X.sp + 1472#64) ≠ 18446744073709551615#64 := by
      rw [show X.sp + 1472#64 = X.at_ 0x5c0 from rfl, hcap]
      decide
    have hck := hTr.1.checked
    simp only [GenF.Layouts.Transcript.checked] at hck
    have hR := And.intro h2 h22
    replace hTl : True → _ := fun _ => hTl
    replace hH : True → _ := fun _ => hH
    replace hTr : True → _ := fun _ => hTr
    replace hEO : True → _ := fun _ => hEO
    replace hEL : True → _ := fun _ => hEL
    replace hEI : True → _ := fun _ => hEI
    replace hrow : True → _ := fun _ => hrow
    replace hES : True → _ := fun _ => hES
    replace hK : True → _ := fun _ => hK
    replace G : True → Geo X := fun _ => G
    have hE' : True → Entry X need ret := fun _ => hE
    clear hE
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [2102, 2188, 1784] with [hL]
    · exact absurd hc h0'
    · have htr := tr_ge (G trivial)
      rw [inWindow_iff, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · have hb := ck884 (G trivial) (M := M) (M.getMem (X.sp + 1488#64)) (M.getMem (X.sp + 1480#64))
      have hnc : ¬ t10.checked := by
        intro hct
        rw [hb, hck, hct] at hc
        exact absurd hc (by decide)
      have rd := st881_rd (G trivial) M (M.getMem (X.sp + 1488#64)) (M.getMem (X.sp + 1480#64)) 0#64
      refine k94 { V with low := low, v := v, is := is, sl := sl } t10 _ _ ⟨⟨_, in876 (G trivial) (hTl trivial)
        hRO (hK trivial) hsc hrun hns (hEO trivial) s40 s38 (hEL trivial) (hEI trivial) (hrow trivial) s10
        (hH trivial) (hTr trivial) (hES trivial) (fw881 X M _ _ 0#64).1 (by simp only [MachineState.code_setMem])
        rd.1 rd.2.1 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
        (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x27 ..)⟩, hnc, (inputs_ok hd hRO (hK trivial) hsc hrun hns).2⟩
    · have hb := ck884 (G trivial) (M := M) (M.getMem (X.sp + 1488#64)) (M.getMem (X.sp + 1480#64))
      have hck' : t10.checked := by
        revert hc
        rw [hb, hck]
        cases t10.checked <;> decide
      have rd := st881_rd (G trivial) M (M.getMem (X.sp + 1488#64)) (M.getMem (X.sp + 1480#64)) (r .x26)
      have fr := (fw881 X M (M.getMem (X.sp + 1488#64)) (M.getMem (X.sp + 1480#64)) (r .x26)).2
      have hll : low.length = 4 := by simpa using Model.Returns.sumcheck _ _ _ _ _ _ hsc
      refine k92 { V with low := low, v := v, is := is, sl := sl } t10 _ _ (c892_of (G trivial) (in876 (G trivial)
        (hTl trivial) hRO (hK trivial) hsc hrun hns (hEO trivial) s40 s38 (hEL trivial) (hEI trivial) (hrow trivial)
        s10 (hH trivial) (hTr trivial) (hES trivial) fr (by simp only [MachineState.code_setMem])
        rd.2.2.1 rd.2.2.2.1 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
        (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x27 ..)) hck' (inputs_ok hd hRO (hK trivial) hsc hrun hns).2
        (Tactic.rf_get_x1 ..) (rd.2.2.2.2.trans h26) (Tactic.rf_get_x10 ..)
        ((Tactic.rf_get_x11 ..).trans (Tactic.rf_get_x9 ..).symm)
        ((Tactic.rf_get_x12 ..).trans (Tactic.rf_get_x25 ..).symm)
        ((Tactic.rf_get_x25 ..).trans (h25.trans
          (fr _ (iw_slot (G trivial) (by norm_num) (by simp) (.inr (Nat.zero_le _)))).symm))
        ((Tactic.rf_get_x13 ..).trans (fr _ (iw_slot (G trivial) (by norm_num) (by simp) (.inr (Nat.zero_le _)))).symm)
        ((Tactic.rf_get_x14 ..).trans (Tactic.rf_get_x21 ..).symm) (by show 0 < low.length; omega))

end Rv64mc.ProofF.Keccak.VerifyKeccak
