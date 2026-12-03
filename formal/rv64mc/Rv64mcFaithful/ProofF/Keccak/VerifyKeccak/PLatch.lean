/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PLatch

  **Part G of `verify_keccak`, the latch** (labels 541 to 563): the staged claim's headers copied to the current
  claim's slots at `0x128 .. 0x178`, the step counted, and the loop left to label 682 at depth 12 or continued to the
  layer call at 564; and the Model's facts at a general step `s` (`kFrom` one layer on, its failure and `MNone`).

  ## Main results

  * `kFrom_eq`, `Cont.step`, `RunL.succ`, `mnone_step`, `stop_step`, `Cont.done`: the Model at step `s`
  * `evecW_of`, `evecW_move`: a vector's header read off or moved by its three words
  * `post541`, `b541`: labels 541 to 563
  * `latch_proof`: `LatchGoal`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PL0Call

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-! ## The Model at step `s` -/

theorem range'_step {s d : Nat} (h : s < d) : List.range' s (d - s) = s :: List.range' (s + 1) (d - (s + 1)) := by
  rw [show d - s = d - (s + 1) + 1 by omega, List.range'_succ]

/-- `kFrom` at `s` is the layer at `s`, then `kFrom` at `s + 1`. -/
theorem kFrom_eq {shape : Model.KeccakShape} {inst : List E} {first : KeccakClaim} {c : E} {s : Nat}
    (hd : s < shape.depth) (cl : KeccakClaim) :
    kFrom shape inst first c s cl =
      Model.verifyLayerRust shape s cl >>= fun cl' => kFrom shape inst first c (s + 1) cl' := by
  simp only [kFrom, range'_step hd, List.foldlM_cons, bind_assoc]

/-- **The layer at `s` had a value**: the continuation moves to `s + 1`. -/
theorem Cont.step {X : Ctx} {V : Vals} {s : Nat} {ts t' : Model.TState} {c' : KeccakClaim}
    (hd : s < X.shape.depth)
    (hc : Cont X (kFrom X.shape X.inst (V.first X) V.c s V.cl) (kFromFail X.shape (V.first X) V.c s V.cl) ts)
    (h : (Model.verifyLayerRust X.shape s V.cl).run ts = some (c', t')) :
    Cont X (kFrom X.shape X.inst (V.first X) V.c (s + 1) c') (kFromFail X.shape (V.first X) V.c (s + 1) c') t' := by
  refine ⟨hc.1.trans (by rw [kFrom_eq hd, run_bind_eq h]), hc.2.trans ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · unfold kFromFail at hf ⊢
    rw [range'_step hd] at hf
    rcases hf with (hf | ⟨c'', t'', h'', hf⟩) | ⟨cl, t'', h'', hf⟩
    · exact absurd (VerifyLayer.vlFail_none hf) (by rw [h]; simp)
    · rw [h] at h''
      cases h''
      exact .inl hf
    · rw [List.foldlM_cons, run_bind_eq h] at h''
      exact .inr ⟨cl, t'', h'', hf⟩
  · unfold kFromFail at hf ⊢
    rw [range'_step hd]
    rcases hf with hf | ⟨cl, t'', h'', hf⟩
    · exact .inl (.inr ⟨c', t', h, hf⟩)
    · exact .inr ⟨cl, t'', by rw [List.foldlM_cons, run_bind_eq h]; exact h'', hf⟩

/-- **After the layer at `s`**, `RunL` at `s + 1` with its claim. -/
theorem RunL.succ {X : Ctx} {V : Vals} {s : Nat} {ts t' : Model.TState} {c' : KeccakClaim} (hs : 1 ≤ s)
    (hR : RunL X V s ts) (h : (Model.verifyLayerRust X.shape s V.cl).run ts = some (c', t')) :
    RunL X { V with cl := c' } (s + 1) t' := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  obtain ⟨t4, h4, hl⟩ := hR
  refine ⟨t4, h4, ?_⟩
  change (layersTo X.shape (V.first X) (k + 1 + 1)).run t4 = some (c', t')
  have hl' : ((0 :: List.range' 1 k).foldlM (fun c st ↦ Model.verifyLayerRust X.shape st c) (V.first X)).run t4 =
      some (V.cl, ts) := by simpa [layersTo] using hl
  have e : 0 :: List.range' 1 (k + 1 + 1 - 1) = (0 :: List.range' 1 k) ++ [k + 1] := by
    rw [show k + 1 + 1 - 1 = k + 1 by omega, List.range'_concat]
    simp [Nat.add_comm]
  unfold layersTo
  rw [e, List.foldlM_append, run_bind_eq hl']
  simpa using h

/-- **The layer at `s` failed** (for `CompleteVerdict`): the whole run fails, without a panic. -/
theorem mnone_step {X : Ctx} {V : Vals} {s : Nat} {ts : Model.TState} (hd : s < X.shape.depth)
    (hc : Cont X (kFrom X.shape X.inst (V.first X) V.c s V.cl) (kFromFail X.shape (V.first X) V.c s V.cl) ts)
    (h : (Model.verifyLayerRust X.shape s V.cl).run ts = none)
    (hnf : ¬ VerifyLayer.vlFail X.shape s V.cl ts) : MNone X := by
  refine ⟨hc.1.trans (by rw [kFrom_eq hd]; simp [StateT.run_bind, h]), fun hf => ?_⟩
  have h2 := hc.2.1 hf
  unfold kFromFail at h2
  rw [range'_step hd] at h2
  rcases h2 with (hf | ⟨c'', t'', h'', -⟩) | ⟨cl, t'', h'', -⟩
  · exact hnf hf
  · rw [h] at h''; cases h''
  · rw [List.foldlM_cons] at h''; simp [StateT.run_bind, h] at h''

/-- **The call's stop at `s` is `verify_keccak`'s** (for `BoolVerdict`). -/
theorem stop_step {X : Ctx} (G : Geo X) {V : Vals} {s : Nat} {ts : Model.TState} (hq : ReqOk X) (hs : s < 12)
    (hd : s < X.shape.depth)
    (hc : Cont X (kFrom X.shape X.inst (V.first X) V.c s V.cl) (kFromFail X.shape (V.first X) V.c s V.cl) ts)
    (h : ¬ Room X.env.alloc (X.τ + vkSL s X.ls) (VerifyLayer.vlP X.ls (X.ls - 3)) ∨
      VerifyLayer.vlFail X.shape s V.cl ts) :
    ¬ Room X.env.alloc X.τ (vkPR X.regs X.m) ∨ vkFail X.shape X.inst X.output X.t := by
  rcases h with h | h
  · refine .inl fun hr => h ?_
    have e := vkSL_succ (s := s) X.ls hs
    have hl := vkSL_le (s + 1) X.ls
    unfold Room at hr ⊢
    rw [vkPR_eq G hq] at hr
    omega
  · refine .inr (hc.2.2 ?_)
    unfold kFromFail
    rw [range'_step hd]
    exact .inl (.inl h)

/-- **Past the twelfth layer**, `kFrom` is the tail. -/
theorem Cont.done {X : Ctx} {V : Vals} {ts : Model.TState} (hd : X.shape.depth = 12)
    (hc : Cont X (kFrom X.shape X.inst (V.first X) V.c 12 V.cl) (kFromFail X.shape (V.first X) V.c 12 V.cl) ts) :
    Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) ts := by
  have e : List.range' 12 (X.shape.depth - 12) = [] := by rw [hd]; rfl
  refine ⟨hc.1.trans ?_, hc.2.trans ?_⟩
  · unfold kFrom; rw [e]; simp
  · unfold kFromFail; rw [e]; simp [layersFail]

/-! ## A `Vec<E>`'s header in registers or in memory -/

/-- **A `Vec<E>` from its header's words in memory**, its header given as `EVecW`. -/
theorem evec_of_w {M : MachineState} {a cap ptr len : Word} {es : List E} {b : List Hole}
    (h : EVecW M cap ptr len es b) (h0 : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = cap)
    (h8 : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr)
    (h16 : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = len) :
    EVecAtH M a (es.map Model.limbs) b := by
  obtain ⟨hl, hle, hlt, hB, hES⟩ := h
  refine ⟨cap.toNat, ptr, b, List.replicate es.length [], by rw [h0]; simp, h8,
    by rw [List.length_map, h16, hl], by rw [List.length_map]; exact hle, cap.isLt, hlt, hB, by simp,
    fun k hk _ => ⟨hES.2 k hk, by simp⟩, by simp⟩

/-- **A `Vec<E>`'s header words as `EVecW`.** -/
theorem evecW_of {M : MachineState} {a : Word} {es : List E} {b : List Hole}
    (h : EVecAtH M a (es.map Model.limbs) b) :
    EVecW M (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len)) es b := by
  obtain ⟨buf, hb, rfl⟩ := h.blocks
  obtain ⟨cap, ptr, buf', ebs, hc, hp, hl, hle, hlt, hw, hB, hlen, he, hbs⟩ := h
  rw [hc, hp, hl]
  rw [hc, hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hb
  simp only [List.length_map] at hle hlen
  refine ⟨by simp, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hle,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hw,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hb,
    ⟨by simp only [List.length_map, GenF.Layouts.E.byteSize] at hw ⊢; omega,
    fun k hk => (he k hk (by simpa [hlen] using hk)).1⟩⟩

/-- **`EVecW` kept** where its blocks' words are. -/
theorem evecW_move {M M' : MachineState} {cap ptr len : Word} {es : List E} {b : List Hole}
    (h : EVecW M cap ptr len es b)
    (hb : ∀ c ∈ b, ∀ y : Word, c.addr ≤ y.toNat → y.toNat < c.stop → M'.getMem y = M.getMem y) :
    EVecW M' cap ptr len es b := by
  obtain ⟨hl, hle, hlt, hB, hES⟩ := h
  refine ⟨hl, hle, hlt, hB, elist_frame hES (W := fun y => M'.getMem y ≠ M.getMem y)
    (fun a ha => not_not.1 ha) fun w h1 h2 hw => hw ?_⟩
  simp only [List.length_map] at h2
  rcases hB with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
  · omega
  have := le_alignSize (16 * cap.toNat)
  exact hb c (by simp) w (by omega) (by simp only [Hole.stop]; omega)

/-! ## The latch: labels 541 to 563 -/

/-- **The memory after labels 541 to 563**: the staged point, weights and value copied from `0x180 .. 0x1b8` to
`0x140 .. 0x178`, `mu`'s header (`v0`, `v1`, `v2`) at `0x128`. -/
abbrev st541 (X : Ctx) (M : MachineState) (v0 v1 v2 : Word) : MachineState :=
  ((((((((((M.setMem (X.sp + 320#64) (M.getMem (X.sp + 384#64))).setMem (X.sp + 328#64)
    (M.getMem (X.sp + 392#64))).setMem (X.sp + 336#64) (M.getMem (X.sp + 400#64))).setMem (X.sp + 344#64)
    (M.getMem (X.sp + 408#64))).setMem (X.sp + 296#64) v0).setMem (X.sp + 304#64) v1).setMem (X.sp + 312#64)
    v2).setMem (X.sp + 352#64) (M.getMem (X.sp + 416#64))).setMem (X.sp + 360#64)
    (M.getMem (X.sp + 424#64))).setMem (X.sp + 368#64) (M.getMem (X.sp + 432#64))).setMem (X.sp + 376#64)
    (M.getMem (X.sp + 440#64))

theorem fw541 {X : Ctx} (G : Geo X) (M : MachineState) (v0 v1 v2 : Word) :
    FrameW (FW X 0x128 0x180) M (st541 X M v0 v1 v2) := by
  intro a ha
  unfold FW at ha
  have n : ∀ o, 0x128 ≤ o → o < 0x180 → a ≠ X.sp + BitVec.ofNat 64 o := fun o h1 h2 =>
    ne_toNat (by rw [G.fr (by omega)]; omega)
  simp only [st541]
  rw [MachineState.getMem_setMem_ne (n 376 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 368 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 360 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 352 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 312 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 304 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 296 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 344 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 336 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 328 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 320 (by norm_num) (by norm_num))]

theorem st541_rd {X : Ctx} (G : Geo X) (M : MachineState) (v0 v1 v2 : Word) (j : Nat) (hj : j < 8) :
    (st541 X M v0 v1 v2).getMem (X.at_ (0x140 + 8 * j)) = M.getMem (X.at_ (0x180 + 8 * j)) := by
  simp only [st541, Ctx.at_]
  interval_cases j <;> simp (disch := exact spne G (by norm_num) (by norm_num) (by decide)) only
    [Nat.reduceMul, Nat.reduceAdd, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

theorem st541_mu {X : Ctx} (G : Geo X) (M : MachineState) (v0 v1 v2 : Word) :
    (st541 X M v0 v1 v2).getMem (X.at_ 0x128) = v0 ∧ (st541 X M v0 v1 v2).getMem (X.at_ 0x130) = v1 ∧
      (st541 X M v0 v1 v2).getMem (X.at_ 0x138) = v2 := by
  simp only [st541, Ctx.at_]
  refine ⟨?_, ?_, ?_⟩ <;> simp (disch := exact spne G (by norm_num) (by norm_num) (by decide)) only
    [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

/-- **What the latch's stores give**: label 541's facts with the staged claim at `0x128`. -/
theorem post541 {X : Ctx} (G : Geo X) {V : Vals} {s : Nat} {ts : Model.TState} {r r' : Reg → Word}
    {M : MachineState} (hC : C541 X V s ts r M) (h2 : r' .x2 = X.sp) (h22 : r' .x22 = r .x22)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = 12#64) (h27 : r' .x27 = r .x27) :
    ∃ bS bL bF bC, Lp X V bS bL bF r' (st541 X M (r .x20) (r .x9) (r .x25)) ∧
      Heap X (bC ++ bF ++ bL ++ bS) (vkSL s X.ls) (st541 X M (r .x20) (r .x9) (r .x25)) ∧ 2 ≤ s ∧ s ≤ 12 ∧
      RunL X V s ts ∧ Tr X ts (st541 X M (r .x20) (r .x9) (r .x25)) ∧
      Cont X (kFrom X.shape X.inst (V.first X) V.c s V.cl) (kFromFail X.shape (V.first X) V.c s V.cl) ts ∧
      KeccakClaimAtH (st541 X M (r .x20) (r .x9) (r .x25)) (X.at_ 0x128) V.cl bC ∧
      (st541 X M (r .x20) (r .x9) (r .x25)).getMem (X.at_ 0x128) = r .x20 ∧
      (st541 X M (r .x20) (r .x9) (r .x25)).getMem (X.at_ 0x130) = r .x9 ∧
      (st541 X M (r .x20) (r .x9) (r .x25)).getMem (X.at_ 0x138) = r .x25 := by
  obtain ⟨bS, bL, bF, bm, bp, bw, hLp, hH, hs2, hs12, hRL, hTr, hK, hmu, hEp, hEw, hEv, -, -, -⟩ := hC
  obtain ⟨hFr, ⟨sh0, sh1⟩, ⟨s60, s48⟩, ⟨s50, s88⟩, ⟨hBS, s58, s78⟩, -, s80, s40, hEVL, hcF, s70, s100, hSz,
    e22, e23, e24, e27⟩ := hLp
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have f1 := fw541 G M (r .x20) (r .x9) (r .x25)
  have hc1 : (st541 X M (r .x20) (r .x9) (r .x25)).code = M.code := by simp only [st541, MachineState.code_setMem]
  have hFr' := fw_fr G (by norm_num) hFr f1 hc1 h2
  have rd := st541_rd G M (r .x20) (r .x9) (r .x25)
  obtain ⟨m0, m1, m2⟩ := st541_mu G M (r .x20) (r .x9) (r .x25)
  generalize st541 X M (r .x20) (r .x9) (r .x25) = M' at f1 hc1 hFr' rd m0 m1 m2 ⊢
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have hbh : ∀ c ∈ bm ++ bp ++ bw ++ bF ++ bL ++ bS ++ X.live,
      X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top := fun c hc =>
    ⟨(block_heap hat hc).1, (block_heap hat hc).2.1⟩
  have sk : ∀ o, o < 0xa50 → o + 8 ≤ 0x128 ∨ 0x180 ≤ o → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h => f1 _ (fw_slot G ho h)
  have nB : ∀ c ∈ bm ++ bp ++ bw ++ bF ++ bL ++ bS ++ X.live, ∀ x : Word, c.addr ≤ x.toNat →
      x.toNat < c.stop → M'.getMem x = M.getMem x :=
    fun c hc x h1 h2 => f1 x (fw_blk G (hbh c hc) x h1 (by simpa only [Hole.stop] using h2))
  have hEVL' : EVecAtH M' (X.at_ 0xb8) (V.lanes.map Model.limbs) bL := by
    refine EVecAtH.move hEVL (fun o ho => ?_) fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at ho
    rcases ho with rfl | rfl | rfl <;> rw [Drops.at_add] <;> exact sk _ (by norm_num) (by omega)
  have hcF' := claim_move (a' := X.at_ 0xd0) hcF (by have := G.at (o := 0xd0) (by omega); have := G.hi; omega)
    (by have := G.at (o := 0xd0) (by omega); have := G.hi; omega)
    (fun j hj => by rw [Drops.at_add, sk _ (by omega) (by omega)])
    fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
  have hmv : ∀ (o o' : Nat), o' = o + 0x40 → o + 24 ≤ 0x180 → 0x140 ≤ o → o % 8 = 0 →
      ∀ q ∈ [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len],
      M'.getMem (X.at_ o + BitVec.ofNat 64 q) = M.getMem (X.at_ o' + BitVec.ofNat 64 q) := by
    intro o o' e h1 h2 h3 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at hq
    subst e
    rcases hq with rfl | rfl | rfl <;> rw [Drops.at_add, Drops.at_add]
    · have := rd ((o - 0x140) / 8) (by omega)
      rwa [show 0x140 + 8 * ((o - 0x140) / 8) = o + 0 by omega,
        show 0x180 + 8 * ((o - 0x140) / 8) = o + 0x40 + 0 by omega] at this
    · have := rd ((o - 0x140) / 8 + 1) (by omega)
      rwa [show 0x140 + 8 * ((o - 0x140) / 8 + 1) = o + 8 by omega,
        show 0x180 + 8 * ((o - 0x140) / 8 + 1) = o + 0x40 + 8 by omega] at this
    · have := rd ((o - 0x140) / 8 + 2) (by omega)
      rwa [show 0x140 + 8 * ((o - 0x140) / 8 + 2) = o + 16 by omega,
        show 0x180 + 8 * ((o - 0x140) / 8 + 2) = o + 0x40 + 16 by omega] at this
  have hcl : KeccakClaimAtH M' (X.at_ 0x128) V.cl (bm ++ bp ++ bw) := by
    refine ⟨bm, bp, bw, ?_, ?_, ?_, ?_, rfl⟩
    · obtain ⟨v0, v1⟩ := hEv
      rw [Drops.at_add] at v0 v1
      refine ⟨?_, ?_⟩ <;> rw [Drops.at_add, Drops.at_add]
      · exact (rd 6 (by norm_num)).trans v0
      · exact (rd 7 (by norm_num)).trans v1
    · refine evec_of_w (evecW_move hmu fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2) ?_ ?_ ?_ <;>
        rw [Drops.at_add, Drops.at_add]
      · exact m0
      · exact m1
      · exact m2
    · rw [Drops.at_add]
      exact EVecAtH.move hEp (hmv 0x140 0x180 rfl (by norm_num) (by norm_num) (by norm_num))
        fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
    · rw [Drops.at_add]
      exact EVecAtH.move hEw (hmv 0x158 0x198 rfl (by norm_num) (by norm_num) (by norm_num))
        fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
  refine ⟨bS, bL, bF, bm ++ bp ++ bw, ⟨hFr', ⟨(sk 0x90 (by norm_num) (by omega)).trans sh0,
    (sk 0x98 (by norm_num) (by omega)).trans sh1⟩, ⟨(sk 0x60 (by norm_num) (by omega)).trans s60,
    (sk 0x48 (by norm_num) (by omega)).trans s48⟩, ⟨(sk 0x50 (by norm_num) (by omega)).trans s50,
    (sk 0x88 (by norm_num) (by omega)).trans s88⟩, ⟨by rw [sk 0x68 (by norm_num) (by omega)]; exact hBS,
    (sk 0x58 (by norm_num) (by omega)).trans s58, (sk 0x78 (by norm_num) (by omega)).trans s78⟩,
    instH_of G hFr'.2.2.2.1, (sk 0x80 (by norm_num) (by omega)).trans s80,
    (sk 0x40 (by norm_num) (by omega)).trans s40, hEVL', hcF',
    by rw [sk 0x70 (by norm_num) (by omega), sk 0x108 (by norm_num) (by omega)]; exact s70,
    (sk 0x100 (by norm_num) (by omega)).trans s100, hSz, h22.trans e22, h23.trans e23, h24,
    by rw [h27, e27, sk 0xc0 (by norm_num) (by omega)]⟩, ?_, hs2, hs12, hRL,
    fw_tr G (by norm_num) hTr f1, hK, hcl, m0, m1, m2⟩
  simpa only [List.append_assoc] using fw_heap G (by norm_num) hH f1

theorem post541_564 {X : Ctx} (G : Geo X) {V : Vals} {s : Nat} {ts : Model.TState} {r r' : Reg → Word}
    {M : MachineState} (hC : C541 X V s ts r M) (hs : s ≠ 12) (h2 : r' .x2 = X.sp) (h8 : r' .x8 = r .x9)
    (h18 : r' .x18 = BitVec.ofNat 64 (s - 1) + 1#64) (h19 : r' .x19 = X.at_ 0x140) (h21 : r' .x21 = r .x21)
    (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = 12#64) (h26 : r' .x26 = r .x20)
    (h27 : r' .x27 = r .x27) : C564 X V s ts r' (st541 X M (r .x20) (r .x9) (r .x25)) := by
  obtain ⟨-, -, -, -, -, -, -, -, hs2, hs12, -, -, -, -, -, -, -, -, -, e21⟩ := id hC
  obtain ⟨bS, bL, bF, bC, hLp, hH, -, -, hRL, hTr, hK, hcl, m0, m1, -⟩ := post541 G hC h2 h22 h23 h24 h27
  refine ⟨bS, bL, bF, bC, hLp, hH, by omega, by omega, hRL, hTr, hK, hcl, ?_, by rw [h8, m1], by rw [h26, m0],
    h19, h21.trans e21⟩
  rw [h18]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem post541_682 {X : Ctx} (G : Geo X) {V : Vals} {ts : Model.TState} {r r' : Reg → Word} {M : MachineState}
    (hC : C541 X V 12 ts r M) (h2 : r' .x2 = X.sp) (h9 : r' .x9 = r .x9) (h20 : r' .x20 = r .x20)
    (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = 12#64) (h25 : r' .x25 = r .x25)
    (h27 : r' .x27 = r .x27) : C682 X V ts r' (st541 X M (r .x20) (r .x9) (r .x25)) := by
  obtain ⟨bS, bL, bF, bC, hLp, hH, -, -, hRL, hTr, hK, hcl, m0, m1, m2⟩ := post541 G hC h2 h22 h23 h24 h27
  exact ⟨bS, bL, bF, bC, hLp, hH, hRL, hTr, Cont.done (by rw [shape_eq (Ctx.depth12 hLp.1.1)]) hK, hcl,
    by rw [h20, m0], by rw [h9, m1], by rw [h25, m2]⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

set_option maxHeartbeats 4000000 in
/-- **Labels 541 to 563**: the staged claim moved to `0x128`; to the head (564) or past the layers (682). -/
theorem b541 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {s : Nat}
    {ts : Model.TState} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hC : C541 X V s ts r M) (k1 : ∀ r' M', C564 X V s ts r' M' → AtO p i Q ret X.top rest 1128 r' M')
    (k2 : ∀ r' M', C682 X V ts r' M' → AtO p i Q ret X.top rest 1364 r' M') :
    AtO p i Q ret X.top rest 1082 r M := by
  have G := Geo.of he F hE
  subst he
  have hC0 := hC
  obtain ⟨bS, bL, bF, bm, bp, bw, hLp, -, -, -, -, -, -, -, -, -, -, h18, h19, -⟩ := hC
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hLp.1.2.1
  have h24 : r .x24 = 12#64 := hLp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h19' : r .x19 = X.sp + 320#64 := h19
  have hcode : M.code = X.m.code := hLp.1.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have hal := F.al
  have hR := And.intro h2 (And.intro h18 (And.intro h19' h24))
  replace G : True → Geo X := fun _ => G
  replace hC0 : True → C541 X V s ts r M := fun _ => hC0
  clear hLp bS bL bF bm bp bw
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1128, 1364] with [hL]
  · have hs : s = 12 := by
      have hs12 := (hC0 trivial).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    subst hs
    exact k2 _ _ (post541_682 (G trivial) (hC0 trivial) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..))
  · exact k1 _ _ (post541_564 (G trivial) (hC0 trivial) (fun hs => hc (by subst hs; rfl)) (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..))

theorem latch_proof : LatchGoal env p i L n need :=
  fun _ _ _ _ _ _ _ _ _ he F hE _ hC k1 k2 => b541 he F hE hC k1 k2

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.latch_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.latch_proof

end Rv64mc.ProofF.Keccak.VerifyKeccak
