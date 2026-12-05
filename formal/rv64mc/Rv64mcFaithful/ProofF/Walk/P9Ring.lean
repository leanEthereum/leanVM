/-
  Rv64mcFaithful.ProofF.Walk.P9Ring

  **`ring_switch`'s call from part P9** (labels 902 to 907): the slot at `sp + 0x418`, the point's header at
  `sp + 0x400` (moved in, owning `bp`), the slices `inputs.2` (`s6`, `a3`) and the transcript at `sp + 0xf8`, the
  call, to label 908 (`C9`). The heap past a call that consumes blocks (`heapAt_own9r`, `heapAt_drop9r`), the
  call's frame as a segment's over the blocks it does not own (`ws_of9r`, `Ok.mw_blk9r`), its stop as `walk`'s
  (`ringStop9r`), and `C9` from its post (`c9_of9r`).

  ## Main results

  * `heapAt_own9r`, `diff_app9r`, `heapAt_drop9r`, `ws_of9r`, `Ok.mw_blk9r`, `elist_keep9r`, `readOk9r`, `hdr9r`,
    `slices9r`, `ringStop9r`, `c9_of9r`, `seg9R`
-/

import Rv64mcFaithful.ProofF.Walk.P9OkCommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK WK evec_move)
open Rv64mc.ProofF.Layout (addN InBlocks)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The heap at a cut after a call owning `o`** that returns the new blocks `bufs`, its drift `D` within the
budget's step from `j` to `j'`. -/
theorem heapAt_own9r {M M' : MachineState} {lv lv' own o bufs : List Hole} {j j' oc τ D : Nat} {g' : LHeap}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hτ : HeapPre V.env.alloc lv [] τ M)
    (hb : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (hA' : AllocAt V.env.alloc M' g' lv') (hr : PostRel lv o τ D lv') (hperm : lv'.Perm (bufs ++ lv))
    (hnew : ∀ b ∈ bufs, b ∉ lv) (hsp : Cut.spentTo V.bc V.pi V.pf j + D ≤ Cut.spentTo V.bc V.pi V.pf j') :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M' (own ++ bufs) j' oc := by
  obtain ⟨g, hA, -, hgτ⟩ := hτ
  have hhi := post_hi hA.1 hgτ hA'.1 hr V.env.alloc_ok.2.1
  have hp : lv'.Perm ((own ++ bufs) ++ V.live) := hperm.trans ((h.perm.append_left bufs).trans (by
    rw [← List.append_assoc]; exact List.perm_append_comm.append_right _))
  refine ⟨hp, fun b hb => ?_, (List.nodup_append.1 (hp.nodup_iff.1 (canon_nodup hA'.1.2.2.1))).1,
    ⟨g'.list.hi, ⟨g', hA', by simp, le_refl _⟩, by omega⟩, h.charged⟩
  rcases List.mem_append.1 hb with hb | hb
  · exact h.fresh b hb
  · refine ⟨fun hl => hnew b hb (h.perm.symm.subset (List.mem_append_right _ hl)), ?_⟩
    have := hA'.1.2.2.1.block b (hperm.symm.subset (List.mem_append_left _ hb))
    rw [hA'.1.1, hA'.1.2.1] at this
    unfold InHeapB; simp only [Hole.stop] at this; omega

/-- `B ++ X` without `B` is `X`. -/
theorem diff_app9r (B X : List Hole) : (B ++ X).diff B = X := by
  induction B with
  | nil => simp
  | cons b B ih => simp [List.diff_cons, ih]

/-- **The heap at a cut after a call that frees the blocks `bp` it owns**: the cut's blocks without them, the drift
`D` within the budget's step from `j` to `j'`. -/
theorem heapAt_drop9r {M M' : MachineState} {lv lv' own bp : List Hole} {j j' oc τ D : Nat} {g' : LHeap}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (own ++ bp) j oc) (hτ : HeapPre V.env.alloc lv [] τ M)
    (hb : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (hA' : AllocAt V.env.alloc M' g' lv') (hr : PostRel lv bp τ D lv') (hperm : lv'.Perm (lv.diff bp))
    (hsp : Cut.spentTo V.bc V.pi V.pf j + D ≤ Cut.spentTo V.bc V.pi V.pf j') :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M' own j' oc := by
  obtain ⟨g, hA, -, hgτ⟩ := hτ
  have hhi := post_hi hA.1 hgτ hA'.1 hr V.env.alloc_ok.2.1
  have hp : lv'.Perm (own ++ V.live) := by
    refine hperm.trans ((h.perm.diff_right bp).trans ?_)
    refine (List.Perm.diff_right bp (l₁ := own ++ bp ++ V.live) (l₂ := bp ++ (own ++ V.live)) ?_).trans ?_
    · rw [← List.append_assoc bp own]; exact List.perm_append_comm.append_right _
    · rw [diff_app9r]
  exact ⟨hp, fun b hb => h.fresh b (List.mem_append_left _ hb), h.nodup.sublist (List.sublist_append_left _ _),
    ⟨g'.list.hi, ⟨g', hA', by simp, le_refl _⟩, by omega⟩, h.charged⟩

/-- **A call's frame owning `bp` as a segment's** over blocks in use outside `bp`. -/
theorem ws_of9r {lv lvp bp : List Hole} {out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word}
    {M M' : MachineState} (e2 : regs .x2 = V.sp) (hsub : ∀ b ∈ lvp, b ∈ lv ∧ b ∉ bp)
    (hf : FrameW (HeapW V.env lv bp out regs M) M M') : FrameW (WS V lvp (out regs M)) M M' :=
  fun a ha => hf a fun hw => ha (by
    unfold HeapW at hw
    rw [e2] at hw
    rcases hw with h | h | h | ⟨h1, h2, hpr⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => hpr ⟨b, (hsub b hb).1, (hsub b hb).2, hm⟩⟩)))

/-- **A word of a protected block in the heap is outside a segment's write set**, its `out` in the frame. -/
theorem Ok.mw_blk9r (hO : Ok V L need) {lvp bs : List Hole} (hb : ∀ b ∈ bs, b ∈ lvp ∧ InHeapB V.env b)
    {out : Word → Prop} (hout : ∀ a, out a → V.sp.toNat ≤ a.toNat) {y : Word} (hy : InBlocks bs y) :
    ¬ WS V lvp out y := by
  obtain ⟨b, hbs, hm⟩ := hy
  have hi := (hb b hbs).2
  unfold InHeapB at hi
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hfrn := hO.frn
  simp only [Hole.Mem, Hole.stop] at hm
  rintro (h1 | h1 | h1 | ⟨-, -, h3⟩)
  · omega
  · have := hout y h1; omega
  · omega
  · exact h3 ⟨b, (hb b hbs).1, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- A list of `E` limbs kept where nothing in its bytes changed. -/
theorem elist_keep9r {M M' : MachineState} {p : Word} {xs : List (Word × Word)} (h : EListAtH M p xs)
    (hk : ∀ a : Word, p.toNat ≤ a.toNat → a.toNat < p.toNat + 16 * xs.length → M'.getMem a = M.getMem a) :
    EListAtH M' p xs := by
  refine ⟨h.1, fun k hk' => ?_⟩
  obtain ⟨e0, e1⟩ := h.2 k hk'
  have h1 := h.1
  simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at h1 e0 e1 ⊢
  refine ⟨(hk _ ?_ ?_).trans e0, (hk _ ?_ ?_).trans e1⟩ <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

/-- **An aligned range in a window is readable.** -/
theorem readOk9r {env : EnvH} {sp a : Word} {n : Nat} (ha : a.toNat % 8 = 0) (hn : n % 8 = 0)
    (hw : inWindow a n = true) (hs : a.toNat + n ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat) :
    ReadOk env sp a n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact .inl h0
  refine .inr ⟨?_, ?_⟩
  · have e : BitVec.ofNat 64 (a.toNat / 8 * 8) = a := BitVec.eq_of_toNat_eq (by simp; omega)
    rw [e, show (a.toNat + n + 7) / 8 * 8 - a.toNat / 8 * 8 = n by omega]
    exact hw
  · rw [show (a.toNat + n + 7) / 8 * 8 = a.toNat + n by omega, show a.toNat / 8 * 8 = a.toNat by omega]
    exact hs

/-- **The point's header at `sp + 0x400`** with its three words' addresses folded. -/
theorem hdr9r {M : MachineState} {sp : Word} {es : List (Word × Word)} {bs : List Hole}
    (h : EVecAtH M (sp + 1024#64) es bs) :
    ∃ (cap : Nat) (ptr : Word) (buf : List Hole) (ebs : List (List Hole)),
      M.getMem (sp + 1024#64) = BitVec.ofNat 64 cap ∧ M.getMem (sp + 1032#64) = ptr ∧
      M.getMem (sp + 1040#64) = BitVec.ofNat 64 es.length ∧ es.length ≤ cap ∧ cap < 2 ^ 64 ∧
      ptr.toNat + GenF.Layouts.E.byteSize * cap < 2 ^ 64 ∧ BufH ptr (GenF.Layouts.E.byteSize * cap) buf ∧
      ebs.length = es.length ∧
      (∀ (k : ℕ) (h : k < es.length) (h' : k < ebs.length),
        EAtH M (ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)) es[k] ∧ ebs[k] = []) ∧
      bs = buf ++ ebs.flatten := by
  obtain ⟨cap, ptr, buf, ebs, h0, h8, h16, rest⟩ := h
  have a0 : sp + 1024#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = sp + 1024#64 := by
    simp only [GenF.Layouts.Vec.cap]; bv_omega
  have a8 : sp + 1024#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = sp + 1032#64 := by
    simp only [GenF.Layouts.Vec.ptr]; bv_omega
  have a16 : sp + 1024#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = sp + 1040#64 := by
    simp only [GenF.Layouts.Vec.len]; bv_omega
  rw [a0] at h0; rw [a8] at h8; rw [a16] at h16
  exact ⟨cap, ptr, buf, ebs, h0, h8, h16, rest⟩

/-- **The slices `inputs.2` as `ring_switch`'s `s`**: readable, in a block in use, apart from the transcript,
aligned unless empty. -/
theorem slices9r (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bp lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S902 V v k bp lv r M) :
    InputOk V.env lv V.sp (V.sp + 248#64) (r .x22) (GenF.Layouts.E.byteSize * v.ko.inputs.2.length) ∧
      (v.ko.inputs.2 = [] ∨ (r .x22).toNat % 8 = 0) := by
  have hfrn := hO.frn
  have e248 := hO.sl_toNat (o := 248) (by decide)
  obtain ⟨c, -, hlen, hc60, hel, hbuf, hal, -⟩ := hS.slices
  rcases Nat.eq_zero_or_pos v.ko.inputs.2.length with h0 | hpos
  · exact ⟨⟨.inl (by simp [h0]), .inl (by simp [h0]), .inl (by simp [h0])⟩,
      .inl (List.eq_nil_of_length_eq_zero h0)⟩
  rcases hbuf with ⟨h0', -⟩ | ⟨-, b, hbe, hba, hbs⟩
  · omega
  have hbK : b ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ bp :=
    List.mem_append_left _ (List.mem_append_right _ (by rw [hbe]; simp))
  have hb := heapAt_mem8 hS.heap hbK
  have hi := (hS.heap.fresh b hbK).2
  have hal8 : (r .x22).toNat % 8 = 0 := by rw [← hba]; exact hal b (by rw [hbe]; simp)
  have hle := le_alignSize (16 * c)
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hS.fix.md.fr.code
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hwin : 0x10000000 ≤ V.env.alloc.bottom ∧ V.env.alloc.top ≤ 0x78000000 :=
    ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
  have hly := V.env.layout
  have hsl : V.env.alloc.top ≤ V.env.stackLimit.toNat := by omega
  have hlo : b.addr ≤ (r .x22).toNat := by omega
  have hhi : (r .x22).toNat + GenF.Layouts.E.byteSize * v.ko.inputs.2.length ≤ b.addr + b.size := by
    simp only [GenF.Layouts.E.byteSize]; omega
  have F := blkFacts5 hb hi hlo hhi hal8 V.sp hwin hsl
  exact ⟨⟨readOk9r hal8 (by simp only [GenF.Layouts.E.byteSize]; omega) F.2.2.2.2.1 F.2.2.2.2.2,
    .inr (.inr ⟨b, hb, hlo, hhi⟩), .inr (F.2.2.1 _ _ (by rw [e248]; omega))⟩, .inr hal8⟩

/-- **`ring_switch`'s stop is `walk`'s**: no `Room` for its peak above `τ` leaves none for `walkP` above the
entry's, and its panic is `walkFail`'s past step 6. -/
theorem ringStop9r (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bp lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S902 V v k bp lv r M) {τ : Nat}
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 9 +
      Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length))
    {regs : Reg → Word} (h13 : regs .x13 = BitVec.ofNat 64 v.ko.inputs.2.length) :
    ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room V.env.alloc τ (ringSwitchP (regs .x13).toNat) ∨ grindFail 13 v.t7) →
      rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩ → V.Q ⟨fr :: st, r', m'⟩ := by
  intro fr st r' m' hs hacc
  rcases hs.2 with hR' | hF
  · refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hR => hR' ?_⟩ hacc
    -- Budget note: `ring_switch`'s `HeapStop` (no `Room` for `ringSwitchP |inputs.2|` above `τ`) goes to `¬ Room`
    -- for `walkP` above the entry's `τ`, by `Cut.budget_call` at `j = 9` (`RunK.walkCosts_get9`).
    have h9 := hS.model.walkCosts_get9
    have hb := Cut.budget_call hbud hS.heap.charged (Cut.walkCosts_lt_length h9)
    rw [Cut.walkCosts_getElem h9] at hb
    obtain ⟨c, -, hc, hc60, -⟩ := hS.slices
    rw [h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold Room at hR ⊢
    omega
  · -- Budget note: `ring_switch`'s panic (`grindFail 13`) is `walkFail`'s past step 6 (`RunK.walkFail_ring9`).
    exact hO.hstop fr st r' m' ⟨hs.1, .inr (hS.model.walkFail_ring9 hF)⟩ hacc

/-- **Label 908 from `ring_switch`'s post**: the call's frame within `HeapW` over its slot at `sp + 0x418`, the
transcript at `sp + 0xf8` and the point's blocks `bp` it owns, at `C9`. -/
theorem c9_of9r (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bp lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hS : S902 V v k bp lv r M) {τ : Nat} (hτ : HeapPre V.env.alloc lv [] τ M)
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 9 +
      Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length))
    {regs r' r1 : Reg → Word} {M' : MachineState} {g' : LHeap} {lv' : List Hole}
    (e2 : regs .x2 = V.sp) (e10 : regs .x10 = V.sp + 1048#64) (e14 : regs .x14 = V.sp + 248#64)
    (hf : FrameW (HeapW V.env lv bp RingSwitchOut regs M) M M') (hst : V.env.Static M') (hcd : M'.code = M.code)
    (hA' : AllocAt V.env.alloc M' g' lv') (hPR : PostRel lv bp τ ringSwitchD lv')
    (hpost : RingSwitchPost V.env v.t7 V.pbs v.ko.inputs.1 v.ko.inputs.2 bp lv bp τ regs M r' M' lv')
    (h2 : r1 .x2 = V.sp) (h19 : r1 .x19 = r .x19) (h22 : r1 .x22 = r .x22) (h23 : r1 .x23 = r .x23)
    (h24 : r1 .x24 = r .x24) (h25 : r1 .x25 = r .x25) (h26 : r1 .x26 = r .x26) (h27 : r1 .x27 = r .x27) :
    V.on Cut.C9 lv' r1 M' v k := by
  have hfrn := hO.frn
  have hH := hS.heap
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have hnd := List.nodup_append.1 hH.nodup
  have hlvp : ∀ b ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ V.live, b ∈ lv ∧ b ∉ bp := fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    · exact ⟨heapAt_mem8 hH (List.mem_append_left _ hb), fun hbp => hnd.2.2 b hb b hbp rfl⟩
    · exact ⟨heapAt_sub hH b hb, fun hbp => (hH.fresh b (List.mem_append_right _ hbp)).1 hb⟩
  have hf' : FrameW (WS V (k.toM ++ k.bC ++ k.bP ++ k.bK ++ V.live) (RingSwitchOut regs M)) M M' :=
    ws_of9r e2 hlvp hf
  have hout : ∀ a, RingSwitchOut regs M a → O9 V.sp a := fun a ha => by
    unfold RingSwitchOut at ha
    rw [e10, e14, e1048, e248] at ha
    simp only [GenF.Layouts.ResultERingWeight.byteSize, GenF.Layouts.Transcript.byteSize] at ha
    unfold O9; omega
  have ks : ∀ o, o + 8 ≤ 0x620 → (o + 8 ≤ 0xf8 ∨ (0x260 ≤ o ∧ o + 8 ≤ 0x418) ∨ 0x458 ≤ o) →
      M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o h1 h3 => by
    rw [hO.sl_eq]
    refine hf' _ (hO.mw_frame (by rw [hO.sl_toNat (by omega)]; omega) fun ho => ?_)
    unfold RingSwitchOut at ho
    rw [e10, e14, e1048, e248, hO.sl_toNat (by omega)] at ho
    simp only [GenF.Layouts.ResultERingWeight.byteSize, GenF.Layouts.Transcript.byteSize] at ho
    omega
  have bk : ∀ bs : List Hole, (∀ b ∈ bs, b ∈ k.toM ++ k.bC ++ k.bP ++ k.bK) → BK M M' bs :=
    fun bs hs y hy => hf' y (hO.mw_blk9r (fun b hb => ⟨List.mem_append_left _ (hs b hb),
      (hH.fresh b (List.mem_append_left _ (hs b hb))).2⟩) (fun a ha => (O9.out (hout a ha)).1) hy)
  have wk : ∀ o n, o + n ≤ 0x418 → 0x260 ≤ o → n % 8 = 0 → WK M M' (Cut.sl V.R0 o) (Cut.sl V.R0 o) n :=
    fun o n h1 h3 h8 o' h4 h5 => by rw [addN]; exact ks _ (by omega) (by omega)
  have hfix := hO.fix9_keep hS.fix hH
    (fun b hb => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))))
    hf' hout (fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))
      · exact List.mem_append_right _ hb) h2 hst hcd
  have hsp : Cut.spentTo V.bc V.pi V.pf 9 + ringSwitchD ≤ Cut.spentTo V.bc V.pi V.pf 10 := by
    rw [Cut.spentTo_succ hS.model.walkCosts_get9]
  obtain ⟨hpe, hp340, hpc0⟩ := hS.point
  obtain ⟨c, h19c, hlen, hc60, hel, hbuf, hal, -⟩ := hS.slices
  have hel' : EListAtH M' (r .x22) (v.ko.inputs.2.map Model.limbs) := by
    refine elist_keep9r hel fun y hy1 hy2 => ?_
    simp only [List.length_map] at hy2
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := le_alignSize (16 * c)
      exact bk [b] (fun b' hb' => List.mem_append_right _ (by rw [List.mem_singleton.1 hb', hbe]; simp))
        y ⟨b, List.mem_singleton_self b, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have eadd : ∀ o, Cut.sl V.R0 (0x418 + o) = V.sp + 1048#64 + BitVec.ofNat 64 o := fun o => by
    rw [hO.sl_eq, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  refine ⟨hfix.md, hfix.root, hS.model, hS.model.ringF9, hfix.ood,
    ⟨evec_move hpe (wk _ _ (by decide) (by decide) (by decide))
      (bk _ fun b hb => List.mem_append_left _ (List.mem_append_right _ hb)),
      by rw [ks 0x340 (by decide) (by decide)]; exact hp340,
      by rw [ks 0xc0 (by decide) (by decide), ks 0x348 (by decide) (by decide)]; exact hpc0⟩,
    ⟨claims_keep8 hS.claims.1 (ks 0x328 (by decide) (by decide)) ?_ ?_
      (bk _ fun b hb => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))),
      by rw [ks 0x328 (by decide) (by decide)]; exact hS.claims.2⟩,
    ⟨c, h19.trans h19c, hlen, hc60, h22 ▸ hel', h22 ▸ hbuf⟩, ⟨h23.trans hS.pos.1, h24.trans hS.pos.2⟩,
    ⟨h25.trans hS.rg.2.1, by rw [h26, hS.rg.2.2.1, ks 0x50 (by decide) (by decide)],
      by rw [h27, hS.rg.2.2.2, ks 0x48 (by decide) (by decide)]⟩, ?_⟩
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x330 (by decide) (by decide)
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x338 (by decide) (by decide)
  unfold RingSwitchPost at hpost
  rw [e10, e14] at hpost
  rcases hk : (Model.ringSwitchRust v.ko.inputs.1 v.ko.inputs.2).run v.t7 with _ | ⟨⟨rt, w⟩, t8⟩ <;>
    rw [hk] at hpost <;> dsimp only at hpost ⊢
  · obtain ⟨htag, -, hperm, -, -⟩ := hpost
    exact ⟨by rw [eadd]; exact htag, heapAt_drop9r hH hτ hbud hA' hPR hperm hsp⟩
  · obtain ⟨hne, hE, ⟨bc, hperm, hnew, hrw, -⟩, htr', hpa⟩ := hpost
    have hh := heapAt_own9r hH hτ hbud hA' hPR hperm hnew hsp
    rw [List.append_assoc (k.toM ++ k.bC ++ k.bP ++ k.bK)] at hh
    refine ⟨by rw [eadd]; exact hne, ?_, bp ++ bc, ⟨bp, bc, rfl, ?_⟩,
      ⟨etA ▸ htr', by rw [etA, hpa, ← etA]; exact hS.transcript.proof⟩, hh⟩
    · have := eadd 0
      simp only [Nat.add_zero] at this
      rw [this]; exact hE
    · rw [show (0x428 : Nat) = 0x418 + rwOff from rfl, eadd]; exact hrw

set_option rv_sym.heap true in
/-- **Labels 902 to 907**: from label 902 through `ring_switch`, to label 908. -/
theorem seg9R (hO : Ok V L need) {v : Cut.V} (hK : K9 V v) {k : Cut.Bk} {bp lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S902 V v k bp lv r M) : At V 1804 r M := by
  have hfr := hS.fix.md.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nR, hring, hnR⟩ := hO.callees.ring
  have h2 : r .x2 = V.sp := hS.rg.1
  obtain ⟨τ, hτ, hbud⟩ := hS.heap.budget
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  have hst : V.env.Static M := hfr.static
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hwin : 0x10000000 ≤ V.env.alloc.bottom ∧ V.env.alloc.top ≤ 0x78000000 :=
    ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
  have hly := V.env.layout
  have hsl : V.env.alloc.top ≤ V.env.stackLimit.toNat := by omega
  have hpre := hO.fx.pre
  have hblk : ∀ b ∈ V.bbs ++ V.pbs, b ∈ V.live ∧ InHeapB V.env b := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hq13 := hpre.2.2.2.2.2.1
  rw [hO.fx.r0sp] at hq13
  unfold OnCallerStack at hq13
  simp only [GenF.Layouts.Proof.byteSize] at hq13
  have hlvP : ∀ b ∈ V.pbs, b ∈ lv := fun b hb =>
    heapAt_sub hS.heap b (hblk b (List.mem_append_right _ hb)).1
  have hab : ∀ b ∈ V.pbs, (BitVec.ofNat 64 b.addr).toNat + b.size ≤ V.env.alloc.top := fun b hb => by
    have := (hblk b (List.mem_append_right _ hb)).2; unfold InHeapB at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e1024 := hO.sl_toNat (o := 1024) (by decide)
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have htrA : TranscriptAtH V.env M (V.sp + 248#64) v.t7 V.pbs := etA ▸ hS.transcript.at_
  have hq : proofAddr M (V.sp + 248#64) = V.R0 .x13 := etA ▸ hS.transcript.proof
  have h576 : M.getMem (V.sp + 576#64) = V.R0 .x13 := by
    rw [← hq]; unfold proofAddr; rw [BitVec.add_assoc]; rfl
  have hin1 := hS.inputs1
  obtain ⟨c, -, hlen, hc60, hel, hbuf, hal, h13⟩ := hS.slices
  unfold At Layout.Frame.At
  have hR := And.intro h2 h13
  have hal16 : V.sp.toNat % 16 = 0 := by have := hO.fx.ctx.al; omega
  -- the facts only the closers read wait here, out of the executor's context
  have stash : True → _ := fun _ => And.intro hO (And.intro hK (And.intro hS (And.intro hfr (And.intro hwf
    (And.intro hpre (And.intro hblk (And.intro hab (And.intro etA (And.intro hq (And.intro hbud (And.intro hin1
    (And.intro hel (And.intro hbuf (And.intro hal (And.intro hlen hc60)))))))))))))))
  clear hO hK hS hfr hwf hpre hblk hab etA hq hbud hin1 hel hbuf hal hlen hc60
  rv_introT hR
  rv_symTH hp stop [1816] with [hL, hnR] using [hring v.t7 V.pbs v.ko.inputs.1 v.ko.inputs.2 bp lv bp τ]
  all_goals have stash' := stash trivial
  all_goals obtain ⟨hO, hK, hS, hfr, hwf, hpre, hblk, hab, etA, hq, hbud, hin1, hel, hbuf, hal, hlen, hc60⟩ :=
    stash'
  · exact (List.nodup_append.1 hS.heap.nodup).2.1
  · exact fun b hb => heapAt_mem8 hS.heap (List.mem_append_right _ hb)
  -- the transcript, its proof and the result's slot (`TranscSlotPre`)
  · rw [h576]; simp only [GenF.Layouts.Proof.byteSize]
    refine .inr ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr ?_⟩ <;> (try simp only [BitVec.toNat_ofNat]) <;> omega
  · exact fun b hb => .inl (by have := hab b hb; rw [e248]; omega)
  · exact .inr (.inl ⟨.inr (by rw [e248]; omega), .inr (by rw [e248]; omega)⟩)
  · rw [h576]; exact .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)
  · exact .inr (.inl ⟨.inr (by rw [e1048]; omega), .inr (by rw [e1048]; omega)⟩)
  · exact fun b hb => .inl (by have := hab b hb; rw [e1048]; omega)
  -- the point's header at `sp + 0x400` and its blocks `bp`
  · exact hdr9r hin1
  · exact hO.readOk (by decide) (by decide)
  · exact .inr (.inl ⟨.inr (by rw [e1024]; omega), .inr (by rw [e1024]; omega)⟩)
  · intro b hb
    have hf := hS.heap.fresh b (List.mem_append_right _ hb)
    have hi := hf.2
    unfold InHeapB at hi
    have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨fun h => hf.1 (hblk b (List.mem_append_right _ h)).1, .inl (by rw [e, e1048]; omega),
      .inl (by rw [e, e248]; omega)⟩
  -- the slices `inputs.2`
  · exact (slices9r hO hS).1.1
  · exact (slices9r hO hS).1.2.1
  · exact (slices9r hO hS).1.2.2
  · exact (slices9r hO hS).2
  · exact hel.1
  · exact hel.2
  · obtain ⟨g, hA, -, hg⟩ := hτ
    exact ⟨g, hA, fun b hb => heapAt_mem8 hS.heap (List.mem_append_right _ hb), hg⟩
  -- Budget note: `ring_switch`'s stop is `¬ Room` by `Cut.budget_call` at `j = 9` (`RunK.walkCosts_get9`), its
  -- `grindFail 13` `walkFail` past step 6 (`ringStop9r`).
  · exact ringStop9r hO hS hbud rfl
  · obtain ⟨g', lv', hA', hPR, hpost⟩ := hret1_16
    exact hK k lv' _ m1 (c9_of9r hO hS hτ hbud rfl rfl rfl hret1_14 hret1_15 hret1_17 hA' hPR hpost rfl rfl rfl rfl
      rfl rfl rfl rfl)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.heapAt_own9r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heapAt_own9r

/-- info: 'Rv64mc.ProofF.Walk.diff_app9r' depends on axioms: [propext] -/
#guard_msgs in #print axioms diff_app9r

/-- info: 'Rv64mc.ProofF.Walk.heapAt_drop9r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heapAt_drop9r

/-- info: 'Rv64mc.ProofF.Walk.ws_of9r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ws_of9r

/-- info: 'Rv64mc.ProofF.Walk.Ok.mw_blk9r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.mw_blk9r

/-- info: 'Rv64mc.ProofF.Walk.elist_keep9r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms elist_keep9r

/-- info: 'Rv64mc.ProofF.Walk.readOk9r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms readOk9r

/-- info: 'Rv64mc.ProofF.Walk.hdr9r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hdr9r

/-- info: 'Rv64mc.ProofF.Walk.slices9r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slices9r

/-- info: 'Rv64mc.ProofF.Walk.ringStop9r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ringStop9r

/-- info: 'Rv64mc.ProofF.Walk.c9_of9r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c9_of9r

/-- info: 'Rv64mc.ProofF.Walk.seg9R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg9R

end Rv64mc.ProofF.Walk
