/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Ends

  **The prologue and the epilogue of `Form::add_scaled`**, in continuation style as the other parts.

  * The prologue (labels 0 to 32): the frame and its slots, then either the loop's head (pc 162) with `Inv` after
    no term, or, when `other` has no term, the epilogue (pc 616) with the stores to `sp + 0`, `8`, `32` skipped.
  * The epilogue (labels 308 to 322): from `SavedA`, the static data, the code, the contract's frame and `HeapK`
    after every term (all that both the empty path and the loop's exit give), the return with `ContractTH`'s post.

  ## Main definitions

  * `Ret`: the contract's return as its continuation reads it; `StkW`: the stack below the entry's `sp`

  ## Main results

  * `heapK0`, `heap_post`, `hdr_win`, `glen`, `otherT_of`
  * `body`, `prologue`, `epilogue`, `epilogue_core`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Iter

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {E : En} {M : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- The contract's return, as `ContractTH`'s continuation reads it. -/
abbrev Ret (env : EnvH) (E : En) (ret : Word) (r' : Reg → Word) (m' : MachineState) : Prop :=
  HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc E.lv E.own E.τ (addScaledP E.f E.g
      (memNat m (regs .x10).toNat)) (AddScaledPost E.f E.g E.lv E.own E.τ regs m r' m') m')
    (HeapW env E.lv E.own fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (regs .x10).toNat + GenF.Layouts.Form.byteSize) ret (E.regs .x2) E.regs E.m r' m'

/-- **The heap at the loop's head before any term**, from the entry's, the memory changed only on the stack below
the entry's `sp`; and the contract's frame. -/
theorem heapK0 (hpre : AddScaledPre E.f E.g E.lv E.own E.τ E.regs E.m) (hH : HeapPre env.alloc E.lv E.own E.τ E.m)
    (hfr : ∀ a : Word, ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (E.regs .x2).toNat) →
      M.getMem a = E.m.getMem a) :
    HeapK env E 0 M ∧ FrameW (E.W env) E.m M := by
  obtain ⟨⟨hs8, hsw⟩, hF, hn, -⟩ := hpre
  obtain ⟨gh, hA, hsub, hhi⟩ := hH
  have hly := env.layout
  have hst := env.stat_le_stack
  have hfw : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (E.regs .x2).toNat) E.m M := hfr
  have hblk : ∀ b ∈ E.lv, b.stop ≤ env.alloc.top := fun b hb => by
    have hk := hA.1.2.2.1.block b hb
    rw [hA.1.1, hA.1.2.1] at hk
    simp only [Hole.stop] at hk ⊢
    omega
  have hself : ∀ o, o < 24 → ¬ (env.stackLimit.toNat ≤ (E.self + BitVec.ofNat 64 o).toNat ∧
      (E.self + BitVec.ofNat 64 o).toNat < (E.regs .x2).toNat) := fun o ho => by
    dsimp only [En.self]
    simp only [GenF.Layouts.Form.byteSize] at hsw
    rcases hsw with ⟨h1, h2⟩ | ⟨c, hc, -, h1, h2⟩
    · rw [toNat_add_ofNat (by omega)]; omega
    · have := hblk c hc
      simp only [Hole.stop] at this h2
      rw [toNat_add_ofNat (by omega)]; omega
  have hcap : M.getMem E.self = BitVec.ofNat 64 E.cap0 := by
    have := hfr E.self (by simpa using hself 0 (by omega))
    rw [this]; unfold En.cap0 memNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hle : E.f.terms.length ≤ E.cap0 := by
    have hF' := hF
    unfold FormAtH at hF'
    rw [show ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Form.terms = x from fun x => BitVec.add_zero x] at hF'
    obtain ⟨cap, -, -, hcw, -, hle, hlt, -⟩ := VecAtH.arr hF'
    rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero] at hcw
    unfold En.cap0 memNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hcw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact hle
  have hc0 : capTo E.cap0 (E.pre 0).length = E.cap0 := by
    rw [capTo]; simp only [En.pre, pre_zero, hle, ↓reduceIte]
  refine ⟨⟨gh, E.lv, E.own, allocAt_keep hA hfw fun a ha => ⟨by omega, by omega⟩, by omega,
    (List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.1 (hn.subperm hsub))).symm,
    fun _ hb => .inr hb, ?_, by rw [hc0]; exact hcap, by rw [hc0]; exact BitVec.isLt _⟩, fun a ha => hfr a ?_⟩
  · refine FormAtH.keep hF hfw (fun o ho => hself o (by omega)) fun b hb x h1 h2 => ?_
    have := hblk b (hsub b hb)
    simp only [Hole.stop] at this
    omega
  · exact fun h => ha (HeapW.stack h.1 h.2)

/-- **The heap post from the loop's heap after the last term**: the live set and `self` as `HeapK` names them,
`pre_all` making `self` the Model's result, the drift from the top's bound. -/
theorem heap_post (hH : HeapK env E E.g.terms.length M) (r' : Reg → Word) :
    ∃ h' live', AllocAt env.alloc M h' live' ∧ PostRel E.lv E.own E.τ (addScaledP E.f E.g E.cap0) live' ∧
      AddScaledPost E.f E.g E.lv E.own E.τ E.regs E.m r' M live' := by
  obtain ⟨gh, lv, bs, hA, hhi, hp, hbs, hF, hc, hcl⟩ := hH
  refine ⟨gh, lv, hA, ⟨fun b hb hbo => hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hb hbo)),
    fun b hb _ => ?_⟩, bs, ?_, hp, hbs, ?_⟩
  · have hs := hA.1.2.2.1.stop_le_hi hb
    have h1 := growsP_mono 40 E.cap0 (pre_length_le (f := E.f) (w := E.w) (le_refl E.g.terms.length))
    simp only [List.take_length, En.pre] at hhi
    have eg : monoCost ⟨E.g.terms⟩ = monoCost E.g := rfl
    show b.stop ≤ E.τ + (growsP 40 E.cap0 (E.f.terms.length + E.g.terms.length) + monoCost E.g)
    omega
  · show FormAtH M E.self ⟨(Model.addScaledRust E.f E.g E.w).terms⟩ bs
    rw [← pre_all]; exact hF
  · have e : M.getMem (BitVec.ofNat 64 E.self.toNat) = M.getMem E.self := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    show memNat M E.self.toNat = capTo E.cap0 (Model.addScaledRust E.f E.g E.w).terms.length
    rw [← pre_all]; unfold memNat; rw [e, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]

/-- **The epilogue** (labels 308 to 322, pc 616): the saved registers restored, the frame popped, the return with
`ContractTH`'s post: the frame against the contract's write set, the static data, and `AddScaledPost` at drift
`addScaledP` (`heap_post`). It takes only what the empty path (`other` with no term) also gives. -/
theorem epilogue (F : Fx env p i L (E.regs .x2) E.m) (hret : E.regs .x1 = ret)
    (hk : ∀ r' m', Ret env E ret r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {r : Reg → Word} (h2 : r .x2 = E.sp) (hsv : SavedA E.sp E.regs M) (hst : env.Static M)
    (hcd : M.code = E.m.code) (hfw : FrameW (E.W env) E.m M) (hH : HeapK env E E.g.terms.length M) :
    At p i Q ret (E.regs .x2) rest 616 r M := by
  have hp := F.hp
  have hroom := F.room
  obtain ⟨wf1, -, -, -, -, -, -, wf8, -⟩ := F.win.winFacts
  have hsp : (r .x2).toNat = (E.regs .x2).toNat - 192 := by
    rw [h2]; exact Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27⟩ := hsv
  rw [← h2] at s1 s8 s9 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27
  unfold At
  rv_symT hp
  · exact s1.trans hret
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp]; have := (E.regs .x2).isLt
    simp only [BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp]; have := (E.regs .x2).isLt
    simp only [BitVec.toNat_ofNat]; omega
  · exact hfw
  · exact hst
  · exact heap_post hH _

/-- **A header `HdrH` places**, on the image's windows: 8-aligned, on the stack above `sp` or in the heap. -/
theorem hdr_win {M : MachineState} {gh : LHeap} {lv own : List Hole} {sp a : Word}
    (hA : AllocAt env.alloc M gh lv) (hb : 0x10000000 ≤ env.alloc.bottom) (ht : env.alloc.top ≤ 0x78000000)
    (h : HdrH lv own sp a.toNat GenF.Layouts.Form.byteSize) : a.toNat % 8 = 0 ∧
      ((sp.toNat ≤ a.toNat ∧ a.toNat + 24 ≤ 0xc0000000) ∨
        (0x10000000 ≤ a.toNat ∧ a.toNat + 24 ≤ 0x78000000)) := by
  obtain ⟨h8, ⟨h1, h2⟩ | ⟨c, hc, -, h1, h2⟩⟩ := h
  · exact ⟨h8, .inl ⟨h1, h2⟩⟩
  · have hk := hA.1.2.2.1.block c hc
    rw [hA.1.1, hA.1.2.1] at hk
    simp only [Hole.stop, GenF.Layouts.Form.byteSize] at hk h2
    exact ⟨h8, .inr ⟨by omega, by omega⟩⟩

/-- **`other`'s length word** at entry. -/
theorem glen (hpre : AddScaledPre E.f E.g E.lv E.own E.τ E.regs E.m) :
    E.m.getMem (E.regs .x11 + 16#64) = BitVec.ofNat 64 E.g.terms.length ∧ E.g.terms.length < 2 ^ 64 := by
  obtain ⟨-, -, -, -, gbs, hG, -⟩ := hpre
  unfold FormAtH at hG
  rw [show ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Form.terms = x from fun x => BitVec.add_zero x] at hG
  obtain ⟨cap, -, -, -, hl, hle, hlt, -⟩ := VecAtH.arr hG
  exact ⟨hl, by omega⟩

/-- **`other`'s terms at entry** (`OtherT`) and the end of its buffer below `2 ^ 64`, from `AddScaledPre`'s
`FormAtH` at `a1` with its blocks in use, not owned and apart from `self`'s header. -/
theorem otherT_of (hae : env.alloc = AllocEnv.image)
    (hpre : AddScaledPre E.f E.g E.lv E.own E.τ E.regs E.m) (hH : HeapPre env.alloc E.lv E.own E.τ E.m)
    (hgp : E.gp = (E.m.getMem (E.regs .x11 + 8#64)).toNat) :
    OtherT E ∧ E.gp + 40 * E.g.terms.length < 2 ^ 64 := by
  obtain ⟨-, -, -, -, gbs, hG, hgb⟩ := hpre
  obtain ⟨gh, hA, -, -⟩ := hH
  have hU : ∀ c ∈ gbs, Unowned E c := fun c hc => by
    obtain ⟨h1, h2, h3⟩ := hgb c hc
    exact ⟨h1, h2, by simpa [GenF.Layouts.Form.byteSize, Hole.stop] using h3⟩
  have hsub : ∀ c ∈ gbs, c ∈ E.lv := fun c hc => (hU c hc).1
  unfold FormAtH at hG
  rw [show ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Form.terms = x from fun x => BitVec.add_zero x] at hG
  obtain ⟨cap, buf, ebs, -, -, hle, -, -, hbuf, harr, rfl⟩ := VecAtH.arr hG
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 from rfl] at hbuf harr
  revert hgp
  generalize E.m.getMem (E.regs .x11 + 8#64) = P at hbuf harr
  intro hgp
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hbuf harr hle
  rcases Nat.eq_zero_or_pos E.g.terms.length with h0 | hl0
  · refine ⟨fun k hk => absurd hk (by omega), ?_⟩
    rw [h0, hgp]; exact P.isLt
  obtain ⟨bb, rfl, hba, hbs⟩ :
      ∃ bb : Hole, buf = [bb] ∧ bb.addr = P.toNat ∧ bb.size = alignSize (40 * cap) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, hb⟩
    · omega
    · exact hb
  have hbi := blk_img hae hA (hsub bb (List.mem_cons_self ..))
  have hal := Rv64mc.ProofF.Layout.le_alignSize' (40 * cap)
  refine ⟨fun j hj => ?_, by omega⟩
  have hjc : 40 * j + 40 ≤ 40 * cap := by omega
  refine ⟨by omega, ⟨bb, hU bb (List.mem_cons_self ..), by omega,
    by simp only [Hole.stop]; omega⟩, ?_⟩
  have hel := harr.2 j hj (by rw [harr.1]; exact hj)
  obtain ⟨hu, h24, h32⟩ := hel
  have ec : ∀ o, P + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 GenF.Layouts.VecUsizeE.f1 +
      BitVec.ofNat 64 o = BitVec.ofNat 64 (E.gp + 40 * j) + BitVec.ofNat 64 (24 + o) := fun o => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.VecUsizeE.f1, hgp]
    omega
  rw [ec] at h24 h32
  unfold UsizeVecAtH PVecAtH at hu
  obtain ⟨cap', buf', ebs', -, hl', hle', -, -, hbuf', harr', he'⟩ := VecAtH.arr hu
  have e0 : P + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 GenF.Layouts.VecUsizeE.f0 =
      BitVec.ofNat 64 (E.gp + 40 * j) := by
    rw [show BitVec.ofNat 64 GenF.Layouts.VecUsizeE.f0 = 0#64 from rfl, BitVec.add_zero, add_ofNat_eq, hgp]
  rw [e0] at hl' hbuf' harr'
  refine ⟨_, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], hl', h24, h32, ?_⟩
  generalize E.m.getMem (BitVec.ofNat 64 (E.gp + 40 * j) + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = q
    at hbuf' harr'
  rcases eq_or_ne E.g.terms[j].1 [] with hm | hm
  · exact .inl hm
  refine .inr ?_
  have hm0 : 0 < E.g.terms[j].1.length := List.length_pos_iff.2 hm
  simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at hbuf' harr'
  obtain ⟨bq, rfl, hqa, hqs⟩ :
      ∃ bq : Hole, buf' = [bq] ∧ bq.addr = q.toNat ∧ bq.size = alignSize (8 * cap') := by
    rcases hbuf' with ⟨h0, -⟩ | ⟨-, hb⟩
    · omega
    · exact hb
  have hjb : ebs[j]'(by rw [harr.1]; exact hj) ∈ ebs := List.getElem_mem _
  have hbq : bq ∈ [bb] ++ ebs.flatten :=
    List.mem_append_right _ (List.mem_flatten.2 ⟨_, hjb, by rw [he']; exact List.mem_cons_self ..⟩)
  have hqi := blk_img hae hA (hsub bq hbq)
  have hal' := Rv64mc.ProofF.Layout.le_alignSize' (8 * cap')
  refine ⟨⟨by omega, by omega, by omega, fun i hi => ?_⟩, bq, hU bq hbq, by omega,
    by simp only [Hole.stop]; omega⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := harr'.2 i hi (by rw [harr'.1]; exact hi)
  refine ⟨h1, ?_⟩
  rw [add_ofNat_eq] at h2
  exact h2

/-- The stack below the entry's `sp`, where the prologue writes. -/
abbrev StkW (env : EnvH) (E : En) (a : Word) : Prop :=
  env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (E.regs .x2).toNat

/-- **The prologue's second half** (labels 16 to 32, from pc 32): `other`'s length read; with none, straight to the
epilogue (`k616`), the stores to `sp + 0`, `8`, `32` skipped; else those stores, the registers set, and the loop's
head with `Inv` after no term (`k162`). -/
theorem body (F : Fx env p i L (E.regs .x2) E.m)
    (hpre : AddScaledPre E.f E.g E.lv E.own E.τ E.regs E.m) (hH : HeapPre env.alloc E.lv E.own E.τ E.m)
    (hgp : E.gp = (E.m.getMem (E.regs .x11 + 8#64)).toNat)
    (k162 : ∀ r M, Inv env E 0 r M → At p i Q ret (E.regs .x2) rest 162 r M)
    (k616 : ∀ r M, r .x2 = E.sp → SavedA E.sp E.regs M → env.Static M → M.code = E.m.code →
      FrameW (E.W env) E.m M → HeapK env E E.g.terms.length M → At p i Q ret (E.regs .x2) rest 616 r M)
    {r : Reg → Word} (h2 : r .x2 = E.regs .x2 + 0xffffffffffffff40#64) (h10 : r .x10 = E.regs .x10)
    (h11 : r .x11 = E.regs .x11) (h12 : r .x12 = E.regs .x12) (h13 : r .x13 = E.regs .x13)
    (hfr : FrameW (StkW env E) E.m M) (hsv : SavedA E.sp E.regs M) (hst : env.Static M) (hcd : M.code = E.m.code)
    (s16 : M.getMem (E.sp + 16#64) = E.regs .x12) (s24 : M.getMem (E.sp + 24#64) = E.regs .x13) :
    At p i Q ret (E.regs .x2) rest 32 r M := by
  have hp := F.hp
  have hroom := F.room
  have hW := F.win
  obtain ⟨wf1, -, -, -, wf5, -, wf7, wf8, -⟩ := F.win.winFacts
  obtain ⟨gh, hA, -, -⟩ := id hH
  obtain ⟨a10, w10⟩ := hdr_win hA wf5 wf7 hpre.1
  obtain ⟨a11, w11⟩ := hdr_win hA wf5 wf7 hpre.2.2.2.1
  have f10 : (E.regs .x10 + 8#64).toNat = (E.regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have f11 : (E.regs .x11 + 8#64).toNat = (E.regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
  have f16 : (E.regs .x11 + 16#64).toNat = (E.regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
  have hR := And.intro h2 (And.intro h10 (And.intro h11 (And.intro h12 h13)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [162, 616]
  all_goals have hS : ∀ a : Word, ¬ StkW env E a → M.getMem a = E.m.getMem a := hfr
  all_goals have n16 : ¬ StkW env E (E.regs .x11 + 16#64) := by unfold StkW; rw [f16]; omega
  all_goals obtain ⟨gl, glt⟩ := glen hpre
  all_goals have hK := heapK0 hpre hH hfr
  · have hg0 : E.g.terms.length = 0 := by
      rw [hS _ n16, gl] at hc
      have := congrArg BitVec.toNat hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt glt] at this
    exact k616 _ _ rfl hsv hst hcd hK.2 (by rw [hg0]; exact hK.1)
  have e160 : (E.regs .x2 + 18446744073709551456#64).toNat = (E.regs .x2).toNat - 160 := toNat_neg rfl (by omega)
  have e168 : (E.regs .x2 + 18446744073709551448#64).toNat = (E.regs .x2).toNat - 168 := toNat_neg rfl (by omega)
  have e176 : (E.regs .x2 + 18446744073709551440#64).toNat = (E.regs .x2).toNat - 176 := toNat_neg rfl (by omega)
  have e184 : (E.regs .x2 + 18446744073709551432#64).toNat = (E.regs .x2).toNat - 184 := toNat_neg rfl (by omega)
  have e192 : (E.regs .x2 + 18446744073709551424#64).toNat = (E.regs .x2).toNat - 192 := toNat_neg rfl (by omega)
  have n8 : ¬ StkW env E (E.regs .x11 + 8#64) := by unfold StkW; rw [f11]; omega
  have n10 : ¬ StkW env E (E.regs .x10 + 8#64) := by unfold StkW; rw [f10]; omega
  have hspo : ∀ o, o < 192 → (E.sp + BitVec.ofNat 64 o).toNat = (E.regs .x2).toNat - 192 + o := fun o ho => by
    rw [toNat_add_ofNat (by rw [e192]; omega), e192]
  have q8 : E.sp + 8#64 = E.regs .x2 + 18446744073709551432#64 := by rw [BitVec.add_assoc]; rfl
  have q16 : E.sp + 16#64 = E.regs .x2 + 18446744073709551440#64 := by rw [BitVec.add_assoc]; rfl
  have q24 : E.sp + 24#64 = E.regs .x2 + 18446744073709551448#64 := by rw [BitVec.add_assoc]; rfl
  have q32 : E.sp + 32#64 = E.regs .x2 + 18446744073709551456#64 := by rw [BitVec.add_assoc]; rfl
  rw [q16] at s16
  rw [q24] at s24
  have hfr2 : ∀ a : Word, ¬ StkW env E a → ∀ v0 v1 v2 : Word, (((M.setMem (E.regs .x2 + 18446744073709551432#64)
      v0).setMem (E.regs .x2 + 18446744073709551424#64) v1).setMem (E.regs .x2 + 18446744073709551456#64)
      v2).getMem a = E.m.getMem a := fun a ha v0 v1 v2 => by
    unfold StkW at ha
    simp (disch := (apply Tactic.ne_of_toNat; simp only [e160, e168, e176, e184, e192]; omega)) only
      [MachineState.getMem_setMem_ne]
    exact hfr a ha
  have hK2 := fun v0 v1 v2 => heapK0 hpre hH (M := ((M.setMem (E.regs .x2 + 18446744073709551432#64)
      v0).setMem (E.regs .x2 + 18446744073709551424#64) v1).setMem (E.regs .x2 + 18446744073709551456#64) v2)
    fun a ha => hfr2 a ha v0 v1 v2
  have hlen : 0 < E.g.terms.length := by
    rw [hS _ n16, gl] at hc
    exact Nat.pos_of_ne_zero fun h => hc (by rw [h])
  refine k162 _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (hK2 _ _ _).2, (hK2 _ _ _).1⟩, hlen, rfl, rfl, ?_, ?_, rfl⟩
  all_goals simp (disch := (apply Tactic.ne_of_toNat; simp only [e160, e168, e176, e184, e192, f10]; omega)) only
    [q8, q16, q24, q32, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, MachineState.code_setMem,
      Tactic.rf_get_x8, Tactic.rf_get_x23, s16, s24]
  · exact BitVec.xor_comm _ _
  · rw [hS _ n8, hS _ n16, gl, hgp]
    apply BitVec.eq_of_toNat_eq
    have := (E.m.getMem (E.regs .x11 + 8#64)).isLt
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  · refine hsv.keep fun o h1 h2 => ?_
    simp (disch := (apply Tactic.ne_of_toNat; rw [hspo o (by omega)]; simp only [e160, e184, e192]; omega)) only
      [MachineState.getMem_setMem_ne]
  · refine env.static_frame M _ (fun a h1 h2 => ?_) hst
    have := env.layout
    simp (disch := (apply Tactic.ne_of_toNat; simp only [e160, e184, e192]; omega)) only
      [MachineState.getMem_setMem_ne]
  · exact hcd
  · rw [hS _ n8, hgp, Nat.mul_zero, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option maxHeartbeats 360000 in -- one executor run of 16 instructions, then 15 reads through 15 stores
/-- **The prologue** (labels 0 to 32, from the entry): the frame, the saved registers and the weight's limbs stored,
then `body`; continuation style, `k162` the loop's head and `k616` the epilogue. -/
theorem prologue (F : Fx env p i L (E.regs .x2) E.m)
    (hpre : AddScaledPre E.f E.g E.lv E.own E.τ E.regs E.m) (hH : HeapPre env.alloc E.lv E.own E.τ E.m)
    (hst : env.Static E.m) (hgp : E.gp = (E.m.getMem (E.regs .x11 + 8#64)).toNat)
    (k162 : ∀ r M, Inv env E 0 r M → At p i Q ret (E.regs .x2) rest 162 r M)
    (k616 : ∀ r M, r .x2 = E.sp → SavedA E.sp E.regs M → env.Static M → M.code = E.m.code →
      FrameW (E.W env) E.m M → HeapK env E E.g.terms.length M → At p i Q ret (E.regs .x2) rest 616 r M) :
    At p i Q ret (E.regs .x2) rest 0 E.regs E.m := by
  have hp := F.hp
  have hroom := F.room
  have hW := F.win
  obtain ⟨wf1, -, -, -, -, -, -, wf8, -⟩ := F.win.winFacts
  unfold At
  rv_symTH hp stop [32]
  have e8 : (E.regs .x2 + 18446744073709551608#64).toNat = (E.regs .x2).toNat - 8 := toNat_neg rfl (by omega)
  have e16 : (E.regs .x2 + 18446744073709551600#64).toNat = (E.regs .x2).toNat - 16 := toNat_neg rfl (by omega)
  have e24 : (E.regs .x2 + 18446744073709551592#64).toNat = (E.regs .x2).toNat - 24 := toNat_neg rfl (by omega)
  have e32 : (E.regs .x2 + 18446744073709551584#64).toNat = (E.regs .x2).toNat - 32 := toNat_neg rfl (by omega)
  have e40 : (E.regs .x2 + 18446744073709551576#64).toNat = (E.regs .x2).toNat - 40 := toNat_neg rfl (by omega)
  have e48 : (E.regs .x2 + 18446744073709551568#64).toNat = (E.regs .x2).toNat - 48 := toNat_neg rfl (by omega)
  have e56 : (E.regs .x2 + 18446744073709551560#64).toNat = (E.regs .x2).toNat - 56 := toNat_neg rfl (by omega)
  have e64 : (E.regs .x2 + 18446744073709551552#64).toNat = (E.regs .x2).toNat - 64 := toNat_neg rfl (by omega)
  have e72 : (E.regs .x2 + 18446744073709551544#64).toNat = (E.regs .x2).toNat - 72 := toNat_neg rfl (by omega)
  have e80 : (E.regs .x2 + 18446744073709551536#64).toNat = (E.regs .x2).toNat - 80 := toNat_neg rfl (by omega)
  have e88 : (E.regs .x2 + 18446744073709551528#64).toNat = (E.regs .x2).toNat - 88 := toNat_neg rfl (by omega)
  have e96 : (E.regs .x2 + 18446744073709551520#64).toNat = (E.regs .x2).toNat - 96 := toNat_neg rfl (by omega)
  have e104 : (E.regs .x2 + 18446744073709551512#64).toNat = (E.regs .x2).toNat - 104 := toNat_neg rfl (by omega)
  have e168 : (E.regs .x2 + 18446744073709551448#64).toNat = (E.regs .x2).toNat - 168 := toNat_neg rfl (by omega)
  have e176 : (E.regs .x2 + 18446744073709551440#64).toNat = (E.regs .x2).toNat - 176 := toNat_neg rfl (by omega)
  have hly := env.layout
  refine body F hpre hH hgp k162 k616 rfl rfl rfl rfl rfl (fun a ha => ?_) ?_
    (env.static_frame E.m _ (fun a h1 h2 => ?_) hst) (by simp only [MachineState.code_setMem]) ?_ ?_
  all_goals try unfold StkW at ha
  all_goals try unfold SavedA
  all_goals simp (disch := (apply Tactic.ne_of_toNat; simp only [e8, e16, e24, e32, e40, e48, e56, e64, e72, e80,
      e88, e96, e104, e168, e176]; omega)) only
    [En.sp, BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, and_self]

/-- **The epilogue from the loop's exit**: `Core` after every term of `other`, as `iter`'s `hexit` gives it. -/
theorem epilogue_core (F : Fx env p i L (E.regs .x2) E.m) (hret : E.regs .x1 = ret)
    (hk : ∀ r' m', Ret env E ret r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {r : Reg → Word} (hC : Core env E E.g.terms.length M) (h2 : r .x2 = E.sp) :
    At p i Q ret (E.regs .x2) rest 616 r M :=
  let ⟨_, _, _, _, _, hsv, hst, hcd, hfw, hH⟩ := hC
  epilogue F hret hk h2 hsv hst hcd hfw hH

end Rv64mc.ProofF.Layout.AddScaled

/--
info: 'Rv64mc.ProofF.Layout.AddScaled.prologue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.AddScaled.prologue

/--
info: 'Rv64mc.ProofF.Layout.AddScaled.epilogue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.AddScaled.epilogue
