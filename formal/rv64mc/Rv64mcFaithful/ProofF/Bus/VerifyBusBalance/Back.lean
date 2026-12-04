/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Back

  **Part B20 of `verify_bus_balance`, `y`** (wave B2), labels 1778 to 1842: from `Prods` (or the unchecked replay at
  1809), `poly_eval` of the products against the claim (its mismatch to `ErrL` at 2461), the products' buffer freed,
  `y`'s buffer allocated (`__rust_alloc`'s stop without room) and its `step` samples (the cached challenge, or
  `duplex` and the squeeze), to `Ys` (label 1843). The exit at 1809 from 1799 (no products) is dead.

  ## Main definitions

  * `BK`: what the layer's back keeps, `LyK` with the children
  * `Y0`: label 1809, the products checked or not checked; `YL`: label 1828, `j` of `y`'s samples stored

  ## Main results

  * `ys_eq`, `step_eqM`, `step_none_ys`, `step_some`: `ysRun` and `Model.gkrStepRust` through it
  * `Vx.lyk_free`, `Vx.lyk_w0`, `Vx.childrenAt_live`: `LyK` across a free and across the stack and the sponge
  * `y0_prods`, `y0_chk`: labels 1778 to 1808, and B13's unchecked exit, to `Y0`
  * `y0_yl`, `yl_step` (with `yl_tail`, `yl_next`), `yl_loop`, `ys_of`: the allocation, one sample, the loop, `Ys`
  * `b20_y`, `b20`, `b20u`: part B20, from `Y0`, from `Prods` and from B13's unchecked exit
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ProdLoop

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-! ## The Model -/

/-- **`ysRun` from `chRun`**: `none` where the transcript is checked and the products miss the claim, else `y`'s
samples. -/
theorem ys_eq {Ly : Nat} {vs pt : List E} {ti : Model.TState} {c cl : E} {xs : List E} {ch : List (List E)}
    {t3 : Model.TState} (h1 : (chRun Ly vs pt 3).run ti = some ((c, xs, cl, ch), t3)) :
    (ysRun Ly vs pt).run ti = if t3.checked = true ∧ cl ≠ Model.polyEvalRust (prods ch) c then none else
      ((Model.TM.samples (layerStep Ly)).run t3).map fun y => ((c, xs, cl, ch, y.1), y.2) := by
  unfold ysRun
  rw [StateT.run_bind, h1]
  simp only
  rw [gb_step]
  have e1 : (Model.TM.checked).run t3 = some (t3.checked, t3) := rfl
  have e2 : ∀ (q : Prop) [Decidable q], (Model.TM.require q).run t3 = if q then some ((), t3) else none :=
    fun _ _ => rfl
  have e3 : (pure () : Model.TM Unit).run t3 = some ((), t3) := rfl
  cases hc : t3.checked <;> by_cases he : cl = Model.polyEvalRust (prods ch) c <;>
    simp [Model.TM.whenChecked, StateT.run_bind, e1, e2, e3, hc, he, grind_zero, Option.map]

/-- **A layer is `ysRun`, then the children's evaluations at `y`.** -/
theorem step_eqM (Ly : Nat) (vs pt : List E) :
    Model.gkrStepRust Ly vs pt = (do
      let (_, x, _, ch, y) ← ysRun Ly vs pt
      let v ← Model.TM.ofOption (ch.mapM fun child => Model.multilinearEvalRust child y)
      Pure.pure (v, y ++ x)) := by
  unfold Model.gkrStepRust ysRun chRun scRun
  simp only [childrenRun, bind_assoc, pure_bind, layerStep]
  rfl

theorem step_none_ys {Ly : Nat} {vs pt : List E} {ti : Model.TState} (h : (ysRun Ly vs pt).run ti = none) :
    (Model.gkrStepRust Ly vs pt).run ti = none := by
  rw [step_eqM]; exact bind_none h

theorem step_some {Ly : Nat} {vs pt : List E} {ti ty : Model.TState} {c cl : E} {xs ys : List E}
    {ch : List (List E)} {v : List E} (h : (ysRun Ly vs pt).run ti = some ((c, xs, cl, ch, ys), ty))
    (hm : ch.mapM (fun child => Model.multilinearEvalRust child ys) = some v) :
    (Model.gkrStepRust Ly vs pt).run ti = some ((v, ys ++ xs), ty) := by
  rw [step_eqM, StateT.run_bind, h]
  simp [hm, Model.TM.ofOption]

theorem limbs_eq {x y : E} (h : Model.limbs x = Model.limbs y) : x = y := by
  have := congrArg Model.ofLimbsW h
  rwa [Model.ofLimbsW_limbs, Model.ofLimbsW_limbs] at this

/-! ## The heap -/

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

set_option maxHeartbeats 1000000 in
/-- **`LyK` across a free** of its block `pb` (`deallocate`'s step over the live set without it, the `used` store
merged), the other blocks' bytes and the frame kept. -/
theorem lyk_free {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {cc : E} {xs : List E} {pb : Hole} {ex : List Hole} {spent : Nat} {tt : Model.TState}
    {M M' : MachineState} {regs' : Reg → Word}
    (h : LyK env l bs live0 R0 m0 τ0 live regs M bL wb w b ct Ly vs pt vp vc eqp xp cc xs (pb :: ex) spent tt)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ + gkrP Ly pt.length ≤ τ0 + gkrTop l + spent) {l' : HoleList}
    (hdl : g.list.deallocate pb.addr pb.size = some l') {sp' : Word} (hsp : sp'.toNat ≤ (spOf R0).toNat)
    (hf : FrameW (StepW env (live.erase pb) sp') M M')
    (hA' : AllocAt env.alloc M' ⟨l', g.used - pb.size⟩ (live.erase pb))
    (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19) :
    LyK env l bs live0 R0 m0 τ0 (live.erase pb) regs' M' bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent tt ∧
      (∀ c ∈ live.erase pb, ∀ y : Word, c.addr ≤ y.toNat → y.toNat < c.addr + c.size → M'.getMem y = M.getMem y) ∧
      ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hp := h.lk.heap.perm
  have hpb : pb ∈ live := h.hex pb (List.mem_append_right _ (List.mem_cons_self ..))
  have hp1 : live.Perm (pb :: (lcOwn R0 M bL wb vp vc ++ (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++
      eBuf xp pt.length ++ ex) ++ live0)) :=
    hp.trans (List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons]; omega)
  have hp2 : (live.erase pb).Perm (lcOwn R0 M bL wb vp vc ++ (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++
      eBuf xp pt.length ++ ex) ++ live0) := by
    have := hp1.erase pb; simpa using this
  have hin : ∀ c ∈ lcOwn R0 M bL wb vp vc ++ (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++
      eBuf xp pt.length ++ ex) ++ live0, c ∈ live.erase pb := fun c hc => hp2.symm.subset hc
  have hl' : ∀ c ∈ live0, c ∈ live.erase pb := fun c hc => hin c (List.mem_append_right _ hc)
  have nb : ∀ c ∈ live.erase pb, ∀ y : Word, c.addr ≤ y.toNat → y.toNat < c.addr + c.size →
      M'.getMem y = M.getMem y := fun c hc y h3 h4 => hf y (notStep_block hA' hc h3 h4)
  have kf : ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hf _ (notStep_frame (by omega) hsp (by rw [V.frame_toNat hc]; omega))
  have e : lcOwn R0 M' bL wb vp vc = lcOwn R0 M bL wb vp vc := by
    unfold lcOwn; rw [kf 0x120 (by decide), kf 0xc0 (by decide)]
  have ho : ∀ c ∈ lcOwn R0 M bL wb vp vc, c ∈ live.erase pb := fun c hc =>
    hin c (List.mem_append_left _ (List.mem_append_left _ hc))
  have hx : ∀ c ∈ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++ eBuf xp pt.length ++ ex,
      c ∈ live.erase pb := fun c hc => hin c (List.mem_append_left _ (List.mem_append_right _ hc))
  have hlc0 := V.lc_keep0 h.lk.lc hA hf (fun x hx _ => notStep_frame (by omega) hsp (by
    rcases hx with ⟨c, hc, h1, -⟩ | ⟨h1, -⟩ <;> omega)) fun c hc x h1 h2 => notStep_block hA' (ho c hc) h1 h2
  have mono : ∀ {a n cap}, (∀ c ∈ eBuf a cap, c ∈ live.erase pb) → BufLive live a n cap →
      BufLive (live.erase pb) a n cap := fun hc h' => by
    rcases h' with h' | ⟨-, h2, h3⟩
    · exact .inl h'
    · exact .inr ⟨hc, h2, h3⟩
  have hlc : LC env l R0 m0 (live.erase pb) M' bL wb w b ct vp vc vs pt :=
    { hlc0 with
      values := ⟨mono (fun c hc => ho c (List.mem_append_left _ (List.mem_append_right _ hc))) hlc0.values.1,
        hlc0.values.2⟩
      point := ⟨mono (fun c hc => ho c (List.mem_append_right _ (by
        rw [kf 0x120 (by decide), kf 0xc0 (by decide)] at hc; exact hc))) hlc0.point.1,
        hlc0.point.2⟩ }
  refine ⟨⟨⟨V.fr_step h.lk.fr hf hl' hsp r2, r25.trans h.lk.res, r27.trans h.lk.la, r26.trans h.lk.alloc,
    ⟨r21.trans h.lk.push.1, r19.trans h.lk.push.2⟩, hlc, (kf 0x158 (by decide)).trans h.lk.layer,
    ⟨by rw [e]; exact hp2, ⟨τ, ⟨l', g.used - pb.size⟩, hA', by simp, (free_hi hA.1 hpb hdl).trans hτg⟩,
      ⟨τ, ⟨⟨l', g.used - pb.size⟩, hA', by simp, (free_hi hA.1 hpb hdl).trans hτg⟩, hτ⟩⟩⟩,
    (kf 0xb0 (by decide)).trans h.ev0, by rw [kf 0xb8 (by decide)]; exact h.ev8, h.vlen,
    (kf 0x78 (by decide)).trans h.p78, (kf 0x80 (by decide)).trans h.e80, (kf 0x88 (by decide)).trans h.e88,
    (kf 0xa8 (by decide)).trans h.ea8, (kf 0xa0 (by decide)).trans h.comb_lo, h.eqa,
    V.ents_keep h hA fun c hc => nb c (hx c (List.mem_append_left _ (List.mem_append_left _ hc))),
    ⟨h.xs.1, mono (fun c hc => hx c (List.mem_append_left _ (List.mem_append_right _ hc))) h.xs.2.1,
      buf_keep hA hf (by rw [h.xs.1]; exact h.xs.2.1) h.xs.2.2 fun c hc y h3 h4 =>
        notStep_block hA' (hx c (List.mem_append_left _ (List.mem_append_right _ hc))) h3 h4⟩, ?_⟩, nb, kf⟩
  -- the transcript: its blocks are the entry's, still in use
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  refine h.transcript.keep hf (fun x h1 h2 hw => V.notStep_ta hl' (by omega) h1 h2 hw) (fun x h1 h2 hw => ?_)
    (fun c hc x h1 h2 hw => ?_)
  · have hal := h.transcript.proof.aligned
    rw [h.lk.fr.proof] at h1 h2 hal
    have ho' := V.pre.2.1.2.2.2.1
    have hr := V.pre.2.1.2.1.2.2.1
    simp only [GenF.Layouts.Proof.byteSize] at h2 ho' hr
    have hs2 : x.toNat < env.stackLimit.toNat ∨ top.toNat ≤ x.toNat := by
      rw [V.x2] at hr; unfold ReadOk at hr; omega
    exact notStep_off hA' (sp := top) hs2 ho' hl' (by omega) (by omega) (by omega) hw
  · have hbl := hl' c (V.pre.2.1.1 c hc)
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA' hbl
    rcases hw with ⟨h5, h6⟩ | hw | hw | ⟨-, -, hp'⟩
    · omega
    · exact hw
    · omega
    · exact hp' ⟨c, hbl, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

set_option maxHeartbeats 1000000 in
/-- **`LyK` across writes to a callee's stack and the sponge**, the transcript at `tt'`; its own blocks' bytes and the
frame kept. -/
theorem lyk_w0 {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {cc : E} {xs : List E} {ex : List Hole} {spent : Nat} {tt tt' : Model.TState}
    {M M' : MachineState} {regs' : Reg → Word}
    (h : LyK env l bs live0 R0 m0 τ0 live regs M bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent tt)
    {W : Word → Prop} (hf : FrameW W M M')
    (hW : ∀ x, W x → (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨ TaS R0 x)
    (htr : TranscriptAtH env M' (R0 .x12) tt' bs)
    (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19) :
    LyK env l bs live0 R0 m0 τ0 live regs' M' bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent tt' ∧
      (∀ c ∈ ex, ∀ y : Word, c.addr ≤ y.toNat → y.toNat < c.addr + c.size → M'.getMem y = M.getMem y) ∧
      ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.lk.heap.budget
  have hp : live.Perm (lcOwn R0 M bL wb vp vc ++ (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++
      eBuf xp pt.length ++ ex) ++ [] ++ live0) := by rw [List.append_nil]; exact h.lk.heap.perm
  have hW' : ∀ x, W x → LWr env R0 [] x := fun x hx => (hW x hx).elim .inl fun h => .inr (.inr (.inl h))
  have nb : ∀ c ∈ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++ eBuf xp pt.length ++ ex, ∀ y : Word,
      c.addr ≤ y.toNat → y.toNat < c.addr + c.size → M'.getMem y = M.getMem y := fun c hc y h3 h4 =>
    hf y fun hw => V.nw_own hA hp (List.mem_append_right _ hc) h3 h4 (hW' y hw)
  have kf : ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hf _ fun hw => by
      have ec := V.frame_toNat (R0 := R0) hc
      rcases hW _ hw with ⟨-, h2⟩ | ⟨h3, h4⟩
      · omega
      · have := V.ta_off h3 (by simp only [GenF.Layouts.Sponge.byteSize,
          GenF.Layouts.Transcript.byteSize] at h4 ⊢; omega)
        omega
  refine ⟨⟨V.lk_keep h.lk hf (fun x hx => ?_) r2 r25 r27 r26 r21 r19, (kf 0xb0 (by decide)).trans h.ev0,
    by rw [kf 0xb8 (by decide)]; exact h.ev8, h.vlen,
    (kf 0x78 (by decide)).trans h.p78, (kf 0x80 (by decide)).trans h.e80, (kf 0x88 (by decide)).trans h.e88,
    (kf 0xa8 (by decide)).trans h.ea8, (kf 0xa0 (by decide)).trans h.comb_lo, h.eqa,
    V.ents_keep h hA fun c hc => nb c (List.mem_append_left _ (List.mem_append_left _ hc)),
    ⟨h.xs.1, h.xs.2.1, buf_keep hA hf (by rw [h.xs.1]; exact h.xs.2.1) h.xs.2.2 fun c hc y h3 h4 hw =>
      V.nw_own hA hp (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hc))) h3 h4
        (hW' y hw)⟩, htr⟩, fun c hc => nb c (List.mem_append_right _ hc), kf⟩
  rcases hW' x hx with h1 | h1 | h1 | ⟨e, he, -⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl h1))
  · simp at he

end Vx

/-! ## The cuts -/

/-- **What the layer's back keeps**: `LyK` with its other blocks `ex` then the children's `cho`, the equalities at
`sp + 0x40`, `x` at `sp + 0xe0`, the children. -/
structure BK (env : EnvH) (l : Model.LayoutRust) (bs live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole) (w : List E) (b ct : E)
    (L : Nat) (vs pt : List E) (vp : Word) (vc : Nat) (eqp xp : Word) (c : E) (xs : List E) (ch : List (List E))
    (cho ex : List Hole) (spent : Nat) (tt : Model.TState) : Prop where
  lyk : LyK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct L vs pt vp vc eqp xp c xs (ex ++ cho) spent tt
  e40 : m.getMem (spOf R0 + 0x40#64) = eqp
  ee0 : m.getMem (spOf R0 + 0xe0#64) = xp
  cho : chOwn m (spOf R0) = cho
  children : ChildrenAt R0 live m (2 ^ layerStep L) ch

/-- **`Y0`, label 1809**: the products checked (or the transcript unchecked), their buffer freed; the transcript in
`x8`, the children's count in `x22`. -/
structure Y0 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (vp : Word)
    (vc : Nat) (eqp xp : Word) (c : E) (xs : List E) (cl : E) (ch : List (List E)) (cho : List Hole)
    (t3 : Model.TState) : Prop where
  bk : BK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct L vs pt vp vc eqp xp c xs ch cho []
    (layerSpent L pt.length 7) t3
  tr : regs .x8 = R0 .x12
  n : regs .x22 = 3#64
  model : Head l t w b sh ct tc L vs pt ti ∧ (chRun L vs pt 3).run ti = some ((c, xs, cl, ch), t3) ∧
    (t3.checked = true → cl = Model.polyEvalRust (prods ch) c)

/-- **`YL j`, label 1828**: `y`'s buffer at `yp` (in `x9`), its first `j` samples `ys` stored, at `tj`; the cursor
`x8`, the count `x18` up to `0`, the ground challenge's tag word in `x10`. -/
structure YL (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (vp : Word)
    (vc : Nat) (eqp xp : Word) (c : E) (xs : List E) (cl : E) (ch : List (List E)) (cho : List Hole)
    (t3 : Model.TState) (yp : Word) (j : Nat) (ys : List E) (tj : Model.TState) : Prop where
  bk : BK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct L vs pt vp vc eqp xp c xs ch cho
    [⟨yp.toNat, alignSize (16 * layerStep L)⟩] (layerSpent L pt.length 8) tj
  y : regs .x9 = yp ∧ yp.toNat % 8 = 0
  cur : regs .x8 = yp + BitVec.ofNat 64 (16 * j + 8) ∧ regs .x18 + BitVec.ofNat 64 (layerStep L - j) = 0#64 ∧
    regs .x10 = m.getMem (R0 .x12)
  sz : m.getMem (spOf R0 + 0x1f8#64) = BitVec.ofNat 64 (layerStep L) ∧
    m.getMem (spOf R0 + 0x1f0#64) = BitVec.ofNat 64 (16 * layerStep L)
  yb : ys.length = j ∧ j ≤ layerStep L ∧ EsAt m yp ys
  n : regs .x22 = 3#64
  model : Head l t w b sh ct tc L vs pt ti ∧ (chRun L vs pt 3).run ti = some ((c, xs, cl, ch), t3) ∧
    (t3.checked = true → cl = Model.polyEvalRust (prods ch) c) ∧ (Model.TM.samples j).run t3 = some (ys, tj)

/-! ## `LyK` from and to the cuts -/

/-- **`LSlots` from `LyK`**, the equalities at `sp + 0x40`. -/
theorem lslots_of {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {cc : E} {xs : List E} {ex : List Hole} {spent : Nat} {tt : Model.TState}
    (h : LyK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent tt) :
    LSlots env l R0 m0 live m bL wb w b ct Ly vs pt eqp cc (regs .x25) (regs .x27) (regs .x26) (regs .x21)
      (regs .x19) :=
  ⟨h.lk.lc.ta, h.lk.res, h.lk.la, h.lk.lc.lm, h.lk.lc.lb, h.lk.lc.beta, h.lk.lc.weights, h.lk.lc.layouts,
    ⟨h.lk.alloc, h.lk.lc.alloc8⟩, h.lk.push, h.lk.lc.lens, h.lk.lc.consts, h.lk.lc.ptrs, h.lk.lc.count,
    ⟨h.lk.layer, h.p78⟩, ⟨by rw [h.ev0, h.ev8, ← h.vlen]; exact h.lk.lc.values.1, by rw [h.ev0]; exact
      h.lk.lc.values.2⟩, h.lk.lc.point,
    ⟨h.e80, h.e88, h.eqa, fun e he => h.hex e (List.mem_append_left _ (List.mem_append_left _ he)), h.ents⟩,
    h.comb_lo⟩

/-- **`LyK` from `Prods`**, the frame's spilled words reloaded into the registers; the products' block first. -/
theorem lyk_prods {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : Prods env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = m.getMem (spOf R0 + 0x10#64))
    (r27 : regs' .x27 = m.getMem (spOf R0 + 0x8#64)) (r26 : regs' .x26 = m.getMem (spOf R0 + 0x68#64))
    (r21 : regs' .x21 = m.getMem (spOf R0 + 0x18#64)) (r19 : regs' .x19 = m.getMem (spOf R0 + 0x38#64)) :
    LyK env l bs live0 R0 m0 τ0 live regs' m bL wb w b ct Ly vs pt (m.getMem (spOf R0 + 0xb0#64))
      (m.getMem (spOf R0 + 0xb8#64)).toNat (m.getMem (spOf R0 + 0x40#64)) (m.getMem (spOf R0 + 0xe0#64)) c xs
      (⟨(regs .x18).toNat, alignSize 48⟩ :: chOwn m (spOf R0)) (layerSpent Ly pt.length 7) t3 := by
  have hv := head_vlen h.model.1
  obtain ⟨ts, hsc, -⟩ := ch_sc h.model.2.1
  have eb : eBuf (regs .x18) 3 = [⟨(regs .x18).toNat, alignSize 48⟩] := by simp [vBuf]
  have hp : live.Perm (lcOwn R0 m bL wb (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat ++
      (vBuf GenF.Layouts.OptionE.byteSize (m.getMem (spOf R0 + 0x40#64)) pt.length ++
        eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++
        (⟨(regs .x18).toNat, alignSize 48⟩ :: chOwn m (spOf R0))) ++ live0) := by
    refine h.heap.perm.trans (List.perm_iff_count.2 fun a => ?_)
    simp only [lcOwn, lOwn, eb, List.count_append, List.count_cons, List.count_nil]
    omega
  obtain ⟨-, hal, hbud⟩ := h.heap
  exact ⟨⟨{ h.fr with sp := r2 }, r25.trans h.slots.res, r27.trans h.slots.la, r26.trans h.slots.alloc.1,
    ⟨r21.trans h.slots.push.1, r19.trans h.slots.push.2⟩,
    ⟨h.slots.ta, h.slots.lm, h.slots.lb, h.slots.beta, h.slots.weights, h.slots.layouts, h.slots.alloc.2,
      h.slots.lens, h.slots.consts, h.slots.ptrs, h.slots.count, ⟨by rw [hv]; exact h.slots.values.1,
      h.slots.values.2⟩, h.slots.point⟩, h.slots.layer.1, ⟨hp, hal, hbud⟩⟩, rfl, rfl, hv, h.slots.layer.2,
    h.slots.eqs.1, h.slots.eqs.2.1, h.x.1, h.slots.comb_lo, h.slots.eqs.2.2.1, h.slots.eqs.2.2.2.2,
    ⟨sc_len hsc, h.x.2.1, h.x.2.2⟩, h.transcript⟩

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

omit V in
set_option maxHeartbeats 1000000 in
/-- **`ErrL` at 2461** from `LyK` with the products' block (`x18`, three: `x9`) first, the children's count in
`x22`, a layer that fails. -/
theorem errl_y {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cho : List Hole}
    {tt : Model.TState} {M : MachineState}
    (hK : LyK env l bs live0 R0 m0 τ0 live regs M bL wb w b ct Ly vs pt vp vc eqp xp c xs
      (⟨(regs .x18).toNat, alignSize 48⟩ :: cho) (layerSpent Ly pt.length 7) tt)
    (e40 : M.getMem (spOf R0 + 0x40#64) = eqp) (ee0 : M.getMem (spOf R0 + 0xe0#64) = xp)
    (hcho : chOwn M (spOf R0) = cho) (hH : Head l t w b sh ct tc Ly vs pt ti)
    (hn : (Model.gkrStepRust Ly vs pt).run ti = none) (r9 : regs .x9 = 3#64) (r22 : regs .x22 = 3#64) :
    ErrL env l t live0 R0 m0 τ0 live regs M bc 2461 bL wb w := by
  have hLy := heads_layer hH
  have hn64 : pt.length < 2 ^ 64 := by have := gkr0_depth hH.1; omega
  have hH' := LHeap.heapAt (bc := bc) hK.lk.heap (spent_le hLy.1 _ _)
  refine ⟨⟨hK.lk.fr.toFrE, vbb_errL hH hn, hK.lk.alloc, hK.lk.lc.layouts⟩, hK.lk.res, hK.lk.lc.alloc8,
    fun h => by rcases h with h | h <;> exact absurd h (by decide), fun h => absurd h (by decide),
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, hK.lk.lc.weights,
    ⟨hH'.perm.trans ?_, hH'.allocator, hH'.budget⟩⟩
  have e9 : (regs .x9).toNat = 3 := by rw [r9]; rfl
  have e22 : (regs .x22).toNat = 3 := by rw [r22]; rfl
  have eb : eBuf (regs .x18) 3 = [⟨(regs .x18).toNat, alignSize 48⟩] := by simp [vBuf]
  have hc : ∀ a, (childBufs M (M.getMem (spOf R0 + 0x148#64)) 3).count a +
      (vBuf GenF.Layouts.Vec.byteSize (M.getMem (spOf R0 + 0x148#64))
        (M.getMem (spOf R0 + 0x70#64)).toNat).count a = cho.count a := fun a => by
    rw [← hcho, chOwn, List.count_append]
  simp only [layerErrRest, (by decide : ¬ (2461 : Nat) = 2355), (by decide : ¬ (2461 : Nat) = 2603),
    (by decide : ¬ (2461 : Nat) = 2482), ↓reduceIte, lcOwn, e9, e22, eb, e40, ee0, hK.ev0, hK.ev8, hK.ea8, hK.e80,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  refine List.perm_iff_count.2 fun a => ?_
  have := hc a
  simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
  omega

omit V in
/-- **`ChildrenAt` under another live set** holding the children's blocks. -/
theorem childrenAt_live {M : MachineState} {n : Nat} {ch : List (List E)} {live' : List Hole}
    (h : ChildrenAt R0 live M n ch) (hown : ∀ e ∈ chOwn M (spOf R0), e ∈ live') : ChildrenAt R0 live' M n ch := by
  obtain ⟨hc8, h70, hpa, hlen, hj⟩ := h
  refine ⟨hc8, h70, hpa, hlen, fun j hjl => ?_⟩
  obtain ⟨c16, cl, cb, ce⟩ := hj j hjl
  have hj3 : j < 3 := hlen ▸ hjl
  refine ⟨c16, cl, ?_, ce⟩
  rcases cb with h0 | ⟨-, h2, h3⟩
  · exact .inl h0
  refine .inr ⟨fun e he => hown e (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj3, ?_⟩)), h2, h3⟩
  have a8 : M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + 8#64 =
      M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have a0 : M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) =
      M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) := rfl
  rw [← a8]
  exact he

set_option maxHeartbeats 1000000 in
/-- **`Y0` after the products' check** (labels 1778 to 1808): `poly_eval`'s stack `hf1`, the products' free `hf2`
and `used` lowered (at `A`). -/
theorem y0_mk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : Prods env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ + gkrP Ly pt.length ≤ τ0 + gkrTop l + layerSpent Ly pt.length 7) {m1 m2 : MachineState}
    (hf1 : FrameW (StackW env (spOf R0) fun _ => False) m m1) {l' : HoleList}
    (hd : g.list.deallocate (regs .x18).toNat (alignSize 48) = some l')
    (hf2 : FrameW (StepW env (live.erase ⟨(regs .x18).toNat, alignSize 48⟩) (spOf R0)) m1 m2)
    (hA2 : AllocAt env.alloc m2 ⟨l', g.used - alignSize 48⟩ (live.erase ⟨(regs .x18).toNat, alignSize 48⟩))
    (hcl : t3.checked = true → cl = Model.polyEvalRust (prods ch) c) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = m.getMem (spOf R0 + 0x10#64))
    (r27 : regs' .x27 = m.getMem (spOf R0 + 0x8#64)) (r26 : regs' .x26 = m.getMem (spOf R0 + 0x68#64))
    (r21 : regs' .x21 = m.getMem (spOf R0 + 0x18#64)) (r19 : regs' .x19 = m.getMem (spOf R0 + 0x38#64))
    (r8 : regs' .x8 = m.getMem (spOf R0 + 0x160#64)) (r22 : regs' .x22 = m.getMem (spOf R0 + 0xc8#64)) :
    Y0 env l t bs live0 R0 m0 τ0 (live.erase ⟨(regs .x18).toNat, alignSize 48⟩) regs' m2 bL wb w b sh ct tc Ly vs pt
      ti (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat (m.getMem (spOf R0 + 0x40#64))
      (m.getMem (spOf R0 + 0xe0#64)) c xs cl ch (chOwn m (spOf R0)) t3 := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hK0 := lyk_prods h r2 r25 r27 r26 r21 r19
  have htr1 := V.tr_keep h.transcript h.fr.proof hA hf1 (fun x hx => hx.elim (fun h => .inl (.inl h)) False.elim) hl
    (Nat.le_refl _)
  obtain ⟨hK1, kb1, kf1⟩ := V.lyk_w0 hK0 hf1 (fun x hx => hx.elim .inl False.elim) htr1 r2 rfl rfl rfl rfl rfl
  have hA1 : AllocAt env.alloc m1 g live := allocAt_frameW hA hf1 fun x hx => by
    rcases hx with ⟨h3, -⟩ | h3
    · exact notStep_frame (Nat.le_refl _) (Nat.le_refl _) h3
    · exact h3.elim
  obtain ⟨hK2, kb2, kf2⟩ := V.lyk_free hK1 hA1 hτg hτ hd (Nat.le_refl _) hf2 hA2 r2 rfl rfl rfl rfl rfl
  have kf : ∀ c, c < 0x5d0 → m2.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => (kf2 c hc).trans (kf1 c hc)
  have hown : ∀ e ∈ chOwn m (spOf R0), e ∈ live := fun e he =>
    hK0.hex e (List.mem_append_right _ (List.mem_cons_of_mem _ he))
  have hown' : ∀ e ∈ chOwn m (spOf R0), e ∈ live.erase ⟨(regs .x18).toNat, alignSize 48⟩ := fun e he =>
    hK2.hex e (List.mem_append_right _ he)
  obtain ⟨hch, hcho⟩ := childrenAt_keep hA h.children hown (fun b hb => hb) (kf 0x148 (by decide))
    (kf 0x70 (by decide)) (kf 0xc8 (by decide)) fun e he y h3 h4 =>
      (kb2 e (hown' e he) y h3 h4).trans (kb1 e (List.mem_cons_of_mem _ he) y h3 h4)
  refine ⟨⟨by simpa using hK2, kf 0x40 (by decide), kf 0xe0 (by decide), hcho,
    childrenAt_live hch (by rw [hcho]; exact hown')⟩, r8.trans h.slots.ta, r22.trans h.children.1,
    h.model.1, h.model.2.1, hcl⟩

omit V in
theorem nsw {c : Nat} (hc : c < 0x5d0) (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) :
    ¬ StackW env (spOf R0) (fun _ => False) (spOf R0 + BitVec.ofNat 64 c) := fun hw => by
  have hs := V.sp_toNat
  rcases hw with ⟨-, h2⟩ | h2
  · rw [V.frame_toNat hc] at h2; omega
  · exact h2

set_option maxHeartbeats 1000000 in
/-- **`ErrL` at 2461 from `Prods`**, across `poly_eval`'s stack, the products missing the claim. -/
theorem errl_m {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : Prods env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {m1 : MachineState}
    (hf1 : FrameW (StackW env (spOf R0) fun _ => False) m m1)
    (hne : (Model.limbs cl).1 = (Model.limbs (Model.polyEvalRust (prods ch) c)).1 →
      (Model.limbs cl).2 ≠ (Model.limbs (Model.polyEvalRust (prods ch) c)).2) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r9 : regs' .x9 = 3#64) (r18 : regs' .x18 = regs .x18)
    (r22 : regs' .x22 = m.getMem (spOf R0 + 0xc8#64)) (r25 : regs' .x25 = m.getMem (spOf R0 + 0x10#64))
    (r27 : regs' .x27 = m.getMem (spOf R0 + 0x8#64)) (r26 : regs' .x26 = m.getMem (spOf R0 + 0x68#64))
    (r21 : regs' .x21 = m.getMem (spOf R0 + 0x18#64)) (r19 : regs' .x19 = m.getMem (spOf R0 + 0x38#64)) :
    ErrL env l t live0 R0 m0 τ0 live regs' m1 bc 2461 bL wb w := by
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hK0 := lyk_prods h r2 r25 r27 r26 r21 r19
  have htr1 := V.tr_keep h.transcript h.fr.proof hA hf1 (fun x hx => hx.elim (fun h => .inl (.inl h)) False.elim) hl
    (Nat.le_refl _)
  obtain ⟨hK1, kb1, kf1⟩ := V.lyk_w0 hK0 hf1 (fun x hx => hx.elim .inl False.elim) htr1 r2 rfl rfl rfl rfl rfl
  rw [← r18] at hK1
  have hown : ∀ e ∈ chOwn m (spOf R0), e ∈ live := fun e he =>
    hK0.hex e (List.mem_append_right _ (List.mem_cons_of_mem _ he))
  have hcho := (childrenAt_keep hA h.children hown (fun b hb => hb) (kf1 0x148 (by decide)) (kf1 0x70 (by decide))
    (kf1 0xc8 (by decide)) fun e he y h3 h4 => kb1 e (List.mem_cons_of_mem _ he) y h3 h4).2
  have hn : (Model.gkrStepRust Ly vs pt).run ti = none := by
    have hc' : t3.checked = true ∧ cl ≠ Model.polyEvalRust (prods ch) c :=
      ⟨h.model.2.2, fun he => hne (by rw [he]) (by rw [he])⟩
    refine step_none_ys ?_
    rw [ys_eq h.model.2.1, ite_eq_left_of_eq_true _ _ (eq_true hc')]
  exact Vx.errl_y hK1 (kf1 0x40 (by decide)) (kf1 0xe0 (by decide)) hcho h.model.1 hn r9
    (r22.trans h.children.1)

end Vx

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **Labels 1778 to 1808**: the frame's words reloaded, `poly_eval` of the products (a mismatch with the claim to
`ErrL` at 2461), the products' buffer freed and `used` lowered, to `Y0`. -/
theorem y0_prods (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nP nD : Nat}
    (hPE : Contracts.PolyEvalC env p L.polyEval.idx nP) (hnP : 0x5d0 + nP ≤ need)
    (hDe : Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : Prods env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3)
    (hk : ∀ live' regs' m', Y0 env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti
      (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat (m.getMem (spOf R0 + 0x40#64))
      (m.getMem (spOf R0 + 0xe0#64)) c xs cl ch (chOwn m (spOf R0)) t3 → Run p i Q ret top rest m0 3618 regs' m')
    (hx : ∀ regs' m', ErrL env l t live0 R0 m0 τ0 live regs' m' bc 2461 bL wb w →
      Run p i Q ret top rest m0 4922 regs' m') :
    Run p i Q ret top rest m0 3556 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hstk := V.stk
  have hae := V.hae
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hpl := head_vlen h.model.1
  have hcl3 : (prods ch).length = 3 := by rw [prods, List.length_map]; exact h.children.2.2.2.1
  have hb : (⟨(regs .x18).toNat, alignSize 48⟩ : Hole) ∈ live :=
    h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (by simp [vBuf])))
  obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
  have hsl := V.vs_slice hA (by rw [hcl3]; exact h.products.2.2.1) h.products.2.2.2 hcl3 hw
  have e68 : top + 18446744073709550232#64 = spOf R0 + 0x68#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e10 : top + 18446744073709550144#64 = spOf R0 + 0x10#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e8 : top + 18446744073709550136#64 = spOf R0 + 0x8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e18 : top + 18446744073709550152#64 = spOf R0 + 0x18#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e38 : top + 18446744073709550184#64 = spOf R0 + 0x38#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e160 : top + 18446744073709550480#64 = spOf R0 + 0x160#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ec8 : top + 18446744073709550328#64 = spOf R0 + 0xc8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ea0 : top + 18446744073709550288#64 = spOf R0 + 0xa0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e20 : top + 18446744073709550160#64 = spOf R0 + 0x20#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e30 : top + 18446744073709550176#64 = spOf R0 + 0x30#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e28 : top + 18446744073709550168#64 = spOf R0 + 0x28#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = 3#64 := ⟨h.fr.sp.trans V.sp_eq, h.products.1⟩
  have c28 : m.getMem (spOf R0 + 0x28#64) = (Model.limbs cl).1 := congrArg Prod.fst h.claim
  have c20 : m.getMem (spOf R0 + 0x20#64) = (Model.limbs cl).2 := congrArg Prod.snd h.claim
  have h68 : m.getMem (top + 18446744073709550232#64) = 0xa0002008#64 := by rw [e68, h.slots.alloc.1, hAW]
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [3618, 4922] with [hL, hnP, hnD, h68] using [hPE (prods ch) c, hgD]
  all_goals subst hP
  all_goals simp only [e68, e10, e8, e18, e38, e160, ec8, ea0, e20, e30, e28, e150] at *
  all_goals try rw [← V.sp_eq] at hret1_14
  all_goals try rw [← V.sp_eq] at hret2_14
  · exact V.static h.fr.frame
  · rw [hcl3]
  · exact hsl.2.1.2
  · exact hsl.2.2
  · exact h.slots.comb_lo
  · exact h.comb_hi
  · -- the claim's low limb missed
    exact hx _ _ (V.errl_m h hA hret1_14 (fun he => absurd (by rw [hret1_14 _ (Vx.nsw (by decide) V), c28, he]) hc)
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..))
      (by rw [hret1_18]; exact hcd)
  · -- the claim's high limb missed
    exact hx _ _ (V.errl_m h hA hret1_14 (fun _ he => hc (by rw [c20, he]))
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..))
      (by rw [hret1_18]; exact hcd)
  · exact absurd hc (by decide)
  · exact AllocAtS.intro (allocAt_frameW hA hret1_14 fun x hx => by
      rcases hx with ⟨h3, -⟩ | h3
      · exact notStep_frame (Nat.le_refl _) (Nat.le_refl _) h3
      · exact h3.elim)
  · rw [hret1_14 _ (Vx.nsw (by decide) V), h.slots.alloc.2, hAW, i1]; rfl
  · decide
  · have hcl : t3.checked = true → cl = Model.polyEvalRust (prods ch) c := fun _ => by
      have h1 := h.claim
      rw [hret1_14 _ (Vx.nsw (by decide) V)] at hc_1
      rw [hc_1, hc_2] at h1
      exact (limbs_eq h1).symm
    have hf2 := (show FrameW _ m1 m2 from hret2_14).setMem
      (v := MachineState.getMem m2 2684362760#64 - r2 .x11) (a := 2684362760#64)
      (StepW.static (by rw [i1]; rfl) (by rw [i1, (imgFacts hae).2.1]; decide))
    have h68' : m.getMem (spOf R0 + 0x68#64) = 2684362760#64 := h.slots.alloc.1.trans hAW
    rw [h68']
    refine hk _ _ _ (V.y0_mk h hA hτg hτ hret1_14 hd hf2 hret2_18.get hcl ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..) ((Tactic.rf_get_x26 ..).trans h68'.symm) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x22 ..)) ?_
    simp only [MachineState.code_setMem]; rw [hret2_19, hret1_18]; exact hcd

/-- **`LyK` with more spent.** -/
theorem LyK.mono {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {cc : E} {xs : List E} {ex : List Hole} {spent spent' : Nat} {tt : Model.TState}
    (h : LyK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent tt)
    (hle : spent ≤ spent') :
    LyK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent' tt := by
  obtain ⟨τ, hH, hτ⟩ := h.lk.heap.budget
  exact { h with lk := { h.lk with heap := { h.lk.heap with budget := ⟨τ, hH, by omega⟩ } } }

theorem spent_succ (Ly n k : Nat) (hk : k < 13) :
    layerSpent Ly n (k + 1) = layerSpent Ly n k + (layerParts Ly n)[k]'(by simp [layerParts]; omega) := by
  simp only [layerSpent]
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem]
  rfl

/-- **`Y0` from B13's unchecked exit** (the products' check skipped). -/
theorem y0_chk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : Chk env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3)
    (hck : t3.checked = false) (r8 : regs .x8 = R0 .x12) :
    Y0 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti (m.getMem (spOf R0 + 0xb0#64))
      (m.getMem (spOf R0 + 0xb8#64)).toNat (m.getMem (spOf R0 + 0x40#64)) (m.getMem (spOf R0 + 0xe0#64)) c xs cl ch
      (chOwn m (spOf R0)) t3 :=
  ⟨⟨by simpa using (Vx.lyk_chk h).mono (by rw [spent_succ _ _ 6 (by decide)]; omega), rfl, rfl, rfl, h.children⟩, r8,
    h.held.1, h.model.1, h.model.2, fun h' => by rw [hck] at h'; cases h'⟩

/-- **`y`'s size from the parity** (labels 1809 to 1813), the count's start (1821). -/
theorem par_y (L : Nat) : 2#64 - BitVec.ofNat 64 (L % 2) = BitVec.ofNat 64 (layerStep L) ∧
    BitVec.ofNat 64 (layerStep L) <<< 4 = BitVec.ofNat 64 (16 * layerStep L) ∧
    (UnOp.sext Width.b4).eval (BitVec.ofNat 64 (L % 2) + 18446744073709551614#64) +
      BitVec.ofNat 64 (layerStep L - 0) = 0#64 ∧ 0 < layerStep L ∧ layerStep L ≤ 2 := by
  rcases Nat.mod_two_eq_zero_or_one L with h | h <;> simp only [layerStep, h] <;> decide

/-- **`LyK` at another register file** agreeing on the registers it names. -/
theorem LyK.rg {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {cc : E} {xs : List E} {ex : List Hole} {spent : Nat} {tt : Model.TState} {regs' : Reg → Word}
    (h : LyK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent tt)
    (r2 : regs' .x2 = regs .x2) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19) :
    LyK env l bs live0 R0 m0 τ0 live regs' m bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent tt := by
  refine { h with lk := ⟨{ h.lk.fr with sp := r2.trans h.lk.fr.sp }, r25.trans h.lk.res, r27.trans h.lk.la,
    r26.trans h.lk.alloc, ⟨r21.trans h.lk.push.1, r19.trans h.lk.push.2⟩, h.lk.lc, h.lk.layer, h.lk.heap⟩ }

theorem spent_eight (Ly n : Nat) :
    layerSpent Ly n 8 = layerSpent Ly n 7 + alignSize (16 * layerStep Ly) := by
  rw [spent_succ _ _ 7 (by decide)]
  have := (par_y Ly).2.2.2.1
  have e : (layerParts Ly n)[7]'(by simp [layerParts]) = allocP (16 * layerStep Ly) := rfl
  rw [e, allocP]
  split
  · omega
  · rfl

set_option maxHeartbeats 1000000 in
/-- **`YL 0`** after `y`'s byte size is spilled (`M1`) and its buffer `y` allocated. -/
theorem yl0_mk (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {t3 : Model.TState}
    (h : Y0 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho t3)
    {g : Rv64mc.Heap.Llff.LHeap} {τ : Nat} (hA : AllocAt env.alloc m g live)
    (hτ : τ + gkrP Ly pt.length ≤ τ0 + gkrTop l + layerSpent Ly pt.length 7) {m1 : MachineState}
    {g' : Rv64mc.Heap.Llff.LHeap} {y : Word}
    (hf : FrameW (StepW env live (spOf R0)) ((m.setMem (spOf R0 + 0x1f8#64) (BitVec.ofNat 64 (layerStep Ly))).setMem
      (spOf R0 + 0x1f0#64) (BitVec.ofNat 64 (16 * layerStep Ly))) m1)
    (hN : Auto.AllocNew env g live τ (16 * layerStep Ly) 8 y.toNat g' m1) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19)
    (r9 : regs' .x9 = y) (r8 : regs' .x8 = y + 8#64)
    (r18 : regs' .x18 = (UnOp.sext Width.b4).eval (m.getMem (spOf R0 + 0x78#64) + 18446744073709551614#64))
    (r10 : regs' .x10 = m1.getMem (R0 .x12)) (r22 : regs' .x22 = regs .x22) :
    YL env l t bs live0 R0 m0 τ0 (⟨y.toNat, alignSize (16 * layerStep Ly)⟩ :: live) regs' m1 bL wb w b sh ct tc Ly
      vs pt ti vp vc eqp xp c xs cl ch cho t3 y 0 [] t3 := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hK : LyK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt vp vc eqp xp c xs cho
      (layerSpent Ly pt.length 7) t3 := by simpa using h.bk.lyk
  have hK1 := V.lyk_store (c := 0x1f8) (BitVec.ofNat 64 (layerStep Ly)) hK (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl rfl rfl rfl rfl
  have hK2 := V.lyk_store (c := 0x1f0) (BitVec.ofNat 64 (16 * layerStep Ly)) hK1 (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl rfl rfl rfl rfl
  have nsf : ∀ c, c < 0x5d0 → ¬ StepW env live (spOf R0) (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
    notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega)
  have hA2 := allocAt_store (v := BitVec.ofNat 64 (16 * layerStep Ly))
    (allocAt_store (v := BitVec.ofNat 64 (layerStep Ly)) hA (nsf 0x1f8 (by decide))) (nsf 0x1f0 (by decide))
  have hK3 := V.lyk_alloc hK2 hA2 hτ (Nat.le_refl _) hf hN
  have kf : ∀ d, d < 0x5d0 → d ≠ 0x1f8 → d ≠ 0x1f0 →
      m1.getMem (spOf R0 + BitVec.ofNat 64 d) = m.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd h1 h2 => by
    rw [hf _ (nsf d hd), V.fw_ne (by decide) hd h2, V.fw_ne (by decide) hd h1]
  have kh : ∀ x : Word, x.toNat < env.alloc.top → ¬ StepW env live (spOf R0) x →
      m1.getMem x = m.getMem x := fun x hx hn => by
    rw [hf _ hn, V.fw_heap (by decide) _ hx, V.fw_heap (by decide) _ hx]
  have hown : ∀ e ∈ chOwn m (spOf R0), e ∈ live := fun e he => hK.hex e (List.mem_append_right _ (h.bk.cho ▸ he))
  obtain ⟨hch, hcho⟩ := Vx.childrenAt_keep hA h.bk.children hown (fun e he => List.mem_cons_of_mem _ he)
    (kf 0x148 (by decide) (by decide) (by decide)) (kf 0x70 (by decide) (by decide) (by decide))
    (kf 0xc8 (by decide) (by decide) (by decide)) fun e he x h1 h2 => by
      obtain ⟨-, c2, -⟩ := allocAt_block hA (hown e he)
      exact kh x (by omega) (notStep_block hA (hown e he) h1 h2)
  obtain ⟨-, -, hr18, -, hle⟩ := par_y Ly
  have hK4 := (hK3.rg (r2.trans hK.lk.fr.sp.symm) r25 r27 r26 r21 r19).perm
    (List.perm_append_comm (l₁ := cho) (l₂ := [⟨y.toNat, alignSize (16 * layerStep Ly)⟩]))
  rw [← spent_eight] at hK4
  refine ⟨⟨hK4, (kf 0x40 (by decide) (by decide) (by decide)).trans h.bk.e40,
    (kf 0xe0 (by decide) (by decide) (by decide)).trans h.bk.ee0, hcho.trans h.bk.cho, hch⟩, ⟨r9, hN.al8⟩,
    ⟨r8, by rw [r18, hK.p78]; exact hr18, r10⟩, ⟨?_, ?_⟩,
    ⟨rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
    r22.trans h.n, h.model.1, h.model.2.1, h.model.2.2, rfl⟩
  · rw [hf _ (nsf 0x1f8 (by decide)), V.fw_ne (by decide) (by decide) (by decide)]
    exact MachineState.getMem_setMem_eq
  · rw [hf _ (nsf 0x1f0 (by decide))]
    exact MachineState.getMem_setMem_eq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **Labels 1809 to 1822**: `y`'s byte size spilled, its buffer allocated (`__rust_alloc`'s stop without room), the
cursor and the count set, the tag word read, to `YL 0`. -/
theorem y0_yl (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nA : Nat}
    (hRA : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {t3 : Model.TState}
    (h : Y0 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho t3)
    (hk : ∀ live' regs' m' yp, YL env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp
      xp c xs cl ch cho t3 yp 0 [] t3 → Run p i Q ret top rest m0 3656 regs' m') :
    Run p i Q ret top rest m0 3618 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hstk := V.stk
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.bk.lyk.lk.heap.budget
  have ha := hRA.site V.hae (g := g) (lv := live) hτg
  have nsf : ∀ c, c < 0x5d0 → ¬ StepW env live (spOf R0) (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
    notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega)
  have hK : LyK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt vp vc eqp xp c xs cho
      (layerSpent Ly pt.length 7) t3 := by simpa using h.bk.lyk
  have e78 : top + 18446744073709550248#64 = spOf R0 + 0x78#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1f8 : top + 18446744073709550632#64 = spOf R0 + 0x1f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1f0 : top + 18446744073709550624#64 = spOf R0 + 0x1f0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x8 = R0 .x12 := ⟨hK.lk.fr.sp.trans V.sp_eq, h.tr⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [3656] with [hL, hnA] using [ha]
  all_goals subst hP
  all_goals simp only [e78, e1f8, e1f0] at *
  all_goals try rw [← V.sp_eq] at hret1_14
  all_goals try simp only [hK.p78, (par_y Ly).1, (par_y Ly).2.1] at *
  · exact (V.lyk_store (c := 0x1f0) _ (V.lyk_store (c := 0x1f8) _ hK (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl rfl rfl rfl rfl rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl).lk.fr.frame |> V.static
  · exact AllocAtS.intro (allocAt_store (allocAt_store hA (nsf 0x1f8 (by decide))) (nsf 0x1f0 (by decide)))
  · decide
  · obtain ⟨-, -, -, h1, h2⟩ := par_y Ly
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega
  · intro fr st r' m' hS hacc
    obtain ⟨h2, hg⟩ := hS
    have hg' : galloc g (BitVec.ofNat 64 (16 * layerStep Ly)).toNat 8 = none := hg
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (par_y Ly).2.2.2.2; omega)] at hg'
    have hnr := galloc_none_not_room hA.1 hτg (by decide) hg'
    refine V.hstop fr st r' m' ⟨h2, .inl (Vx.room_layer hτ ?_ hnr)⟩ hacc
    have := spent_le (heads_layer h.model.1).1 pt.length 8
    rw [spent_eight] at this
    exact this
  · have hn := hK.transcript.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hn
    exact V.ta_win (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  · obtain ⟨g', hN⟩ := hret1_16
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (par_y Ly).2.2.2.2; omega)] at hN
    refine hk _ _ _ _ (yl0_mk V h hA hτ hret1_14 hN ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x18 ..).trans ?_) (Tactic.rf_get_x10 ..)
      (Tactic.rf_get_x22 ..)) ?_
    · rw [hK.p78]
    · rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd

/-! ## `y`'s samples -/

/-- **The ground challenge's tag word** is the same in two memories holding the same transcript. -/
theorem tag_eq {M M' : MachineState} {a : Word} {tt : Model.TState} (h : TranscriptAtH env M a tt bs)
    (h' : TranscriptAtH env M' a tt bs) : M'.getMem a = M.getMem a := by
  rcases TranscriptStep.ground_word (TranscriptStep.sponge0 h) with ⟨g, e⟩ | ⟨g, e⟩ <;>
    rcases TranscriptStep.ground_word (TranscriptStep.sponge0 h') with ⟨g', e'⟩ | ⟨g', e'⟩
  · rw [e, e']
  · exact absurd g g'
  · exact absurd g' g
  · rw [e, e']

/-- **`BK` kept** by a memory that keeps the children's blocks and the frame. -/
theorem bk_keep {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {c : E} {xs : List E} {ch : List (List E)} {cho ex : List Hole} {spent : Nat}
    {tt tt' : Model.TState} {regs' : Reg → Word} {M' : MachineState}
    (h : BK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt vp vc eqp xp c xs ch cho ex spent tt)
    (hK : LyK env l bs live0 R0 m0 τ0 live regs' M' bL wb w b ct Ly vs pt vp vc eqp xp c xs (ex ++ cho) spent tt')
    (kc : ∀ e ∈ cho, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size → M'.getMem y = m.getMem y)
    (kf : ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c)) :
    BK env l bs live0 R0 m0 τ0 live regs' M' bL wb w b ct Ly vs pt vp vc eqp xp c xs ch cho ex spent tt' := by
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.lyk.lk.heap.budget
  have hown : ∀ e ∈ chOwn m (spOf R0), e ∈ live := fun e he =>
    h.lyk.hex e (List.mem_append_right _ (List.mem_append_right _ (h.cho ▸ he)))
  obtain ⟨hch, hcho⟩ := Vx.childrenAt_keep hA h.children hown (fun _ h => h) (kf 0x148 (by decide))
    (kf 0x70 (by decide)) (kf 0xc8 (by decide)) fun e he => kc e (h.cho ▸ he)
  exact ⟨hK, (kf 0x40 (by decide)).trans h.e40, (kf 0xe0 (by decide)).trans h.ee0, hcho.trans h.cho, hch⟩

set_option maxHeartbeats 1000000 in
/-- **`YL (j + 1)`** from `YL j`: the transcript moved to the next sample's (a write `W` of the stack below the frame
or of the sponge, `M1`), the sample's limbs stored at `yp + 16 j`, the cursor and the count moved on. -/
theorem yl_next (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {t3 : Model.TState} {yp : Word} {j : Nat} {ys : List E} {tj : Model.TState}
    (h : YL env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho t3 yp j
      ys tj) (hj : j < layerStep Ly)
    {M1 : MachineState} {W : Word → Prop} (hf : FrameW W m M1)
    (hW : ∀ x, W x → (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨ TaS R0 x)
    (htr : TranscriptAtH env M1 (R0 .x12) { tj with sponge := tj.sponge.sample.2 } bs)
    {lo hi : Word} (hl : (lo, hi) = Model.limbs tj.sponge.sample.1) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19)
    (r9 : regs' .x9 = yp) (r8 : regs' .x8 = yp + BitVec.ofNat 64 (16 * (j + 1) + 8))
    (r18 : regs' .x18 = regs .x18 + 1#64) (r10 : regs' .x10 = M1.getMem (R0 .x12)) (r22 : regs' .x22 = regs .x22) :
    YL env l t bs live0 R0 m0 τ0 live regs'
      ((M1.setMem (yp + BitVec.ofNat 64 (16 * j)) lo).setMem (yp + BitVec.ofNat 64 (16 * j + 8)) hi) bL wb w b sh ct
      tc Ly vs pt ti vp vc eqp xp c xs cl ch cho t3 yp (j + 1) (ys ++ [tj.sponge.sample.1])
      { tj with sponge := tj.sponge.sample.2 } := by
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨hlen, -, hE⟩ := h.yb
  subst hlen
  have hl1 : lo = (Model.limbs tj.sponge.sample.1).1 := congrArg Prod.fst hl
  have hl2 : hi = (Model.limbs tj.sponge.sample.1).2 := congrArg Prod.snd hl
  subst hl1 hl2
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.bk.lyk.lk.heap.budget
  have hyb : (⟨yp.toNat, alignSize (16 * layerStep Ly)⟩ : Hole) ∈ live := h.bk.lyk.hex _ (by simp)
  obtain ⟨-, c2, -⟩ := allocAt_block hA hyb
  dsimp only at c2
  have hal := le_alignSize (16 * layerStep Ly)
  obtain ⟨hK1, kex1, kf1⟩ := V.lyk_w0 h.bk.lyk hf hW htr (regs' := regs) h.bk.lyk.lk.fr.sp rfl rfl rfl rfl rfl
  have eA0 : (yp + BitVec.ofNat 64 (16 * ys.length)).toNat = yp.toNat + 16 * ys.length := toNat_add_ofNat (by omega)
  have eA1 : (yp + BitVec.ofNat 64 (16 * ys.length + 8)).toNat = yp.toNat + 16 * ys.length + 8 :=
    toNat_add_ofNat (by omega)
  have hf2 : FrameW (fun x => x = yp + BitVec.ofNat 64 (16 * ys.length) ∨ x = yp + BitVec.ofNat 64 (16 * ys.length + 8))
      M1 ((M1.setMem (yp + BitVec.ofNat 64 (16 * ys.length)) (Model.limbs tj.sponge.sample.1).1).setMem
        (yp + BitVec.ofNat 64 (16 * ys.length + 8)) (Model.limbs tj.sponge.sample.1).2) :=
    ((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr rfl)
  obtain ⟨hK2, kex2, kf2⟩ := V.lyk_inb (ex := cho) hK1 hf2 (fun x hx => by
      refine ⟨_, List.mem_singleton_self _, ?_, ?_⟩ <;> rcases hx with rfl | rfl <;> dsimp only <;> omega)
    (r2.trans h.bk.lyk.lk.fr.sp.symm) r25 r27 r26 r21 r19
  have kf : ∀ c, c < 0x5d0 → _ = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc => (kf2 c hc).trans (kf1 c hc)
  have hE1 := esAt_keep (M' := M1) (by omega) hE fun x h3 h4 =>
    kex1 _ (List.mem_append_left _ (List.mem_singleton_self _)) x h3 (by dsimp only; omega)
  refine ⟨bk_keep h.bk hK2 (fun e he y h3 h4 => (kex2 e he y h3 h4).trans
      (kex1 e (List.mem_append_right _ he) y h3 h4)) kf, ⟨r9, h.y.2⟩,
    ⟨r8, ?_, r10.trans (tag_eq hK2.transcript htr)⟩, ⟨(kf 0x1f8 (by decide)).trans h.sz.1,
      (kf 0x1f0 (by decide)).trans h.sz.2⟩, ⟨by simp, by omega, esAt_snoc (by omega) hE1 _⟩, r22.trans h.n,
    h.model.1, h.model.2.1, h.model.2.2.1, Model.samples_snoc _ h.model.2.2.2⟩
  rw [r18, BitVec.add_assoc, ← h.cur.2.1, show layerStep Ly - ys.length = 1 + (layerStep Ly - (ys.length + 1)) by
    omega, BitVec.ofNat_add]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **Labels 1823 to 1827**: the sample's limbs (`x11`, `x12`) stored at the cursor, the cursor and the count moved
on; back to 1828 or, the last, to `Ys` at 1843. -/
theorem yl_tail (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {t3 : Model.TState} {yp : Word} {j : Nat} {ys : List E} {tj : Model.TState}
    (h : YL env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho t3 yp j
      ys tj) (hj : j < layerStep Ly)
    {M1 : MachineState} {W : Word → Prop} (hf : FrameW W m M1)
    (hW : ∀ x, W x → (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨ TaS R0 x)
    (htr : TranscriptAtH env M1 (R0 .x12) { tj with sponge := tj.sponge.sample.2 } bs)
    {lo hi : Word} (hl : (lo, hi) = Model.limbs tj.sponge.sample.1) {regs1 : Reg → Word}
    (r2 : regs1 .x2 = spOf R0) (r25 : regs1 .x25 = regs .x25) (r27 : regs1 .x27 = regs .x27)
    (r26 : regs1 .x26 = regs .x26) (r21 : regs1 .x21 = regs .x21) (r19 : regs1 .x19 = regs .x19)
    (r9 : regs1 .x9 = yp) (r8 : regs1 .x8 = regs .x8) (r18 : regs1 .x18 = regs .x18)
    (r10 : regs1 .x10 = M1.getMem (R0 .x12)) (r11 : regs1 .x11 = lo) (r12 : regs1 .x12 = hi)
    (r22 : regs1 .x22 = regs .x22)
    (hk : ∀ regs' m', YL env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch
      cho t3 yp (j + 1) (ys ++ [tj.sponge.sample.1]) { tj with sponge := tj.sponge.sample.2 } → j + 1 < layerStep Ly →
      Run p i Q ret top rest m0 3656 regs' m')
    (hx : ∀ regs' m', YL env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch
      cho t3 yp (j + 1) (ys ++ [tj.sponge.sample.1]) { tj with sponge := tj.sponge.sample.2 } → j + 1 = layerStep Ly →
      Run p i Q ret top rest m0 3686 regs' m') :
    Run p i Q ret top rest m0 3646 regs1 M1 := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top M1 := V.win.after hcd
  have hlim := V.lim
  have hs := V.sp_toNat
  have hR : regs1 .x2 = top + 18446744073709550128#64 ∧ regs1 .x8 = yp + BitVec.ofNat 64 (16 * j + 8) :=
    ⟨r2.trans V.sp_eq, r8.trans h.cur.1⟩
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨-, hle⟩ := (par_y Ly).2.2.2
  obtain ⟨hlen, -, -⟩ := h.yb
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.bk.lyk.lk.heap.budget
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (h.bk.lyk.hex ⟨yp.toNat, alignSize (16 * layerStep Ly)⟩ (by simp))
  dsimp only at c1 c2
  have hal := le_alignSize (16 * layerStep Ly)
  have hy8 := h.y.2
  have t0 : (yp + BitVec.ofNat 64 (16 * j)).toNat = yp.toNat + 16 * j := toNat_add_ofNat (by omega)
  have t1 : (yp + BitVec.ofNat 64 (16 * j + 8)).toNat = yp.toNat + 16 * j + 8 := toNat_add_ofNat (by omega)
  have eA0 : yp + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64 = yp + BitVec.ofNat 64 (16 * j) := by
    apply BitVec.eq_of_toNat_eq
    rw [t0, BitVec.toNat_add, t1]
    simp only [BitVec.toNat_ofNat]
    omega
  have e8 : yp + BitVec.ofNat 64 (16 * j + 8) + 16#64 = yp + BitVec.ofNat 64 (16 * (j + 1) + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  have hfin : regs1 .x18 + 1#64 = 0#64 ↔ j + 1 = layerStep Ly := by
    have e1 := h.cur.2.1
    rw [← r18] at e1
    constructor
    · intro e2
      have e3 : BitVec.ofNat 64 (layerStep Ly - j) = 1#64 := by
        have := e1.trans e2.symm
        bv_omega
      have := congrArg BitVec.toNat e3
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    · intro e2
      rw [show layerStep Ly - j = 1 by omega] at e1
      exact e1
  have w0 : inWindow (yp + BitVec.ofNat 64 (16 * j)) 8 = true := hw.heap (by rw [t0]; omega) (by rw [t0]; omega)
  have w1 : inWindow (yp + BitVec.ofNat 64 (16 * j + 8)) 8 = true :=
    hw.heap (by rw [t1]; omega) (by rw [t1]; omega)
  have a0 : (yp + BitVec.ofNat 64 (16 * j)).toNat % 8 = 0 := by rw [t0]; omega
  have a1 : (yp + BitVec.ofNat 64 (16 * j + 8)).toNat % 8 = 0 := by rw [t1]; omega
  have n0 := hw.noCodeAt w0 (by decide)
  have n1 : ∀ v, noCodeAt (M1.setMem (yp + BitVec.ofNat 64 (16 * j)) v) (yp + BitVec.ofNat 64 (16 * j + 8)) 8 = true :=
    fun v => (V.win.after (by simp only [MachineState.code_setMem]; exact hcd)).noCodeAt w1 (by decide)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [3656, 3686] with [hL]
  all_goals subst hP
  all_goals simp only [eA0] at *
  all_goals rw [r11, r12]
  · have hjs := hfin.1 hc
    exact hx _ _ (yl_next V h hj hf hW htr hl ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      ((Tactic.rf_get_x25 ..).trans r25) ((Tactic.rf_get_x27 ..).trans r27) ((Tactic.rf_get_x26 ..).trans r26)
      ((Tactic.rf_get_x21 ..).trans r21) ((Tactic.rf_get_x19 ..).trans r19) ((Tactic.rf_get_x9 ..).trans r9)
      ((Tactic.rf_get_x8 ..).trans e8) ((Tactic.rf_get_x18 ..).trans (by rw [r18]))
      ((Tactic.rf_get_x10 ..).trans r10) ((Tactic.rf_get_x22 ..).trans r22)) hjs
      (by simp only [MachineState.code_setMem]; exact hcd)
  · have hjs : j + 1 < layerStep Ly := by
      rcases Nat.lt_or_ge (j + 1) (layerStep Ly) with h1 | h1
      · exact h1
      · exact absurd (hfin.2 (by omega)) hc
    exact hk _ _ (yl_next V h hj hf hW htr hl ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      ((Tactic.rf_get_x25 ..).trans r25) ((Tactic.rf_get_x27 ..).trans r27) ((Tactic.rf_get_x26 ..).trans r26)
      ((Tactic.rf_get_x21 ..).trans r21) ((Tactic.rf_get_x19 ..).trans r19) ((Tactic.rf_get_x9 ..).trans r9)
      ((Tactic.rf_get_x8 ..).trans e8) ((Tactic.rf_get_x18 ..).trans (by rw [r18]))
      ((Tactic.rf_get_x10 ..).trans r10) ((Tactic.rf_get_x22 ..).trans r22)) hjs
      (by simp only [MachineState.code_setMem]; exact hcd)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **Labels 1828 to 1842, then 1823 to 1827**: one of `y`'s samples (the cached challenge, or `duplex` and the
squeeze), stored; back to 1828 or, the last, to `Ys` at 1843. -/
theorem yl_step (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {t3 : Model.TState} {yp : Word} {j : Nat} {ys : List E} {tj : Model.TState}
    (h : YL env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho t3 yp j
      ys tj) (hj : j < layerStep Ly)
    (hk : ∀ regs' m', YL env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch
      cho t3 yp (j + 1) (ys ++ [tj.sponge.sample.1]) { tj with sponge := tj.sponge.sample.2 } → j + 1 < layerStep Ly →
      Run p i Q ret top rest m0 3656 regs' m')
    (hx : ∀ regs' m', YL env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch
      cho t3 yp (j + 1) (ys ++ [tj.sponge.sample.1]) { tj with sponge := tj.sponge.sample.2 } → j + 1 = layerStep Ly →
      Run p i Q ret top rest m0 3686 regs' m') :
    Run p i Q ret top rest m0 3656 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hK := h.bk.lyk
  have hst := V.static hK.lk.fr.frame
  obtain ⟨s1, s2, s3, s4, s5, s6, -, s8⟩ := V.tr_side hnD hK.lk.fr hK.transcript hcd
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hK.lk.heap.budget
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => hK.lk.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hbs := V.bs_apart hA hl
  have hn := hK.transcript.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have e160 : top + 18446744073709550480#64 = spOf R0 + 0x160#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have h160 : m.getMem (top + 18446744073709550480#64) = R0 .x12 := by rw [e160]; exact hK.lk.lc.ta
  have ft := V.ta_off (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have h160' : (m.setMem (R0 .x12) 0#64).getMem (top + 18446744073709550480#64) = R0 .x12 := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e160, V.frame_toNat (by decide)]; omega)), h160]
  let W : Word → Prop := StackW env (spOf R0) fun a =>
    (R0 .x12).toNat ≤ a.toNat ∧ a.toNat < (R0 .x12).toNat + GenF.Layouts.Sponge.byteSize
  have hW : ∀ x, W x → (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨ TaS R0 x := fun _ h => h
  have h1 : FrameW W m (m.setMem (R0 .x12) 0#64) :=
    (FrameW.refl _ _).setMem (.inr ⟨Nat.le_refl _, by simp only [GenF.Layouts.Sponge.byteSize]; omega⟩)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x10 = m.getMem (R0 .x12) :=
    ⟨hK.lk.fr.sp.trans V.sp_eq, h.cur.2.2⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [3646, 3656, 3686] with [hL, hnD, h160] using [hD tj.sponge]
  all_goals subst hP
  all_goals simp only [h160, h160'] at *
  · -- a challenge was cached
    rcases hK.transcript.ground_cases with ⟨-, h0⟩ | ⟨e, hg, -, -, -⟩
    · rw [h0] at hc; exact absurd rfl hc
    obtain ⟨-, l8, l16, htr3⟩ := hK.transcript.sample_take hbs hg
    exact yl_tail V h hj h1 hW htr3 (by rw [l8, l16]) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x9 ..).trans h.y.1) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x18 ..)
      ((Tactic.rf_get_x10 ..).trans MachineState.getMem_setMem_eq.symm) (Tactic.rf_get_x11 ..)
      (Tactic.rf_get_x12 ..) (Tactic.rf_get_x22 ..) hk hx (by simp only [MachineState.code_setMem]; exact hcd)
  · rcases hK.transcript.ground_cases with ⟨hg, -⟩ | ⟨e, -, h1, -, -⟩
    · exact TranscriptStep.sponge0 (hK.transcript.take_none hbs hg)
    · rw [h1] at hc; exact absurd hc (by decide)
  · unfold DstOk at s4; exact s4
  · simpa using s8 0 (by decide)
  · exact s8 24 (by decide)
  · exact s8 32 (by decide)
  · rcases hK.transcript.ground_cases with ⟨hg, -⟩ | ⟨e, -, h1', -, -⟩
    swap
    · rw [h1'] at hc; exact absurd hc (by decide)
    have htr3 := hK.transcript.take_none hbs hg
    have hK3 := (V.lyk_w0 hK h1 hW htr3 (regs' := regs) hK.lk.fr.sp rfl rfl rfl rfl rfl).1
    have hf : FrameW W (m.setMem (R0 .x12) 0#64) m1 := by rw [← V.sp_eq] at hret1_14; exact hret1_14
    have hpl := V.ta_place hK3.lk.fr.proof
    have htr4 := htr3.of_duplex hbs hret1_16 hf hpl.1 hpl.2
    obtain ⟨l24, l32, htr5⟩ := TranscriptAtH.sample_squeeze hg htr4
    exact yl_tail V h hj (h1.trans hf fun _ h => h) hW htr5 (by rw [l24, l32])
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x9 ..).trans h.y.1) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x22 ..) hk hx
      (by rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd)

/-- **`y`'s loop** (labels 1823 to 1842), by induction on the samples left. -/
theorem yl_loop (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {t3 : Model.TState} {yp : Word}
    (hx : ∀ regs' m' j ys ty, YL env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c
      xs cl ch cho t3 yp j ys ty → j = layerStep Ly → Run p i Q ret top rest m0 3686 regs' m') :
    ∀ n j ys tj (regs1 : Reg → Word) (m1 : MachineState), layerStep Ly - j = n → j < layerStep Ly →
      YL env l t bs live0 R0 m0 τ0 live regs1 m1 bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho t3 yp j
        ys tj → Run p i Q ret top rest m0 3656 regs1 m1 := by
  intro n
  induction n with
  | zero => intro j ys tj regs1 m1 hn hj; omega
  | succ n ih =>
    intro j ys tj regs1 m1 hn hj h
    exact yl_step V hD hnD h hj (fun r m' h' hj' => ih (j + 1) _ _ r m' (by omega) hj' h')
      fun r m' h' hj' => hx r m' _ _ _ h' hj'

/-- **`Ys` at 1843** from `y`'s loop done. -/
theorem ys_of {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {t3 : Model.TState} {yp : Word} {j : Nat} {ys : List E} {ty : Model.TState}
    (h : YL env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho t3 yp j
      ys ty) (hj : j = layerStep Ly) :
    Ys env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty := by
  have hK := h.bk.lyk
  have hpos := (par_y Ly).2.2.2.1
  have eb : eBuf (regs .x9) (layerStep Ly) = [⟨yp.toNat, alignSize (16 * layerStep Ly)⟩] := by
    rw [h.y.1]; simp [vBuf, show layerStep Ly ≠ 0 by omega]
  have hp : live.Perm (lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
      eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0) ++ eBuf (regs .x9) (layerStep Ly) ++
      live0) := by
    refine hK.lk.heap.perm.trans (List.perm_iff_count.2 fun a => ?_)
    simp only [lcOwn, lOwn]
    rw [eb, h.bk.e40, h.bk.ee0, h.bk.cho, hK.ev0, hK.ev8]
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  obtain ⟨-, hal, hbud⟩ := hK.lk.heap
  obtain ⟨hlen, -, hE⟩ := h.yb
  have hmodel : (ysRun Ly vs pt).run ti = some ((c, xs, cl, ch, ys), ty) := by
    rw [ys_eq h.model.2.1]
    split
    · next hn => exact absurd (h.model.2.2.1 hn.1) hn.2
    · rw [← hj, h.model.2.2.2]; rfl
  refine ⟨hK.lk.fr, by rw [h.bk.e40]; exact lslots_of hK, ⟨hK.ea8, by rw [h.bk.ee0]; exact hK.xs.2.1,
    by rw [h.bk.ee0]; exact hK.xs.2.2⟩, h.bk.children, ⟨h.sz.1, h.sz.2, hlen.trans hj,
    .inr ⟨fun e he => hK.hex e (by rw [eb] at he; simp only [List.mem_singleton] at he; simp [he]), Nat.le_refl _,
      by rw [h.y.1]; exact h.y.2⟩, by rw [h.y.1]; exact hE⟩, h.n, ⟨hp, hal, hbud⟩, hK.transcript, h.model.1,
    hmodel⟩

/-! ## Part B20 -/

/-- **Labels 1809 to 1843** from `Y0`: `y`'s allocation and its `step` samples, to `Ys`. -/
theorem b20_y (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nA nD : Nat}
    (hRA : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {t3 : Model.TState}
    (h : Y0 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho t3)
    (hk : ∀ live' regs' m' ys ty, Ys env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl ch
      ys ty → Run p i Q ret top rest m0 3686 regs' m') :
    Run p i Q ret top rest m0 3618 regs m :=
  y0_yl V hRA hnA h fun live' regs' m' _ hL =>
    yl_loop V hD hnD (live := live') (fun r m' _ ys ty hY hj => hk live' r m' ys ty (ys_of hY hj)) _ 0 [] t3 regs' m'
      rfl (par_y Ly).2.2.2.1 hL

/-- **Part B20** (labels 1778 to 1843): from `Prods`, `poly_eval` of the products checked against the claim, the
products freed, `y` allocated and sampled, to `Ys`; or `ErrL` at 2461 where the check fails. -/
theorem b20 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nP nDe nA nD : Nat}
    (hPE : Contracts.PolyEvalC env p L.polyEval.idx nP) (hnP : 0x5d0 + nP ≤ need)
    (hDe : Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    (hRA : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : Prods env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3)
    (hk : ∀ live' regs' m' ys ty, Ys env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl ch
      ys ty → Run p i Q ret top rest m0 3686 regs' m')
    (hx : ∀ regs' m', ErrL env l t live0 R0 m0 τ0 live regs' m' bc 2461 bL wb w →
      Run p i Q ret top rest m0 4922 regs' m') :
    Run p i Q ret top rest m0 3556 regs m :=
  y0_prods V hPE hnP hDe hnDe h (fun _ _ _ hY => b20_y V hRA hnA hD hnD hY hk) hx

/-- **Part B20, unchecked** (labels 1809 to 1843): from `Chk` with the transcript unchecked (`b13`'s other exit), to
`Ys`. -/
theorem b20u (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nA nD : Nat}
    (hRA : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : Chk env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3)
    (hck : t3.checked = false) (r8 : regs .x8 = R0 .x12)
    (hk : ∀ live' regs' m' ys ty, Ys env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl ch
      ys ty → Run p i Q ret top rest m0 3686 regs' m') :
    Run p i Q ret top rest m0 3618 regs m :=
  b20_y V hRA hnA hD hnD (y0_chk h hck r8) hk

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b20

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b20u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b20u
