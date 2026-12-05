/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Children

  **Part B11 of `verify_bus_balance`, the first child** (wave B2), labels 766 to 850: the equalities' and `x`'s
  pointers and the claim spilled, `next_scalars(sp + 0x3c0, tr, 2^step)`, to `Ch1` (label 851) or `ErrL` (2603) on
  its `Err` (`StreamExhausted`). The exits at 786 (a capacity of `2^64 - 2`) and 831 (an error word of `2^64 - 1`)
  are dead: `next_scalars`' capacity is `collectCap (2^step) = 4`, its error word `StreamExhausted`.

  ## Main definitions

  * `LyK`: what the layer's cuts from `Sc` to `Ch1` keep (`Lk`, the equalities, `x`, the frame words)

  ## Main results

  * `head_vlen`: a head's values are three
  * `Vx.lyk_sc`, `Vx.lyk_store`, `Vx.lyk_call`: `LyK` from `Sc`, across a frame store and across a call
  * `b11`: part B11, from `Sc` to `Ch1` or `ErrL`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ScCall

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-! ## The Model's side -/

theorem mapM_len {α β : Type} (f : α → Option β) : ∀ (xs : List α) {r : List β}, xs.mapM f = some r →
    r.length = xs.length
  | [], r, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: xs, r, h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, -, r', h1, rfl⟩ := h
    simp only [List.length_cons, mapM_len f xs h1]

/-- **A layer's values are three.** -/
theorem step_vlen (L : Nat) (v p : List E) : Model.Returns (Model.gkrStepRust L v p) fun r => r.1.length = 3 := by
  unfold Model.gkrStepRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun xc => ?_
  obtain ⟨x, c⟩ := xc
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ =>
    Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  exact Model.Returns.bind (Model.Returns.ofOption _) fun vs hvs => Model.Returns.pure (mapM_len _ _ hvs)

theorem heads_vlen : ∀ (d : Nat) (v p : List E) (t : Model.TState) {L : Nat} {vs pt : List E} {ti : Model.TState},
    (L, vs, pt, ti) ∈ gkrHeads d v p t → v.length = 3 → vs.length = 3 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v p t L vs pt ti h hv
    rw [gkrHeads] at h
    by_cases hd : 0 < d
    · simp only [hd, ↓reduceDIte] at h
      rcases List.mem_cons.1 h with he | h
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact hv
      · rcases hs : (Model.gkrStepRust d v p).run t with _ | ⟨⟨v', p'⟩, t'⟩ <;> simp only [hs] at h
        · exact absurd h List.not_mem_nil
        exact ih _ (by split <;> omega) v' p' t' h (step_vlen d v p t _ t' hs)
    · simp only [hd, ↓reduceDIte] at h
      exact absurd h List.not_mem_nil

/-- **A head's values are three.** -/
theorem head_vlen {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E} {ti : Model.TState}
    (hH : Head l t w b sh ct tc Ly vs pt ti) : vs.length = 3 :=
  heads_vlen _ _ _ _ hH.2 rfl

/-- The sumcheck leaves the sponge's ground state empty. -/
theorem sc_ground0 {Ly : Nat} {vs pt : List E} {r : E × List E × E} {ti ts : Model.TState}
    (h : (scRun Ly vs pt).run ti = some (r, ts)) : Ground0 ts := by
  unfold scRun at h
  rw [gb_two] at h
  obtain ⟨⟨⟩, t0, h0, h⟩ := bind_some_inv h
  rw [grind_zero, Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨-, rfl⟩ := h0
  obtain ⟨c', t1, h1, h⟩ := bind_some_inv h
  obtain ⟨⟨x', cl'⟩, t2, h2, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨-, rfl⟩ := h
  exact sumcheck_ground0 (sample_ground0 h1) h2

theorem children_one {n : Nat} {t t' : Model.TState} {c : List E} (h : (Model.TM.nextScalars n).run t = some (c, t')) :
    (childrenRun n 1).run t = some ([c], t') :=
  children_snoc n 0 (cs := []) rfl h

theorem collect_four {Ly : Nat} : collectCap (2 ^ layerStep Ly) = 4 ∧ collectP (2 ^ layerStep Ly) = 64 := by
  rcases Nat.mod_two_eq_zero_or_one Ly with h | h <;> simp only [layerStep, h] <;> decide

/-! ## What the layer's cuts keep -/

/-- **What the layer keeps from `Sc` to `Ch1`**: `Lk` owning the equalities' (at `eqp`), `x`'s (at `xp`) and `ex`;
the values at `vp` (capacity `vc`, three of them); the parity, the equalities' lengths, `x`'s capacity, the combiner's
low limb; the equalities and `xs`; the transcript at `tt`. -/
structure LyK (env : EnvH) (l : Model.LayoutRust) (bs live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole) (w : List E) (b ct : E)
    (L : Nat) (vs pt : List E) (vp : Word) (vc : Nat) (eqp xp : Word) (c : E) (xs : List E) (ex : List Hole)
    (spent : Nat) (tt : Model.TState) : Prop where
  lk : Lk env l live0 R0 m0 τ0 live regs m bL wb w b ct L vs pt vp vc
    (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++ eBuf xp pt.length ++ ex) spent
  ev0 : m.getMem (spOf R0 + 0xb0#64) = vp
  ev8 : (m.getMem (spOf R0 + 0xb8#64)).toNat = vc
  vlen : vs.length = 3
  p78 : m.getMem (spOf R0 + 0x78#64) = BitVec.ofNat 64 (L % 2)
  e80 : m.getMem (spOf R0 + 0x80#64) = BitVec.ofNat 64 pt.length
  e88 : m.getMem (spOf R0 + 0x88#64) = BitVec.ofNat 64 pt.length
  ea8 : m.getMem (spOf R0 + 0xa8#64) = BitVec.ofNat 64 pt.length
  comb_lo : m.getMem (spOf R0 + 0xa0#64) = (Model.limbs c).1
  eqa : eqp.toNat % 8 = 0
  ents : ∀ k (hk : k < pt.length), OptEAtH m (eqp + BitVec.ofNat 64 (24 * k)) (some (Model.limbs pt[k]))
  xs : xs.length = pt.length ∧ BufLive live xp pt.length pt.length ∧ EsAt m xp xs
  transcript : TranscriptAtH env m (R0 .x12) tt bs

theorem LyK.hex {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {c : E} {xs : List E} {ex : List Hole} {spent : Nat} {tt : Model.TState}
    (h : LyK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt vp vc eqp xp c xs ex spent tt) :
    ∀ e ∈ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++ eBuf xp pt.length ++ ex, e ∈ live := fun _ he =>
  h.lk.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ he))

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- A frame word's store keeps the heap's words. -/
theorem fw_heap {c : Nat} (hc : c < 0x5d0) (v : Word) {M : MachineState} {y : Word} (hy : y.toNat < env.alloc.top) :
    (M.setMem (spOf R0 + BitVec.ofNat 64 c) v).getMem y = M.getMem y := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [V.frame_toNat hc]; omega))

/-- A frame word's store keeps the other frame words. -/
theorem fw_ne {c d : Nat} (hc : c < 0x5d0) (hd : d < 0x5d0) (hcd : d ≠ c) (v : Word) {M : MachineState} :
    (M.setMem (spOf R0 + BitVec.ofNat 64 c) v).getMem (spOf R0 + BitVec.ofNat 64 d) =
      M.getMem (spOf R0 + BitVec.ofNat 64 d) :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [V.frame_toNat hd, V.frame_toNat hc]; omega))

omit V in
/-- **`LyK` from `Sc`.** -/
theorem lyk_sc {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ts : Model.TState}
    (h : Sc env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ts) :
    LyK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt (m.getMem (spOf R0 + 0xb0#64))
      (m.getMem (spOf R0 + 0xb8#64)).toNat (regs .x18) (m.getMem (spOf R0 + 0x3c8#64)) c xs []
      (layerSpent Ly pt.length 2) ts := by
  have hv := head_vlen h.model.1
  have e : lcOwn R0 m bL wb (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat ++
      (vBuf GenF.Layouts.OptionE.byteSize (regs .x18) pt.length ++ eBuf (m.getMem (spOf R0 + 0x3c8#64)) pt.length ++
        []) = lOwn bL wb m (spOf R0) (regs .x18) pt.length ++ eBuf (m.getMem (spOf R0 + 0x3c8#64)) pt.length := by
    simp only [lcOwn, lOwn, List.append_nil, List.append_assoc]
  refine ⟨⟨h.fr, h.slots.res, h.slots.la, h.slots.alloc.1, h.slots.push, ⟨h.slots.ta, h.slots.lm, h.slots.lb,
    h.slots.beta, h.slots.weights, h.slots.layouts, h.slots.alloc.2, h.slots.lens, h.slots.consts, h.slots.ptrs,
    h.slots.count, ⟨by rw [hv]; exact h.slots.values.1, h.slots.values.2⟩, h.slots.point⟩, h.slots.layer.1,
    e ▸ h.heap⟩, rfl, rfl, hv, h.slots.layer.2, h.slots.eqs.1, h.slots.eqs.2.1, h.x.2.2.2.2.2.2, h.slots.comb_lo,
    h.slots.eqs.2.2.1, h.slots.eqs.2.2.2.2, ⟨h.x.2.2.1, h.x.2.2.2.1, h.x.2.2.2.2.1⟩, h.transcript⟩

/-- **`LyK` across a store to a frame word** `sp + c` of `FWL` that `LyK` does not read. -/
theorem lyk_store {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {cc : E} {xs : List E} {ex : List Hole} {spent : Nat} {tt : Model.TState} {M : MachineState}
    {regs' : Reg → Word} {c : Nat} (v : Word)
    (h : LyK env l bs live0 R0 m0 τ0 live regs M bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent tt)
    (h8 : c % 8 = 0) (hc : c ∉ lwList) (hr : c + 8 ≤ 0x218 ∨ 0x2d8 ≤ c) (h2 : c + 8 ≤ 0x568)
    (hd : c ≠ 0xb0 ∧ c ≠ 0xb8 ∧ c ≠ 0x78 ∧ c ≠ 0x80 ∧ c ≠ 0x88 ∧ c ≠ 0xa8 ∧ c ≠ 0xa0)
    (r2 : regs' .x2 = regs .x2) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19) :
    LyK env l bs live0 R0 m0 τ0 live regs' (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) bL wb w b ct Ly vs pt vp vc
      eqp xp cc xs ex spent tt := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.lk.heap.budget
  have hf : FrameW (· = spOf R0 + BitVec.ofNat 64 c) M (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) :=
    (FrameW.refl _ M).setMem rfl
  have hF := V.fwl_c h8 hc hr h2
  have kf : ∀ d, d < 0x5d0 → d ≠ c → (M.setMem (spOf R0 + BitVec.ofNat 64 c) v).getMem
      (spOf R0 + BitVec.ofNat 64 d) = M.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd hdc =>
    V.fw_ne (by omega) hd hdc v
  have kh : ∀ y : Word, y.toNat < env.alloc.top → (M.setMem (spOf R0 + BitVec.ofNat 64 c) v).getMem y = M.getMem y :=
    fun y hy => V.fw_heap (by omega) v hy
  have hex := h.hex
  refine ⟨V.lk_keep h.lk hf (fun x hx => hx ▸ .inr (.inl hF)) (r2.trans h.lk.fr.sp) r25 r27 r26 r21 r19,
    (kf 0xb0 (by decide) (by omega)).trans h.ev0, by rw [kf 0xb8 (by decide) (by omega)]; exact h.ev8, h.vlen,
    (kf 0x78 (by decide) (by omega)).trans h.p78, (kf 0x80 (by decide) (by omega)).trans h.e80,
    (kf 0x88 (by decide) (by omega)).trans h.e88, (kf 0xa8 (by decide) (by omega)).trans h.ea8,
    (kf 0xa0 (by decide) (by omega)).trans h.comb_lo, h.eqa, fun k hk => ?_, ⟨h.xs.1, h.xs.2.1, ?_⟩,
    V.tr_lk hA h.lk.heap.perm (fun e he => List.mem_append_right _ he) h.transcript h.lk.fr.proof hf
      (fun x hx => .inr (.inl (hx ▸ hF)))⟩
  · have hn : pt.length ≠ 0 := by omega
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hex _ (List.mem_append_left _ (List.mem_append_left _
      (by simp [vBuf, hn] : (⟨eqp.toNat, alignSize (GenF.Layouts.OptionE.byteSize * pt.length)⟩ : Hole) ∈
        vBuf GenF.Layouts.OptionE.byteSize eqp pt.length))))
    have hle := le_alignSize (GenF.Layouts.OptionE.byteSize * pt.length)
    simp only [GenF.Layouts.OptionE.byteSize] at c1 c2 hle
    have e : (eqp + BitVec.ofNat 64 (24 * k)).toNat = eqp.toNat + 24 * k := toNat_add_ofNat (by omega)
    exact optE_keep (by omega) (h.ents k hk) fun y h3 h4 => kh y (by omega)
  · refine buf_keep hA hf (by rw [h.xs.1]; exact h.xs.2.1) h.xs.2.2 fun e he x h3 h4 hw => ?_
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hex _ (List.mem_append_left _ (List.mem_append_right _ he)))
    subst hw
    rw [V.frame_toNat (by omega)] at h3 h4
    omega

omit V in
theorem bufLive_mono {a : Word} {n cap : Nat} {live' : List Hole} (h : BufLive live a n cap)
    (hl : ∀ c ∈ live, c ∈ live') : BufLive live' a n cap := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨fun c hc => hl c (h1 c hc), h2, h3⟩

/-- **`LyK`'s equalities kept** by a memory keeping their blocks' bytes. -/
theorem ents_keep {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {cc : E} {xs : List E} {ex : List Hole} {spent : Nat} {tt : Model.TState} {M M' : MachineState}
    (h : LyK env l bs live0 R0 m0 τ0 live regs M bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent tt)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live)
    (hk : ∀ e ∈ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length, ∀ y : Word, e.addr ≤ y.toNat →
      y.toNat < e.addr + e.size → M'.getMem y = M.getMem y) :
    ∀ k (hk : k < pt.length), OptEAtH M' (eqp + BitVec.ofNat 64 (24 * k)) (some (Model.limbs pt[k])) := by
  intro k hkl
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hn : pt.length ≠ 0 := by omega
  have hm : (⟨eqp.toNat, alignSize (GenF.Layouts.OptionE.byteSize * pt.length)⟩ : Hole) ∈
      vBuf GenF.Layouts.OptionE.byteSize eqp pt.length := by simp [vBuf, hn]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (h.hex _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  have hle := le_alignSize (GenF.Layouts.OptionE.byteSize * pt.length)
  simp only [GenF.Layouts.OptionE.byteSize] at c1 c2 hle hm
  have e : (eqp + BitVec.ofNat 64 (24 * k)).toNat = eqp.toNat + 24 * k := toNat_add_ofNat (by omega)
  exact optE_keep (by omega) (h.ents k hkl) fun y h3 h4 => hk _ hm y (by dsimp only; omega) (by dsimp only; omega)

/-- **`LyK` across a call** writing `ScOut`'s words (a step's, the slot, the transcript), returning with the blocks
`new` (its `PostRel` of drift `D`) and the transcript at `tt'`, the proof's reference kept. -/
theorem lyk_call {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {cc : E} {xs : List E} {ex : List Hole} {spent : Nat} {tt tt' : Model.TState}
    {M1 m1 : MachineState} {g g' : Rv64mc.Heap.Llff.LHeap} {τ D : Nat} {live' new : List Hole}
    {regs' : Reg → Word}
    (h : LyK env l bs live0 R0 m0 τ0 live regs M1 bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent tt)
    (hA : AllocAt env.alloc M1 g live) (hτg : g.list.hi ≤ τ)
    (hτ : τ + gkrP Ly pt.length ≤ τ0 + gkrTop l + spent)
    (hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64))) M1 m1)
    (hA' : AllocAt env.alloc m1 g' live') (hPR : PostRel live [] τ D live') (hlp : live'.Perm (new ++ live))
    (htr : TranscriptAtH env m1 (R0 .x12) tt' bs) (hpr : proofAddr m1 (R0 .x12) = proofAddr M1 (R0 .x12))
    (r2 : regs' .x2 = spOf R0) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19) :
    LyK env l bs live0 R0 m0 τ0 live' regs' m1 bL wb w b ct Ly vs pt vp vc eqp xp cc xs (ex ++ new) (spent + D)
      tt' := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hp := h.lk.heap.perm
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have hll : ∀ b ∈ live, b ∈ live' := fun b hb => hlp.symm.subset (List.mem_append_right _ hb)
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have kc : ∀ c, c < 0x5d0 → c + 8 ≤ 0x3c0 ∨ 0x3e8 ≤ c →
      m1.getMem (spOf R0 + BitVec.ofNat 64 c) = M1.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hc' =>
    hf _ (V.sc_nf f3c0 (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega) (by rw [V.frame_toNat hc]; omega)
      (by rw [V.frame_toNat hc, f3c0]; omega))
  have nb : ∀ e ∈ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++ eBuf xp pt.length ++ ex, ∀ y : Word,
      e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
        ¬ MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64)) y :=
    fun e he y h3 h4 => V.sc_nb hA hp f3c0 (List.mem_append_right _ he) h3 h4
  have eo : lcOwn R0 m1 bL wb vp vc = lcOwn R0 M1 bL wb vp vc := by
    unfold lcOwn; rw [kc 0x120 (by decide) (by decide), kc 0xc0 (by decide) (by decide)]
  have hLH := lheap_call (new := new) hp ⟨g, hA, by simp, hτg⟩ hτ hA' hPR hlp
  refine ⟨⟨V.fr_sc h.lk.fr hf hl0 f3c0 (Nat.le_refl _) r2 hpr, r25.trans h.lk.res, r27.trans h.lk.la,
    r26.trans h.lk.alloc, ⟨r21.trans h.lk.push.1, r19.trans h.lk.push.2⟩,
    Vx.lc_mono (V.lc_sc h.lk.lc hA hp (fun c hc => List.mem_append_left _ hc) f3c0 (Nat.le_refl _) hf) hll,
    (kc 0x158 (by decide) (by decide)).trans h.lk.layer, ?_⟩,
    (kc 0xb0 (by decide) (by decide)).trans h.ev0, by rw [kc 0xb8 (by decide) (by decide)]; exact h.ev8, h.vlen,
    (kc 0x78 (by decide) (by decide)).trans h.p78, (kc 0x80 (by decide) (by decide)).trans h.e80,
    (kc 0x88 (by decide) (by decide)).trans h.e88, (kc 0xa8 (by decide) (by decide)).trans h.ea8,
    (kc 0xa0 (by decide) (by decide)).trans h.comb_lo, h.eqa,
    V.ents_keep h hA fun e he y h3 h4 => hf y (nb e (List.mem_append_left _ (List.mem_append_left _ he)) y h3 h4),
    ⟨h.xs.1, bufLive_mono h.xs.2.1 hll, buf_keep hA hf (by rw [h.xs.1]; exact h.xs.2.1) h.xs.2.2
      fun e he => nb e (List.mem_append_left _ (List.mem_append_right _ he))⟩, htr⟩
  rw [eo]
  simp only [List.append_assoc] at hLH ⊢
  exact hLH

/-- **A frame word off the slot** kept by a call writing `ScOut`'s words. -/
theorem sc_kc {lv : List Hole} {M M' : MachineState}
    (hf : FrameW (MayWriteH env.stackLimit env.alloc lv [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64))) M M') {c : Nat}
    (hc : c < 0x5d0) (hc' : c + 8 ≤ 0x3c0 ∨ 0x3e8 ≤ c) :
    M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  have hs := V.sp_toNat
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  exact hf _ (V.sc_nf f3c0 (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega) (by rw [V.frame_toNat hc]; omega)
    (by rw [V.frame_toNat hc, f3c0]; omega))

/-- **`FrE` across a store into the frame below the saves.** -/
theorem frE_store {c : Nat} (hc : c + 8 ≤ 0x568) (v : Word) {regs' : Reg → Word} {M : MachineState}
    (h : FrE env live0 R0 m0 regs M) (hx2 : regs' .x2 = spOf R0) :
    FrE env live0 R0 m0 regs' (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) := by
  have e := V.frame_toNat (R0 := R0) (c := c) (by omega)
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hf : FrameW (· = spOf R0 + BitVec.ofNat 64 c) M (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) :=
    (FrameW.refl _ M).setMem rfl
  exact ⟨hx2, h.frame.trans hf fun a ha => .inl (by subst ha; rw [e, V.x2]; omega),
    Saved.keep' h.saved (by omega) fun a h3 h4 => hf a fun hw => by subst hw; omega⟩

/-- **`Ch1` from `LyK` after `next_scalars`' `Ok`** (labels 776 to 850): the child's pointer at `sp + 0x148`, the
combiner's high limb at `sp + 0x30`, the count `1` at `sp + 0xc8`, the push length at `sp + 0x38`. -/
theorem ch1_mk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ts t1 : Model.TState} {eqp xp vp : Word} {vc : Nat}
    {m1 : MachineState} {live' bufs : List Hole} {ch0 : List E} {regs' : Reg → Word} (v30 : Word)
    (hK : LyK env l bs live0 R0 m0 τ0 live' regs m1 bL wb w b ct Ly vs pt vp vc eqp xp c xs bufs
      (layerSpent Ly pt.length 2 + collectP (2 ^ layerStep Ly)) t1)
    (hH : Head l t w b sh ct tc Ly vs pt ti) (hsc : (scRun Ly vs pt).run ti = some ((c, xs, cl), ts))
    (hns : (Model.TM.nextScalars (2 ^ layerStep Ly)).run ts = some (ch0, t1))
    (hev : EVecAtH m1 (spOf R0 + 0x3c0#64) (ch0.map Model.limbs) bufs)
    (hcap : m1.getMem (spOf R0 + 0x3c0#64) = BitVec.ofNat 64 (collectCap (2 ^ layerStep Ly)))
    (hnew : ∀ b ∈ bufs, b ∈ live') (h40 : m1.getMem (spOf R0 + 0x40#64) = eqp)
    (he0 : m1.getMem (spOf R0 + 0xe0#64) = xp) (h28 : m1.getMem (spOf R0 + 0x28#64) = (Model.limbs cl).1)
    (h30 : v30 = (Model.limbs c).2)
    (r2 : regs' .x2 = spOf R0) (r8 : regs' .x8 = 1#64) (r9 : regs' .x9 = m1.getMem (spOf R0 + 0x3d0#64))
    (r18 : regs' .x18 = m1.getMem (spOf R0 + 0x3c0#64)) (r19 : regs' .x19 = 0#64)
    (r20 : regs' .x20 = (Model.limbs cl).2) (r21 : regs' .x21 = regs .x21) (r22 : regs' .x22 = -1#64)
    (r23 : regs' .x23 = m1.getMem (spOf R0 + 0xa0#64)) (r24 : regs' .x24 = BitVec.ofNat 64 (2 ^ layerStep Ly))
    (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    Ch1 env l t bs live0 R0 m0 τ0 live' regs'
      ((((m1.setMem (spOf R0 + 0x148#64) (m1.getMem (spOf R0 + 0x3c8#64))).setMem (spOf R0 + 0x30#64) v30).setMem
        (spOf R0 + 0xc8#64) 1#64).setMem (spOf R0 + 0x38#64) (regs .x19)) bL wb w b sh ct tc Ly vs pt ti c xs cl ch0
      t1 := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hK4 := V.lyk_store (c := 0x38) (regs .x19) (V.lyk_store (c := 0xc8) 1#64 (V.lyk_store (c := 0x30) v30
    (V.lyk_store (c := 0x148) (m1.getMem (spOf R0 + 0x3c8#64)) hK (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl rfl rfl rfl rfl rfl) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
      rfl rfl) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
  generalize hMf : (((m1.setMem (spOf R0 + 0x148#64) (m1.getMem (spOf R0 + 0x3c8#64))).setMem (spOf R0 + 0x30#64)
    v30).setMem (spOf R0 + 0xc8#64) 1#64).setMem (spOf R0 + 0x38#64) (regs .x19) = Mf at hK4
  have kf : ∀ d, d < 0x5d0 → d ≠ 0x148 → d ≠ 0x30 → d ≠ 0xc8 → d ≠ 0x38 →
      Mf.getMem (spOf R0 + BitVec.ofNat 64 d) = m1.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd h1 h2 h3 h4 => by
    rw [← hMf, V.fw_ne (by decide) hd h4, V.fw_ne (by decide) hd h3, V.fw_ne (by decide) hd h2,
      V.fw_ne (by decide) hd h1]
  have kh : ∀ y : Word, y.toNat < env.alloc.top → Mf.getMem y = m1.getMem y := fun y hy => by
    rw [← hMf, V.fw_heap (by decide) _ hy, V.fw_heap (by decide) _ hy, V.fw_heap (by decide) _ hy,
      V.fw_heap (by decide) _ hy]
  have m148 : Mf.getMem (spOf R0 + 0x148#64) = m1.getMem (spOf R0 + 0x3c8#64) := by
    rw [← hMf, V.fw_ne (c := 0x38) (d := 0x148) (by decide) (by decide) (by decide),
      V.fw_ne (c := 0xc8) (d := 0x148) (by decide) (by decide) (by decide),
      V.fw_ne (c := 0x30) (d := 0x148) (by decide) (by decide) (by decide)]
    exact MachineState.getMem_setMem_eq
  have m30 : Mf.getMem (spOf R0 + 0x30#64) = v30 := by
    rw [← hMf, V.fw_ne (c := 0x38) (d := 0x30) (by decide) (by decide) (by decide),
      V.fw_ne (c := 0xc8) (d := 0x30) (by decide) (by decide) (by decide)]
    exact MachineState.getMem_setMem_eq
  have mc8 : Mf.getMem (spOf R0 + 0xc8#64) = 1#64 := by
    rw [← hMf, V.fw_ne (c := 0x38) (d := 0xc8) (by decide) (by decide) (by decide)]
    exact MachineState.getMem_setMem_eq
  have m38 : Mf.getMem (spOf R0 + 0x38#64) = regs .x19 := by rw [← hMf]; exact MachineState.getMem_setMem_eq
  have m40 : Mf.getMem (spOf R0 + 0x40#64) = eqp := (kf 0x40 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans h40
  have me0 : Mf.getMem (spOf R0 + 0xe0#64) = xp := (kf 0xe0 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans he0
  -- the child
  obtain ⟨cap, ptr, buf, ebs, hc0, hc8, hc16, hle, hcl64, hpe, hbuf, hebl, helem, hbs⟩ := hev
  have e8 : spOf R0 + 0x3c0#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = spOf R0 + 0x3c8#64 := by
    rw [BitVec.add_assoc]; rfl
  have e16 : spOf R0 + 0x3c0#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = spOf R0 + 0x3d0#64 := by
    rw [BitVec.add_assoc]; rfl
  have e0 : spOf R0 + 0x3c0#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = spOf R0 + 0x3c0#64 := by
    simp [GenF.Layouts.Vec.cap]
  rw [e0] at hc0
  rw [e8] at hc8
  rw [e16] at hc16
  have hl0 : ch0.length = 2 ^ layerStep Ly := Model.Returns.nextScalars _ _ _ _ hns
  obtain ⟨cc4, -⟩ := collect_four (Ly := Ly)
  simp only [List.length_map] at hc16 hle hebl helem
  have hcn : cap = collectCap (2 ^ layerStep Ly) := by
    have := congrArg BitVec.toNat (hc0.symm.trans hcap)
    simp only [BitVec.toNat_ofNat, cc4] at this
    rw [cc4]; omega
  subst hcn
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun e he => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    exact (helem k (by omega) hk).2
  have hz : collectCap (2 ^ layerStep Ly) ≠ 0 := by rw [cc4]; decide
  have hbf : bufs = eBuf ptr (collectCap (2 ^ layerStep Ly)) := by
    rw [hbs, hfl, List.append_nil]
    rcases hbuf with ⟨h0, rfl⟩ | ⟨h0, bb, rfl, ha, hsz⟩
    · simp only [GenF.Layouts.E.byteSize, cc4] at h0; omega
    · obtain ⟨a', s'⟩ := bb
      simp only at ha hsz
      subst ha hsz
      simp only [eBuf, vBuf, hz, ↓reduceIte]
  subst hbf
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hK.lk.heap.budget
  have hmb : (⟨ptr.toNat, alignSize (16 * collectCap (2 ^ layerStep Ly))⟩ : Hole) ∈
      eBuf ptr (collectCap (2 ^ layerStep Ly)) := by
    simp only [eBuf, vBuf, hz, ↓reduceIte, List.mem_singleton]
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA (hnew _ hmb)
  have hle16 := le_alignSize (16 * collectCap (2 ^ layerStep Ly))
  dsimp only at c1 c2 c3
  have hch : EsAt Mf ptr ch0 := by
    refine esAt_keep (M := m1) (by simp only [GenF.Layouts.E.byteSize] at hpe; omega) (fun k hk => ?_)
      fun y h3 h4 => kh y (by omega)
    have := (helem k (by omega) (by omega)).1
    simpa [List.getElem_map, GenF.Layouts.E.byteSize] using this
  have hlc := hK4.lk.lc
  have e3 : layerSpent Ly pt.length 3 = layerSpent Ly pt.length 2 + collectP (2 ^ layerStep Ly) := by
    simp [layerSpent, layerParts, Nat.add_assoc]
  refine ⟨⟨r2, hK4.lk.fr.frame, hK4.lk.fr.saved, hK4.lk.fr.proof⟩, ⟨hlc.ta, r25.trans hK4.lk.res,
    r27.trans hK4.lk.la, hlc.lm, hlc.lb, hlc.beta, hlc.weights, hlc.layouts, ⟨r26.trans hK4.lk.alloc, hlc.alloc8⟩,
    ⟨r21.trans hK4.lk.push.1, m38.trans hK4.lk.push.2⟩, hlc.lens, hlc.consts, hlc.ptrs, hlc.count,
    ⟨hK4.lk.layer, hK4.p78⟩, ?_, hlc.point, ⟨hK4.e80, hK4.e88, by rw [m40]; exact hK4.eqa,
      by rw [m40]; exact fun e he => hK4.hex e (List.mem_append_left _ (List.mem_append_left _ he)),
      by rw [m40]; exact hK4.ents⟩, hK4.comb_lo⟩, ⟨hK4.ea8, by rw [me0]; exact hK4.xs.2.1,
    by rw [me0]; exact hK4.xs.2.2⟩, m30.trans h30, ?_, ⟨(kf 0x3c0 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hcap, (kf 0x3d0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hc16.trans (by rw [hl0])), (kf 0x3c8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      m148.symm, hl0, by rw [m148, hc8]; exact .inr ⟨fun e he => hnew e he, by omega, c3⟩,
      by rw [m148, hc8]; exact hch⟩, ⟨r24, mc8⟩, ⟨r8, r9.trans (hc16.trans (by rw [hl0])), r18.trans hcap, r19,
      r22, r23.trans hK.comb_lo⟩, ?_, hK4.transcript, hH, ch_run hsc (children_one (by
        rw [Nat.one_shiftLeft]; exact hns))⟩
  · rw [hK4.ev0, hK4.ev8, ← hK4.vlen]; exact hlc.values
  · rw [Prod.ext_iff]
    exact ⟨(kf 0x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h28, r20⟩
  · have el : lOwn bL wb Mf (spOf R0) (Mf.getMem (spOf R0 + 0x40#64)) pt.length ++
        eBuf (Mf.getMem (spOf R0 + 0xe0#64)) pt.length ++
        eBuf (Mf.getMem (spOf R0 + 0x148#64)) (collectCap (2 ^ layerStep Ly)) =
        lcOwn R0 Mf bL wb vp vc ++ (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++ eBuf xp pt.length ++
          eBuf ptr (collectCap (2 ^ layerStep Ly))) := by
      simp only [lOwn, lcOwn, hK4.ev0, hK4.ev8, m40, me0, m148, hc8, List.append_assoc]
    rw [el, e3]
    exact hK4.lk.heap

/-- **`ErrL` at 2603 from `next_scalars`' `Err`** (labels 776 to 830): its error word at `sp + 0x148`, `x`'s
pointer in `x14`. -/
theorem errn_mk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ts : Model.TState} {eqp xp vp : Word} {vc : Nat}
    {M1 m1 : MachineState} {g g' : Rv64mc.Heap.Llff.LHeap} {τ : Nat} {live' : List Hole} {regs' : Reg → Word}
    (v30 : Word)
    (h : LyK env l bs live0 R0 m0 τ0 live regs M1 bL wb w b ct Ly vs pt vp vc eqp xp c xs []
      (layerSpent Ly pt.length 2) ts)
    (hH : Head l t w b sh ct tc Ly vs pt ti) (hsc : (scRun Ly vs pt).run ti = some ((c, xs, cl), ts))
    (hA : AllocAt env.alloc M1 g live) (hτg : g.list.hi ≤ τ)
    (hτ : τ + gkrP Ly pt.length ≤ τ0 + gkrTop l + layerSpent Ly pt.length 2)
    (hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64))) M1 m1)
    (hA' : AllocAt env.alloc m1 g' live') (hPR : PostRel live [] τ (collectP (2 ^ layerStep Ly)) live')
    (hlp : live'.Perm live)
    (hword : m1.getMem (spOf R0 + 0x3c8#64) = BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag)
    (hn : (Model.TM.nextScalars (2 ^ layerStep Ly)).run ts = none)
    (h40 : M1.getMem (spOf R0 + 0x40#64) = eqp) (he0 : M1.getMem (spOf R0 + 0xe0#64) = xp)
    (r2 : regs' .x2 = spOf R0) (r14 : regs' .x14 = m1.getMem (spOf R0 + 0xe0#64)) (r25 : regs' .x25 = regs .x25)
    (r26 : regs' .x26 = regs .x26) :
    ErrL env l t live0 R0 m0 τ0 live' regs' ((m1.setMem (spOf R0 + 0x148#64) (m1.getMem (spOf R0 + 0x3c8#64))).setMem
      (spOf R0 + 0x30#64) v30) bc 2603 bL wb w := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hst := env.stat_le_stack
  have hLy := heads_layer hH
  have hp := h.lk.heap.perm
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have hll : ∀ b ∈ live, b ∈ live' := fun b hb => hlp.symm.subset hb
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have kc : ∀ c, c < 0x5d0 → c + 8 ≤ 0x3c0 ∨ 0x3e8 ≤ c →
      m1.getMem (spOf R0 + BitVec.ofNat 64 c) = M1.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hc' =>
    V.sc_kc hf hc hc'
  generalize hMf : (m1.setMem (spOf R0 + 0x148#64) (m1.getMem (spOf R0 + 0x3c8#64))).setMem (spOf R0 + 0x30#64)
    v30 = Mf
  have kf : ∀ d, d < 0x5d0 → d ≠ 0x148 → d ≠ 0x30 →
      Mf.getMem (spOf R0 + BitVec.ofNat 64 d) = m1.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd h1 h2 => by
    rw [← hMf, V.fw_ne (by decide) hd h2, V.fw_ne (by decide) hd h1]
  have kk : ∀ d, d < 0x5d0 → d + 8 ≤ 0x3c0 → d ≠ 0x148 → d ≠ 0x30 →
      Mf.getMem (spOf R0 + BitVec.ofNat 64 d) = M1.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd hd' h1 h2 =>
    (kf d hd h1 h2).trans (kc d hd (.inl hd'))
  have m148 : Mf.getMem (spOf R0 + 0x148#64) = m1.getMem (spOf R0 + 0x3c8#64) := by
    rw [← hMf, V.fw_ne (c := 0x30) (d := 0x148) (by decide) (by decide) (by decide)]
    exact MachineState.getMem_setMem_eq
  have eo : lcOwn R0 m1 bL wb vp vc = lcOwn R0 M1 bL wb vp vc := by
    unfold lcOwn; rw [kc 0x120 (by decide) (by decide), kc 0xc0 (by decide) (by decide)]
  have hLH := lheap_call (new := []) hp ⟨g, hA, by simp, hτg⟩ hτ hA' hPR (by simpa using hlp)
  have hp1 : live'.Perm (lcOwn R0 m1 bL wb vp vc ++ (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++
      eBuf xp pt.length ++ []) ++ live0) := by
    have := hLH.perm; rw [List.append_nil] at this; rw [eo]; exact this
  have lc1 := Vx.lc_mono (V.lc_sc h.lk.lc hA hp (fun c hc => List.mem_append_left _ hc) f3c0 (Nat.le_refl _) hf) hll
  have hf2 : FrameW (fun x => x = spOf R0 + 0x148#64 ∨ x = spOf R0 + 0x30#64) m1 Mf := by
    rw [← hMf]; exact ((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr rfl)
  have fw148 := V.fwl_c (R0 := R0) (c := 0x148) (by decide) (by decide) (by decide) (by decide)
  have fw30 := V.fwl_c (R0 := R0) (c := 0x30) (by decide) (by decide) (by decide) (by decide)
  have lc2 := V.lc_keep lc1 hA' hp1 hf2 fun x hx => .inl (.inr (.inl (hx.elim (fun e => e ▸ fw148)
    (fun e => e ▸ fw30))))
  have frE1 := V.frE_sc (regs' := regs') h.lk.fr.toFrE hf hl0 f3c0 (Nat.le_refl _) r2
  have frE2 : FrE env live0 R0 m0 regs' Mf := by
    rw [← hMf]; exact V.frE_store (c := 0x30) (by decide) _ (V.frE_store (c := 0x148) (by decide) _ frE1 r2) r2
  have nsf : ∀ c, c < 0x5d0 → ¬ StepW env live' (spOf R0) (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
    notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega)
  have hsP : layerSpent Ly pt.length 2 + collectP (2 ^ layerStep Ly) ≤ gkrP Ly pt.length := by
    have h3 := spent_le hLy.1 pt.length 3
    have e3 : layerSpent Ly pt.length 3 = layerSpent Ly pt.length 2 + collectP (2 ^ layerStep Ly) := by
      simp [layerSpent, layerParts, Nat.add_assoc]
    omega
  obtain ⟨hpm, -, τ', ⟨g'', hA'', -, hhi⟩, hτ'⟩ := hLH
  have hA3 : AllocAt env.alloc Mf g'' live' := by
    rw [← hMf]; exact allocAt_store (allocAt_store hA'' (nsf 0x148 (by decide))) (nsf 0x30 (by decide))
  have hH' := LHeap.heapAt (bc := bc) (live := live') (m := Mf) ⟨hpm, ⟨τ', g'', hA3, by simp, hhi⟩,
    ⟨τ', ⟨g'', hA3, by simp, hhi⟩, hτ'⟩⟩ hsP
  · have hn' : (Model.TM.nextScalars (1 <<< layerStep Ly)).run ts = none := by rw [Nat.one_shiftLeft]; exact hn
    refine ⟨⟨frE2, vbb_errL hH (step_none_ch (j := 0) hsc rfl (by decide) hn'), r26.trans h.lk.alloc,
      lc2.layouts⟩, r25.trans h.lk.res, lc2.alloc8, fun _ => r14.trans (kf 0xe0 (by decide) (by decide)
      (by decide)).symm, fun h => absurd h (by decide), ⟨fun h => absurd h (by decide), fun _ => ?_⟩, lc2.weights,
      ⟨hH'.perm.trans ?_, hH'.allocator, hH'.budget⟩, ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
    · rw [m148, hword, BitVec.toNat_ofNat]; decide
    · simp only [layerErrRest, (by decide : ¬ (2603 : Nat) = 2355), ↓reduceIte, lcOwn, List.append_nil,
        List.append_assoc,
        kk 0xe0 (by decide) (by decide) (by decide) (by decide), kk 0xa8 (by decide) (by decide) (by decide)
          (by decide), kk 0x40 (by decide) (by decide) (by decide) (by decide),
        kk 0x80 (by decide) (by decide) (by decide) (by decide), kk 0x120 (by decide) (by decide) (by decide)
          (by decide), kk 0xc0 (by decide) (by decide) (by decide) (by decide),
        kk 0xb0 (by decide) (by decide) (by decide) (by decide), kk 0xb8 (by decide) (by decide) (by decide)
          (by decide), h.ev0, h.ev8, h.ea8,
        h.e80, h40, he0, BitVec.toNat_ofNat]
      have hn64 : pt.length < 2 ^ 64 := by have := gkr0_depth hH.1; omega
      rw [Nat.mod_eq_of_lt hn64]
      refine List.Perm.append_left _ (List.Perm.append_left _ (List.perm_iff_count.2 fun a => ?_))
      simp only [List.count_append]
      omega

end Vx

set_option maxHeartbeats 680000 in -- one executor run: the spills and the first child's `next_scalars` call
/-- **Part B11** (labels 766 to 850): from `Sc`, the equalities' and `x`'s pointers and the claim spilled, the first
child's `next_scalars(sp + 0x3c0, tr, 2^step)`: to `Ch1` at 851, or to `ErrL` at 2603 on its `Err`. -/
theorem b11 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nN : Nat}
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hnN : 0x5d0 + nN ≤ need) {bL wb : List Hole} {w : List E}
    {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E} {ti : Model.TState} {c : E} {xs : List E} {cl : E}
    {ts : Model.TState} (h : Sc env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ts)
    (hk : ∀ live' regs' m' ch0 t1, Ch1 env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl
      ch0 t1 → Run p i Q ret top rest m0 1702 regs' m')
    (hx : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2603 bL wb w →
      Run p i Q ret top rest m0 5206 regs' m') :
    Run p i Q ret top rest m0 1532 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hx2 := V.x2
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := hw.top_le
  have hpre := V.pre.2.1
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have hLy := heads_layer h.model.1
  have h4 : 2 ^ layerStep Ly ≤ 4 := by unfold layerStep; split <;> decide
  have hn2 : (BitVec.ofNat 64 (2 ^ layerStep Ly)).toNat = 2 ^ layerStep Ly := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨cc4, cp64⟩ := collect_four (Ly := Ly)
  -- the three stores
  have hK1 := V.lyk_store (c := 0x28) (m.getMem (spOf R0 + 0x3d8#64)) (V.lyk_store (c := 0xe0) (regs .x16)
    (V.lyk_store (c := 0x40) (regs .x18) (Vx.lyk_sc h) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      rfl rfl rfl rfl rfl) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hK1.lk.heap.budget
  have hperm := hK1.lk.heap.perm
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x8 = R0 .x12 ∧
      regs .x23 = BitVec.ofNat 64 (2 ^ layerStep Ly) ∧ regs .x24 = -1#64 :=
    ⟨h.fr.sp.trans V.sp_eq, h.tr, h.held.1, h.held.2⟩
  have e40 : top + 18446744073709550192#64 = spOf R0 + 0x40#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ee0 : top + 18446744073709550352#64 = spOf R0 + 0xe0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e28 : top + 18446744073709550168#64 = spOf R0 + 0x28#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d8 : top + 18446744073709551112#64 = spOf R0 + 0x3d8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3e0 : top + 18446744073709551120#64 = spOf R0 + 0x3e0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c8 : top + 18446744073709551096#64 = spOf R0 + 0x3c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d0 : top + 18446744073709551104#64 = spOf R0 + 0x3d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e148 : top + 18446744073709550456#64 = spOf R0 + 0x148#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e30 : top + 18446744073709550176#64 = spOf R0 + 0x30#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ea0 : top + 18446744073709550288#64 = spOf R0 + 0xa0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ec8 : top + 18446744073709550328#64 = spOf R0 + 0xc8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e38 : top + 18446744073709550184#64 = spOf R0 + 0x38#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1702, 5206, 1572, 1662] with [hL, hnN] using [hNS ts bs live [] τ]
  all_goals subst hP
  all_goals simp only [e40, ee0, e28, e3d8, e3e0, e3c0, e3c8, e3d0, e148, e30, ea0, ec8, e38] at *
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static hK1.lk.fr.frame
  · exact fun b hb => hl0 b (hpre.1 b hb)
  · exact hK1.transcript
  · rw [hK1.lk.fr.proof]; exact hpre.2.1.2.2.1.of_sp_le (by rw [hx2, ← V.sp_eq]; omega)
  · exact hpre.2.1.2.2.2
  · exact hpre.2.2.1.mono hl0
  · rw [hK1.lk.fr.proof]; exact hpre.2.2.2.1.mono hl0
  · exact .inr (.inl ⟨.inr (by rw [f3c0]; omega), .inr (by rw [f3c0]; omega)⟩)
  · have hr := hpre.2.1.2.2.1
    rw [hx2] at hr
    rw [hK1.lk.fr.proof]
    simp only [GenF.Layouts.ResultVecE.byteSize, GenF.Layouts.Proof.byteSize, ReadOk] at hr ⊢
    rw [f3c0]
    rcases hr with hr | ⟨-, hr | hr⟩ <;> omega
  · intro b hb
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hl0 _ (hpre.1 b hb))
    have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; omega
    refine Or.inl ?_
    rw [e, f3c0]; omega
  · exact ⟨g, hA, by simp, hτg⟩
  · intro fr st r' m' ⟨h2, hS⟩ hacc
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x12, hn2] at hS
    refine V.hstop fr st r' m' ⟨h2, .inl ?_⟩ hacc
    rcases hS with hr | hF
    · refine Vx.room_layer hτ ?_ hr
      have h3 := spent_le hLy.1 pt.length 3
      have e3 : layerSpent Ly pt.length 3 = layerSpent Ly pt.length 2 + collectP (2 ^ layerStep Ly) := by
        simp [layerSpent, layerParts, Nat.add_assoc]
      omega
    · exact absurd hF (not_nextScalarsFail (sc_ground0 h.model.2))
  all_goals
    obtain ⟨g', lv', hA', hPR, hpost⟩ := hret1_16
    rw [hn2] at hPR hpost
    have hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64)))
        (((m.setMem (spOf R0 + 0x40#64) (regs .x18)).setMem (spOf R0 + 0xe0#64) (regs .x16)).setMem
          (spOf R0 + 0x28#64) (m.getMem (spOf R0 + 0x3d8#64))) m1 := by
      rw [← V.sp_eq] at hret1_14
      refine FrameW.mono hret1_14 fun a ha => ?_
      rcases ha with h' | (⟨h3, h4⟩ | ⟨h3, h4⟩) | h' | h'
      · exact .inl h'
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at h3 h4
        exact .inr (.inl (.inl ⟨h3, by simp only [GenF.Layouts.ResultVecE.byteSize,
          GenF.Layouts.ResultVecEE.byteSize] at h4 ⊢; omega⟩))
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x11] at h3 h4
        exact .inr (.inl (.inr ⟨h3, h4⟩))
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr h'))
    have hcd2 : ((m1.setMem (spOf R0 + 0x148#64) (m1.getMem (spOf R0 + 0x3c8#64))).setMem (spOf R0 + 0x30#64)
        (regs .x22)).code = m0.code := by
      simp only [MachineState.code_setMem]; rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd
    rcases hns : StateT.run (Model.TM.nextScalars (2 ^ layerStep Ly)) ts with _ | ⟨⟨ch0, t1⟩⟩ <;>
      rw [hns] at hpost
  -- 831: an error word of `2^64 - 1`
  · obtain ⟨-, -, hword, -⟩ := hpost
    rw [show spOf R0 + 960#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0 = spOf R0 + 968#64 by
      rw [BitVec.add_assoc]; rfl, hc] at hword
    exact absurd hword (by decide)
  · obtain ⟨-, -, -, -, hcapw, -⟩ := hpost
    simp only [GenF.Layouts.Vec.cap, BitVec.add_zero, cc4] at hcapw
    rw [hcapw] at hc_1
    exact absurd hc_1 (by decide)
  -- 2603
  · obtain ⟨hlp, -, hword, -⟩ := hpost
    rw [show spOf R0 + 960#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0 = spOf R0 + 968#64 by
      rw [BitVec.add_assoc]; rfl] at hword
    refine hx lv' _ _ (V.errn_mk (regs .x22) hK1 h.model.1 h.model.2 hA hτg hτ hf hA' hPR hlp hword hns ?_ ?_
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..)) hcd2
    · rw [V.fw_ne (c := 0x28) (d := 0x40) (by decide) (by decide) (by decide),
        V.fw_ne (c := 0xe0) (d := 0x40) (by decide) (by decide) (by decide)]
      exact MachineState.getMem_setMem_eq
    · rw [V.fw_ne (c := 0x28) (d := 0xe0) (by decide) (by decide) (by decide)]
      exact MachineState.getMem_setMem_eq.trans h.x.2.2.2.2.2.1
  · obtain ⟨-, -, -, -, hcapw, -⟩ := hpost
    simp only [GenF.Layouts.Vec.cap, BitVec.add_zero, cc4] at hcapw
    rw [hcapw] at hc_1
    exact absurd hc_1 (by decide)
  -- 851
  · obtain ⟨-, ⟨-, htag⟩, -⟩ := hpost
    simp only [GenF.Layouts.ResultVecE.tagOffset, BitVec.add_zero] at htag
    exact absurd (htag.trans (by decide)) hc_1
  · obtain ⟨bufs, hlp, -, hev, hcapw, htr, hpr⟩ := hpost
    simp only [GenF.Layouts.Vec.cap, BitVec.add_zero] at hcapw
    have hK2 := V.lyk_call hK1 hA hτg hτ hf hA' hPR hlp htr hpr (regs' := regs) h.fr.sp rfl rfl rfl rfl rfl
    rw [List.nil_append] at hK2
    have hcd3 : ((((m1.setMem (spOf R0 + 0x148#64) (m1.getMem (spOf R0 + 0x3c8#64))).setMem (spOf R0 + 0x30#64)
        (regs .x22)).setMem (spOf R0 + 0xc8#64) 1#64).setMem (spOf R0 + 0x38#64) (regs .x19)).code = m0.code := by
      simp only [MachineState.code_setMem]; rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd
    refine hk lv' _ _ ch0 t1 (V.ch1_mk (regs .x22) hK2 h.model.1 h.model.2 hns hev hcapw
      (fun b hb => hlp.symm.subset (List.mem_append_left _ hb)) ?_ ?_ ?_ h.comb_hi
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x20 ..).trans (congrArg Prod.snd h.claim))
      (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x22 ..).trans (by decide)) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) hcd3
    · rw [V.sc_kc hf (c := 0x40) (by decide) (by decide), V.fw_ne (c := 0x28) (d := 0x40) (by decide) (by decide)
        (by decide), V.fw_ne (c := 0xe0) (d := 0x40) (by decide) (by decide) (by decide)]
      exact MachineState.getMem_setMem_eq
    · rw [V.sc_kc hf (c := 0xe0) (by decide) (by decide), V.fw_ne (c := 0x28) (d := 0xe0) (by decide) (by decide)
        (by decide)]
      exact MachineState.getMem_setMem_eq.trans h.x.2.2.2.2.2.1
    · rw [V.sc_kc hf (c := 0x28) (by decide) (by decide)]
      exact MachineState.getMem_setMem_eq.trans (congrArg Prod.fst h.claim)
  -- 786: a capacity of `2^64 - 2`
  · obtain ⟨-, ⟨-, htag⟩, -⟩ := hpost
    simp only [GenF.Layouts.ResultVecE.tagOffset, BitVec.add_zero] at htag
    rw [htag] at hc
    exact absurd hc (by decide)
  · obtain ⟨-, -, -, -, hcapw, -⟩ := hpost
    simp only [GenF.Layouts.Vec.cap, BitVec.add_zero, cc4] at hcapw
    rw [hcapw] at hc
    exact absurd hc (by decide)

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b11
