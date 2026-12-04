/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Pulls

  **Part B12 of `verify_bus_balance`, the other two children** (wave B2), labels 851 to 936: the children's `Vec`
  allocated (four, `GenericShunt`'s `with_capacity`), the first child pushed, then the pull loop (870 to 905) for
  the second and third: to `Chk` (label 937), or `ErrL` (2482) on a pull's `Err`. The growth (907 to 915, the `Vec`
  full) and the exits at 883 (a capacity of `2^64 - 2`), 926 from 865 (`x19` is `0`), 923 (an error word of
  `2^64 - 1`) and 936 (a capacity of `2^64 - 1`) are dead.

  ## Main definitions

  * `ChL`: label 870, the pull loop's head after `j` children

  ## Main results

  * `Vx.lyk_alloc`, `Vx.lyk_inb`: `LyK` across an allocation and across writes into one of its blocks
  * `Vx.chl1_mk`, `c1`: labels 851 to 869, from `Ch1` to `ChL` with one child
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Children

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`LyK` with its other blocks permuted.** -/
theorem LyK.perm {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {cc : E} {xs : List E} {ex ex' : List Hole} {spent : Nat} {tt : Model.TState}
    (h : LyK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent tt)
    (hp : ex.Perm ex') :
    LyK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex' spent tt :=
  { h with lk := { h.lk with heap := { h.lk.heap with
      perm := h.lk.heap.perm.trans (((hp.append_left _).append_left _).append_right _) } } }

theorem perm_pull {A B C D Z : List Hole} {b : Hole} :
    (A ++ (B ++ C ++ b :: D) ++ Z).Perm (A ++ (B ++ C ++ D) ++ [b] ++ Z) :=
  List.perm_iff_count.2 fun a => by
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega

/-! ## The Model's side -/

theorem ch_sc {Ly : Nat} {vs pt xs : List E} {c cl : E} {cs : List (List E)} {ti tj : Model.TState} {j : Nat}
    (h : (chRun Ly vs pt j).run ti = some ((c, xs, cl, cs), tj)) :
    ∃ ts, (scRun Ly vs pt).run ti = some ((c, xs, cl), ts) ∧
      (childrenRun (1 <<< layerStep Ly) j).run ts = some (cs, tj) := by
  unfold chRun at h
  obtain ⟨⟨c', xs', cl'⟩, ts, h1, h⟩ := bind_some_inv h
  obtain ⟨cs', tj', h2, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
  exact ⟨ts, h1, h2⟩

theorem sc_len {Ly : Nat} {vs pt xs : List E} {c cl : E} {ti ts : Model.TState}
    (h : (scRun Ly vs pt).run ti = some ((c, xs, cl), ts)) : xs.length = pt.length := by
  unfold scRun at h
  obtain ⟨⟨⟩, t0, -, h⟩ := bind_some_inv h
  obtain ⟨c', t1, -, h⟩ := bind_some_inv h
  obtain ⟨⟨x', cl'⟩, t2, h2, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨⟨-, rfl, -⟩, -⟩ := h
  simpa using TableSumcheck.sumcheck_length h2

theorem children_ground0 (n : Nat) : ∀ (j : Nat) {t t' : Model.TState} {cs : List (List E)}, Ground0 t →
    (childrenRun n j).run t = some (cs, t') → Ground0 t'
  | 0, t, t', cs, h0, h => by
    simp only [childrenRun, StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    exact h0
  | j + 1, t, t', cs, h0, h => by
    unfold childrenRun at h
    obtain ⟨c0, ta, ha, h⟩ := bind_some_inv h
    obtain ⟨cs', tb, hb, h⟩ := bind_some_inv h
    simp only [StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    exact children_ground0 n j (nextScalars_ground0 h0 ha) hb

/-! ## The pull loop's head -/

/-- **`ChL`, label 870**: the pull loop's head after the children `chs` (one or two), at `tj`: `LyK` (its register
file `rk`, with the push length in `x19`) owning the children's `Vec` at `P` (four, at `sp + 0x528`, its length also
at `sp + 0xc8`) and the pulled children's buffers (`qs k`, capacity `4`); the equalities' and `x`'s pointers, the
claim and the combiner's high limb in the frame; the count in `x8`, `P` in `x11`, the pushes in `x18`. -/
structure ChL (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (c : E)
    (xs : List E) (cl : E) (rk : Reg → Word) (vp : Word) (vc : Nat) (eqp xp P : Word) (qs : Nat → Word)
    (chs : List (List E)) (tj : Model.TState) : Prop where
  k : LyK env l bs live0 R0 m0 τ0 live rk m bL wb w b ct L vs pt vp vc eqp xp c xs
    (⟨P.toNat, alignSize 96⟩ :: (List.range chs.length).flatMap fun k => eBuf (qs k) 4)
    (layerSpent L pt.length (3 + chs.length)) tj
  hrk : rk .x2 = regs .x2 ∧ rk .x21 = regs .x21 ∧ rk .x25 = regs .x25 ∧ rk .x26 = regs .x26 ∧
    rk .x27 = regs .x27
  w38 : m.getMem (spOf R0 + 0x38#64) = rk .x19
  w40 : m.getMem (spOf R0 + 0x40#64) = eqp
  we0 : m.getMem (spOf R0 + 0xe0#64) = xp
  w28 : m.getMem (spOf R0 + 0x28#64) = (Model.limbs cl).1
  w20 : m.getMem (spOf R0 + 0x20#64) = (Model.limbs cl).2
  w30 : m.getMem (spOf R0 + 0x30#64) = (Model.limbs c).2
  vec : m.getMem (spOf R0 + 0x520#64) = 4#64 ∧ m.getMem (spOf R0 + 0x528#64) = P ∧
    m.getMem (spOf R0 + 0x530#64) = BitVec.ofNat 64 chs.length ∧
    m.getMem (spOf R0 + 0xc8#64) = BitVec.ofNat 64 chs.length
  pal : P.toNat % 8 = 0
  len : 1 ≤ chs.length ∧ chs.length < 3
  ch : ∀ k (hk : k < chs.length), m.getMem (P + BitVec.ofNat 64 (24 * k)) = 4#64 ∧
    m.getMem (P + BitVec.ofNat 64 (24 * k + 8)) = qs k ∧
    m.getMem (P + BitVec.ofNat 64 (24 * k + 16)) = BitVec.ofNat 64 (2 ^ layerStep L) ∧
    chs[k].length = 2 ^ layerStep L ∧ (qs k).toNat % 8 = 0 ∧ EsAt m (qs k) chs[k]
  held : regs .x8 = BitVec.ofNat 64 chs.length ∧ regs .x11 = P ∧ regs .x18 = BitVec.ofNat 64 (chs.length - 1) ∧
    regs .x20 = (Model.limbs cl).2 ∧ regs .x22 = -1#64 ∧ regs .x23 = (Model.limbs c).1 ∧
    regs .x24 = BitVec.ofNat 64 (2 ^ layerStep L)
  model : Head l t w b sh ct tc L vs pt ti ∧ (chRun L vs pt chs.length).run ti = some ((c, xs, cl, chs), tj)

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

set_option maxHeartbeats 1000000 in
/-- **`LyK` across an allocation** by a callee's step (`AllocNew` of the block `⟨q, alignSize s⟩`): `LyK` owns the
new block last, `alignSize s` more spent. -/
theorem lyk_alloc {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {cc : E} {xs : List E} {ex : List Hole} {spent : Nat} {tt : Model.TState} {M M' : MachineState}
    (h : LyK env l bs live0 R0 m0 τ0 live regs M bL wb w b ct Ly vs pt vp vc eqp xp cc xs ex spent tt)
    {g : Rv64mc.Heap.Llff.LHeap} {τ : Nat} (hA : AllocAt env.alloc M g live)
    (hτ : τ + gkrP Ly pt.length ≤ τ0 + gkrTop l + spent) {sp' : Word} (hsp : sp'.toNat ≤ (spOf R0).toNat)
    (hf : FrameW (StepW env live sp') M M') {s q : Nat} {g' : Rv64mc.Heap.Llff.LHeap}
    (hN : Auto.AllocNew env g live τ s 8 q g' M') :
    LyK env l bs live0 R0 m0 τ0 (⟨q, alignSize s⟩ :: live) regs M' bL wb w b ct Ly vs pt vp vc eqp xp cc xs
      (ex ++ [⟨q, alignSize s⟩]) (spent + alignSize s) tt := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hp := h.lk.heap.perm
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have ho : ∀ c ∈ lcOwn R0 M bL wb vp vc, c ∈ live := fun c hc =>
    hp.symm.subset (List.mem_append_left _ (List.mem_append_left _ hc))
  have hex := h.hex
  have hcons : ∀ c ∈ live, c ∈ (⟨q, alignSize s⟩ : Hole) :: live := fun c hc => List.mem_cons_of_mem _ hc
  have kf : ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hf _ (notStep_frame (by omega) hsp (by rw [V.frame_toNat hc]; omega))
  have nb : ∀ e ∈ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++ eBuf xp pt.length ++ ex, ∀ y : Word,
      e.addr ≤ y.toNat → y.toNat < e.addr + e.size → M'.getMem y = M.getMem y := fun e he y h3 h4 =>
    hf y (notStep_block hA (hex e he) h3 h4)
  have e : lcOwn R0 M' bL wb vp vc = lcOwn R0 M bL wb vp vc := by
    unfold lcOwn; rw [kf 0x120 (by decide), kf 0xc0 (by decide)]
  have hp' : ((⟨q, alignSize s⟩ : Hole) :: live).Perm (lcOwn R0 M' bL wb vp vc ++
      (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++ eBuf xp pt.length ++ (ex ++ [⟨q, alignSize s⟩])) ++
        live0) := by
    rw [e]
    refine (hp.cons _).trans (List.perm_iff_count.2 fun a => ?_)
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  refine ⟨⟨V.fr_step h.lk.fr hf hl hsp h.lk.fr.sp, h.lk.res, h.lk.la, h.lk.alloc, h.lk.push,
    lc_mono (V.lc_step h.lk.lc hA ho hsp hf) hcons, (kf 0x158 (by decide)).trans h.lk.layer,
    ⟨hp', ⟨τ + alignSize s, g', hN.mem, by simp, hN.top⟩, ⟨τ + alignSize s, ⟨g', hN.mem, by simp, hN.top⟩,
      by omega⟩⟩⟩, (kf 0xb0 (by decide)).trans h.ev0, by rw [kf 0xb8 (by decide)]; exact h.ev8, h.vlen,
    (kf 0x78 (by decide)).trans h.p78, (kf 0x80 (by decide)).trans h.e80, (kf 0x88 (by decide)).trans h.e88,
    (kf 0xa8 (by decide)).trans h.ea8, (kf 0xa0 (by decide)).trans h.comb_lo, h.eqa,
    V.ents_keep h hA fun e he => nb e (List.mem_append_left _ (List.mem_append_left _ he)),
    ⟨h.xs.1, bufLive_mono h.xs.2.1 hcons, buf_keep hA hf (by rw [h.xs.1]; exact h.xs.2.1) h.xs.2.2
      fun e he y h3 h4 => notStep_block hA (hex e (List.mem_append_left _ (List.mem_append_right _ he))) h3 h4⟩,
    V.tr_keep h.transcript h.lk.fr.proof hA hf (fun x hx => .inl hx) hl hsp⟩

set_option maxHeartbeats 1000000 in
/-- **`LyK` across writes into its block `pb`** (the first of its other blocks), the other blocks' bytes and the
frame kept. -/
theorem lyk_inb {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {cc : E} {xs : List E} {pb : Hole} {ex : List Hole} {spent : Nat} {tt : Model.TState}
    {M M' : MachineState} {regs' : Reg → Word}
    (h : LyK env l bs live0 R0 m0 τ0 live regs M bL wb w b ct Ly vs pt vp vc eqp xp cc xs (pb :: ex) spent tt)
    {W : Word → Prop} (hf : FrameW W M M') (hW : ∀ x, W x → InB [pb] x)
    (r2 : regs' .x2 = regs .x2) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19) :
    LyK env l bs live0 R0 m0 τ0 live regs' M' bL wb w b ct Ly vs pt vp vc eqp xp cc xs (pb :: ex) spent tt ∧
      (∀ e ∈ ex, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size → M'.getMem y = M.getMem y) ∧
      ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.lk.heap.budget
  have hex := h.hex
  have hpb : pb ∈ live := hex pb (List.mem_append_right _ (List.mem_cons_self ..))
  have hp1 := h.lk.heap.perm.trans perm_pull
  have nw : ∀ e ∈ lcOwn R0 M bL wb vp vc ++ (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++
      eBuf xp pt.length ++ ex), ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size → ¬ W y :=
    fun e he y h3 h4 hw => V.nw_own hA hp1 he h3 h4 (.inr (.inr (.inr (hW y hw))))
  have kf : ∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hf _ fun hw => by
      obtain ⟨e, he, h3, h4⟩ := hW _ hw
      simp only [List.mem_singleton] at he
      subst he
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hpb
      rw [V.frame_toNat hc] at h3 h4; omega
  refine ⟨⟨V.lk_keep h.lk hf (fun x hx => by
      obtain ⟨e, he, h3, h4⟩ := hW x hx
      simp only [List.mem_singleton] at he
      exact .inr (.inr (.inr ⟨e, he ▸ List.mem_append_right _ (List.mem_cons_self ..), h3, h4⟩)))
    (r2.trans h.lk.fr.sp) r25 r27 r26 r21 r19, (kf 0xb0 (by decide)).trans h.ev0,
    by rw [kf 0xb8 (by decide)]; exact h.ev8, h.vlen, (kf 0x78 (by decide)).trans h.p78,
    (kf 0x80 (by decide)).trans h.e80, (kf 0x88 (by decide)).trans h.e88, (kf 0xa8 (by decide)).trans h.ea8,
    (kf 0xa0 (by decide)).trans h.comb_lo, h.eqa,
    V.ents_keep h hA fun e he y h3 h4 => hf y (nw e (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ he))) y h3 h4),
    ⟨h.xs.1, h.xs.2.1, buf_keep hA hf (by rw [h.xs.1]; exact h.xs.2.1) h.xs.2.2 fun e he => nw e
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ he)))⟩,
    V.tr_lk hA hp1 (ex := [pb]) (fun e he => by simp only [List.mem_singleton] at he; simp [he]) h.transcript
      h.lk.fr.proof hf fun x hx => .inr (.inr (hW x hx))⟩, fun e he y h3 h4 => hf y (nw e
      (List.mem_append_right _ (List.mem_append_right _ he)) y h3 h4), kf⟩

omit V in
/-- **`LyK` from `Ch1`**, its register file `rk` holding the push length in `x19`. -/
theorem lyk_ch1 {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch0 : List E} {t1 : Model.TState}
    (h : Ch1 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch0 t1) :
    LyK env l bs live0 R0 m0 τ0 live (updReg regs .x19 (BitVec.ofNat 64 l.push.length)) m bL wb w b ct Ly vs pt
      (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat (m.getMem (spOf R0 + 0x40#64))
      (m.getMem (spOf R0 + 0xe0#64)) c xs (eBuf (m.getMem (spOf R0 + 0x148#64)) (collectCap (2 ^ layerStep Ly)))
      (layerSpent Ly pt.length 3) t1 := by
  have hv := head_vlen h.model.1
  obtain ⟨ts, hsc, -⟩ := ch_sc h.model.2
  have e : lcOwn R0 m bL wb (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat ++
      (vBuf GenF.Layouts.OptionE.byteSize (m.getMem (spOf R0 + 0x40#64)) pt.length ++
        eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++
        eBuf (m.getMem (spOf R0 + 0x148#64)) (collectCap (2 ^ layerStep Ly))) =
      lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
        eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++
        eBuf (m.getMem (spOf R0 + 0x148#64)) (collectCap (2 ^ layerStep Ly)) := by
    simp only [lcOwn, lOwn, List.append_assoc]
  refine ⟨⟨⟨by simp only [updReg_apply, reduceCtorEq, ite_false]; exact h.fr.sp, h.fr.frame, h.fr.saved,
    h.fr.proof⟩,
    by simp only [updReg_apply, reduceCtorEq, ite_false]; exact h.slots.res,
    by simp only [updReg_apply, reduceCtorEq, ite_false]; exact h.slots.la,
    by simp only [updReg_apply, reduceCtorEq, ite_false]; exact h.slots.alloc.1,
    ⟨by simp only [updReg_apply, reduceCtorEq, ite_false]; exact h.slots.push.1, by simp [updReg_apply]⟩,
    ⟨h.slots.ta, h.slots.lm, h.slots.lb, h.slots.beta, h.slots.weights, h.slots.layouts, h.slots.alloc.2,
      h.slots.lens, h.slots.consts, h.slots.ptrs, h.slots.count, ⟨by rw [hv]; exact h.slots.values.1,
      h.slots.values.2⟩, h.slots.point⟩, h.slots.layer.1, e ▸ h.heap⟩, rfl, rfl, hv, h.slots.layer.2,
    h.slots.eqs.1, h.slots.eqs.2.1, h.x.1, h.slots.comb_lo, h.slots.eqs.2.2.1, h.slots.eqs.2.2.2.2,
    ⟨sc_len hsc, h.x.2.1, h.x.2.2⟩, h.transcript⟩

set_option maxHeartbeats 1000000 in
/-- **`ChL` with one child from `Ch1`** after the children's `Vec` is allocated at `P` (labels 855 to 869). -/
theorem chl1_mk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch0 : List E} {t1 : Model.TState}
    (h : Ch1 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch0 t1)
    {g : Rv64mc.Heap.Llff.LHeap} {τ : Nat} (hA : AllocAt env.alloc m g live)
    (hτ : τ + gkrP Ly pt.length ≤ τ0 + gkrTop l + layerSpent Ly pt.length 3)
    {m1 : MachineState} (hf : FrameW (StepW env live (spOf R0)) m m1) {P : Word} {g' : Rv64mc.Heap.Llff.LHeap}
    (hN : Auto.AllocNew env g live τ 96 8 P.toNat g' m1) {regs' : Reg → Word}
    (r2 : regs' .x2 = regs .x2) (r8 : regs' .x8 = regs .x8) (r11 : regs' .x11 = P) (r18 : regs' .x18 = 0#64)
    (r20 : regs' .x20 = regs .x20) (r21 : regs' .x21 = regs .x21) (r22 : regs' .x22 = regs .x22)
    (r23 : regs' .x23 = regs .x23) (r24 : regs' .x24 = regs .x24) (r25 : regs' .x25 = regs .x25)
    (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    ChL env l t bs live0 R0 m0 τ0 (⟨P.toNat, alignSize 96⟩ :: live) regs'
      ((((((((m1.setMem (spOf R0 + 0x520#64) 4#64).setMem P (regs .x18)).setMem (P + 8#64)
        (((m1.setMem (spOf R0 + 0x520#64) 4#64).setMem P (regs .x18)).getMem (spOf R0 + 0x148#64))).setMem
        (P + 16#64) (regs .x9)).setMem (spOf R0 + 0x528#64) P).setMem (spOf R0 + 0x530#64) 1#64).setMem
        (spOf R0 + 0xc8#64) 1#64).setMem (spOf R0 + 0x20#64) (regs .x20))
      bL wb w b sh ct tc Ly vs pt ti c xs cl (updReg regs .x19 (BitVec.ofNat 64 l.push.length))
      (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat (m.getMem (spOf R0 + 0x40#64))
      (m.getMem (spOf R0 + 0xe0#64)) P (fun _ => m.getMem (spOf R0 + 0x148#64)) [ch0] t1 := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have htop := top.isLt
  have h96 : alignSize 96 = 96 := by decide
  obtain ⟨cc4, -⟩ := collect_four (Ly := Ly)
  have hlo := hN.lo
  have hhi := hN.hi
  have hal := hN.al8
  rw [h96] at hhi
  have eP : ∀ x, x ≤ 96 → (P + BitVec.ofNat 64 x).toNat = P.toNat + x := fun x hx => toNat_add_ofNat (by omega)
  have hK0 := Vx.lyk_ch1 h
  rw [cc4] at hK0
  have hK1 := (V.lyk_alloc hK0 hA hτ (Nat.le_refl _) hf hN).perm List.perm_append_comm
  have hK2 := V.lyk_store (c := 0x520) 4#64 hK1 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl
  have hW : FrameW (fun x => x = P ∨ x = P + 8#64 ∨ x = P + 16#64) (m1.setMem (spOf R0 + 0x520#64) 4#64)
      ((((m1.setMem (spOf R0 + 0x520#64) 4#64).setMem P (regs .x18)).setMem (P + 8#64)
        (((m1.setMem (spOf R0 + 0x520#64) 4#64).setMem P (regs .x18)).getMem (spOf R0 + 0x148#64))).setMem
        (P + 16#64) (regs .x9)) :=
    (((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr (.inl rfl))).setMem (.inr (.inr rfl))
  obtain ⟨hK5, kx5, kf5⟩ := V.lyk_inb hK2 hW (fun x hx => ⟨_, List.mem_singleton_self _, by
    rcases hx with rfl | rfl | rfl
    · dsimp only; omega
    · rw [eP 8 (by decide)]; dsimp only; omega
    · rw [eP 16 (by decide)]; dsimp only; omega⟩) rfl rfl rfl rfl rfl rfl
  have hK9 := V.lyk_store (c := 0x20) (regs .x20) (V.lyk_store (c := 0xc8) 1#64 (V.lyk_store (c := 0x530) 1#64
    (V.lyk_store (c := 0x528) P hK5 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
      rfl) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl rfl rfl rfl rfl
  have hsp : (spOf R0).toNat ≤ (spOf R0).toNat := Nat.le_refl _
  have kf : ∀ d, d < 0x5d0 → d ≠ 0x520 → d ≠ 0x528 → d ≠ 0x530 → d ≠ 0xc8 → d ≠ 0x20 →
      ((((((((m1.setMem (spOf R0 + 0x520#64) 4#64).setMem P (regs .x18)).setMem (P + 8#64)
        (((m1.setMem (spOf R0 + 0x520#64) 4#64).setMem P (regs .x18)).getMem (spOf R0 + 0x148#64))).setMem
        (P + 16#64) (regs .x9)).setMem (spOf R0 + 0x528#64) P).setMem (spOf R0 + 0x530#64) 1#64).setMem
        (spOf R0 + 0xc8#64) 1#64).setMem (spOf R0 + 0x20#64) (regs .x20)).getMem (spOf R0 + BitVec.ofNat 64 d) =
        m.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd h1 h2 h3 h4 h5 => by
    rw [V.fw_ne (by decide) hd h5, V.fw_ne (by decide) hd h4, V.fw_ne (by decide) hd h3, V.fw_ne (by decide) hd h2,
      kf5 d hd, V.fw_ne (by decide) hd h1]
    exact hf _ (notStep_frame (by omega) hsp (by rw [V.frame_toNat hd]; omega))
  have kh : ∀ y : Word, y.toNat < env.alloc.top →
      ((((((((m1.setMem (spOf R0 + 0x520#64) 4#64).setMem P (regs .x18)).setMem (P + 8#64)
        (((m1.setMem (spOf R0 + 0x520#64) 4#64).setMem P (regs .x18)).getMem (spOf R0 + 0x148#64))).setMem
        (P + 16#64) (regs .x9)).setMem (spOf R0 + 0x528#64) P).setMem (spOf R0 + 0x530#64) 1#64).setMem
        (spOf R0 + 0xc8#64) 1#64).setMem (spOf R0 + 0x20#64) (regs .x20)).getMem y =
      ((((m1.setMem (spOf R0 + 0x520#64) 4#64).setMem P (regs .x18)).setMem (P + 8#64)
        (((m1.setMem (spOf R0 + 0x520#64) 4#64).setMem P (regs .x18)).getMem (spOf R0 + 0x148#64))).setMem
        (P + 16#64) (regs .x9)).getMem y := fun y hy => by
    rw [V.fw_heap (by decide) _ hy, V.fw_heap (by decide) _ hy, V.fw_heap (by decide) _ hy,
      V.fw_heap (by decide) _ hy]
  have f148 := V.frame_toNat (R0 := R0) (c := 0x148) (by decide)
  have v8 : ((m1.setMem (spOf R0 + 0x520#64) 4#64).setMem P (regs .x18)).getMem (spOf R0 + 0x148#64) =
      m.getMem (spOf R0 + 0x148#64) := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f148]; omega)),
      V.fw_ne (c := 0x520) (d := 0x148) (by decide) (by decide) (by decide)]
    exact hf _ (notStep_frame (by omega) hsp (by rw [f148]; omega))
  have hB := h.child.2.2.2.2.1
  rcases hB with ⟨h0, -⟩ | ⟨hin, hle, hqa⟩
  · rw [cc4] at h0; exact absurd h0 (by decide)
  rw [cc4] at hin hle
  have hmb : (⟨(m.getMem (spOf R0 + 0x148#64)).toNat, alignSize (16 * 4)⟩ : Hole) ∈
      eBuf (m.getMem (spOf R0 + 0x148#64)) 4 := by simp [eBuf, vBuf]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hin _ hmb)
  have h64 : alignSize (16 * 4) = 64 := by decide
  dsimp only at c1 c2
  rw [h64] at c2
  have hl0 := h.child.2.2.2.1
  have hch : EsAt _ (m.getMem (spOf R0 + 0x148#64)) ch0 := esAt_keep (M := m) (by omega) h.child.2.2.2.2.2
    fun y h3 h4 => by
      rw [kh y (by omega), kx5 _ (List.mem_append_right _ hmb) y (by dsimp only; omega) (by dsimp only; omega),
        V.fw_heap (by decide) _ (by omega)]
      exact hf y (notStep_block hA (hin _ hmb) (by dsimp only; omega) (by dsimp only; omega))
  have e4 : layerSpent Ly pt.length (3 + [ch0].length) = layerSpent Ly pt.length 3 + alignSize 96 := by
    simp [layerSpent, layerParts, Nat.add_assoc, GenF.Layouts.Vec.byteSize]
  have hrk : ∀ r : Reg, r ≠ .x19 → regs' r = regs r →
      updReg regs .x19 (BitVec.ofNat 64 l.push.length) r = regs' r :=
    fun r hr e => by simp only [updReg_apply, hr, ite_false, e]
  refine ⟨?_, ⟨hrk _ (by decide) r2, hrk _ (by decide) r21, hrk _ (by decide) r25, hrk _ (by decide) r26,
    hrk _ (by decide) r27⟩, (kf 0x38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (h.slots.push.2.trans (by simp [updReg_apply])),
    kf 0x40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    kf 0xe0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    (kf 0x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (congrArg Prod.fst h.claim), MachineState.getMem_setMem_eq.trans (congrArg Prod.snd h.claim),
    (kf 0x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.comb_hi,
    ⟨?_, ?_, ?_, ?_⟩,
    hal, by simp, ?_, ⟨r8.trans h.held.1, r11, r18, r20.trans (congrArg Prod.snd h.claim), r22.trans h.held.2.2.2.2.1,
      r23.trans h.held.2.2.2.2.2, r24.trans h.n.1⟩, h.model⟩
  · rw [e4]
    exact hK9.perm (List.Perm.of_eq (by simp))
  · rw [V.fw_ne (c := 0x20) (d := 0x520) (by decide) (by decide) (by decide),
      V.fw_ne (c := 0xc8) (d := 0x520) (by decide) (by decide) (by decide),
      V.fw_ne (c := 0x530) (d := 0x520) (by decide) (by decide) (by decide),
      V.fw_ne (c := 0x528) (d := 0x520) (by decide) (by decide) (by decide), kf5 0x520 (by decide)]
    exact MachineState.getMem_setMem_eq
  · rw [V.fw_ne (c := 0x20) (d := 0x528) (by decide) (by decide) (by decide),
      V.fw_ne (c := 0xc8) (d := 0x528) (by decide) (by decide) (by decide),
      V.fw_ne (c := 0x530) (d := 0x528) (by decide) (by decide) (by decide)]
    exact MachineState.getMem_setMem_eq
  · rw [V.fw_ne (c := 0x20) (d := 0x530) (by decide) (by decide) (by decide),
      V.fw_ne (c := 0xc8) (d := 0x530) (by decide) (by decide) (by decide)]
    exact MachineState.getMem_setMem_eq
  · rw [V.fw_ne (c := 0x20) (d := 0xc8) (by decide) (by decide) (by decide)]
    exact MachineState.getMem_setMem_eq
  · intro k hk
    obtain rfl : k = 0 := by simpa using hk
    have e0 : P + BitVec.ofNat 64 (24 * 0) = P := BitVec.add_zero P
    have hy0 : P.toNat < env.alloc.top := by omega
    have hy8 : (P + BitVec.ofNat 64 (24 * 0 + 8)).toNat < env.alloc.top := by rw [eP 8 (by decide)]; omega
    have hy16 : (P + BitVec.ofNat 64 (24 * 0 + 16)).toNat < env.alloc.top := by rw [eP 16 (by decide)]; omega
    refine ⟨?_, ?_, ?_, hl0, hqa, hch⟩
    · rw [e0, kh _ hy0, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eP 16 (by decide)]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eP 8 (by decide)]; omega)),
        MachineState.getMem_setMem_eq, h.held.2.2.1, cc4]
    · rw [kh _ hy8]
      show MachineState.getMem _ (P + 8#64) = _
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eP 16 (by decide), eP 8 (by decide)]; omega)),
        MachineState.getMem_setMem_eq, v8]
    · rw [kh _ hy16]
      show MachineState.getMem _ (P + 16#64) = _
      rw [MachineState.getMem_setMem_eq, h.held.2.1]

end Vx

set_option maxHeartbeats 1000000 in
/-- **Labels 851 to 869**: the children's `Vec` allocated (`__rust_alloc`'s stop without room), the first child
pushed, to `ChL` with one child. -/
theorem c1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nA : Nat}
    (hRA : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch0 : List E} {t1 : Model.TState}
    (h : Ch1 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch0 t1)
    (hk : ∀ live' regs' m' P qs, ChL env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl
      (updReg regs .x19 (BitVec.ofNat 64 l.push.length)) (m.getMem (spOf R0 + 0xb0#64))
      (m.getMem (spOf R0 + 0xb8#64)).toNat (m.getMem (spOf R0 + 0x40#64)) (m.getMem (spOf R0 + 0xe0#64)) P qs [ch0]
      t1 → Run p i Q ret top rest m0 1740 regs' m') :
    Run p i Q ret top rest m0 1702 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hK0 := Vx.lyk_ch1 h
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hK0.lk.heap.budget
  have ha := hRA.site V.hae (g := g) (lv := live) hτg
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x19 = 0#64 :=
    ⟨h.fr.sp.trans V.sp_eq, h.held.2.2.2.1⟩
  have e520 : top + 18446744073709551440#64 = spOf R0 + 0x520#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e528 : top + 18446744073709551448#64 = spOf R0 + 0x528#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e530 : top + 18446744073709551456#64 = spOf R0 + 0x530#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ec8 : top + 18446744073709550328#64 = spOf R0 + 0xc8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e20 : top + 18446744073709550160#64 = spOf R0 + 0x20#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e148 : top + 18446744073709550456#64 = spOf R0 + 0x148#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1740, 1852] with [hL, hnA] using [ha]
  all_goals subst hP
  all_goals simp only [e520, e528, e530, ec8, e20, e148] at *
  all_goals try rw [← V.sp_eq] at hret1_14
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static hK0.lk.fr.frame
  · exact Auto.AllocAtS.intro hA
  · rfl
  · intro fr st r' m' ⟨h2, hg⟩ hacc
    have hg' : galloc g 96 8 = none := hg
    have hnr := galloc_none_not_room hA.1 hτg (by decide) hg'
    refine V.hstop fr st r' m' ⟨h2, .inl (Vx.room_layer hτ ?_ hnr)⟩ hacc
    have h4 := spent_le (heads_layer h.model.1).1 pt.length 4
    have h96 : alignSize 96 = 96 := by decide
    have e4 : layerSpent Ly pt.length 4 = layerSpent Ly pt.length 3 + 96 := by
      simp [layerSpent, layerParts, Nat.add_assoc, GenF.Layouts.Vec.byteSize, h96]
    rw [h96]; omega
  all_goals obtain ⟨g', hN⟩ := hret1_16
  all_goals have htop := top.isLt
  all_goals have hlo : env.alloc.bottom ≤ (r1 .x10).toNat := hN.lo
  all_goals have hhi : (r1 .x10).toNat + 96 ≤ env.alloc.top := hN.hi
  all_goals have hal : (r1 .x10).toNat % 8 = 0 := hN.al8
  all_goals have e8 : (r1 .x10 + 8#64).toNat = (r1 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  all_goals have e16 : (r1 .x10 + 16#64).toNat = (r1 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  · exact hw.heap (by omega) (by omega)
  · exact hal
  · exact WindowsH.noCodeAt_of_code hw (by simp only [MachineState.code_setMem]; exact hret1_17)
      (hw.heap (by omega) (by omega)) (by decide)
  · exact hw.heap (by rw [e8]; omega) (by rw [e8]; omega)
  · rw [e8]; omega
  · exact WindowsH.noCodeAt_of_code hw (by simp only [MachineState.code_setMem]; exact hret1_17)
      (hw.heap (by rw [e8]; omega) (by rw [e8]; omega)) (by decide)
  · exact hw.heap (by rw [e16]; omega) (by rw [e16]; omega)
  · rw [e16]; omega
  · exact WindowsH.noCodeAt_of_code hw (by simp only [MachineState.code_setMem]; exact hret1_17)
      (hw.heap (by rw [e16]; omega) (by rw [e16]; omega)) (by decide)
  · exact absurd trivial hc
  · refine hk _ _ _ _ _ (V.chl1_mk h hA hτ hret1_14 hN ((Tactic.rf_get_x2 ..).trans hR_1.symm) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x11 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) ?_
    simp only [MachineState.code_setMem]; rw [hret1_17]; exact hcd

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.c1
