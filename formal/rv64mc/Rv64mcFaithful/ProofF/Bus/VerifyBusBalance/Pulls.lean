/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Pulls

  **Part B12 of `verify_bus_balance`, the other two children** (wave B2), labels 851 to 936: the children's `Vec`
  allocated (four, `GenericShunt`'s `with_capacity`), the first child pushed, then the pull loop (870 to 905) for
  the second and third: to `Chk` (label 937), or `ErrL` (2482) on a pull's `Err`. The growth (907 to 915, the `Vec`
  full) and the exits at 883 (a capacity of `2^64 - 2`), 926 from 865 (`x19` is `0`), 923 (an error word of
  `2^64 - 1`) and 936 (a capacity of `2^64 - 1`) are dead.

  ## Main definitions

  * `ChL`: label 870, the pull loop's head after `j` children
  * `ChP`: `ChL`'s memory after a push, without its registers

  ## Main results

  * `Vx.lyk_alloc`, `Vx.lyk_inb`: `LyK` across an allocation and across writes into one of its blocks
  * `Vx.chl1_mk`, `c1`: labels 851 to 869, from `Ch1` to `ChL` with one child
  * `Vx.push_mk`, `Vx.chk_mk`, `Vx.errp_mk`, `c2`: labels 870 to 936, one pull, to `ChL`, `Chk` or `ErrL` at 2482
  * `b12`: part B12, from `Ch1` to `Chk` or `ErrL` at 2482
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

/-- **`ChP`, after a push** (labels 890 to 900): `ChL`'s memory facts with the children `chs` (one to three), without
its registers. -/
structure ChP (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (c : E)
    (xs : List E) (cl : E) (rk : Reg → Word) (vp : Word) (vc : Nat) (eqp xp P : Word) (qs : Nat → Word)
    (chs : List (List E)) (tj : Model.TState) : Prop where
  k : LyK env l bs live0 R0 m0 τ0 live rk m bL wb w b ct L vs pt vp vc eqp xp c xs
    (⟨P.toNat, alignSize 96⟩ :: (List.range chs.length).flatMap fun k => eBuf (qs k) 4)
    (layerSpent L pt.length (3 + chs.length)) tj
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
  ch : ∀ k (hk : k < chs.length), m.getMem (P + BitVec.ofNat 64 (24 * k)) = 4#64 ∧
    m.getMem (P + BitVec.ofNat 64 (24 * k + 8)) = qs k ∧
    m.getMem (P + BitVec.ofNat 64 (24 * k + 16)) = BitVec.ofNat 64 (2 ^ layerStep L) ∧
    chs[k].length = 2 ^ layerStep L ∧ (qs k).toNat % 8 = 0 ∧ EsAt m (qs k) chs[k]
  model : Head l t w b sh ct tc L vs pt ti ∧ (chRun L vs pt chs.length).run ti = some ((c, xs, cl, chs), tj)

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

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

/-- **`ErrL` at 2482 from a later child's `Err`** (labels 877 to 922): the children's pointer at `sp + 0x148`, the
error word in `x19`, `x`'s pointer in `x14`. -/
theorem errp_mk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {rk : Reg → Word} {vp : Word} {vc : Nat} {eqp xp P : Word}
    {qs : Nat → Word} {chs : List (List E)} {tj : Model.TState} {m1 : MachineState} {g g' : Rv64mc.Heap.Llff.LHeap}
    {τ : Nat} {live' : List Hole} {regs' : Reg → Word}
    (h : ChL env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl rk vp vc eqp xp P qs chs tj)
    (hA : AllocAt env.alloc (m.setMem (spOf R0 + 0x1f8#64) P) g live) (hτg : g.list.hi ≤ τ)
    (hτ : τ + gkrP Ly pt.length ≤ τ0 + gkrTop l + layerSpent Ly pt.length (3 + chs.length))
    (hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64)))
      (m.setMem (spOf R0 + 0x1f8#64) P) m1)
    (hA' : AllocAt env.alloc m1 g' live') (hPR : PostRel live [] τ (collectP (2 ^ layerStep Ly)) live')
    (hlp : live'.Perm live)
    (hword : m1.getMem (spOf R0 + 0x3c8#64) = BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag)
    (hn : (Model.TM.nextScalars (2 ^ layerStep Ly)).run tj = none)
    (r2 : regs' .x2 = spOf R0) (r11 : regs' .x11 = 4#64) (r14 : regs' .x14 = m1.getMem (spOf R0 + 0xe0#64))
    (r18 : regs' .x18 = regs .x18) (r19 : regs' .x19 = m1.getMem (spOf R0 + 0x3c8#64))
    (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26) :
    ErrL env l t live0 R0 m0 τ0 live' regs' (m1.setMem (spOf R0 + 0x148#64) (m1.getMem (spOf R0 + 0x528#64))) bc
      2482 bL wb w := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hst := env.stat_le_stack
  have htop := top.isLt
  have hLy := heads_layer h.model.1
  have hlen := h.len
  have hK1 := V.lyk_store (c := 0x1f8) P h.k (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    rfl rfl rfl
  have hp := hK1.lk.heap.perm
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have hll : ∀ b ∈ live, b ∈ live' := fun b hb => hlp.symm.subset hb
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have kc : ∀ c, c < 0x5d0 → c + 8 ≤ 0x3c0 ∨ 0x3e8 ≤ c → c ≠ 0x1f8 →
      m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hc' h1 =>
    (V.sc_kc hf hc hc').trans (V.fw_ne (by decide) hc h1 P)
  have kc1 : ∀ c, c < 0x5d0 → c + 8 ≤ 0x3c0 ∨ 0x3e8 ≤ c →
      m1.getMem (spOf R0 + BitVec.ofNat 64 c) =
        (m.setMem (spOf R0 + 0x1f8#64) P).getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc hc' => V.sc_kc hf hc hc'
  generalize hMf : m1.setMem (spOf R0 + 0x148#64) (m1.getMem (spOf R0 + 0x528#64)) = Mf
  have kf : ∀ d, d < 0x5d0 → d ≠ 0x148 →
      Mf.getMem (spOf R0 + BitVec.ofNat 64 d) = m1.getMem (spOf R0 + BitVec.ofNat 64 d) :=
    fun d hd h1 => by rw [← hMf, V.fw_ne (by decide) hd h1]
  have kk : ∀ d, d < 0x5d0 → d + 8 ≤ 0x3c0 → d ≠ 0x148 → d ≠ 0x1f8 →
      Mf.getMem (spOf R0 + BitVec.ofNat 64 d) = m.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd hd' h1 h2 =>
    (kf d hd h1).trans (kc d hd (.inl hd') h2)
  have m148 : Mf.getMem (spOf R0 + 0x148#64) = P := by
    rw [← hMf]; exact MachineState.getMem_setMem_eq.trans ((kc 0x528 (by decide) (by decide) (by decide)).trans
      h.vec.2.1)
  have eo : lcOwn R0 m1 bL wb vp vc = lcOwn R0 (m.setMem (spOf R0 + 0x1f8#64) P) bL wb vp vc := by
    unfold lcOwn; rw [kc1 0x120 (by decide) (by decide), kc1 0xc0 (by decide) (by decide)]
  have hLH := lheap_call (new := []) hp ⟨g, hA, by simp, hτg⟩ hτ hA' hPR (by simpa using hlp)
  rw [List.append_nil] at hLH
  have hp1 := hLH.perm
  rw [← eo] at hp1
  have lc1 := Vx.lc_mono (V.lc_sc hK1.lk.lc hA hp (fun c hc => List.mem_append_left _ hc) f3c0 (Nat.le_refl _) hf) hll
  have hf2 : FrameW (fun x => x = spOf R0 + 0x148#64) m1 Mf := by rw [← hMf]; exact (FrameW.refl _ _).setMem rfl
  have fw148 := V.fwl_c (R0 := R0) (c := 0x148) (by decide) (by decide) (by decide) (by decide)
  have lc2 := V.lc_keep lc1 hA' hp1 hf2 fun x hx => .inl (.inr (.inl (hx ▸ fw148)))
  have frE1 := V.frE_sc (regs' := regs') hK1.lk.fr.toFrE hf hl0 f3c0 (Nat.le_refl _) r2
  have frE2 : FrE env live0 R0 m0 regs' Mf := by rw [← hMf]; exact V.frE_store (c := 0x148) (by decide) _ frE1 r2
  have nsf : ∀ c, c < 0x5d0 → ¬ StepW env live' (spOf R0) (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
    notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega)
  have hsP : layerSpent Ly pt.length (3 + chs.length) + collectP (2 ^ layerStep Ly) ≤ gkrP Ly pt.length := by
    have h5 := spent_le hLy.1 pt.length (3 + chs.length + 1)
    have e12 : chs.length = 1 ∨ chs.length = 2 := by omega
    have e5 : layerSpent Ly pt.length (3 + chs.length + 1) =
        layerSpent Ly pt.length (3 + chs.length) + collectP (2 ^ layerStep Ly) := by
      rcases e12 with e | e <;> simp [e, layerSpent, layerParts, Nat.add_assoc]
    omega
  obtain ⟨hpm, -, τ', ⟨g'', hA'', -, hhi⟩, hτ'⟩ := hLH
  have hA3 : AllocAt env.alloc Mf g'' live' := by rw [← hMf]; exact allocAt_store hA'' (nsf 0x148 (by decide))
  have hH' := LHeap.heapAt (bc := bc) (live := live') (m := Mf) ⟨hpm, ⟨τ', g'', hA3, by simp, hhi⟩,
    ⟨τ', ⟨g'', hA3, by simp, hhi⟩, hτ'⟩⟩ hsP
  obtain ⟨ts, hsc, hch⟩ := ch_sc h.model.2
  have hn' : (Model.TM.nextScalars (1 <<< layerStep Ly)).run tj = none := by rw [Nat.one_shiftLeft]; exact hn
  -- the children's blocks, read back
  have hex := hK1.hex
  have hPb : (⟨P.toNat, alignSize 96⟩ : Hole) ∈ live :=
    hex _ (List.mem_append_right _ (List.mem_cons_self ..))
  have hown : ∀ e ∈ (⟨P.toNat, alignSize 96⟩ : Hole) ::
      (List.range chs.length).flatMap (fun k => eBuf (qs k) 4),
      e ∈ lcOwn R0 (m.setMem (spOf R0 + 0x1f8#64) P) bL wb vp vc ++
        (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++
        eBuf xp pt.length ++ (⟨P.toNat, alignSize 96⟩ :: (List.range chs.length).flatMap fun k => eBuf (qs k) 4)) :=
    fun e he => List.mem_append_right _ (List.mem_append_right _ he)
  obtain ⟨pb1, pb2, -⟩ := allocAt_block hA hPb
  have h96 : alignSize 96 = 96 := by decide
  dsimp only at pb1 pb2
  rw [h96] at pb2
  have kP : ∀ y : Word, P.toNat ≤ y.toNat → y.toNat < P.toNat + 96 → Mf.getMem y = m.getMem y :=
    fun y h3 h4 => by
    rw [← hMf, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [V.frame_toNat (c := 0x148) (by decide)]; omega)),
      hf y (V.sc_nb hA hp f3c0 (hown _ (List.mem_cons_self ..)) (by dsimp only; omega)
        (by dsimp only; rw [h96]; omega))]
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [V.frame_toNat (c := 0x1f8) (by decide)]; omega))
  have hcb : childBufs Mf P ((regs .x18).toNat + 1) = (List.range chs.length).flatMap fun k => eBuf (qs k) 4 := by
    have e18 : (regs .x18).toNat + 1 = chs.length := by
      rw [h.held.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [childBufs, e18]
    refine List.flatMap_congr fun k hk => ?_
    rw [List.mem_range] at hk
    obtain ⟨c0, c8, -⟩ := h.ch k hk
    have e0 : (P + BitVec.ofNat 64 (24 * k)).toNat = P.toNat + 24 * k := toNat_add_ofNat (by omega)
    have e8 : (P + BitVec.ofNat 64 (24 * k + 8)).toNat = P.toNat + (24 * k + 8) := toNat_add_ofNat (by omega)
    rw [kP _ (by omega) (by omega), kP _ (by omega) (by omega), c0, c8]
    rfl
  refine ⟨⟨frE2, vbb_errL h.model.1 (step_none_ch hsc hch (by omega) hn'),
    r26.trans (h.hrk.2.2.2.1.symm.trans hK1.lk.alloc), lc2.layouts⟩,
    r25.trans (h.hrk.2.2.1.symm.trans hK1.lk.res), lc2.alloc8,
    fun _ => r14.trans (kf 0xe0 (by decide) (by decide)).symm, fun _ => r19.trans hword,
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, lc2.weights,
    ⟨hH'.perm.trans ?_, hH'.allocator, hH'.budget⟩, ⟨fun _ => ?_, fun h => absurd h (by decide)⟩⟩
  rotate_left
  · have := h.len
    rw [r18, h.held.2.2.1, r11, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hn64 : pt.length < 2 ^ 64 := by have := gkr0_depth h.model.1.1; omega
  have e11 : (regs' .x11).toNat = 4 := by rw [r11]; rfl
  simp only [layerErrRest, (by decide : ¬ (2482 : Nat) = 2355), (by decide : ¬ (2482 : Nat) = 2603), ↓reduceIte,
    lcOwn, List.append_assoc, m148, r18, hcb, e11,
    kk 0xe0 (by decide) (by decide) (by decide) (by decide), kk 0xa8 (by decide) (by decide) (by decide)
      (by decide), kk 0x40 (by decide) (by decide) (by decide) (by decide),
    kk 0x80 (by decide) (by decide) (by decide) (by decide), kk 0x120 (by decide) (by decide) (by decide)
      (by decide), kk 0xc0 (by decide) (by decide) (by decide) (by decide),
    kk 0xb0 (by decide) (by decide) (by decide) (by decide), kk 0xb8 (by decide) (by decide) (by decide)
      (by decide), h.k.ev0, h.k.ev8, h.k.ea8, h.k.e80, h.w40, h.we0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
    V.fw_ne (c := 0x1f8) (d := 0x120) (by decide) (by decide) (by decide) P,
    V.fw_ne (c := 0x1f8) (d := 0xc0) (by decide) (by decide) (by decide) P]
  have ev : vBuf GenF.Layouts.Vec.byteSize P 4 = [⟨P.toNat, alignSize 96⟩] := by
    simp [vBuf, GenF.Layouts.Vec.byteSize]
  rw [ev]
  refine List.Perm.append_left _ (List.Perm.append_left _ (List.perm_iff_count.2 fun a => ?_))
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

/-- **A pull's `Ok`, pushed** (labels 877 to 900): from `ChL` and `next_scalars`' `Some` arm, `ChP` with the new
child last, its buffer at `sp + 0x3c8`. -/
theorem push_mk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {rk : Reg → Word} {vp : Word} {vc : Nat} {eqp xp P : Word}
    {qs : Nat → Word} {chs : List (List E)} {tj : Model.TState} {m1 : MachineState} {g g' : Rv64mc.Heap.Llff.LHeap}
    {τ : Nat} {live' bufs : List Hole} {ch : List E} {t' : Model.TState}
    (h : ChL env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl rk vp vc eqp xp P qs chs tj)
    (hA : AllocAt env.alloc (m.setMem (spOf R0 + 0x1f8#64) P) g live) (hτg : g.list.hi ≤ τ)
    (hτ : τ + gkrP Ly pt.length ≤ τ0 + gkrTop l + layerSpent Ly pt.length (3 + chs.length))
    (hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64)))
      (m.setMem (spOf R0 + 0x1f8#64) P) m1)
    (hA' : AllocAt env.alloc m1 g' live') (hPR : PostRel live [] τ (collectP (2 ^ layerStep Ly)) live')
    (hlp : live'.Perm (bufs ++ live)) (hev : EVecAtH m1 (spOf R0 + 0x3c0#64) (ch.map Model.limbs) bufs)
    (hcapw : m1.getMem (spOf R0 + 0x3c0#64) = 4#64) (htr : TranscriptAtH env m1 (R0 .x12) t' bs)
    (hpr : proofAddr m1 (R0 .x12) = proofAddr (m.setMem (spOf R0 + 0x1f8#64) P) (R0 .x12))
    (hns : (Model.TM.nextScalars (2 ^ layerStep Ly)).run tj = some (ch, t')) :
    ChP env l t bs live0 R0 m0 τ0 live'
      (((((m1.setMem (P + BitVec.ofNat 64 (24 * chs.length)) (m1.getMem (spOf R0 + 0x3c0#64))).setMem
        (P + BitVec.ofNat 64 (24 * chs.length) + 8#64) (m1.getMem (spOf R0 + 0x3c8#64))).setMem
        (P + BitVec.ofNat 64 (24 * chs.length) + 16#64) (m1.getMem (spOf R0 + 0x3d0#64))).setMem
        (spOf R0 + 0xc8#64) (BitVec.ofNat 64 chs.length + 1#64)).setMem (spOf R0 + 0x530#64)
        (BitVec.ofNat 64 chs.length + 1#64))
      bL wb w b sh ct tc Ly vs pt ti c xs cl rk vp vc eqp xp P
      (fun k => if k < chs.length then qs k else m1.getMem (spOf R0 + 0x3c8#64)) (chs ++ [ch]) t' := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have htop := top.isLt
  have hLy := heads_layer h.model.1
  have hlen := h.len
  obtain ⟨cc4, cp64⟩ := collect_four (Ly := Ly)
  have h4 : 2 ^ layerStep Ly ≤ 4 := by unfold layerStep; split <;> decide
  have h96 : alignSize 96 = 96 := by decide
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have hK1 := V.lyk_store (c := 0x1f8) P h.k (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    rfl rfl rfl
  have hp := hK1.lk.heap.perm
  have hex := hK1.hex
  have hK2 := V.lyk_call hK1 hA hτg hτ hf hA' hPR hlp htr hpr hK1.lk.fr.sp rfl rfl rfl rfl rfl
  -- the new child's buffer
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
  have hl0 : ch.length = 2 ^ layerStep Ly := Model.Returns.nextScalars _ _ _ _ hns
  simp only [List.length_map] at hc16 hle hebl helem
  have hcn : cap = 4 := by
    have := congrArg BitVec.toNat (hc0.symm.trans hcapw)
    simp only [BitVec.toNat_ofNat] at this
    omega
  subst hcn
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun e he => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    exact (helem k (by omega) hk).2
  have hbf : bufs = eBuf ptr 4 := by
    rw [hbs, hfl, List.append_nil]
    rcases hbuf with ⟨h0, rfl⟩ | ⟨h0, bb, rfl, ha, hsz⟩
    · simp only [GenF.Layouts.E.byteSize] at h0; omega
    · obtain ⟨a', s'⟩ := bb
      simp only at ha hsz
      subst ha hsz
      simp only [eBuf, vBuf, (by decide : (4 : Nat) ≠ 0), ↓reduceIte]
  subst hbf
  have hmb : (⟨ptr.toNat, alignSize (16 * 4)⟩ : Hole) ∈ eBuf ptr 4 := by simp [eBuf, vBuf]
  have hnew : (⟨ptr.toNat, alignSize (16 * 4)⟩ : Hole) ∈ live' := hlp.symm.subset (List.mem_append_left _ hmb)
  obtain ⟨τ2, ⟨g2, hA2, -, -⟩, -⟩ := hK2.lk.heap.budget
  obtain ⟨d1, d2, d3⟩ := allocAt_block hA2 hnew
  have h64 : alignSize (16 * 4) = 64 := by decide
  dsimp only at d1 d2 d3
  rw [h64] at d2
  -- the children's block
  have hPb : (⟨P.toNat, alignSize 96⟩ : Hole) ∈ live :=
    hex _ (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨pb1, pb2, -⟩ := allocAt_block hA hPb
  dsimp only at pb1 pb2
  rw [h96] at pb2
  have eA : ∀ x, x ≤ 72 → (P + BitVec.ofNat 64 x).toNat = P.toNat + x := fun x hx => toNat_add_ofNat (by omega)
  have eA0 := eA (24 * chs.length) (by omega)
  have eAk : ∀ x, x ≤ 16 → (P + BitVec.ofNat 64 (24 * chs.length) + BitVec.ofNat 64 x).toNat =
      P.toNat + 24 * chs.length + x := fun x hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, eA _ (by omega)]; omega
  have eA8 := eAk 8 (by decide)
  have eA16 := eAk 16 (by decide)
  have hW : FrameW (fun x => x = P + BitVec.ofNat 64 (24 * chs.length) ∨
      x = P + BitVec.ofNat 64 (24 * chs.length) + 8#64 ∨ x = P + BitVec.ofNat 64 (24 * chs.length) + 16#64) m1
      (((m1.setMem (P + BitVec.ofNat 64 (24 * chs.length)) (m1.getMem (spOf R0 + 0x3c0#64))).setMem
        (P + BitVec.ofNat 64 (24 * chs.length) + 8#64) (m1.getMem (spOf R0 + 0x3c8#64))).setMem
        (P + BitVec.ofNat 64 (24 * chs.length) + 16#64) (m1.getMem (spOf R0 + 0x3d0#64))) :=
    (((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr (.inl rfl))).setMem (.inr (.inr rfl))
  obtain ⟨hK3, kx3, kf3⟩ := V.lyk_inb hK2 hW (fun x hx => ⟨_, List.mem_singleton_self _, by
    rcases hx with rfl | rfl | rfl
    · rw [eA0]; dsimp only; omega
    · rw [eA8]; dsimp only; omega
    · rw [eA16]; dsimp only; omega⟩) rfl rfl rfl rfl rfl rfl
  have hK5 := V.lyk_store (c := 0x530) (BitVec.ofNat 64 chs.length + 1#64) (V.lyk_store (c := 0xc8)
    (BitVec.ofNat 64 chs.length + 1#64) hK3 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    rfl rfl rfl) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
  generalize hM4 : ((m1.setMem (P + BitVec.ofNat 64 (24 * chs.length)) (m1.getMem (spOf R0 + 0x3c0#64))).setMem
    (P + BitVec.ofNat 64 (24 * chs.length) + 8#64) (m1.getMem (spOf R0 + 0x3c8#64))).setMem
    (P + BitVec.ofNat 64 (24 * chs.length) + 16#64) (m1.getMem (spOf R0 + 0x3d0#64)) = M4 at hK5 kx3 kf3 ⊢
  have kF : ∀ d, d < 0x5d0 → d + 8 ≤ 0x3c0 ∨ 0x3e8 ≤ d → d ≠ 0x1f8 → d ≠ 0xc8 → d ≠ 0x530 →
      ((M4.setMem (spOf R0 + 0xc8#64) (BitVec.ofNat 64 chs.length + 1#64)).setMem (spOf R0 + 0x530#64)
        (BitVec.ofNat 64 chs.length + 1#64)).getMem (spOf R0 + BitVec.ofNat 64 d) =
        m.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd hd' h1 h2 h3 => by
    rw [V.fw_ne (by decide) hd h3, V.fw_ne (by decide) hd h2, kf3 d hd, V.sc_kc hf hd hd', V.fw_ne (by decide) hd h1]
  have kH : ∀ y : Word, y.toNat < env.alloc.top →
      ((M4.setMem (spOf R0 + 0xc8#64) (BitVec.ofNat 64 chs.length + 1#64)).setMem (spOf R0 + 0x530#64)
        (BitVec.ofNat 64 chs.length + 1#64)).getMem y = M4.getMem y := fun y hy => by
    rw [V.fw_heap (by decide) _ hy, V.fw_heap (by decide) _ hy]
  have f1f8 := V.frame_toNat (R0 := R0) (c := 0x1f8) (by decide)
  have kM : ∀ e ∈ lcOwn R0 (m.setMem (spOf R0 + 0x1f8#64) P) bL wb vp vc ++
      (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++ eBuf xp pt.length ++
        (⟨P.toNat, alignSize 96⟩ :: (List.range chs.length).flatMap fun k => eBuf (qs k) 4)),
      ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size → m1.getMem y = m.getMem y :=
    fun e he y h3 h4 => by
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hp.symm.subset (List.mem_append_left _ he))
    rw [hf y (V.sc_nb hA hp f3c0 he h3 h4)]
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f1f8]; omega))
  have kPold : ∀ y : Word, P.toNat ≤ y.toNat → y.toNat + 8 ≤ P.toNat + 24 * chs.length →
      M4.getMem y = m.getMem y :=
    fun y h3 h4 => by
      rw [← hM4, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA0]; omega))]
      exact kM _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..))) y (by dsimp only; omega)
        (by dsimp only; rw [h96]; omega)
  have e12 : chs.length = 1 ∨ chs.length = 2 := by omega
  have e5 : layerSpent Ly pt.length (3 + chs.length) + collectP (2 ^ layerStep Ly) =
      layerSpent Ly pt.length (3 + (chs ++ [ch]).length) := by
    rw [List.length_append, List.length_singleton]
    rcases e12 with e | e <;> simp [e, layerSpent, layerParts, Nat.add_assoc]
  have hq : (List.range chs.length).flatMap (fun k => eBuf (if k < chs.length then qs k else
      m1.getMem (spOf R0 + 0x3c8#64)) 4) = (List.range chs.length).flatMap fun k => eBuf (qs k) 4 :=
    List.flatMap_congr fun k hk => by simp only [List.mem_range.1 hk, ↓reduceIte]
  have eEX : (⟨P.toNat, alignSize 96⟩ : Hole) :: ((List.range chs.length).flatMap fun k => eBuf (qs k) 4).append
      (eBuf ptr 4) = ⟨P.toNat, alignSize 96⟩ :: (List.range (chs ++ [ch]).length).flatMap fun k =>
        eBuf (if k < chs.length then qs k else m1.getMem (spOf R0 + 0x3c8#64)) 4 := by
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append, hq]
    simp [hc8]
  have hlenw : BitVec.ofNat 64 chs.length + 1#64 = BitVec.ofNat 64 (chs ++ [ch]).length := by
    rw [List.length_append, List.length_singleton, BitVec.ofNat_add]
  obtain ⟨ts, hsc, hch⟩ := ch_sc h.model.2
  have hns' : (Model.TM.nextScalars (1 <<< layerStep Ly)).run tj = some (ch, t') := by
    rw [Nat.one_shiftLeft]; exact hns
  refine ⟨?_, (kF 0x38 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.w38,
    (kF 0x40 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.w40,
    (kF 0xe0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.we0,
    (kF 0x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.w28,
    (kF 0x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.w20,
    (kF 0x30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.w30,
    ⟨(kF 0x520 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.vec.1,
      (kF 0x528 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.vec.2.1,
      MachineState.getMem_setMem_eq.trans hlenw, (V.fw_ne (c := 0x530) (d := 0xc8) (by decide) (by decide)
        (by decide) _).trans (MachineState.getMem_setMem_eq.trans hlenw)⟩, h.pal, fun k hk => ?_,
    h.model.1, by rw [List.length_append, List.length_singleton]; exact ch_run hsc (children_snoc _ _ hch hns')⟩
  · rw [← e5]; exact hK5.perm (List.Perm.of_eq eEX)
  rw [List.length_append, List.length_singleton] at hk
  by_cases hkl : k < chs.length
  · obtain ⟨c0, c8, c16, cl0, ca, ce⟩ := h.ch k hkl
    simp only [hkl, ↓reduceIte, List.getElem_append_left hkl]
    have e0 := eA (24 * k) (by omega)
    have e8' := eA (24 * k + 8) (by omega)
    have e16' := eA (24 * k + 16) (by omega)
    refine ⟨?_, ?_, ?_, cl0, ca, ?_⟩
    · rw [kH _ (by omega), kPold _ (by omega) (by omega), c0]
    · rw [kH _ (by omega), kPold _ (by omega) (by omega), c8]
    · rw [kH _ (by omega), kPold _ (by omega) (by omega), c16]
    · have hqm : (⟨(qs k).toNat, alignSize (16 * 4)⟩ : Hole) ∈
          (List.range chs.length).flatMap fun k => eBuf (qs k) 4 :=
        List.mem_flatMap.2 ⟨k, List.mem_range.2 hkl, by simp [eBuf, vBuf]⟩
      have hql := hex _ (List.mem_append_right _ (List.mem_cons_of_mem _ hqm))
      obtain ⟨q1, q2, -⟩ := allocAt_block hA hql
      dsimp only at q1 q2
      rw [h64] at q2
      refine esAt_keep (M := m) (by omega) ce fun y h3 h4 => ?_
      rw [kH y (by omega), kx3 _ (List.mem_append_left _ hqm) y (by dsimp only; omega) (by dsimp only; rw [h64]; omega)]
      exact kM _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ hqm))) y
        (by dsimp only; omega) (by dsimp only; rw [h64]; omega)
  · obtain rfl : k = chs.length := by omega
    simp only [lt_irrefl, ↓reduceIte, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
    have a8 : P + BitVec.ofNat 64 (24 * chs.length + 8) = P + BitVec.ofNat 64 (24 * chs.length) + 8#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have a16 : P + BitVec.ofNat 64 (24 * chs.length + 16) = P + BitVec.ofNat 64 (24 * chs.length) + 16#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [a8, a16]
    refine ⟨?_, ?_, ?_, hl0, by rw [hc8]; exact d3, ?_⟩
    · rw [kH _ (by omega), ← hM4, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA8]; omega)), MachineState.getMem_setMem_eq,
        hcapw]
    · rw [kH _ (by omega), ← hM4, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA16, eA8]; omega)),
        MachineState.getMem_setMem_eq]
    · rw [kH _ (by omega), ← hM4, MachineState.getMem_setMem_eq, hc16, hl0]
    · rw [hc8]
      refine esAt_keep (M := m1) (by simp only [GenF.Layouts.E.byteSize] at hpe; omega) (fun k hk => ?_)
        fun y h3 h4 => ?_
      · have := (helem k (by omega) (by omega)).1
        simpa [List.getElem_map, GenF.Layouts.E.byteSize] using this
      · rw [kH y (by omega), kx3 _ (List.mem_append_right _ hmb) y (by dsimp only; omega)
          (by dsimp only; rw [h64]; omega)]

/-- **`Chk` from `ChP` with three children** (labels 926 to 936): the children's pointer at `sp + 0x148`, their
capacity `4` at `sp + 0x70`. -/
theorem chk_mk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {rk : Reg → Word} {vp : Word} {vc : Nat} {eqp xp P : Word}
    {qs : Nat → Word} {chs : List (List E)} {tj : Model.TState} {M : MachineState} {regs' : Reg → Word}
    (hP : ChP env l t bs live0 R0 m0 τ0 live M bL wb w b sh ct tc Ly vs pt ti c xs cl rk vp vc eqp xp P qs chs tj)
    (h3 : chs.length = 3) (r2 : regs' .x2 = spOf R0) (r19 : regs' .x19 = rk .x19)
    (r20 : regs' .x20 = (Model.limbs cl).2) (r21 : regs' .x21 = rk .x21) (r22 : regs' .x22 = 3#64)
    (r23 : regs' .x23 = (Model.limbs c).1) (r24 : regs' .x24 = -1#64) (r25 : regs' .x25 = rk .x25)
    (r26 : regs' .x26 = rk .x26) (r27 : regs' .x27 = rk .x27) :
    Chk env l t bs live0 R0 m0 τ0 live regs' ((M.setMem (spOf R0 + 0x148#64) P).setMem (spOf R0 + 0x70#64) 4#64) bL
      wb w b sh ct tc Ly vs pt ti c xs cl chs tj := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have htop := top.isLt
  have h4 : 2 ^ layerStep Ly ≤ 4 := by unfold layerStep; split <;> decide
  have h96 : alignSize 96 = 96 := by decide
  have h64 : alignSize (16 * 4) = 64 := by decide
  have hK := V.lyk_store (c := 0x70) 4#64 (V.lyk_store (c := 0x148) P hP.k (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl rfl rfl rfl rfl) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    rfl rfl rfl rfl rfl
  generalize hM8 : (M.setMem (spOf R0 + 0x148#64) P).setMem (spOf R0 + 0x70#64) 4#64 = M8 at hK ⊢
  have kf : ∀ d, d < 0x5d0 → d ≠ 0x148 → d ≠ 0x70 →
      M8.getMem (spOf R0 + BitVec.ofNat 64 d) = M.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd h1 h2 => by
    rw [← hM8, V.fw_ne (by decide) hd h2, V.fw_ne (by decide) hd h1]
  have kh : ∀ y : Word, y.toNat < env.alloc.top → M8.getMem y = M.getMem y := fun y hy => by
    rw [← hM8, V.fw_heap (by decide) _ hy, V.fw_heap (by decide) _ hy]
  have m148 : M8.getMem (spOf R0 + 0x148#64) = P := by
    rw [← hM8, V.fw_ne (c := 0x70) (d := 0x148) (by decide) (by decide) (by decide)]
    exact MachineState.getMem_setMem_eq
  have m70 : M8.getMem (spOf R0 + 0x70#64) = 4#64 := by rw [← hM8]; exact MachineState.getMem_setMem_eq
  have m40 : M8.getMem (spOf R0 + 0x40#64) = eqp := (kf 0x40 (by decide) (by decide) (by decide)).trans hP.w40
  have me0 : M8.getMem (spOf R0 + 0xe0#64) = xp := (kf 0xe0 (by decide) (by decide) (by decide)).trans hP.we0
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hK.lk.heap.budget
  have hex := hK.hex
  have hPb : (⟨P.toNat, alignSize 96⟩ : Hole) ∈ live :=
    hex _ (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨pb1, pb2, -⟩ := allocAt_block hA hPb
  dsimp only at pb1 pb2
  rw [h96] at pb2
  have eA : ∀ x, x ≤ 72 → (P + BitVec.ofNat 64 x).toNat = P.toNat + x := fun x hx => toNat_add_ofNat (by omega)
  have hqm : ∀ j, j < chs.length → (⟨(qs j).toNat, alignSize (16 * 4)⟩ : Hole) ∈
      (List.range chs.length).flatMap fun k => eBuf (qs k) 4 := fun j hj =>
    List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by simp [eBuf, vBuf]⟩
  have hcb : childBufs M8 P 3 = (List.range chs.length).flatMap fun k => eBuf (qs k) 4 := by
    rw [childBufs, h3]
    refine List.flatMap_congr fun k hk => ?_
    rw [List.mem_range] at hk
    obtain ⟨c0, c8, -⟩ := hP.ch k (by omega)
    rw [kh _ (by rw [eA _ (by omega)]; omega), kh _ (by rw [eA _ (by omega)]; omega), c0, c8]
    rfl
  have hlc := hK.lk.lc
  refine ⟨⟨r2, hK.lk.fr.frame, hK.lk.fr.saved, hK.lk.fr.proof⟩, ⟨hlc.ta, r25.trans hK.lk.res,
    r27.trans hK.lk.la, hlc.lm, hlc.lb, hlc.beta, hlc.weights, hlc.layouts, ⟨r26.trans hK.lk.alloc, hlc.alloc8⟩,
    ⟨r21.trans hK.lk.push.1, r19.trans hK.lk.push.2⟩, hlc.lens, hlc.consts, hlc.ptrs, hlc.count,
    ⟨hK.lk.layer, hK.p78⟩, ?_, hlc.point, ⟨hK.e80, hK.e88, by rw [m40]; exact hK.eqa,
      by rw [m40]; exact fun e he => hK.hex e (List.mem_append_left _ (List.mem_append_left _ he)),
      by rw [m40]; exact hK.ents⟩, hK.comb_lo⟩, ⟨hK.ea8, by rw [me0]; exact hK.xs.2.1,
    by rw [me0]; exact hK.xs.2.2⟩, (kf 0x30 (by decide) (by decide) (by decide)).trans hP.w30,
    Prod.ext ((kf 0x28 (by decide) (by decide) (by decide)).trans hP.w28) r20,
    ⟨(kf 0xc8 (by decide) (by decide) (by decide)).trans (hP.vec.2.2.2.trans (by rw [h3])),
      by rw [m70]; decide, by rw [m148]; exact hP.pal, h3, fun j hj => ?_⟩, ⟨r22, r23, r24⟩, ?_, hK.transcript,
    hP.model.1, by rw [← h3]; exact hP.model.2⟩
  · rw [hK.ev0, hK.ev8, ← hK.vlen]; exact hlc.values
  · obtain ⟨c0, c8, c16, cl0, ca, ce⟩ := hP.ch j hj
    have e0 := eA (24 * j) (by omega)
    have a8 : P + BitVec.ofNat 64 (24 * j) + 8#64 = P + BitVec.ofNat 64 (24 * j + 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have a16 : P + BitVec.ofNat 64 (24 * j) + 16#64 = P + BitVec.ofNat 64 (24 * j + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [m148, a8, a16]
    have q8 : M8.getMem (P + BitVec.ofNat 64 (24 * j + 8)) = qs j := by
      rw [kh _ (by rw [eA _ (by omega)]; omega), c8]
    have hql := hex _ (List.mem_append_right _ (List.mem_cons_of_mem _ (hqm j hj)))
    obtain ⟨q1, q2, -⟩ := allocAt_block hA hql
    dsimp only at q1 q2
    rw [h64] at q2
    refine ⟨by rw [kh _ (by rw [eA _ (by omega)]; omega), c16], cl0, ?_, ?_⟩
    · rw [q8, kh _ (by omega), c0]
      exact .inr ⟨fun e he => hex e (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, he⟩))), h4, ca⟩
    · rw [q8]
      exact esAt_keep (M := M) (by omega) ce fun y h3 h4 => kh y (by omega)
  · have e6 : layerSpent Ly pt.length (3 + chs.length) = layerSpent Ly pt.length 6 := by rw [h3]
    have hh := hK.lk.heap
    rw [e6] at hh
    refine { hh with perm := hh.perm.trans (List.Perm.append_right _ (List.perm_iff_count.2 fun a => ?_)) }
    have ev : vBuf GenF.Layouts.Vec.byteSize P 4 = [⟨P.toNat, alignSize 96⟩] := by
      simp [vBuf, GenF.Layouts.Vec.byteSize]
    simp only [lOwn, chOwn, lcOwn, m148, m70, m40, me0, hcb, hK.ev0, hK.ev8, BitVec.toNat_ofNat, ev,
      List.count_append, List.count_cons, List.count_nil]
    omega

/-- Three stores into the heap keep the frame's words. -/
theorem hs3_fr {d : Nat} (hd : d < 0x5d0) {M : MachineState} {a1 a2 a3 v1 v2 v3 : Word}
    (h1 : a1.toNat < env.alloc.top) (h2 : a2.toNat < env.alloc.top) (h3 : a3.toNat < env.alloc.top) :
    (((M.setMem a1 v1).setMem a2 v2).setMem a3 v3).getMem (spOf R0 + BitVec.ofNat 64 d) =
      M.getMem (spOf R0 + BitVec.ofNat 64 d) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hst := env.stat_le_stack
  have e := V.frame_toNat (R0 := R0) hd
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; omega))]

end Vx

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in -- one executor run: a pull's `next_scalars` call, the push and its three exits
/-- **Labels 870 to 936, one pull**: from `ChL` with `j` children, `next_scalars`' next child pushed: to `ChL` with
`j + 1` (fewer than three), to `Chk` with three, or to `ErrL` at 2482 on its `Err`. -/
theorem c2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nN : Nat}
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hnN : 0x5d0 + nN ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {rk : Reg → Word} {vp : Word} {vc : Nat} {eqp xp P : Word}
    {qs : Nat → Word} {chs : List (List E)} {tj : Model.TState}
    (h : ChL env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl rk vp vc eqp xp P qs chs tj)
    (hk : ∀ live' regs' m' qs' ch t', ChL env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti c
      xs cl rk vp vc eqp xp P qs' (chs ++ [ch]) t' → Run p i Q ret top rest m0 1740 regs' m')
    (hkc : ∀ live' regs' m' ch t3, Chk env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti c xs
      cl ch t3 → Run p i Q ret top rest m0 1874 regs' m')
    (hx : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2482 bL wb w →
      Run p i Q ret top rest m0 4964 regs' m') :
    Run p i Q ret top rest m0 1740 regs m := by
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
  have hK1 := V.lyk_store (c := 0x1f8) P h.k (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    rfl rfl rfl
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hK1.lk.heap.budget
  have hperm := hK1.lk.heap.perm
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨r8, r11, r18, r20, r22, r23, r24⟩ := h.held
  have hta := h.k.lk.lc.ta
  have h96 : alignSize 96 = 96 := by decide
  have htop := top.isLt
  have hlen := h.len
  have hPb : (⟨P.toNat, alignSize 96⟩ : Hole) ∈ live :=
    hK1.hex _ (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨pb1, pb2, pb3⟩ := allocAt_block hA hPb
  dsimp only at pb1 pb2 pb3
  rw [h96] at pb2
  have eA : ∀ x, x ≤ 72 → (P + BitVec.ofNat 64 x).toNat = P.toNat + x := fun x hx => toNat_add_ofNat (by omega)
  have eA0 := eA (24 * chs.length) (by omega)
  have eAk : ∀ x, x ≤ 16 → (P + BitVec.ofNat 64 (24 * chs.length) + BitVec.ofNat 64 x).toNat =
      P.toNat + 24 * chs.length + x := fun x hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, eA _ (by omega)]; omega
  have eA8 := eAk 8 (by decide)
  have eA16 := eAk 16 (by decide)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x8 = BitVec.ofNat 64 chs.length ∧ regs .x11 = P ∧
      regs .x22 = -1#64 ∧ regs .x24 = BitVec.ofNat 64 (2 ^ layerStep Ly) :=
    ⟨h.hrk.1.symm.trans (h.k.lk.fr.sp.trans V.sp_eq), r8, r11, r22, r24⟩
  have e1f8 : top + 18446744073709550632#64 = spOf R0 + 0x1f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e160 : top + 18446744073709550480#64 = spOf R0 + 0x160#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c8 : top + 18446744073709551096#64 = spOf R0 + 0x3c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d0 : top + 18446744073709551104#64 = spOf R0 + 0x3d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e520 : top + 18446744073709551440#64 = spOf R0 + 0x520#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e528 : top + 18446744073709551448#64 = spOf R0 + 0x528#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e530 : top + 18446744073709551456#64 = spOf R0 + 0x530#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ec8 : top + 18446744073709550328#64 = spOf R0 + 0xc8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ea0 : top + 18446744073709550288#64 = spOf R0 + 0xa0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e20 : top + 18446744073709550160#64 = spOf R0 + 0x20#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e148 : top + 18446744073709550456#64 = spOf R0 + 0x148#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ee0 : top + 18446744073709550352#64 = spOf R0 + 0xe0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e38 : top + 18446744073709550184#64 = spOf R0 + 0x38#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e70 : top + 18446744073709550240#64 = spOf R0 + 0x70#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = PV at V
  rv_introT hR
  rv_symTH hp stop [1740, 1874, 4964, 1766, 1814, 5206] through [1744, 1780] with [hL, hnN] using [hNS tj bs live [] τ]
  all_goals subst hP
  all_goals simp only [e1f8, e160, e3c0, e3c8, e3d0, e520, e528, e530, ec8, ea0, e20, e148, ee0, e38, e70] at *
  all_goals try rw [hta]
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static hK1.lk.fr.frame
  · exact fun b hb => hl0 b (hpre.1 b hb)
  · exact hK1.transcript
  · exact hpre.2.1.2.1.of_sp_le (by rw [hx2, ← V.sp_eq]; omega)
  · rw [hK1.lk.fr.proof]; exact hpre.2.1.2.2.1.of_sp_le (by rw [hx2, ← V.sp_eq]; omega)
  · exact hpre.2.1.2.2.2
  · exact hpre.2.2.1.mono hl0
  · rw [hK1.lk.fr.proof]; exact hpre.2.2.2.1.mono hl0
  · exact .inr (.inl ⟨.inr (by rw [f3c0]; omega), .inr (by rw [f3c0]; omega)⟩)
  · have hr := hpre.2.1.2.1
    rw [hx2] at hr
    simp only [GenF.Layouts.ResultVecE.byteSize, GenF.Layouts.Transcript.byteSize, DstOk] at hr ⊢
    rw [f3c0]
    rcases hr with hr | hr | hr <;> omega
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
    obtain ⟨ts, hsc, hch⟩ := ch_sc h.model.2
    rcases hS with hr | hF
    · refine Vx.room_layer hτ ?_ hr
      have h5 := spent_le hLy.1 pt.length (3 + chs.length + 1)
      have e12 : chs.length = 1 ∨ chs.length = 2 := by have := h.len; omega
      have e5 : layerSpent Ly pt.length (3 + chs.length + 1) =
          layerSpent Ly pt.length (3 + chs.length) + collectP (2 ^ layerStep Ly) := by
        rcases e12 with e | e <;> simp [e, layerSpent, layerParts, Nat.add_assoc]
      omega
    · exact absurd hF (not_nextScalarsFail (children_ground0 _ _ (sc_ground0 hsc) hch))
  all_goals
    obtain ⟨g', lv', hA', hPR, hpost⟩ := hret1_16
    rw [hn2] at hPR hpost
    simp only [hta] at hpost hret1_14
    have hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64)))
        (m.setMem (spOf R0 + 0x1f8#64) P) m1 := by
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
    have kc : ∀ c, c < 0x5d0 → c + 8 ≤ 0x3c0 ∨ 0x3e8 ≤ c → c ≠ 0x1f8 →
        m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hc' h1 =>
      (V.sc_kc hf hc hc').trans (V.fw_ne (by decide) hc h1 P)
    have m1f8 : m1.getMem (spOf R0 + 504#64) = P :=
      (V.sc_kc hf (c := 0x1f8) (by decide) (by decide)).trans MachineState.getMem_setMem_eq
    have m1c8 : m1.getMem (spOf R0 + 200#64) = BitVec.ofNat 64 chs.length :=
      (kc 0xc8 (by decide) (by decide) (by decide)).trans h.vec.2.2.2
    have m520 : m1.getMem (spOf R0 + 1312#64) = 4#64 := (kc 0x520 (by decide) (by decide) (by decide)).trans h.vec.1
    have e24 := shl24 (x := BitVec.ofNat 64 chs.length) rfl (by have := h.len; omega)
    simp only [m1f8, m1c8, m520, e24] at *
    rcases hns : StateT.run (Model.TM.nextScalars (2 ^ layerStep Ly)) tj with _ | ⟨⟨ch, t'⟩⟩ <;>
      rw [hns] at hpost
  all_goals first
    | (obtain ⟨hlp, ⟨-, htag⟩, hword, -⟩ := hpost
       simp only [GenF.Layouts.ResultVecE.tagOffset, BitVec.add_zero] at htag
       replace htag : m1.getMem (spOf R0 + 0x3c0#64) = -1#64 := htag.trans (by decide)
       rw [show spOf R0 + 960#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0 = spOf R0 + 968#64 by
         rw [BitVec.add_assoc]; rfl] at hword)
    | (obtain ⟨bufs, hlp, hfr, hev, hcapw, htr, hpr⟩ := hpost
       simp only [GenF.Layouts.Vec.cap, BitVec.add_zero, cc4] at hcapw)
  -- reducible `assumption`: a failed default one unfolds the memory against every hypothesis
  all_goals try first
    | exact absurd (hword.symm.trans (show m1.getMem (spOf R0 + 0x3c8#64) = -1#64 by with_reducible assumption))
        (by decide)
    | exact absurd htag (show ¬m1.getMem (spOf R0 + 0x3c0#64) = -1#64 by with_reducible assumption)
    | exact absurd (hcapw.symm.trans (show m1.getMem (spOf R0 + 0x3c0#64) = -1#64 by with_reducible assumption))
        (by decide)
    | exact absurd (hcapw.symm.trans
        (show m1.getMem (spOf R0 + 0x3c0#64) = 18446744073709551614#64 by with_reducible assumption)) (by decide)
  -- 2482
  · refine hx lv' _ _ (V.errp_mk h hA hτg hτ hf hA' hPR hlp hword hns ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x11 ..) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)) ?_
    simp only [MachineState.code_setMem, hret1_17]; exact hcd
  -- 907: the `Vec` full
  · have := congrArg BitVec.toNat ‹BitVec.ofNat 64 chs.length = 4#64›
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
    omega
  -- the three stores
  · exact hw.heap (by rw [eA0]; omega) (by rw [eA0]; omega)
  · rw [eA0]; omega
  · exact WindowsH.noCodeAt_of_code hw (by simp only [MachineState.code_setMem, hret1_17])
      (hw.heap (by rw [eA0]; omega) (by rw [eA0]; omega)) (by decide)
  · exact hw.heap (by rw [eA8]; omega) (by rw [eA8]; omega)
  · rw [eA8]; omega
  · exact WindowsH.noCodeAt_of_code hw (by simp only [MachineState.code_setMem, hret1_17])
      (hw.heap (by rw [eA8]; omega) (by rw [eA8]; omega)) (by decide)
  · exact hw.heap (by rw [eA16]; omega) (by rw [eA16]; omega)
  · rw [eA16]; omega
  · exact WindowsH.noCodeAt_of_code hw (by simp only [MachineState.code_setMem, hret1_17])
      (hw.heap (by rw [eA16]; omega) (by rw [eA16]; omega)) (by decide)
  all_goals
    have kM4 : ∀ d, d < 0x5d0 → d + 8 ≤ 0x3c0 ∨ 0x3e8 ≤ d → d ≠ 0x1f8 →
        (((m1.setMem (P + BitVec.ofNat 64 (24 * chs.length)) (m1.getMem (spOf R0 + 0x3c0#64))).setMem
          (P + BitVec.ofNat 64 (24 * chs.length) + 8#64) (m1.getMem (spOf R0 + 0x3c8#64))).setMem
          (P + BitVec.ofNat 64 (24 * chs.length) + 16#64) (m1.getMem (spOf R0 + 0x3d0#64))).getMem
          (spOf R0 + BitVec.ofNat 64 d) = m.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd hd' h1 =>
      (V.hs3_fr hd (by rw [eA0]; omega) (by rw [eA8]; omega) (by rw [eA16]; omega)).trans (kc d hd hd' h1)
  -- 870: the next pull
  · have hP := V.push_mk h hA hτg hτ hf hA' hPR hlp hev hcapw htr hpr hns
    have hl1 : chs.length = 1 := by
      rcases (by omega : chs.length = 1 ∨ chs.length = 2) with e | e
      · exact e
      · exact absurd (by rw [e]; rfl) ‹¬BitVec.ofNat 64 chs.length + 1#64 = 3#64›
    refine hk lv' _ _ _ ch t' ⟨hP.k, ⟨(h.hrk.1.trans hR_1).trans (Tactic.rf_get_x2 ..).symm,
      h.hrk.2.1.trans (Tactic.rf_get_x21 ..).symm, h.hrk.2.2.1.trans (Tactic.rf_get_x25 ..).symm,
      h.hrk.2.2.2.1.trans (Tactic.rf_get_x26 ..).symm, h.hrk.2.2.2.2.trans (Tactic.rf_get_x27 ..).symm⟩,
      hP.w38, hP.w40, hP.we0, hP.w28, hP.w20, hP.w30, hP.vec, hP.pal, ⟨by simp, by simp [hl1]⟩, hP.ch,
      ⟨(Tactic.rf_get_x8 ..).trans (by simp [hl1]), Tactic.rf_get_x11 ..,
        (Tactic.rf_get_x18 ..).trans (by rw [r18, List.length_append, List.length_singleton, hl1]; decide),
        (Tactic.rf_get_x20 ..).trans ((kM4 0x20 (by decide) (by decide) (by decide)).trans h.w20),
        Tactic.rf_get_x22 .., (Tactic.rf_get_x23 ..).trans ((kM4 0xa0 (by decide) (by decide) (by decide)).trans
          h.k.comb_lo), Tactic.rf_get_x24 ..⟩, hP.model⟩ ?_
    simp only [MachineState.code_setMem, hret1_17]; exact hcd
  -- 937: three children
  · have hP := V.push_mk h hA hτg hτ hf hA' hPR hlp hev hcapw htr hpr hns
    have hl2 : chs.length = 2 := by
      rcases (by omega : chs.length = 1 ∨ chs.length = 2) with e | e
      · exact absurd ‹BitVec.ofNat 64 chs.length + 1#64 = 3#64› (by rw [e]; decide)
      · exact e
    rw [kM4 0x528 (by decide) (by decide) (by decide), kM4 0x520 (by decide) (by decide) (by decide), h.vec.1,
      h.vec.2.1]
    refine hkc lv' _ _ (chs ++ [ch]) t' (V.chk_mk hP (by simp [hl2]) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      ((Tactic.rf_get_x19 ..).trans ((kM4 0x38 (by decide) (by decide) (by decide)).trans h.w38))
      ((Tactic.rf_get_x20 ..).trans ((kM4 0x20 (by decide) (by decide) (by decide)).trans h.w20))
      ((Tactic.rf_get_x21 ..).trans h.hrk.2.1.symm) ((Tactic.rf_get_x22 ..).trans (by rw [hl2]; rfl))
      ((Tactic.rf_get_x23 ..).trans ((kM4 0xa0 (by decide) (by decide) (by decide)).trans h.k.comb_lo))
      ((Tactic.rf_get_x24 ..).trans (by decide)) ((Tactic.rf_get_x25 ..).trans h.hrk.2.2.1.symm)
      ((Tactic.rf_get_x26 ..).trans h.hrk.2.2.2.1.symm) ((Tactic.rf_get_x27 ..).trans h.hrk.2.2.2.2.symm)) ?_
    simp only [MachineState.code_setMem, hret1_17]; exact hcd
  -- 936: a capacity of `2^64 - 1`
  · rw [kM4 0x520 (by decide) (by decide) (by decide), h.vec.1] at hc
    exact absurd hc (by decide)

/-- **Part B12** (labels 851 to 936): from `Ch1`, the children's `Vec` allocated and the other two children pulled:
to `Chk` at 937, or to `ErrL` at 2482 on a pull's `Err`. -/
theorem b12 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nA nN : Nat}
    (hRA : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hnN : 0x5d0 + nN ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch0 : List E} {t1 : Model.TState}
    (h : Ch1 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch0 t1)
    (hk : ∀ live' regs' m' ch t3, Chk env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl
      ch t3 → Run p i Q ret top rest m0 1874 regs' m')
    (hx : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2482 bL wb w →
      Run p i Q ret top rest m0 4964 regs' m') :
    Run p i Q ret top rest m0 1702 regs m :=
  c1 V hRA hnA h fun _ _ _ _ _ h1 => c2 V hNS hnN h1 (fun _ _ _ _ _ _ h2 => c2 V hNS hnN h2
    (fun _ _ _ _ _ _ h3 => absurd h3.len.2 (by simp)) hk hx) hk hx

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b12
