/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ProdKeep

  **What the products' loop keeps** (wave B2, parts B14 to B19): `Prod`'s fields but the running product, the cursor,
  the products written so far and the masks' registers (`PCore`), kept across the loop's writes (`PW`: the product's
  spills, the cursor's three words, the products' buffer), and `Prod` rebuilt from `PCore`.

  ## Main definitions

  * `PW`, `PCore`

  ## Main results

  * `Vx.pw_lwr`, `Vx.pw_frame`: the loop's writes are a layer's and miss the frame's other words
  * `Vx.pcore_keep`: `PCore` across the loop's writes
  * `prod_core`, `pcore_prod`: `Prod` to `PCore` and back
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Products

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **The products' loop's writes**: the product's spills (`sp + 0x188` to `sp + 0x1c8`), the cursor's words
`sp + 0x140`, `sp + 0x138`, `sp + 0x180`, and the products' buffer at `P`. -/
def PW (R0 : Reg → Word) (P x : Word) : Prop :=
  ((spOf R0).toNat + 0x188 ≤ x.toNat ∧ x.toNat ≤ (spOf R0).toNat + 0x1c8) ∨ x = spOf R0 + 0x140#64 ∨
    x = spOf R0 + 0x138#64 ∨ x = spOf R0 + 0x180#64 ∨ InB (eBuf P 3) x

/-- **What the products' loop keeps**: `Prod`'s fields but the running product, the cursor, the products so far and
the masks' registers; the products' buffer's header and the masks' frame words. -/
structure PCore (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (c : E)
    (xs : List E) (cl : E) (ch : List (List E)) (t3 : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  slots : memSlots env l R0 m0 live m bL wb w b ct L vs pt c
  x : XAt R0 live m pt xs
  comb_hi : m.getMem (spOf R0 + 0x30#64) = (Model.limbs c).2
  claim : (m.getMem (spOf R0 + 0x28#64), m.getMem (spOf R0 + 0x20#64)) = Model.limbs cl
  children : ChildrenAt R0 live m (2 ^ layerStep L) ch
  phdr : m.getMem (spOf R0 + 0x118#64) = 3#64 ∧ (m.getMem (spOf R0 + 0x110#64)).toNat % 8 = 0
  masks : m.getMem (spOf R0 + 0x1e0#64) = 0x1111111111111111#64 ∧
    m.getMem (spOf R0 + 0x1e8#64) = 0x2222222222222222#64 ∧ m.getMem (spOf R0 + 0x1f8#64) = 0x4444444444444444#64 ∧
    m.getMem (spOf R0 + 0x1f0#64) = 0x8888888888888888#64
  heap : LHeap env l live0 τ0 live m (lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
    eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0) ++ eBuf (m.getMem (spOf R0 + 0x110#64)) 3) L
    pt.length (layerSpent L pt.length 7)
  transcript : TranscriptAtH env m (R0 .x12) t3 bs
  model : Head l t w b sh ct tc L vs pt ti ∧ (chRun L vs pt 3).run ti = some ((c, xs, cl, ch), t3) ∧
    t3.checked = true

section

variable {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
  {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}

/-- **`PCore` from `Prod`.** -/
theorem prod_core {j k : Nat}
    (h : Prod env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 j k) :
    PCore env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 :=
  ⟨h.fr, h.slots, h.x, h.comb_hi, h.claim, h.children, ⟨h.products.1, h.products.2.1⟩,
    ⟨h.masks.2.1, h.masks.2.2.2.1, h.masks.2.2.2.2.2.1, h.masks.2.2.2.2.2.2.2.1⟩, h.heap, h.transcript,
    h.model.1, h.model.2.1, h.model.2.2.1⟩

/-- **`Prod j k` from `PCore`**, the running product, the cursor, the products so far and the masks' registers. -/
theorem pcore_prod {j k : Nat}
    (h : PCore env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3)
    (hP : EsAt m (m.getMem (spOf R0 + 0x110#64)) (prods (ch.take j)))
    (hacc : (regs .x5, regs .x28) = Model.limbs (((ch.getD j []).take k).foldl (· * ·) 1))
    (hcur : let a := m.getMem (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + 8#64)
      regs .x12 = a + BitVec.ofNat 64 (16 * k + 8) ∧
        m.getMem (spOf R0 + 0x180#64) = a + BitVec.ofNat 64 (16 * 2 ^ layerStep Ly + 8) ∧
        m.getMem (spOf R0 + 0x140#64) = BitVec.ofNat 64 j ∧ m.getMem (spOf R0 + 0x138#64) = BitVec.ofNat 64 (16 * j))
    (hm : regs .x23 = 0x1111111111111111#64 ∧ regs .x22 = 0x2222222222222222#64 ∧
      regs .x19 = 0x4444444444444444#64 ∧ regs .x8 = 0x8888888888888888#64 ∧
      regs .x20 = m.getMem (spOf R0 + 0x1d0#64) ∧ regs .x25 = m.getMem (spOf R0 + 0x1d8#64) ∧
      regs .x21 = 0xff0000#64)
    (hj : j < 3) (hk : k < 2 ^ layerStep Ly) :
    Prod env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 j k :=
  ⟨h.fr, h.slots, h.x, h.comb_hi, h.claim, h.children, ⟨h.phdr.1, h.phdr.2, hP⟩, hacc, hcur,
    ⟨hm.1, h.masks.1, hm.2.1, h.masks.2.1, hm.2.2.1, h.masks.2.2.1, hm.2.2.2.1, h.masks.2.2.2, hm.2.2.2.2⟩,
    h.heap, h.transcript, h.model.1, h.model.2.1, h.model.2.2, hj, hk⟩

end

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The loop's writes are a layer's** (`LWr`), the products' buffer's blocks among `ex`. -/
theorem pw_lwr {P x : Word} {ex : List Hole} (hx : PW R0 P x) (hex : ∀ e ∈ eBuf P 3, e ∈ ex) :
    (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨ FWL R0 x ∨ InB ex x := by
  have hs := V.sp_toNat
  have fw : ∀ c, c ∈ [0x140, 0x138, 0x180] → FWL R0 (spOf R0 + BitVec.ofNat 64 c) := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact V.fwl_c (by decide) (by decide) (by decide) (by decide)
  rcases hx with ⟨h1, h2⟩ | rfl | rfl | rfl | ⟨e, he, h1, h2⟩
  · refine .inr (.inl ⟨by omega, by omega, ?_⟩)
    rintro (⟨c, hc, h3, h4⟩ | ⟨h3, h4⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h <;> subst h <;> omega
    · omega
  · exact .inr (.inl (fw 0x140 (by simp)))
  · exact .inr (.inl (fw 0x138 (by simp)))
  · exact .inr (.inl (fw 0x180 (by simp)))
  · exact .inr (.inr ⟨e, hex e he, h1, h2⟩)

/-- **The loop's writes as `LWr`.** -/
theorem pw_lwr' {P x : Word} {ex : List Hole} (hx : PW R0 P x) (hex : ∀ e ∈ eBuf P 3, e ∈ ex) :
    LWr env R0 ex x := by
  rcases V.pw_lwr hx hex with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr h))

/-- **A frame word off the loop's writes**: below the saves, not a spill nor a cursor word. -/
theorem pw_frame {P : Word} {d : Nat} (hd : d < 0x5d0) (hn : d ≠ 0x140 ∧ d ≠ 0x138 ∧ d ≠ 0x180)
    (hr : d < 0x188 ∨ 0x1c8 < d) (hP : ∀ e ∈ eBuf P 3, e.addr + e.size ≤ env.alloc.top) :
    ¬ PW R0 P (spOf R0 + BitVec.ofNat 64 d) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have e := V.frame_toNat (R0 := R0) hd
  have ne : ∀ c, c < 0x5d0 → c ≠ d → spOf R0 + BitVec.ofNat 64 d ≠ spOf R0 + BitVec.ofNat 64 c := fun c hc hcd h =>
    hcd (by have := congrArg BitVec.toNat h; rw [e, V.frame_toNat hc] at this; omega)
  rintro (⟨h1, h2⟩ | h | h | h | ⟨b, hb, h1, h2⟩)
  · omega
  · exact ne 0x140 (by decide) (Ne.symm hn.1) h
  · exact ne 0x138 (by decide) (Ne.symm hn.2.1) h
  · exact ne 0x180 (by decide) (Ne.symm hn.2.2) h
  · have := hP b hb; omega

/-- **`PCore` across the loop's writes** (`PW`, at the products' buffer `sp + 0x110`), `sp` kept. -/
theorem pcore_keep {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    {regs' : Reg → Word} {M' : MachineState}
    (h : PCore env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3) {W : Word → Prop}
    (hf : FrameW W m M') (hW : ∀ x, W x → PW R0 (m.getMem (spOf R0 + 0x110#64)) x) (r2 : regs' .x2 = spOf R0) :
    PCore env l t bs live0 R0 m0 τ0 live regs' M' bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h.heap.budget
  have hp := h.heap.perm
  have hv := head_vlen h.model.1
  set P := m.getMem (spOf R0 + 0x110#64) with hPdef
  have hPl : ∀ e ∈ eBuf P 3, e ∈ live := fun e he => hp.symm.subset (List.mem_append_left _
    (List.mem_append_right _ he))
  have hW' : ∀ x, W x → LWr env R0 (eBuf P 3) x := fun x hx => V.pw_lwr' (hW x hx) fun e he => he
  have kf : ∀ d, d < 0x5d0 → d ≠ 0x140 ∧ d ≠ 0x138 ∧ d ≠ 0x180 → d < 0x188 ∨ 0x1c8 < d →
      M'.getMem (spOf R0 + BitVec.ofNat 64 d) = m.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd hn hr =>
    hf _ fun hw => V.pw_frame hd hn hr (fun e he => (allocAt_block hA (hPl e he)).2.1) (hW _ hw)
  have kh : ∀ e ∈ lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
      eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0), ∀ y : Word, e.addr ≤ y.toNat →
      y.toNat < e.addr + e.size → M'.getMem y = m.getMem y := fun e he y h1 h2 =>
    hf y fun hw => V.nw_own hA hp he h1 h2 (hW' y hw)
  have nw : ∀ e ∈ lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
      eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0), ∀ y : Word, e.addr ≤ y.toNat →
      y.toNat < e.addr + e.size → ¬ W y := fun e he y h1 h2 hw => V.nw_own hA hp he h1 h2 (hW' y hw)
  have s := h.slots
  have hlc : LC env l R0 m0 live m bL wb w b ct (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat
      vs pt :=
    ⟨s.ta, s.lm, s.lb, s.beta, s.weights, s.layouts, s.alloc.2, s.lens, s.consts, s.ptrs, s.count,
      ⟨by rw [hv]; exact s.values.1, s.values.2⟩, s.point⟩
  have hpl : live.Perm (lcOwn R0 m bL wb (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat ++
      (vBuf GenF.Layouts.OptionE.byteSize (m.getMem (spOf R0 + 0x40#64)) pt.length ++
        eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0) ++ eBuf P 3) ++ live0) := by
    simpa only [lcOwn, lOwn, List.append_assoc] using hp
  have hlc' := V.lc_keep hlc hA hpl hf fun x hx => .inl (V.pw_lwr' (hW x hx) fun e he =>
    List.mem_append_right _ he)
  have k40 := kf 0x40 (by decide) (by decide) (by decide)
  have ke0 := kf 0xe0 (by decide) (by decide) (by decide)
  have kb0 := kf 0xb0 (by decide) (by decide) (by decide)
  have kb8 := kf 0xb8 (by decide) (by decide) (by decide)
  have k110 := kf 0x110 (by decide) (by decide) (by decide)
  have hown : ∀ e ∈ chOwn m (spOf R0), e ∈ live := fun e he => hp.symm.subset (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ he)))
  obtain ⟨hch, hco⟩ := childrenAt_keep hA h.children hown (fun b hb => hb)
    (kf 0x148 (by decide) (by decide) (by decide)) (kf 0x70 (by decide) (by decide) (by decide))
    (kf 0xc8 (by decide) (by decide) (by decide)) fun e he => kh e (List.mem_append_right _ he)
  have hents : ∀ k (hk : k < pt.length), OptEAtH M' (m.getMem (spOf R0 + 0x40#64) + BitVec.ofNat 64 (24 * k))
      (some (Model.limbs pt[k])) := by
    intro k hkl
    have hn : pt.length ≠ 0 := by omega
    have hm : (⟨(m.getMem (spOf R0 + 0x40#64)).toNat, alignSize (GenF.Layouts.OptionE.byteSize * pt.length)⟩ :
        Hole) ∈ lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
          eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0) := by
      simp [lOwn, vBuf, hn]
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hp.symm.subset (List.mem_append_left _ (List.mem_append_left _ hm)))
    have hle := le_alignSize (GenF.Layouts.OptionE.byteSize * pt.length)
    simp only [GenF.Layouts.OptionE.byteSize] at c1 c2 hle hm
    have e : (m.getMem (spOf R0 + 0x40#64) + BitVec.ofNat 64 (24 * k)).toNat =
        (m.getMem (spOf R0 + 0x40#64)).toNat + 24 * k := toNat_add_ofNat (by omega)
    exact optE_keep (by omega) (s.eqs.2.2.2.2 k hkl) fun y h3 h4 => kh _ hm y (by dsimp only; omega)
      (by dsimp only; omega)
  have hA' := V.alloc_lwr hA (fun b hb => hp.symm.subset (List.mem_append_right _ hb)) hPl hf hW'
  have eo : lOwn bL wb M' (spOf R0) (M'.getMem (spOf R0 + 0x40#64)) pt.length ++
      eBuf (M'.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn M' (spOf R0) ++
        eBuf (M'.getMem (spOf R0 + 0x110#64)) 3 = lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
      eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0) ++ eBuf P 3 := by
    simp only [lOwn, hco, k40, ke0, kb0, kb8, k110, kf 0x120 (by decide) (by decide) (by decide),
      kf 0xc0 (by decide) (by decide) (by decide)]
    rfl
  obtain ⟨ts, hsc, -⟩ := ch_sc h.model.2.1
  have hxl := sc_len hsc
  refine ⟨V.fr_lwr h.fr hA hp (fun e he => List.mem_append_right _ he) hf hW' r2,
    ⟨hlc'.ta, (kf 0x10 (by decide) (by decide) (by decide)).trans s.res,
      (kf 0x8 (by decide) (by decide) (by decide)).trans s.la, hlc'.lm, hlc'.lb, hlc'.beta, hlc'.weights,
      hlc'.layouts, ⟨(kf 0x68 (by decide) (by decide) (by decide)).trans s.alloc.1, hlc'.alloc8⟩,
      ⟨(kf 0x18 (by decide) (by decide) (by decide)).trans s.push.1,
        (kf 0x38 (by decide) (by decide) (by decide)).trans s.push.2⟩, hlc'.lens, hlc'.consts, hlc'.ptrs,
      hlc'.count, ⟨(kf 0x158 (by decide) (by decide) (by decide)).trans s.layer.1,
        (kf 0x78 (by decide) (by decide) (by decide)).trans s.layer.2⟩,
      by rw [kb0, kb8]; exact ⟨s.values.1, hlc'.values.2⟩, hlc'.point,
      ⟨(kf 0x80 (by decide) (by decide) (by decide)).trans s.eqs.1,
        (kf 0x88 (by decide) (by decide) (by decide)).trans s.eqs.2.1, by rw [k40]; exact s.eqs.2.2.1,
        by rw [k40]; exact s.eqs.2.2.2.1, by rw [k40]; exact hents⟩,
      (kf 0xa0 (by decide) (by decide) (by decide)).trans s.comb_lo⟩,
    ⟨(kf 0xa8 (by decide) (by decide) (by decide)).trans h.x.1, by rw [ke0]; exact h.x.2.1,
      by rw [ke0]; exact buf_keep hA hf (by rw [hxl]; exact h.x.2.1) h.x.2.2 fun e he => nw e (List.mem_append_left _
        (List.mem_append_right _ he))⟩,
    (kf 0x30 (by decide) (by decide) (by decide)).trans h.comb_hi,
    by rw [kf 0x28 (by decide) (by decide) (by decide), kf 0x20 (by decide) (by decide) (by decide)]; exact h.claim,
    hch, ⟨(kf 0x118 (by decide) (by decide) (by decide)).trans h.phdr.1, by rw [k110]; exact h.phdr.2⟩,
    ⟨(kf 0x1e0 (by decide) (by decide) (by decide)).trans h.masks.1,
      (kf 0x1e8 (by decide) (by decide) (by decide)).trans h.masks.2.1,
      (kf 0x1f8 (by decide) (by decide) (by decide)).trans h.masks.2.2.1,
      (kf 0x1f0 (by decide) (by decide) (by decide)).trans h.masks.2.2.2⟩, ?_,
    V.tr_lk hA hp (fun e he => List.mem_append_right _ he) h.transcript h.fr.proof hf
      (fun x hx => V.pw_lwr (hW x hx) fun e he => he), h.model⟩
  rw [eo]
  exact ⟨hp, ⟨τ, g, hA', ho, hhi⟩, ⟨τ, ⟨g, hA', ho, hhi⟩, hτ⟩⟩

end Vx

end Rv64mc.ProofF.Bus.VerifyBusBalance
