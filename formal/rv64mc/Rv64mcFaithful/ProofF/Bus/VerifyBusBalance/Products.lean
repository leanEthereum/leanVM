/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Products

  **Part B13 of `verify_bus_balance`, the products' setup** (wave B2), labels 937 to 1012: the transcript's
  `checked` byte tested (unchecked to the replay at 1809), the products' buffer allocated (three, `__rust_alloc`'s
  stop without room), the carry-less product's masks built, to `Prod 0 0` (label 1013). The exits at 2095 (a byte
  length past `isize::MAX`), 1788 (no children) and 986 (an empty child) are dead.

  ## Main results

  * `spillMem`, `prodMem`: the memory after the spills (948 to 954) and after the products' stores (979 to 1000)
  * `Vx.childrenAt_keep`: `ChildrenAt` and `chOwn` across writes off the children's blocks
  * `Vx.lyk_chk`, `Vx.chk_regs`: `LyK` from `Chk`; `Chk` at another register file
  * `Vx.prod_mk`, `Vx.prod_at`: `Prod 0 0` at the part's final memory
  * `b13`: part B13, from `Chk` to `Prod 0 0` or the replay at 1809
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Pulls

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- The memory after the spills of labels 948 to 954. -/
abbrev spillMem (M : MachineState) (sp : Word) (r : Reg → Word) : MachineState :=
  ((((((M.setMem (sp + 0x20#64) (r .x20)).setMem (sp + 0xc8#64) 3#64).setMem (sp + 0x38#64) (r .x19)).setMem
    (sp + 0x18#64) (r .x21)).setMem (sp + 0x8#64) (r .x27)).setMem (sp + 0x10#64) (r .x25)).setMem (sp + 0x68#64)
    (r .x26)

/-- The memory after the products' buffer, the masks and the cursor's `j` are stored (labels 979 to 1000). -/
abbrev prodMem (M : MachineState) (sp P : Word) : MachineState :=
  (((((((M.setMem (sp + 0x118#64) 3#64).setMem (sp + 0x110#64) P).setMem (sp + 0x1f0#64)
    0x8888888888888888#64).setMem (sp + 0x1f8#64) 0x4444444444444444#64).setMem (sp + 0x1e8#64)
    0x2222222222222222#64).setMem (sp + 0x1e0#64) 0x1111111111111111#64).setMem (sp + 0x140#64) 0#64).setMem
    (sp + 0x138#64) 0#64

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

omit V in
set_option maxHeartbeats 1000000 in
/-- **`ChildrenAt` and `chOwn` kept** across writes off the children's blocks and their three frame words. -/
theorem childrenAt_keep {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {n : Nat} {ch : List (List E)}
    {live' : List Hole} (hA : AllocAt env.alloc M g live) (h : ChildrenAt R0 live M n ch)
    (hown : ∀ e ∈ chOwn M (spOf R0), e ∈ live) (hl : ∀ b ∈ live, b ∈ live')
    (k148 : M'.getMem (spOf R0 + 0x148#64) = M.getMem (spOf R0 + 0x148#64))
    (k70 : M'.getMem (spOf R0 + 0x70#64) = M.getMem (spOf R0 + 0x70#64))
    (kc8 : M'.getMem (spOf R0 + 0xc8#64) = M.getMem (spOf R0 + 0xc8#64))
    (kh : ∀ e ∈ chOwn M (spOf R0), ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
      M'.getMem y = M.getMem y) :
    ChildrenAt R0 live' M' n ch ∧ chOwn M' (spOf R0) = chOwn M (spOf R0) := by
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨hc8, h70, hpa, hlen, hj⟩ := h
  have hob : (⟨(M.getMem (spOf R0 + 0x148#64)).toNat, alignSize (24 * (M.getMem (spOf R0 + 0x70#64)).toNat)⟩ :
      Hole) ∈ chOwn M (spOf R0) :=
    List.mem_append_right _ (by simp [vBuf, show (M.getMem (spOf R0 + 0x70#64)).toNat ≠ 0 by omega])
  obtain ⟨o1, o2, -⟩ := allocAt_block hA (hown _ hob)
  dsimp only at o1 o2
  have hle := le_alignSize (24 * (M.getMem (spOf R0 + 0x70#64)).toNat)
  have eA : ∀ j x, j < 3 → x ≤ 16 → (M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j + x)).toNat =
      (M.getMem (spOf R0 + 0x148#64)).toNat + (24 * j + x) := fun j x hj hx => toNat_add_ofNat (by omega)
  have kw : ∀ j x, j < 3 → x ≤ 16 → M'.getMem (M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j + x)) =
      M.getMem (M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j + x)) := fun j x hj hx =>
    kh _ hob _ (by dsimp only; rw [eA j x hj hx]; omega) (by dsimp only; rw [eA j x hj hx]; omega)
  have a8 : ∀ j x, M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 x =
      M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j + x) := fun j x => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcb : ∀ j, j < 3 → eBuf (M.getMem (M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j + 8)))
      (M.getMem (M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j))).toNat ⊆ chOwn M (spOf R0) :=
    fun j hj e he => List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, he⟩)
  refine ⟨⟨kc8.trans hc8, by rw [k70]; exact h70, by rw [k148]; exact hpa, hlen, fun j hjl => ?_⟩, ?_⟩
  · obtain ⟨c16, cl, cb, ce⟩ := hj j hjl
    have hj3 : j < 3 := hlen ▸ hjl
    have e0 := kw j 0 hj3 (by decide)
    have e8 := kw j 8 hj3 (by decide)
    have e16 := kw j 16 hj3 (by decide)
    simp only [Nat.add_zero] at e0
    have a16 := a8 j 16
    have a8' := a8 j 8
    dsimp only at c16 cb ce ⊢
    rw [k148, a16, e16, ← a16, a8', e8, e0]
    rw [a8'] at cb ce
    refine ⟨c16, cl, bufLive_mono cb hl, ?_⟩
    rcases cb with ⟨-, h0⟩ | ⟨hin, hnc, -⟩
    · exact fun k hk => absurd hk (by rw [cl, h0]; exact Nat.not_lt_zero _)
    · by_cases hcz : (M.getMem (M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j))).toNat = 0
      · exact fun k hk => absurd hk (by rw [cl]; omega)
      · have hq : (⟨(M.getMem (M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j + 8))).toNat,
            alignSize (16 * (M.getMem (M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j))).toNat)⟩ : Hole) ∈
            eBuf (M.getMem (M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j + 8)))
              (M.getMem (M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j))).toNat := by
          simp [vBuf, hcz]
        obtain ⟨q1, q2, -⟩ := allocAt_block hA (hown _ (hcb j hj3 hq))
        dsimp only at q1 q2
        have hle' := le_alignSize (16 * (M.getMem (M.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j))).toNat)
        exact esAt_keep (by omega) ce fun y y1 y2 => kh _ (hcb j hj3 hq) y y1 (by dsimp only; omega)
  · simp only [chOwn, childBufs, k148, k70]
    congr 1
    refine List.flatMap_congr fun j hj => ?_
    rw [List.mem_range] at hj
    have e0 := kw j 0 hj (by decide)
    simp only [Nat.add_zero] at e0
    rw [kw j 8 hj (by decide), e0]

omit V in
/-- **`LyK` from `Chk`.** -/
theorem lyk_chk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : Chk env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3) :
    LyK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt (m.getMem (spOf R0 + 0xb0#64))
      (m.getMem (spOf R0 + 0xb8#64)).toNat (m.getMem (spOf R0 + 0x40#64)) (m.getMem (spOf R0 + 0xe0#64)) c xs
      (chOwn m (spOf R0)) (layerSpent Ly pt.length 6) t3 := by
  have hv := head_vlen h.model.1
  obtain ⟨ts, hsc, -⟩ := ch_sc h.model.2
  have e : lcOwn R0 m bL wb (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat ++
      (vBuf GenF.Layouts.OptionE.byteSize (m.getMem (spOf R0 + 0x40#64)) pt.length ++
        eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0)) =
      lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
        eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0) := by
    simp only [lcOwn, lOwn, List.append_assoc]
  exact ⟨⟨h.fr, h.slots.res, h.slots.la, h.slots.alloc.1, h.slots.push,
    ⟨h.slots.ta, h.slots.lm, h.slots.lb, h.slots.beta, h.slots.weights, h.slots.layouts, h.slots.alloc.2,
      h.slots.lens, h.slots.consts, h.slots.ptrs, h.slots.count, ⟨by rw [hv]; exact h.slots.values.1,
      h.slots.values.2⟩, h.slots.point⟩, h.slots.layer.1, e ▸ h.heap⟩, rfl, rfl, hv, h.slots.layer.2,
    h.slots.eqs.1, h.slots.eqs.2.1, h.x.1, h.slots.comb_lo, h.slots.eqs.2.2.1, h.slots.eqs.2.2.2.2,
    ⟨sc_len hsc, h.x.2.1, h.x.2.2⟩, h.transcript⟩

omit V in
/-- **`Chk` at another register file** agreeing on `sp` and the registers it names. -/
theorem chk_regs {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : Chk env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r19 : regs' .x19 = regs .x19) (r20 : regs' .x20 = regs .x20)
    (r21 : regs' .x21 = regs .x21) (r22 : regs' .x22 = regs .x22) (r23 : regs' .x23 = regs .x23)
    (r24 : regs' .x24 = regs .x24) (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) :
    Chk env l t bs live0 R0 m0 τ0 live regs' m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 := by
  obtain ⟨fr, slots, x, comb_hi, claim, children, held, heap, transcript, model⟩ := h
  rw [← r19, ← r21, ← r25, ← r26, ← r27] at slots
  rw [← r20] at claim
  rw [← r22, ← r23, ← r24] at held
  exact ⟨⟨r2, fr.frame, fr.saved, fr.proof⟩, slots, x, comb_hi, claim, children, held, heap, transcript, model⟩

omit V in
set_option maxHeartbeats 1000000 in
/-- **`Prod 0 0` from `Chk`** after the products' buffer is allocated at `P` (labels 975 to 1012): `LyK` at the
final memory `Mf`, whose frame words and children's blocks are `m`'s but for the part's stores. -/
theorem prod_mk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : Chk env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3)
    {live' : List Hole} {Mf : MachineState} {P : Word}
    (hK : LyK env l bs live0 R0 m0 τ0 live' regs Mf bL wb w b ct Ly vs pt (m.getMem (spOf R0 + 0xb0#64))
      (m.getMem (spOf R0 + 0xb8#64)).toNat (m.getMem (spOf R0 + 0x40#64)) (m.getMem (spOf R0 + 0xe0#64)) c xs
      (chOwn m (spOf R0) ++ [⟨P.toNat, alignSize 48⟩]) (layerSpent Ly pt.length 6 + alignSize 48) t3)
    (hl : ∀ b ∈ live, b ∈ live')
    (kf : ∀ d, d < 0x5d0 → d ∉ [0x20, 0xc8, 0x38, 0x18, 0x8, 0x10, 0x68, 0x118, 0x110, 0x1f0, 0x1f8, 0x1e8, 0x1e0,
      0x140, 0x138, 0x180] → Mf.getMem (spOf R0 + BitVec.ofNat 64 d) = m.getMem (spOf R0 + BitVec.ofNat 64 d))
    (kh : ∀ e ∈ chOwn m (spOf R0), ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
      Mf.getMem y = m.getMem y)
    (w20 : Mf.getMem (spOf R0 + 0x20#64) = regs .x20) (wc8 : Mf.getMem (spOf R0 + 0xc8#64) = 3#64)
    (w38 : Mf.getMem (spOf R0 + 0x38#64) = regs .x19) (w18 : Mf.getMem (spOf R0 + 0x18#64) = regs .x21)
    (w8 : Mf.getMem (spOf R0 + 0x8#64) = regs .x27) (w10 : Mf.getMem (spOf R0 + 0x10#64) = regs .x25)
    (w68 : Mf.getMem (spOf R0 + 0x68#64) = regs .x26) (w118 : Mf.getMem (spOf R0 + 0x118#64) = 3#64)
    (w110 : Mf.getMem (spOf R0 + 0x110#64) = P) (w140 : Mf.getMem (spOf R0 + 0x140#64) = 0#64)
    (w138 : Mf.getMem (spOf R0 + 0x138#64) = 0#64)
    (w180 : Mf.getMem (spOf R0 + 0x180#64) = Mf.getMem (Mf.getMem (spOf R0 + 0x148#64) + 8#64) + 8#64 +
      Mf.getMem (Mf.getMem (spOf R0 + 0x148#64) + 16#64) <<< 4)
    (wm : Mf.getMem (spOf R0 + 0x1f0#64) = 0x8888888888888888#64 ∧
      Mf.getMem (spOf R0 + 0x1f8#64) = 0x4444444444444444#64 ∧
      Mf.getMem (spOf R0 + 0x1e8#64) = 0x2222222222222222#64 ∧ Mf.getMem (spOf R0 + 0x1e0#64) = 0x1111111111111111#64)
    (hP8 : P.toNat % 8 = 0) (hck : t3.checked = true) {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0)
    (r5 : regs' .x5 = 1#64) (r28 : regs' .x28 = 0#64)
    (r12 : regs' .x12 = Mf.getMem (Mf.getMem (spOf R0 + 0x148#64) + 8#64) + 8#64)
    (rm : regs' .x23 = 0x1111111111111111#64 ∧ regs' .x22 = 0x2222222222222222#64 ∧
      regs' .x19 = 0x4444444444444444#64 ∧ regs' .x8 = 0x8888888888888888#64)
    (r20 : regs' .x20 = Mf.getMem (spOf R0 + 0x1d0#64)) (r25 : regs' .x25 = Mf.getMem (spOf R0 + 0x1d8#64))
    (r21 : regs' .x21 = 0xff0000#64) :
    Prod env l t bs live0 R0 m0 τ0 live' regs' Mf bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 0 0 := by
  have hK0 := lyk_chk h
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hK0.lk.heap.budget
  have hown : ∀ e ∈ chOwn m (spOf R0), e ∈ live := fun e he => hK0.hex e (List.mem_append_right _ he)
  have k148 := kf 0x148 (by decide) (by decide)
  obtain ⟨hch, hco⟩ := childrenAt_keep hA h.children hown hl k148
    (kf 0x70 (by decide) (by decide))
    (wc8.trans h.children.1.symm) kh
  have m40 := kf 0x40 (by decide) (by decide)
  have me0 := kf 0xe0 (by decide) (by decide)
  have hn : Mf.getMem (Mf.getMem (spOf R0 + 0x148#64) + 16#64) = BitVec.ofNat 64 (2 ^ layerStep Ly) := by
    have := (hch.2.2.2.2 0 (by rw [hch.2.2.2.1]; decide)).1
    simpa using this
  have hn2 : 2 ^ layerStep Ly = 2 ∨ 2 ^ layerStep Ly = 4 := by unfold layerStep; split <;> simp
  have hlc := hK.lk.lc
  refine ⟨⟨r2, hK.lk.fr.frame, hK.lk.fr.saved, hK.lk.fr.proof⟩, ⟨hlc.ta, w10.trans h.slots.res,
    w8.trans h.slots.la, hlc.lm, hlc.lb, hlc.beta, hlc.weights, hlc.layouts,
    ⟨w68.trans h.slots.alloc.1, hlc.alloc8⟩,
    ⟨w18.trans h.slots.push.1, w38.trans h.slots.push.2⟩, hlc.lens, hlc.consts, hlc.ptrs, hlc.count,
    ⟨hK.lk.layer, hK.p78⟩, ?_, hlc.point, ⟨hK.e80, hK.e88, by rw [m40]; exact hK.eqa,
      by rw [m40]; exact fun e he => hK.hex e (List.mem_append_left _ (List.mem_append_left _ he)),
      by rw [m40]; exact hK.ents⟩, hK.comb_lo⟩, ⟨hK.ea8, by rw [me0]; exact hK.xs.2.1,
    by rw [me0]; exact hK.xs.2.2⟩,
    (kf 0x30 (by decide) (by decide)).trans h.comb_hi,
    Prod.ext ((kf 0x28 (by decide) (by decide)).trans (congrArg Prod.fst h.claim))
      (w20.trans (congrArg Prod.snd h.claim)), hch,
    ⟨w118, by rw [w110]; exact hP8, fun k hk => absurd hk (by simp [prods])⟩, ?_, ?_,
    ⟨rm.1, wm.2.2.2, rm.2.1, wm.2.2.1, rm.2.2.1, wm.2.1, rm.2.2.2, wm.1, r20, r25, r21⟩, ?_, hK.transcript,
    h.model.1, h.model.2, hck, by decide, Nat.two_pow_pos _⟩
  · rw [hK.ev0, hK.ev8, ← hK.vlen]; exact hlc.values
  · rw [r5, r28, List.take_zero, List.foldl_nil, Model.limbs_one]; rfl
  · dsimp only
    have z0 : BitVec.ofNat 64 (24 * 0) = 0#64 := rfl
    have z8 : BitVec.ofNat 64 (16 * 0 + 8) = 8#64 := rfl
    rw [z0, BitVec.add_zero, z8]
    refine ⟨r12, ?_, w140, w138⟩
    rw [w180, hn, BitVec.add_assoc]
    congr 1
    rcases hn2 with e | e <;> rw [e] <;> decide
  · have e7 : layerSpent Ly pt.length 6 + alignSize 48 = layerSpent Ly pt.length 7 := by
      simp [layerSpent, layerParts, Nat.add_assoc, GenF.Layouts.E.byteSize]
    have hh := hK.lk.heap
    rw [e7] at hh
    refine { hh with perm := hh.perm.trans (List.Perm.append_right _ (List.perm_iff_count.2 fun a => ?_)) }
    have eb : eBuf P 3 = [⟨P.toNat, alignSize 48⟩] := by simp [vBuf]
    simp only [lOwn, lcOwn, m40, me0, hco, w110, eb, hK.ev0, hK.ev8, List.count_append, List.count_cons,
      List.count_nil]
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- **`Prod 0 0` at the part's final memory** (labels 975 to 1012): `Ma`, the memory after the spills (`m`'s but for
seven frame words), `m1` after `__rust_alloc`'s block `P`, then the products' and the masks' stores and the cursor. -/
theorem prod_at {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : Chk env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3)
    {Ma m1 : MachineState} {g g' : Rv64mc.Heap.Llff.LHeap} {τ : Nat} {P : Word}
    (hK1 : LyK env l bs live0 R0 m0 τ0 live regs Ma bL wb w b ct Ly vs pt (m.getMem (spOf R0 + 0xb0#64))
      (m.getMem (spOf R0 + 0xb8#64)).toNat (m.getMem (spOf R0 + 0x40#64)) (m.getMem (spOf R0 + 0xe0#64)) c xs
      (chOwn m (spOf R0)) (layerSpent Ly pt.length 6) t3)
    (hA : AllocAt env.alloc Ma g live) (hτ : τ + gkrP Ly pt.length ≤ τ0 + gkrTop l + layerSpent Ly pt.length 6)
    (hf : FrameW (StepW env live (spOf R0)) Ma m1) (hN : Auto.AllocNew env g live τ 48 8 P.toNat g' m1)
    (kfa : ∀ d, d < 0x5d0 → d ∉ [0x20, 0xc8, 0x38, 0x18, 0x8, 0x10, 0x68] →
      Ma.getMem (spOf R0 + BitVec.ofNat 64 d) = m.getMem (spOf R0 + BitVec.ofNat 64 d))
    (kha : ∀ y : Word, y.toNat < env.alloc.top → Ma.getMem y = m.getMem y)
    (wa : Ma.getMem (spOf R0 + 0x20#64) = regs .x20 ∧ Ma.getMem (spOf R0 + 0xc8#64) = 3#64 ∧
      Ma.getMem (spOf R0 + 0x38#64) = regs .x19 ∧ Ma.getMem (spOf R0 + 0x18#64) = regs .x21 ∧
      Ma.getMem (spOf R0 + 0x8#64) = regs .x27 ∧ Ma.getMem (spOf R0 + 0x10#64) = regs .x25 ∧
      Ma.getMem (spOf R0 + 0x68#64) = regs .x26)
    (hck : t3.checked = true) {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r5 : regs' .x5 = 1#64)
    (r28 : regs' .x28 = 0#64)
    (r12 : regs' .x12 = (prodMem m1 (spOf R0) P).getMem (m1.getMem (spOf R0 + 0x148#64) + 8#64) + 8#64)
    (rm : regs' .x23 = 0x1111111111111111#64 ∧ regs' .x22 = 0x2222222222222222#64 ∧
      regs' .x19 = 0x4444444444444444#64 ∧ regs' .x8 = 0x8888888888888888#64)
    (r20 : regs' .x20 = m1.getMem (spOf R0 + 0x1d0#64)) (r25 : regs' .x25 = m1.getMem (spOf R0 + 0x1d8#64))
    (r21 : regs' .x21 = 0xff0000#64) :
    Prod env l t bs live0 R0 m0 τ0 (⟨P.toNat, alignSize 48⟩ :: live) regs'
      ((prodMem m1 (spOf R0) P).setMem (spOf R0 + 0x180#64)
        ((prodMem m1 (spOf R0) P).getMem (m1.getMem (spOf R0 + 0x148#64) + 8#64) + 8#64 +
          (prodMem m1 (spOf R0) P).getMem (m1.getMem (spOf R0 + 0x148#64) + 16#64) <<< 4))
      bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 0 0 := by
  dsimp only [prodMem] at r12 ⊢
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hown : ∀ e ∈ chOwn m (spOf R0), e ∈ live := fun e he => hK1.hex e (List.mem_append_right _ he)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := wa
  have k1 : ∀ d, d < 0x5d0 → m1.getMem (spOf R0 + BitVec.ofNat 64 d) = Ma.getMem (spOf R0 + BitVec.ofNat 64 d) :=
    fun d hd => hf _ (notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hd]; omega))
  have k148 : m1.getMem (spOf R0 + 0x148#64) = m.getMem (spOf R0 + 0x148#64) :=
    (k1 0x148 (by decide)).trans (kfa 0x148 (by decide) (by decide))
  obtain ⟨-, h70, -, -, -⟩ := h.children
  have hob : (⟨(m.getMem (spOf R0 + 0x148#64)).toNat, alignSize (24 * (m.getMem (spOf R0 + 0x70#64)).toNat)⟩ :
      Hole) ∈ chOwn m (spOf R0) :=
    List.mem_append_right _ (by simp [vBuf, show (m.getMem (spOf R0 + 0x70#64)).toNat ≠ 0 by omega])
  obtain ⟨o1, o2, -⟩ := allocAt_block hA (hown _ hob)
  dsimp only at o1 o2
  have hle := le_alignSize (24 * (m.getMem (spOf R0 + 0x70#64)).toNat)
  have hy8 : (m1.getMem (spOf R0 + 0x148#64) + 8#64).toNat < env.alloc.top := by
    rw [k148, toNat_add_ofNat (by omega)]; omega
  have hy16 : (m1.getMem (spOf R0 + 0x148#64) + 16#64).toNat < env.alloc.top := by
    rw [k148, toNat_add_ofNat (by omega)]; omega
  refine prod_mk h ?_ (fun b hb => List.mem_cons_of_mem _ hb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hN.al8 hck r2 r5 r28 ?_ rm ?_ ?_ r21
  · refine V.lyk_store (c := 0x180) _ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
      rfl rfl rfl
    refine V.lyk_store (c := 0x138) _ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
      rfl rfl rfl
    refine V.lyk_store (c := 0x140) _ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
      rfl rfl rfl
    refine V.lyk_store (c := 0x1e0) _ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
      rfl rfl rfl
    refine V.lyk_store (c := 0x1e8) _ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
      rfl rfl rfl
    refine V.lyk_store (c := 0x1f8) _ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
      rfl rfl rfl
    refine V.lyk_store (c := 0x1f0) _ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
      rfl rfl rfl
    refine V.lyk_store (c := 0x110) _ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
      rfl rfl rfl
    refine V.lyk_store (c := 0x118) _ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
      rfl rfl rfl
    exact V.lyk_alloc hK1 hA hτ (Nat.le_refl _) hf hN
  · intro d hd hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    simp (disch := omega) only [Vx.fw_ne V]
    rw [k1 d hd]
    exact kfa d hd (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
  · intro e he y h1 h2
    have hy : y.toNat < env.alloc.top := by obtain ⟨-, b2, -⟩ := allocAt_block hA (hown e he); omega
    simp (disch := first | exact hy | omega) only [Vx.fw_heap V]
    rw [hf y (notStep_block hA (hown e he) h1 h2)]
    exact kha y hy
  iterate 7 (· simp (disch := decide) only [Vx.fw_ne V, k1]; assumption)
  iterate 4 (· simp (disch := decide) only [Vx.fw_ne V, MachineState.getMem_setMem_eq])
  · rw [MachineState.getMem_setMem_eq]
    simp (disch := first | exact hy8 | exact hy16 | omega) only [Vx.fw_ne V, Vx.fw_heap V]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [Vx.fw_ne V, MachineState.getMem_setMem_eq]
  · rw [r12]
    simp (disch := first | exact hy8 | exact hy16 | omega) only [Vx.fw_ne V, Vx.fw_heap V]
  · rw [r20]; simp (disch := decide) only [Vx.fw_ne V]
  · rw [r25]; simp (disch := decide) only [Vx.fw_ne V]
end Vx

set_option maxHeartbeats 1000000 in
/-- **Part B13, labels 937 to 1012**: from `Chk`, unchecked to the replay at 1809 (`Chk` at the register file with
`x8`, `x10` written, `x8` the transcript), checked to `Prod 0 0` (label 1013). -/
theorem b13 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nA : Nat}
    (hRA : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    (hdat : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : Chk env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3)
    (hk : ∀ live' regs' m', Prod env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl
      ch t3 0 0 → Run p i Q ret top rest m0 2026 regs' m')
    (hr : ∀ regs', Chk env l t bs live0 R0 m0 τ0 live regs' m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 →
      t3.checked = false → regs' .x8 = R0 .x12 → Run p i Q ret top rest m0 3618 regs' m) :
    Run p i Q ret top rest m0 1874 regs m := by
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
  rw [← hL.d_c8_d07a1b83] at hdat
  obtain ⟨hd1a, hd1b⟩ := hw.data_ok _ hdat
  dsimp only at hd1a hd1b
  have c48 := h.slots.consts.c48
  have c50 := h.slots.consts.c50
  have c58 := h.slots.consts.c58
  have c60 := h.slots.consts.c60
  have hK0 := Vx.lyk_chk h
  have hK1 := hK0
  replace hK1 := V.lyk_store (c := 0x20) (regs .x20) hK1 (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    rfl rfl rfl rfl rfl
  replace hK1 := V.lyk_store (c := 0xc8) 3#64 hK1 (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    rfl rfl rfl rfl rfl
  replace hK1 := V.lyk_store (c := 0x38) (regs .x19) hK1 (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    rfl rfl rfl rfl rfl
  replace hK1 := V.lyk_store (c := 0x18) (regs .x21) hK1 (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    rfl rfl rfl rfl rfl
  replace hK1 := V.lyk_store (c := 0x8) (regs .x27) hK1 (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    rfl rfl rfl rfl rfl
  replace hK1 := V.lyk_store (c := 0x10) (regs .x25) hK1 (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    rfl rfl rfl rfl rfl
  replace hK1 := V.lyk_store (c := 0x68) (regs .x26) hK1 (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    rfl rfl rfl rfl rfl
  have hdv := getMem_data hdat (V.static hK1.lk.fr.frame)
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hK1.lk.heap.budget
  have ha := hRA.site V.hae (g := g) (lv := live) hτg
  have hown : ∀ e ∈ chOwn m (spOf R0), e ∈ live := fun e he => hK1.hex e (List.mem_append_right _ he)
  obtain ⟨hc8, h70, hpa, hlen, hj⟩ := h.children
  have hob : (⟨(m.getMem (spOf R0 + 0x148#64)).toNat, alignSize (24 * (m.getMem (spOf R0 + 0x70#64)).toNat)⟩ :
      Hole) ∈ chOwn m (spOf R0) :=
    List.mem_append_right _ (by simp [vBuf, show (m.getMem (spOf R0 + 0x70#64)).toNat ≠ 0 by omega])
  obtain ⟨o1, o2, -⟩ := allocAt_block hA (hown _ hob)
  dsimp only at o1 o2
  have hle := le_alignSize (24 * (m.getMem (spOf R0 + 0x70#64)).toNat)
  have eo8 : (m.getMem (spOf R0 + 0x148#64) + 8#64).toNat = (m.getMem (spOf R0 + 0x148#64)).toNat + 8 :=
    toNat_add_ofNat (by omega)
  have eo16 : (m.getMem (spOf R0 + 0x148#64) + 16#64).toNat = (m.getMem (spOf R0 + 0x148#64)).toNat + 16 :=
    toNat_add_ofNat (by omega)
  have hy8 : (m.getMem (spOf R0 + 0x148#64) + 8#64).toNat < env.alloc.top := by omega
  have hy16 : (m.getMem (spOf R0 + 0x148#64) + 16#64).toNat < env.alloc.top := by omega
  have hn16 : m.getMem (m.getMem (spOf R0 + 0x148#64) + 16#64) = BitVec.ofNat 64 (2 ^ layerStep Ly) := by
    have := (hj 0 (by rw [hlen]; decide)).1
    simpa using this
  have hn2 : 2 ^ layerStep Ly = 2 ∨ 2 ^ layerStep Ly = 4 := by unfold layerStep; split <;> simp
  have kfa : ∀ d, d < 0x5d0 → d ∉ [0x20, 0xc8, 0x38, 0x18, 0x8, 0x10, 0x68] →
      (spillMem m (spOf R0) regs).getMem (spOf R0 + BitVec.ofNat 64 d) = m.getMem (spOf R0 + BitVec.ofNat 64 d) :=
      fun d hd hn => by
    dsimp only [spillMem]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    simp (disch := omega) only [Vx.fw_ne V]
  have kha : ∀ y : Word, y.toNat < env.alloc.top → (spillMem m (spOf R0) regs).getMem y = m.getMem y :=
      fun y hy => by
    dsimp only [spillMem]
    simp (disch := first | decide | exact hy) only [Vx.fw_heap V]
  have k148f : ∀ m1 : MachineState, FrameW (StepW env live (spOf R0)) (spillMem m (spOf R0) regs) m1 →
      m1.getMem (spOf R0 + 0x148#64) = m.getMem (spOf R0 + 0x148#64) := fun m1 hf =>
    (hf _ (notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat (c := 0x148) (by decide)]; omega))).trans
      (kfa 0x148 (by decide) (by decide))
  have khf : ∀ m1 : MachineState, FrameW (StepW env live (spOf R0)) (spillMem m (spOf R0) regs) m1 →
      ∀ e ∈ chOwn m (spOf R0), ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
      m1.getMem y = m.getMem y := fun m1 hf e he y h1 h2 => (hf y (notStep_block hA (hown e he) h1 h2)).trans
    (kha y (by obtain ⟨-, b2, -⟩ := allocAt_block hA (hown e he); omega))
  have hwin : inWindow (R0 .x12 + 352#64) 1 = true := by
    have hn := h.transcript.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hn
    have e : (R0 .x12 + 352#64).toNat = (R0 .x12).toNat + 352 := toNat_add_ofNat (by omega)
    have w8 := V.ta_win (x := R0 .x12 + 352#64) (by rw [e]; omega)
      (by rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega)
    rw [inWindow_iff] at w8 ⊢
    rw [e] at w8 ⊢
    omega
  have hck : BitVec.zeroExtend 64 (m.getByte (m.getMem (spOf R0 + 0x160#64) + 352#64)) = 0#64 ↔
      t3.checked = false := by
    have hb : m.getByte (R0 .x12 + 352#64) = Spec.Transcript.boolByte t3.checked := h.transcript.checked
    have hbz : ∀ c : Bool, BitVec.zeroExtend 64 (Spec.Transcript.boolByte c) = 0#64 ↔ c = false := by decide
    rw [h.slots.ta, hb]
    exact hbz _
  have n3 : 9#64 * (18446744072277895851#64 + 18446744072277895851#64 <<< 32) = 3#64 := by decide
  have n48 : (3#64 <<< 4).toNat = 48 := by decide
  have n1 : 286331153#64 + 286331153#64 <<< 32 = 0x1111111111111111#64 := by decide
  have n2 : 572662306#64 + 572662306#64 <<< 32 = 0x2222222222222222#64 := by decide
  have n4 : 1145324612#64 + 1145324612#64 <<< 32 = 0x4444444444444444#64 := by decide
  have c48 := h.slots.consts.c48
  have c50 := h.slots.consts.c50
  have c58 := h.slots.consts.c58
  have c60 := h.slots.consts.c60
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x22 = 3#64 ∧ regs .x24 = -1#64 :=
    ⟨h.fr.sp.trans V.sp_eq, h.held.1, h.held.2.2⟩
  have e20 : top + 18446744073709550160#64 = spOf R0 + 0x20#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ec8 : top + 18446744073709550328#64 = spOf R0 + 0xc8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e38 : top + 18446744073709550184#64 = spOf R0 + 0x38#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e18 : top + 18446744073709550152#64 = spOf R0 + 0x18#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e8 : top + 18446744073709550136#64 = spOf R0 + 0x8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e10 : top + 18446744073709550144#64 = spOf R0 + 0x10#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e68 : top + 18446744073709550232#64 = spOf R0 + 0x68#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e160 : top + 18446744073709550480#64 = spOf R0 + 0x160#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e60 : top + 18446744073709550224#64 = spOf R0 + 0x60#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e58 : top + 18446744073709550216#64 = spOf R0 + 0x58#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e50 : top + 18446744073709550208#64 = spOf R0 + 0x50#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e48 : top + 18446744073709550200#64 = spOf R0 + 0x48#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1d0 : top + 18446744073709550592#64 = spOf R0 + 0x1d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1d8 : top + 18446744073709550600#64 = spOf R0 + 0x1d8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e118 : top + 18446744073709550408#64 = spOf R0 + 0x118#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e110 : top + 18446744073709550400#64 = spOf R0 + 0x110#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1f0 : top + 18446744073709550624#64 = spOf R0 + 0x1f0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1f8 : top + 18446744073709550632#64 = spOf R0 + 0x1f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1e8 : top + 18446744073709550616#64 = spOf R0 + 0x1e8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1e0 : top + 18446744073709550608#64 = spOf R0 + 0x1e0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e140 : top + 18446744073709550448#64 = spOf R0 + 0x140#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e138 : top + 18446744073709550440#64 = spOf R0 + 0x138#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e180 : top + 18446744073709550512#64 = spOf R0 + 0x180#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e148 : top + 18446744073709550456#64 = spOf R0 + 0x148#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [2026, 3618, 4190, 3576, 1972] with [hL, hnA] using [ha]
  all_goals subst hP
  all_goals simp only [e20, ec8, e38, e18, e8, e10, e68, e160, e60, e58, e50, e48, e1d0, e1d8, e118, e110, e1f0,
    e1f8, e1e8, e1e0, e140, e138, e180, e148] at *
  all_goals try rw [← V.sp_eq] at hret1_14
  all_goals simp only [hdv, c48, c50, c58, c60, n3, n48, n1, n2, n4] at *
  all_goals try obtain ⟨g', hN⟩ := hret1_16
  · rw [h.slots.ta]; exact hwin
  · exact hr _ (Vx.chk_regs h ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x22 ..).trans hR_2.symm) (Tactic.rf_get_x23 ..)
      ((Tactic.rf_get_x24 ..).trans hR_3.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..)) (hck.1 ‹_›) ((Tactic.rf_get_x8 ..).trans h.slots.ta) hcd
  · exact absurd ‹(3#64 : Word) = 0#64› (by decide)
  · exact hd1a
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static hK1.lk.fr.frame
  · exact Auto.AllocAtS.intro hA
  · decide
  · decide
  · intro fr st r' m' ⟨h2, hg⟩ hacc
    have hg' : galloc g 48 8 = none := hg
    have hnr := galloc_none_not_room hA.1 hτg (by decide) hg'
    refine V.hstop fr st r' m' ⟨h2, .inl (Vx.room_layer hτ ?_ hnr)⟩ hacc
    have h7 := spent_le (heads_layer h.model.1).1 pt.length 7
    have e7 : layerSpent Ly pt.length 7 = layerSpent Ly pt.length 6 + alignSize 48 := by
      simp [layerSpent, layerParts, Nat.add_assoc, GenF.Layouts.E.byteSize]
    omega
  · rw [k148f _ hret1_14]; exact hw.heap (by omega) (by omega)
  · rw [k148f _ hret1_14, eo16]; omega
  · exfalso
    rw [k148f _ hret1_14] at hc
    simp (disch := first | decide | exact hy16) only [Vx.fw_heap V] at hc
    rw [khf _ hret1_14 _ hob _ (by dsimp only; omega) (by dsimp only; omega), hn16] at hc
    rcases hn2 with e | e <;> rw [e] at hc <;> exact absurd hc (by decide)
  · rw [k148f _ hret1_14]; exact hw.heap (by omega) (by omega)
  · rw [k148f _ hret1_14, eo8]; omega
  · have hT : t3.checked = true := by
      cases hv : t3.checked
      · exact absurd (hck.2 hv) ‹_›
      · rfl
    refine hk _ _ _ (V.prod_at h hK1 hA hτ hret1_14 hN kfa kha ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hT
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x5 ..) (Tactic.rf_get_x28 ..) (Tactic.rf_get_x12 ..)
      ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x22 .., Tactic.rf_get_x19 .., Tactic.rf_get_x8 ..⟩ (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x21 ..)) ?_
    iterate 7 (· simp (disch := decide) only [Vx.fw_ne V, MachineState.getMem_setMem_eq])
    simp only [MachineState.code_setMem]; rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd
  · exact absurd ‹(-1#64 : Word) <<< 62 + 18446744073709551592#64 < 72#64› (by decide)

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b13

end Rv64mc.ProofF.Bus.VerifyBusBalance
