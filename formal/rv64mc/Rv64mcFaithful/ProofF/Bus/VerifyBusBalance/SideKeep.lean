/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideKeep

  **What the parts after the bytecode checks keep across a step** (wave B2): the cuts from `Chkd` to `OkOut` state
  their vectors through frame words and the blocks they own. A memory that agrees with the cut's on the frame words a
  step does not write and on every word of the blocks in use (`Agr`) keeps each such field.

  ## Main definitions

  * `Agr`: the frame words outside `wr` and the words of `lv`'s blocks kept
  * `restOffs`: the frame words `Rest` reads

  ## Main results

  * `Agr.word`, `Agr.blk`, `Agr.trans`, `Vx.agr_setMem`, `Vx.agr_step`: building the agreement
  * `evec_keep`, `claims_keep`, `formVecs_keep`, `esAt_keep'`: the vectors kept
  * `Rest.keep`, `TotalsAt.keep`: the cut fields kept
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Common
import Rv64mcFaithful.ProofF.Shared.Lemmas.ColumnClaim
import Rv64mcFaithful.ProofF.Shared.Lemmas.Layout

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Layout (InBlocks formAtH_move)

/-- **`M'` agrees with `M`** on the frame words at offsets `c` outside `wr` and on every word of `lv`'s blocks. -/
def Agr (R0 : Reg → Word) (lv : List Hole) (wr : Nat → Prop) (M M' : MachineState) : Prop :=
  (∀ c, c < 0x5d0 → ¬ wr c → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c)) ∧
    ∀ b ∈ lv, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y

section

variable {R0 : Reg → Word} {lv : List Hole} {wr : Nat → Prop} {M M' : MachineState}

theorem Agr.word (h : Agr R0 lv wr M M') {c : Nat} (hc : c < 0x5d0) (hw : ¬ wr c) :
    M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) := h.1 c hc hw

theorem Agr.blk (h : Agr R0 lv wr M M') {bs : List Hole} (hb : ∀ b ∈ bs, b ∈ lv) :
    ∀ b ∈ bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y :=
  fun b h' => h.2 b (hb b h')

theorem Agr.refl : Agr R0 lv wr M M := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem Agr.trans {lv' : List Hole} {wr' : Nat → Prop} {M'' : MachineState} (h : Agr R0 lv wr M M')
    (h' : Agr R0 lv' wr' M' M'') (hl : ∀ b ∈ lv', b ∈ lv) :
    Agr R0 lv' (fun c => wr c ∨ wr' c) M M'' :=
  ⟨fun c hc hw => (h'.1 c hc fun x => hw (.inr x)).trans (h.1 c hc fun x => hw (.inl x)),
    fun b hb y h1 h2 => (h'.2 b hb y h1 h2).trans (h.2 b (hl b hb) y h1 h2)⟩

theorem Agr.mono {wr' : Nat → Prop} {lv' : List Hole} (h : Agr R0 lv wr M M') (hw : ∀ c, wr c → wr' c)
    (hl : ∀ b ∈ lv', b ∈ lv) : Agr R0 lv' wr' M M' :=
  ⟨fun c hc h' => h.1 c hc fun x => h' (hw c x), fun b hb => h.2 b (hl b hb)⟩

end

/-- A word's address in the frame. -/
theorem frame_ofNat {top : Word} {R0 : Reg → Word} (hs : (spOf R0).toNat + 0x5d0 = top.toNat)
    (ht : top.toNat ≤ 0xc0000000) {c : Nat} (hc : c < 0x5d0) :
    (spOf R0 + BitVec.ofNat 64 c).toNat = (spOf R0).toNat + c := toNat_add_ofNat (by omega)

section

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Rv64mc.GenF.Verifier.Bus.VerifyBusBalance.Link}
  {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {l : Model.LayoutRust}
  {bc : Model.BytecodeRust} {t : Model.TState} {bs bl bbs live0 : List Hole} {τ0 : Nat} {R0 : Reg → Word}
  {m0 : MachineState}

/-- **A store into the frame** at offset `c` (in `wr`): the agreement. -/
theorem Vx.agr_setMem (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {lv : List Hole}
    {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g lv) {c : Nat} (hc : c < 0x5d0)
    (v : Word) {wr : Nat → Prop} (hw : wr c) :
    Agr R0 lv wr M (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) := by
  have hs := V.sp_toNat
  have ht := V.win.top_le
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have e := frame_ofNat hs ht hc
  refine ⟨fun c' hc' hw' => ?_, fun b hb y h1 h2 => ?_⟩
  · have e' := frame_ofNat hs ht hc'
    refine MachineState.getMem_setMem_ne fun h => hw' ?_
    have := congrArg BitVec.toNat h
    rw [e, e'] at this
    exact (show c' = c by omega) ▸ hw
  · obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
    simp only [Hole.stop] at h2
    exact MachineState.getMem_setMem_ne fun h => by subst h; omega


/-- **A step's frame** below the function's `sp`: the frame words and the blocks in use kept. -/
theorem Vx.agr_step (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {lv : List Hole}
    {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g lv) {sp' : Word}
    (hf : FrameW (StepW env lv sp') M M') (hsp : sp'.toNat ≤ (spOf R0).toNat) :
    Agr R0 lv (fun _ => False) M M' := by
  have hs := V.sp_toNat
  have ht := V.win.top_le
  have hlim := V.lim
  refine ⟨fun c hc _ => hf _ (notStep_frame (by omega) hsp ?_), fun b hb y h1 h2 => hf _ (notStep_block hA hb h1 h2)⟩
  rw [frame_ofNat hs ht hc]; omega

end

section

variable {M M' : MachineState}

/-- Every word of the blocks `bs` kept. -/
abbrev BKs (M M' : MachineState) (bs : List Hole) : Prop :=
  ∀ b ∈ bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y

theorem BKs.inB {bs : List Hole} (h : BKs M M' bs) : ∀ y, InBlocks bs y → M'.getMem y = M.getMem y :=
  fun y ⟨b, hb, h1, h2⟩ => h b hb y h1 h2

theorem BKs.ofInB {bs : List Hole} (h : ∀ y, InBlocks bs y → M'.getMem y = M.getMem y) : BKs M M' bs :=
  fun b hb y h1 h2 => h y ⟨b, hb, h1, h2⟩

/-- The three header words at `a`, kept. -/
abbrev HK (M M' : MachineState) (a : Word) : Prop :=
  ∀ o ∈ [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len],
    M'.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o)

theorem evec_keep {a : Word} {es : List (Word × Word)} {bs : List Hole} (h : EVecAtH M a es bs) (hh : HK M M' a)
    (hb : BKs M M' bs) : EVecAtH M' a es bs := EVecAtH.move h hh hb

theorem claims_keep {a : Word} {cs : List ColumnClaim} {bs : List Hole} (h : ColumnClaimsAtH M a cs bs)
    (hh : HK M M' a) (hb : BKs M M' bs) : ColumnClaimsAtH M' a cs bs := by
  refine Layout.VecAtH.move (sz := 48) (El := ColumnClaimAtH) (fun _ _ p _ _ he hp hk hb' => ?_) (by decide) h
    (hh _ (by simp)) (hh _ (by simp)) (hh _ (by simp)) hb.inB
  refine ColumnClaimAtH.move he (by omega) (by omega) (fun j hj => ?_) (BKs.ofInB hb')
  have e : (p + BitVec.ofNat 64 (8 * j)).toNat = p.toNat + 8 * j := toNat_add_ofNat (by omega)
  exact hk _ (by omega) (by omega)

theorem form_keep {a : Word} {f : Form} {bs : List Hole} (h : FormAtH M a f bs) (hh : HK M M' a)
    (hb : BKs M M' bs) : FormAtH M' a f bs := by
  have h0 := hh 0 (by simp)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact formAtH_move h h0 (hh 8 (by simp)) (hh 16 (by simp)) hb.inB

theorem forms_keep {a : Word} {fs : List Form} {bs : List Hole} (h : FormsAtH M a fs bs) (hh : HK M M' a)
    (hb : BKs M M' bs) : FormsAtH M' a fs bs := by
  refine Layout.VecAtH.move (sz := 24) (El := FormAtH) (fun _ _ p _ _ he hp hk hb' => ?_) (by decide) h
    (hh _ (by simp)) (hh _ (by simp)) (hh _ (by simp)) hb.inB
  refine form_keep he (fun o ho => ?_) (BKs.ofInB hb')
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
    or_false] at ho ⊢
  have e : ∀ o, o < 24 → (p + BitVec.ofNat 64 o).toNat = p.toNat + o := fun o ho => toNat_add_ofNat (by omega)
  rcases ho with rfl | rfl | rfl <;> exact hk _ (by rw [e _ (by decide)]; omega) (by rw [e _ (by decide)]; omega)

theorem formVecs_keep {a : Word} {fss : List (List Form)} {bs : List Hole} (h : FormVecsAtH M a fss bs)
    (hh : HK M M' a) (hb : BKs M M' bs) : FormVecsAtH M' a fss bs := by
  refine Layout.VecAtH.move (sz := 24) (El := FormsAtH) (fun _ _ p _ _ he hp hk hb' => ?_) (by decide) h
    (hh _ (by simp)) (hh _ (by simp)) (hh _ (by simp)) hb.inB
  refine forms_keep he (fun o ho => ?_) (BKs.ofInB hb')
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
    or_false] at ho ⊢
  have e : ∀ o, o < 24 → (p + BitVec.ofNat 64 o).toNat = p.toNat + o := fun o ho => toNat_add_ofNat (by omega)
  rcases ho with rfl | rfl | rfl <;> exact hk _ (by rw [e _ (by decide)]; omega) (by rw [e _ (by decide)]; omega)

theorem esAt_keep' {a : Word} {es : List E} (h : EsAt M a es) (ha : a.toNat + 16 * es.length < 2 ^ 64)
    (hk : ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + 16 * es.length → M'.getMem y = M.getMem y) :
    EsAt M' a es := fun k hk' => by
  have e : (a + BitVec.ofNat 64 (16 * k)).toNat = a.toNat + 16 * k := toNat_add_ofNat (by omega)
  exact EAtH.keep (fun y h1 h2 => hk y (by omega) (by omega)) (h k hk') (by omega)

end

/-- **A live `Vec<E>`'s words**: the `n` in use of a buffer in use lie in its block. -/
theorem bufLive_esAt {env : EnvH} {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {lv : List Hole}
    (hA : AllocAt env.alloc M g lv) {ptr : Word} {es : List E} {n cap : Nat} (h : BufLive lv ptr n cap)
    (hn : es.length ≤ n) (he : EsAt M ptr es) (hb : BKs M M' (eBuf ptr cap)) : EsAt M' ptr es := by
  rcases h with ⟨-, h0⟩ | ⟨hin, hle, -⟩
  · intro k hk; omega
  by_cases hc : cap = 0
  · intro k hk; omega
  have eB : eBuf ptr cap = [⟨ptr.toNat, alignSize (16 * cap)⟩] := by simp [eBuf, vBuf, hc]
  rw [eB] at hin hb
  obtain ⟨-, c2, -⟩ := allocAt_block hA (hin _ (List.mem_singleton_self _))
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hal := le_alignSize (16 * cap)
  simp only at c2
  refine esAt_keep' he (by omega) fun y h1 h2 => hb _ (List.mem_singleton_self _) y h1 ?_
  simp only [Hole.stop]; omega

theorem ofNat_add2 (a : Word) (c o : Nat) :
    a + BitVec.ofNat 64 c + BitVec.ofNat 64 o = a + BitVec.ofNat 64 (c + o) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

section

variable {R0 : Reg → Word} {lv : List Hole} {wr : Nat → Prop} {M M' : MachineState}

/-- A frame `Vec` header's three words, kept. -/
theorem Agr.hk (h : Agr R0 lv wr M M') {c : Nat} (hc : c + 24 ≤ 0x5d0) (hw : ¬ wr c ∧ ¬ wr (c + 8) ∧ ¬ wr (c + 16)) :
    HK M M' (spOf R0 + BitVec.ofNat 64 c) := by
  intro o ho
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
    or_false] at ho
  rw [ofNat_add2]
  rcases ho with rfl | rfl | rfl
  · exact h.word (by omega) hw.1
  · exact h.word (by omega) hw.2.1
  · exact h.word (by omega) hw.2.2

end

/-- The frame words `Rest` reads. -/
def restOffs : List Nat :=
  [0x2c0, 0x2c8, 0x2d0, 0x2d8, 0x2e0, 0x2e8, 0x140, 0xc0, 0x2f0, 0x2f8, 0x300, 0x308, 0x310, 0x318, 0xb0, 0xb8,
    0x350, 0x358, 0x360, 0xf0]

/-- The blocks `Rest` owns. -/
def restOwn (wb bp bm bk bb : List Hole) (R0 : Reg → Word) (m : MachineState) : List Hole :=
  wb ++ bp ++ eBuf (m.getMem (spOf R0 + 0x140#64)) (vcapOf R0 m) ++ bm ++ bk ++
    eBuf (m.getMem (spOf R0 + 0xb8#64)) (m.getMem (spOf R0 + 0xb0#64)).toNat ++ bb

/-- **`Rest` kept** by an agreeing memory, its blocks still in use. -/
theorem Rest.keep {env : EnvH} {l : Model.LayoutRust} {R0 : Reg → Word} {live live' : List Hole} {m m' : MachineState}
    {wb bp bm bk bb : List Hole} {V : Bcv} {g : Rv64mc.Heap.Llff.LHeap} {wr : Nat → Prop}
    (h : Rest l R0 live m wb bp bm bk bb V) (hA : AllocAt env.alloc m g live) (htv : V.mid.tv.length ≤ 3)
    (hsl : V.slot.length ≤ 4)
    (hag : Agr R0 live' wr m m') (hw : ∀ c ∈ restOffs, ¬ wr c)
    (hlv : ∀ b ∈ restOwn wb bp bm bk bb R0 m, b ∈ live') :
    Rest l R0 live' m' wb bp bm bk bb V ∧ restOwn wb bp bm bk bb R0 m' = restOwn wb bp bm bk bb R0 m := by
  have w : ∀ c ∈ restOffs, m'.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hag.word (by simp [restOffs] at hc; omega) (hw c hc)
  have hk : ∀ c, c ∈ restOffs → c + 8 ∈ restOffs → c + 16 ∈ restOffs → HK m m' (spOf R0 + BitVec.ofNat 64 c) :=
    fun c h0 h8 h16 => hag.hk (by simp [restOffs] at h0; omega)
      ⟨hw c h0, hw _ h8, hw _ h16⟩
  have hB := hag.blk hlv
  unfold restOwn at hB
  have w140 := w 0x140 (by decide)
  have wc0 := w 0xc0 (by decide)
  have wb0 := w 0xb0 (by decide)
  have wb8 := w 0xb8 (by decide)
  have e : restOwn wb bp bm bk bb R0 m' = restOwn wb bp bm bk bb R0 m := by
    unfold restOwn vcapOf; rw [w140, wc0, wb0, wb8]
  obtain ⟨⟨⟨hw1, hw2, hw3⟩, ⟨hp1, hp2⟩, ⟨hv1, hv2⟩⟩, ⟨hm1, hm2⟩, ⟨hc1, hc2, hc3⟩, ⟨hs1, hs2, hs3⟩, ⟨hb1, hb2⟩, hvl⟩ := h
  refine ⟨⟨⟨⟨evec_keep hw1 (hk 0x2c0 (by decide) (by decide) (by decide)) (fun b hb => hB b (by simp [hb])),
    (w 0x2c0 (by decide)).trans hw2, by rw [w 0x2c8 (by decide)]; exact hw3⟩,
    ⟨evec_keep hp1 (hk 0x2d8 (by decide) (by decide) (by decide)) (fun b hb => hB b (by simp [hb])),
      (w 0x2d8 (by decide)).trans hp2⟩, ?_, ?_⟩,
    ⟨evec_keep hm1 (hk 0x2f0 (by decide) (by decide) (by decide)) (fun b hb => hB b (by simp [hb])),
      (w 0x2f0 (by decide)).trans hm2⟩,
    ⟨claims_keep hc1 (hk 0x308 (by decide) (by decide) (by decide)) (fun b hb => hB b (by simp [hb])),
      (w 0x308 (by decide)).trans hc2, fun b hb => hlv b (by unfold restOwn; simp [hb])⟩,
    ⟨wb0.trans hs1, ?_, ?_⟩,
    ⟨evec_keep hb1 (hk 0x350 (by decide) (by decide) (by decide)) (fun b hb => hB b (by simp [hb])),
      (w 0x350 (by decide)).trans hb2⟩, (w 0xf0 (by decide)).trans hvl⟩, e⟩
  · unfold vcapOf; rw [w140, wc0]
    rcases hv1 with h0 | ⟨_, h2, h3⟩
    · exact .inl h0
    · exact .inr ⟨fun b hb => hlv b (by unfold restOwn vcapOf; simp [hb]), h2, h3⟩
  · rw [w140]
    exact bufLive_esAt hA hv1 htv hv2 (fun b hb => hB b (by simp [hb]))
  · rw [wb8]
    rcases hs2 with h0 | ⟨_, h2, h3⟩
    · exact .inl h0
    · exact .inr ⟨fun b hb => hlv b (by unfold restOwn; rw [hs1]; simp [hb]), h2, h3⟩
  · rw [wb8]
    exact bufLive_esAt hA hs2 hsl hs3 (fun b hb => hB b (by rw [hs1]; simp [hb]))

/-- **`TotalsAt` kept.** -/
theorem TotalsAt.keep {R0 : Reg → Word} {lv : List Hole} {wr : Nat → Prop} {m m' : MachineState} {ts : List E}
    {bt : List Hole} (h : TotalsAt R0 m ts bt) (hag : Agr R0 lv wr m m') (hw : ¬ wr 0x390 ∧ ¬ wr 0x398 ∧ ¬ wr 0x3a0)
    (hlv : ∀ b ∈ bt, b ∈ lv) : TotalsAt R0 m' ts bt :=
  ⟨evec_keep h.1 (hag.hk (c := 0x390) (by decide) hw) (hag.blk hlv), (hag.word (by decide) hw.1).trans h.2⟩

/-- **The side loop's own blocks** depend on memory only through four frame words. -/
theorem sideOwn_congr {bL wb bp bm bk bb bfm bt : List Hole} {bfs : List (List Hole)} {R0 : Reg → Word}
    {m m' : MachineState} (h : ∀ c ∈ [0x140, 0xc0, 0xb8, 0xb0],
      m'.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c)) :
    sideOwn bL wb bp bm bk bb bfs bfm bt R0 m' = sideOwn bL wb bp bm bk bb bfs bfm bt R0 m := by
  have h1 := h 0x140 (by simp)
  have h2 := h 0xc0 (by simp)
  have h3 := h 0xb8 (by simp)
  have h4 := h 0xb0 (by simp)
  unfold sideOwn bpOwn clOwn vcapOf
  rw [h1, h2, h3, h4]

/-- `Rest`'s blocks are among the side loop's. -/
theorem restOwn_sub {bL wb bp bm bk bb bfm bt : List Hole} {bfs : List (List Hole)} {R0 : Reg → Word}
    {m : MachineState} : ∀ b ∈ restOwn wb bp bm bk bb R0 m, b ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 m := by
  intro b hb
  simp only [restOwn, List.mem_append] at hb
  simp only [sideOwn, bpOwn, clOwn, List.mem_append]
  rcases hb with (((((h | h) | h) | h) | h) | h) | h
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h)))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h)))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr h)))))
  · exact .inl (.inl (.inl (.inl (.inr h))))
  · exact .inl (.inl (.inl (.inr h)))

end Rv64mc.ProofF.Bus.VerifyBusBalance
