/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Recs

  **Part B31 of `verify_bus_balance`, its last run and the part** (wave B2), labels 2748 to 2797: the stores of the
  three side records (each side's blocks, layout, weights and `beta`; the count side's weights `[1]` from the static
  data at `d_c16`), the tables' pointer and `ALLOC`, to `SInv 0`; then the part from `Chkd`, its five runs composed.

  ## Main definitions

  * `b31W`, `b31Rd`: the frame words the last run writes, and what it stores there

  ## Main results

  * `Vx.b31_sinv`: `SInv 0` from `S4` and the stores
  * `Vx.b31_r5`: `S4` to `SInv 0`
  * `Vx.b31`: `Chkd` to `SInv 0`
  * `b31_evecEs`, `b31_evecLen`, `b31_evec0`, `b31_restMono`, `Vx.b31_key`, `Vx.b31_lay`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Push
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Pull
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Row
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Forms
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.OkCopy

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.B31

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl d_c16_4cbbd8ca_words)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Bus.FromElemForms (fromElemFormsP)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- The frame words labels 2748 to 2793 write. -/
def b31W : List Nat :=
  [0x68, 0x128, 0x3c0, 0x3c8, 0x3e8, 0x3f0, 0x3f8, 0x400, 0x408, 0x410, 0x418, 0x438, 0x440, 0x448, 0x450, 0x458,
    0x460, 0x468, 0x470, 0x478, 0x480, 0x488, 0x490, 0x498, 0x4a0, 0x4a8, 0x4b0, 0x4b8, 0x4c0]

/-- **What labels 2748 to 2793 store**, read at `M`, from the memory `m` and the registers `regs` at 2748 (`d` the
weight's address): the records' words, `ALLOC` at `0x68`. -/
def b31Rd (R0 : Reg → Word) (m : MachineState) (regs : Reg → Word) (d : Word) (M : MachineState) : Prop :=
  M.getMem (spOf R0 + 0x3c8#64) = 3#64 ∧
    M.getMem (spOf R0 + 0x3e8#64) = m.getMem (spOf R0 + 0x18#64) ∧
    M.getMem (spOf R0 + 0x3f0#64) = m.getMem (spOf R0 + 0x38#64) ∧
    M.getMem (spOf R0 + 0x3f8#64) = spOf R0 + 0x218#64 ∧
    M.getMem (spOf R0 + 0x400#64) = regs .x18 ∧
    M.getMem (spOf R0 + 0x408#64) = regs .x19 ∧
    M.getMem (spOf R0 + 0x410#64) = m.getMem (spOf R0 + 0xf8#64) ∧
    M.getMem (spOf R0 + 0x418#64) = m.getMem (spOf R0 + 0x100#64) ∧
    M.getMem (spOf R0 + 0x438#64) = m.getMem (spOf R0 + 0x98#64) ∧
    M.getMem (spOf R0 + 0x440#64) = m.getMem (spOf R0 + 0x108#64) ∧
    M.getMem (spOf R0 + 0x448#64) = spOf R0 + 0x250#64 ∧
    M.getMem (spOf R0 + 0x450#64) = regs .x8 ∧
    M.getMem (spOf R0 + 0x458#64) = regs .x9 ∧
    M.getMem (spOf R0 + 0x460#64) = m.getMem (spOf R0 + 0xf8#64) ∧
    M.getMem (spOf R0 + 0x468#64) = m.getMem (spOf R0 + 0x100#64) ∧
    M.getMem (spOf R0 + 0x470#64) = 0#64 ∧
    M.getMem (spOf R0 + 0x478#64) = regs .x20 ∧
    M.getMem (spOf R0 + 0x480#64) = 0#64 ∧
    M.getMem (spOf R0 + 0x488#64) = m.getMem (spOf R0 + 0x90#64) ∧
    M.getMem (spOf R0 + 0x490#64) = regs .x22 ∧
    M.getMem (spOf R0 + 0x498#64) = spOf R0 + 0x288#64 ∧
    M.getMem (spOf R0 + 0x4a0#64) = d ∧
    M.getMem (spOf R0 + 0x4a8#64) = regs .x23 ∧
    M.getMem (spOf R0 + 0x4b0#64) = 0#64 ∧
    M.getMem (spOf R0 + 0x4b8#64) = 0#64 ∧
    M.getMem (spOf R0 + 0x68#64) = regs .x26

/-- **An `E` vector's elements** from its pointer word. -/
theorem b31_evecEs {M : MachineState} {a : Word} {es : List E} {bs : List Hole}
    (h : EVecAtH M a (es.map Model.limbs) bs) : EsAt M (M.getMem (a + 8#64)) es := by
  unfold EVecAtH PVecAtH VecAtH at h
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, -, -, -, -, he, hel, -⟩ := h
  intro k hk
  have := (hel k (by simpa using hk) (by simp at he; omega)).1
  rw [show a + 8#64 = a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr from rfl, hp]
  simpa [GenF.Layouts.E.byteSize] using this

/-- **An `E` vector's length word.** -/
theorem b31_evecLen {M : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole}
    (h : EVecAtH M a es bs) : M.getMem (a + 16#64) = BitVec.ofNat 64 es.length := by
  unfold EVecAtH PVecAtH VecAtH at h
  obtain ⟨-, -, -, -, -, -, hl, -⟩ := h
  exact hl

/-- **The empty `E` vector** from its words `0`, `8`, `0`. -/
theorem b31_evec0 {M : MachineState} {a : Word} (h0 : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 0#64)
    (h8 : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = 8#64)
    (hl : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = 0#64) :
    EVecAtH M a (([] : List E).map Model.limbs) [] := by
  unfold EVecAtH PVecAtH; exact b31_vec0 h0 h8 hl

/-- **`Rest` in a larger set of blocks in use.** -/
theorem b31_restMono {lv lv' : List Hole} {M : MachineState} {wb bp bm bk bb : List Hole} {B : Bcv}
    (h : Rest l R0 lv M wb bp bm bk bb B) (hs : ∀ b ∈ lv, b ∈ lv') : Rest l R0 lv' M wb bp bm bk bb B := by
  have bl : ∀ {p : Word} {n c : Nat}, BufLive lv p n c → BufLive lv' p n c := fun h =>
    h.imp id fun ⟨a, b, c⟩ => ⟨fun x hx => hs x (a x hx), b, c⟩
  obtain ⟨⟨hw, hp, hv1, hv2⟩, hm, ⟨hc1, hc2, hc3⟩, ⟨hs1, hs2, hs3⟩, hb, hvl⟩ := h
  exact ⟨⟨hw, hp, bl hv1, hv2⟩, hm, ⟨hc1, hc2, fun b hb => hs b (hc3 b hb)⟩, ⟨hs1, bl hs2, hs3⟩, hb, hvl⟩

/-- **`SInv 0` at label 2797** from `S4` and the stores of labels 2748 to 2793 (`hv`, only at `b31W`), `x24` zero,
the tables' pointer at `sp + 0x128` (`h128`), `x27` loaded from `sp + 0x150`: the records of the three sides (the count
    side's weights `[1]` at `d_c16`, the
static data's `hD`), the forms, the empty totals. -/
theorem Vx.b31_sinv (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hD : DataWords env L.d_c16_4cbbd8ca.addr d_c16_4cbbd8ca_words)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {b0 b1 bfm : List Hole} {fp0 fp1 : List E}
    (h : S4 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC b0 b1 fp0 fp1 bfm)
    {M : MachineState} {regs' : Reg → Word} (hf : FrameW (FS R0 (· ∈ b31W)) m M)
    (hv : b31Rd R0 m regs L.d_c16_4cbbd8ca.addr M)
    (h128 : M.getMem (spOf R0 + 0x128#64) = blocksPtr R0 m0 GenF.Layouts.Layout.tables)
    (r2 : regs' .x2 = spOf R0) (r21 : regs' .x21 = regs .x21) (r22 : regs' .x22 = regs .x22)
    (r24 : regs' .x24 = 0#64) (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = m.getMem (spOf R0 + 0x150#64)) :
    SInv env l t bs live0 R0 m0 τ0 live regs' M bc bL wb bp bm bk bb [b0, b1, []] bfm [] B tb fp0 fp1 0 (forms0 l)
      [] := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hlim := V.lim
  obtain ⟨v3c8, v3e8, v3f0, v3f8, v400, v408, v410, v418, v438, v440, v448, v450, v458, v460, v468, v470, v478, v480,
      v488, v490, v498, v4a0, v4a8, v4b0, v4b8, v68⟩ := hv
  obtain ⟨hsC, hoC, hown, hl0⟩ := h.g.sub
  obtain ⟨τ', ⟨g, hA, -, -⟩, -⟩ := h.g.heap.budget
  have hwr : ∀ c, c ∈ b31W → Wr c := fun c hc => by
    simp only [b31W, List.mem_cons, List.not_mem_nil, or_false] at hc; unfold Wr; omega
  have hf' : FrameW (fun x => StepW env live (spOf R0) x ∨ FS R0 (· ∈ b31W) x) m M := hf.mono fun x hx => .inr hx
  have ag : Agr R0 live (· ∈ b31W) m M := Vx.b31_agr V hA (fun _ h' => h') (Nat.le_refl _) hf'
  have H := b31_heapFr h.g.heap hf fun x ⟨c, _, _, he⟩ => by omega
  have G := Vx.gh_run V h.g hA (fun _ h' => h') hsC hl0 hwr hf' H r2 r21 r22 r26
  have nW : ∀ c, (c ≠ 0x68 ∧ c ≠ 0x128 ∧ c ≠ 0x130 ∧ c ≤ 0x360) → ¬ Wr c := fun c hc hw => by
    unfold Wr at hw; omega
  -- words of `m` that `Chkd` names, read at `M`
  have wC : ∀ c, c < 0x5d0 → c ∉ b31W → ¬ Wr c → M.getMem (spOf R0 + BitVec.ofNat 64 c) =
      mC.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h1 h2 => (ag.word hc h1).trans (h.g.agr.word hc h2)
  have wm : ∀ c, c < 0x5d0 → ¬ Wr c → m.getMem (spOf R0 + BitVec.ofNat 64 c) =
      mC.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h2 => h.g.agr.word hc h2
  have hb : ∀ X : List Hole, (∀ b ∈ X, b ∈ live) → BKs m M X := fun X hX => ag.blk hX
  have hk3 : ∀ c, c + 24 ≤ 0x5d0 → c ∉ b31W → c + 8 ∉ b31W → c + 16 ∉ b31W → HK m M (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc h1 h2 h3 => ag.hk hc ⟨h1, h2, h3⟩
  obtain ⟨τC, ⟨gC, hAC, -, -⟩, -⟩ := h.g.h.heap.budget
  have hRest := Rest.keep (live' := liveC) ⟨h.g.h.kept, h.g.h.memory, h.g.h.claims, h.g.h.slot_point, h.g.h.bpoint,
    h.g.h.values_len⟩ hAC (okLens h.g.h.model).1 (okLens h.g.h.model).2 G.agr
    (fun c hc => by simp only [restOffs, List.mem_cons, List.not_mem_nil, or_false] at hc; unfold Wr; omega)
    (fun b hb' => hoC b (by
      have := restOwn_sub (bL := bL) (bfs := []) (bfm := []) (bt := []) b hb'
      simpa [sideOwn] using this))
  have hW : EVecAtH M (spOf R0 + 0x2c0#64) (B.mid.w.map Model.limbs) wb := hRest.1.kept.weights.1
  have hw8 : M.getMem (spOf R0 + 0x2c8#64) = mC.getMem (spOf R0 + 0x2c8#64) :=
    wC 0x2c8 (by decide) (by decide) (nW _ (by decide))
  have hwE : EsAt M (mC.getMem (spOf R0 + 0x2c8#64)) B.mid.w := by
    have := b31_evecEs hW; rw [BitVec.add_assoc] at this; exact hw8 ▸ this
  have hwL : mC.getMem (spOf R0 + 0x2d0#64) = BitVec.ofNat 64 B.mid.w.length := by
    have := b31_evecLen h.g.h.kept.weights.1; rw [BitVec.add_assoc] at this; simpa using this
  have hst := V.static G.fr.frame
  have d1w : ∀ M', env.Static M' → EsAt M' L.d_c16_4cbbd8ca.addr [1] := fun M' hM' k hk => by
    obtain rfl : k = 0 := by simpa using hk
    have l1 : Model.limbs (1 : E) = (1#64, 0#64) := by decide
    refine ⟨?_, ?_⟩
    · simpa [GenF.Layouts.E.c0, l1, d_c16_4cbbd8ca_words] using env.static_data M' hM' _ (hD 0 (by decide))
    · simpa [GenF.Layouts.E.c1, l1, d_c16_4cbbd8ca_words] using env.static_data M' hM' _ (hD 1 (by decide))
  have dwin : inWindow L.d_c16_4cbbd8ca.addr 16 = true ∧ L.d_c16_4cbbd8ca.addr.toNat % 8 = 0 := by
    have q0 := V.win.data_ok _ (hD 0 (by decide))
    have q1 := V.win.data_ok _ (hD 1 (by decide))
    simp only [Nat.mul_zero, BitVec.add_zero] at q0
    have w0 := inWindow_iff.1 q0.1
    have w1 := inWindow_iff.1 q1.1
    rw [toNat_add_ofNat (by omega)] at w1
    exact ⟨inWindow_iff.2 (by omega), q0.2⟩
  have fl0 := b31_fw_len h.fps.fw0.2.2
  have fl1 := b31_fw_len h.fps.fw1.2.2
  have hbeta := h.g.h.hd.beta
  have hbl := h.g.h.blocks
  refine ⟨G.fr, ⟨(wC 0x10 (by decide) (by decide) (nW _ (by decide))).trans h.g.h.hd.res,
      ⟨r26.trans h.g.x26, r27.trans ((wm 0x150 (by decide) (nW _ (by decide))).trans h.g.h.hd.alloc.2)⟩,
      ⟨h128, (ag.word (c := 0x130) (by decide) (by decide)).trans h.tl⟩,
      ⟨v68.trans h.g.x26,
        (wC 0x150 (by decide) (by decide) (nW _ (by decide))).trans h.g.h.hd.alloc.2⟩⟩,
    by rw [r24], ⟨v3c8, rfl, ?_⟩,
    LayoutsAt.keep h.g.h.layouts (by omega) fun x hx => ?_,
    b31_restMono hRest.1 hsC, ⟨⟨formVecs_keep h.forms.forms.1 (hk3 0x3a8 (by decide) (by decide) (by decide)
      (by decide)) (hb _ h.forms.forms.2.1), h.forms.forms.2.1,
      (ag.word (c := 0x3a8) (by decide) (by decide)).trans h.forms.forms.2.2⟩,
      b31_capsKeep h.forms.forms.1 h.forms.caps (by simp [fcAt, forms0]) (fun i hi hi' => by
        simp [fcAt, forms0]) (by rw [BitVec.add_assoc]; exact ag.word (c := 0x3b0) (by decide) (by decide))
        (hb _ h.forms.forms.2.1)⟩,
    ⟨b31_evec0 (by rw [ofNat_add2]; exact (ag.word (c := 0x390) (by decide) (by decide)).trans h.fps.totals.1)
      (by rw [ofNat_add2]; exact (ag.word (c := 0x398) (by decide) (by decide)).trans h.fps.totals.2.1)
      (by rw [ofNat_add2]; exact (ag.word (c := 0x3a0) (by decide) (by decide)).trans h.fps.totals.2.2),
      by rw [(ag.word (c := 0x390) (by decide) (by decide)).trans h.fps.totals.1]; simp⟩,
    ?_, G.tr, ⟨⟨h.g.h.model, h.fps.fw0.2.2, h.fps.fw1.2.2, rfl⟩, by decide⟩,
    fun hc => by
      rcases hc with h1 | h1 | h1 | h1
      · exact h.g.h.pt_mem h1
      · exact h.g.h.pt_bc h1
      · exact h.g.h.mem_len h1
      · exact h.g.h.eval h1,
    fun s hs => absurd hs (by simp)⟩
  · -- the records
    intro i hi
    rcases i with _ | _ | _ | i
    · simp only [RecordAt, sideArgs, List.getElem_cons_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc,
        BitVec.reduceAdd]
      refine ⟨evec_keep h.fps.fw0.1 (hk3 0x3d0 (by decide) (by decide) (by decide) (by decide))
          (hb _ fun b hb' => hown b (by simp [hb'])), ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h
          (by decide)⟩
      · rw [fl0]; exact (ag.word (c := 0x3d0) (by decide) (by decide)).trans h.fps.fw0.2.1
      · rw [v3e8, wm 0x18 (by decide) (nW _ (by decide))]; exact hbl.1
      · rw [v3f0, wm 0x38 (by decide) (nW _ (by decide))]; exact hbl.2.1
      · exact v3f8
      · rw [v408, h.w0.2]; exact hwL
      · rw [v400, h.w0.1]; exact hwE
      · rw [v410, v418, wm 0xf8 (by decide)
          (nW _ (by decide)), wm 0x100 (by decide) (nW _ (by decide))]; exact hbeta
      · rw [v400, h.w0.1, hw8]
    · simp only [RecordAt, sideArgs, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceMul, Nat.reduceAdd,
        BitVec.add_assoc, BitVec.reduceAdd]
      refine ⟨evec_keep h.fps.fw1.1 (hk3 0x420 (by decide) (by decide) (by decide) (by decide))
          (hb _ fun b hb' => hown b (by simp [hb'])), ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h
          (by decide)⟩
      · rw [fl1]; exact (ag.word (c := 0x420) (by decide) (by decide)).trans h.fps.fw1.2.1
      · rw [v438, wm 0x98 (by decide) (nW _ (by decide))]; exact hbl.2.2.1
      · rw [v440, wm 0x108 (by decide) (nW _ (by decide))]; exact hbl.2.2.2.1
      · exact v448
      · rw [v458, h.w.2]; exact hwL
      · rw [v450, h.w.1]; exact hwE
      · rw [v460, v468, wm 0xf8 (by decide)
          (nW _ (by decide)), wm 0x100 (by decide) (nW _ (by decide))]; exact hbeta
      · rw [v450, h.w.1, hw8]
    · simp only [RecordAt, sideArgs, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceMul, Nat.reduceAdd,
        BitVec.add_assoc, BitVec.reduceAdd]
      refine ⟨b31_evec0 ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ?_⟩
      · rw [ofNat_add2]; exact v470
      · rw [ofNat_add2]; exact v478.trans h.x20
      · rw [ofNat_add2]; exact v480
      · exact v470
      · rw [v488, wm 0x90 (by decide) (nW _ (by decide))]; exact hbl.2.2.2.2.1
      · rw [v490, h.g.x22]
      · exact v498
      · rw [v4a8, h.x23]; rfl
      · rw [v4a0]; exact d1w M hst
      · rw [v4b0, v4b8]; rfl
      · rw [v4a0]; exact ⟨dwin.1, dwin.2, d1w⟩
    · simp only [List.length_cons, List.length_nil] at hi; omega
  · -- the layouts
    rcases hx with ⟨h1, h2⟩ | ⟨b, hb', h1, h2⟩
    · have ex : x = spOf R0 + BitVec.ofNat 64 (x.toNat - (spOf R0).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [V.frame_toNat (by omega)]; omega
      rw [ex]; exact G.agr.word (by omega) (fun hw => by unfold Wr at hw; omega)
    · exact G.agr.2 b (hoC b (by simp [bpOwn, clOwn, hb'])) x h1 h2
  · -- the heap
    have e : sideOwn bL wb bp bm bk bb [b0, b1, []] bfm [] R0 M = bpOwn bL wb bp bm bk bb R0 mC ++ (b0 ++ b1 ++ bfm) :=
        by
      rw [sideOwn_congr fun c hc => G.agr.word (by simp at hc; omega) (fun hw => by
        simp at hc; unfold Wr at hw; omega)]
      simp [sideOwn]
    rw [e, Nat.add_zero, b31_spent17]
    exact G.heap

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.B31.Vx.b31_sinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.b31_sinv

/-- A frame word of `b31W` as `top + k`. -/
theorem Vx.b31_key (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) (k : Word)
    (hk : (k + 1488#64).toNat ∈ b31W) : FS R0 (· ∈ b31W) (top + k) := by
  have hl : (k + 1488#64).toNat < 0x568 := by
    simp only [b31W, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  refine ⟨_, hk, hl, ?_⟩
  have e := V.frame_toNat (c := (k + 1488#64).toNat) (by omega)
  have e2 : BitVec.ofNat 64 (k + 1488#64).toNat = k + 1488#64 := BitVec.eq_of_toNat_eq (by simp)
  rw [e2] at e
  rw [Vx.b31_top V, e]

/-- **The tables' pointer** read through the frame's stores. -/
theorem Vx.b31_lay (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {b0 b1 bfm : List Hole} {fp0 fp1 : List E}
    (h : S4 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC b0 b1 fp0 fp1 bfm)
    {X : MachineState} (hX : FrameW (FS R0 (· ∈ b31W)) m X) :
    X.getMem (regs .x21 + 8#64) = blocksPtr R0 m0 GenF.Layouts.Layout.tables := by
  have hs := V.sp_toNat
  have F : Fr env live0 R0 m0 regs X := V.fr_keep (regs' := regs) h.g.fr hX (fun x ⟨c, _, hc, he⟩ =>
    .inr (.inl ⟨by omega, by omega⟩)) h.g.sub.2.2.2 (Nat.le_refl _) h.g.fr.sp
  rw [h.g.x21]
  exact V.lay_word F.frame (c := 8) (by decide)

set_option maxHeartbeats 270000 in -- one executor run over the records' stores
set_option rv_sym.heap true in
set_option linter.unusedSimpArgs false in
/-- **Labels 2748 to 2797**: the records' stores, to `SInv 0`. -/
theorem Vx.b31_r5 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hD : DataWords env L.d_c16_4cbbd8ca.addr d_c16_4cbbd8ca_words)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {b0 b1 bfm : List Hole} {fp0 fp1 : List E}
    (h : S4 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC b0 b1 fp0 fp1 bfm)
    (hk : ∀ regs' m', SInv env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb [b0, b1, []] bfm [] B tb fp0
      fp1 0 (forms0 l) [] → Run p i Q ret top rest m0 5594 regs' m') :
    Run p i Q ret top rest m0 5496 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hR : regs .x2 = top + 18446744073709550128#64 := h.g.fr.sp.trans V.sp_eq
  have hlw := V.lay_win (c := 8) (by decide) (by decide)
  rw [← h.g.x21] at hlw
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5594] with [hL]
  all_goals subst hP
  · exact hlw.1
  refine hk _ _ (Vx.b31_sinv V hD h ?_ ?_ ?_ (by rw [Tactic.rf_get_x2, V.sp_eq]) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..)
    (by rw [Tactic.rf_get_x24]) (Tactic.rf_get_x26 ..) ?_) (by simp only [MachineState.code_setMem]; exact hcd)
  · iterate 29 refine FrameW.setMem ?_ (Vx.b31_key V _ (by decide))
    exact FrameW.refl _ _
  · unfold b31Rd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp (disch := decide) only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd, b31_gs_ne,
      MachineState.getMem_setMem_eq, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x8, Tactic.rf_get_x9,
      Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20, Tactic.rf_get_x22, Tactic.rf_get_x23,
      Tactic.rf_get_x26, hL.d_c16_4cbbd8ca]
  · simp (disch := decide) only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd, b31_gs_ne,
      MachineState.getMem_setMem_eq]
    refine Vx.b31_lay V h ?_
    iterate 20 refine FrameW.setMem ?_ (Vx.b31_key V _ (by decide))
    exact FrameW.refl _ _
  · rw [Tactic.rf_get_x27]
    simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd]

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.B31.Vx.b31_r5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.b31_r5

/-! ### The part -/

open Rv64mc.ProofF.Bus.Framework Rv64mc.ProofF.Bus.FromElemForm Rv64mc.ProofF.Bus.FromElemForms
  Rv64mc.ProofF.Shared.Contracts in
/-- **Part B31, labels 2668 to 2797**: from `Chkd` to `SInv 0`, the records of the three sides `[b0, b1, []]`, the
forms `forms0 l` (owning `bfm`), no totals. The callees at their contracts: `pow` (`EPowC`), closure 2
(`FrameworkC`, twice), `from_elem<Form>` (`FromElemFormC`), `from_elem<Vec<Form>>` (`FromElemFormsC`), each within
the frame's need; the count side's weights `[1]` in the static data at `d_c16` (`hD`). Each callee's allocator
stop, and a fingerprint's failure, halts (`Vx.hstop`); the part has no `Err` exit. -/
theorem Vx.b31 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nP nF nE nS : Nat}
    (hPw : EPowC env p L.pow.idx nP) (hnP : 0x5d0 + nP ≤ need)
    (hFw : FrameworkC env p L.closure2.idx nF) (hnF : 0x5d0 + nF ≤ need)
    (hE : FromElemFormC env p L.form_AsSpecFromElem_FromElemGlobal.idx nE) (hnE : 0x5d0 + nE ≤ need)
    (hS : FromElemFormsC env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hD : DataWords env L.d_c16_4cbbd8ca.addr d_c16_4cbbd8ca_words)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState}
    (h : Chkd env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb)
    (hk : ∀ live' regs' m' b0 b1 bfm fp0 fp1, SInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb
      [b0, b1, []] bfm [] B tb fp0 fp1 0 (forms0 l) [] → Run p i Q ret top rest m0 5594 regs' m') :
    Run p i Q ret top rest m0 5336 regs m :=
  Vx.b31_r1 V hPw hnP hFw hnF h fun _ _ _ _ _ h1 =>
    Vx.b31_r2 V hFw hnF h1 fun _ _ _ _ _ h2 =>
      Vx.b31_r3 V hE hnE h2 fun _ _ _ _ h3 =>
        Vx.b31_r4 V hS hnS h3 fun live' _ _ _ h4 =>
          Vx.b31_r5 V hD h4 fun _ _ h5 => hk live' _ _ _ _ _ _ _ h5

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.B31.Vx.b31' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.b31

end Rv64mc.ProofF.Bus.VerifyBusBalance.B31
