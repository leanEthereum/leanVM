/-
  Rv64mcFaithful.ProofF.Walk.P10Keep

  **What part P10's segments keep**: the frame slots P10 writes (`O10`, and `O10w` with the root's copy, which
  `verify_stacked_opening` overwrites), `Md` and `Fix8` kept outside them (`Cut.Md.keep10`, `Ok.fix10_keep`), and
  `committed(QKECCAK)` read from the layout's placements (`plc10`, labels 918 and 926 to 932).

  ## Main definitions

  * `O10`, `O10w`

  ## Main results

  * `Cut.Md.keep10`, `O10w.out`, `Ok.fix10_keep`, `plc10`
-/

import Rv64mcFaithful.ProofF.Walk.P10Common

namespace Rv64mc.ProofF.Walk

/-- **The frame slots part P10 writes before `verify_stacked_opening`**, from `sp`: the transcript, the claims' and
the public point's headers, the stack claims' header at `0x358`, the ring weight's copy at `0x3c0` and the callees'
slot at `0x418` to `0x478`. -/
def O10 (sp a : Word) : Prop :=
  (sp.toNat + 0xf8 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x260) ∨
    (sp.toNat + 0x328 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x478)

/-- **`O10` with the root's copy** at `0x260` to `0x298`, which `verify_stacked_opening` owns and overwrites. -/
def O10w (sp a : Word) : Prop :=
  (sp.toNat + 0xf8 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x298) ∨
    (sp.toNat + 0x328 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x478)

end Rv64mc.ProofF.Walk

namespace Rv64mc.ProofF.Walk.Cut

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
  LeanVM.Protocol.Compile
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK vec_move evec_move formVecs_move layout_move)
open Rv64mc.ProofF.Layout (InBlocks addN)

variable {M M' : MachineState} {R0 : Reg → Word} {env : EnvH} {bc : Model.BytecodeRust} {pi : List (BitVec 8)}
  {pf : Proof} {bbs pbs live0 : List Hole} {m0 : MachineState} {τ0 : Nat}

/-- **`Md` kept** by a memory that agrees on the frame below the saves outside `O10w` and on the blocks held, with
the frame re-established. -/
theorem Md.keep10 {regs regs' : Reg → Word} {v : V} {k : Bk}
    (h : Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs M v k)
    (hfr : Fr env bc pi pf bbs pbs live0 R0 m0 τ0 regs' M')
    (hsp : (spOf R0).toNat + 0x620 ≤ 2 ^ 64)
    (hbR : ∀ b ∈ k.bR, b.addr + b.size ≤ 2 ^ 64)
    (hK : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < (spOf R0).toNat + 0x5b8 → ¬ O10w (spOf R0) y →
      M'.getMem y = M.getMem y)
    (hB : BK M M' k.toM) :
    Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs' M' v k := by
  obtain ⟨-, hslot, ⟨he8, hf0⟩, ⟨p40, p60, p68⟩, hann, hrows, hrate, hhv, hbus, hxi, ⟨hevs, e30, e38, eb8⟩, hlay,
    hwd⟩ := h
  have kw : ∀ o, o + 8 ≤ 0x5b8 → (o + 8 ≤ 0xf8 ∨ (0x298 ≤ o ∧ o + 8 ≤ 0x328) ∨ 0x478 ≤ o) →
      M'.getMem (sl R0 o) = M.getMem (sl R0 o) :=
    fun o h1 h2 => hK _ (by rw [sl_toNat' hsp (by omega)]; omega) (by rw [sl_toNat' hsp (by omega)]; omega)
      (by unfold O10w; rw [sl_toNat' hsp (by omega)]; omega)
  have wk : ∀ o n, o + n ≤ 0x5b8 → ((0x298 ≤ o ∧ o + n ≤ 0x328) ∨ 0x478 ≤ o) → n % 8 = 0 →
      WK M M' (sl R0 o) (sl R0 o) n :=
    fun o n h1 h2 h8 o' h3 h4 => by rw [sl, addN]; exact kw _ (by omega) (by omega)
  have hBR : BK M M' k.bR := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  have hBL : BK M M' k.bL := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  have hBB : BK M M' k.bB := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  have hBX : BK M M' k.bX := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  have hBE : BK M M' k.bE := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  refine ⟨hfr, (kw 0xb0 (by omega) (by omega)).trans hslot,
    ⟨(kw 0xe8 (by omega) (by omega)).trans he8, (kw 0xf0 (by omega) (by omega)).trans hf0⟩, ?_, ?_, ?_,
    (kw 0x90 (by omega) (by omega)).trans hrate, ?_, ?_,
    evec_move hxi (wk _ _ (by omega) (by omega) (by omega)) hBX, ⟨rows_move6 hevs
      (wk _ _ (by omega) (by omega) (by omega)) hBE, ?_, (kw 0x38 (by omega) (by omega)).trans e38, ?_⟩,
    layout_move hlay (wk _ _ (by omega) (by omega) (by omega)) hBL, ?_⟩
  · rw [kw 0x40 (by omega) (by omega), kw 0x2e8 (by omega) (by omega), kw 0x60 (by omega) (by omega),
      kw 0x2b8 (by omega) (by omega), kw 0x68 (by omega) (by omega), kw 0x300 (by omega) (by omega)]
    exact ⟨p40, p60, p68⟩
  · rw [kw 0x50 (by omega) (by omega), kw 0x48 (by omega) (by omega)]; exact hann
  · rw [kw 0x88 (by omega) (by omega)]
    refine hrows.keep hBR ?_
    obtain ⟨-, hbuf, -⟩ := hrows
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := hbR b (by rw [hbe]; exact List.mem_singleton_self _)
      have := le_alignSize 48
      omega
  · rw [kw 0x58 (by omega) (by omega), kw 0xa8 (by omega) (by omega)]; exact hhv
  · obtain ⟨b2, b3, b4, b5, h2, h3, h4, h5, he⟩ := hbus
    rw [he] at hBB
    exact ⟨b2, b3, b4, b5, evec_move h2 (wk _ _ (by omega) (by omega) (by omega)) hBB.left.left.left,
      evec_move h3 (wk _ _ (by omega) (by omega) (by omega)) hBB.left.left.right,
      formVecs_move h4 (wk _ _ (by omega) (by omega) (by omega)) hBB.left.right,
      evec_move h5 (wk _ _ (by omega) (by omega) (by omega)) hBB.right, he⟩
  · rw [kw 0x30 (by omega) (by omega), kw 0x318 (by omega) (by omega)]; exact e30
  · rw [kw 0xb8 (by omega) (by omega), kw 0x318 (by omega) (by omega)]; exact eb8
  · obtain ⟨w3, w2, w1, w0⟩ := hwd
    exact ⟨(kw 0xc8 (by omega) (by omega)).trans w3, (kw 0xd0 (by omega) (by omega)).trans w2,
      (kw 0xd8 (by omega) (by omega)).trans w1, (kw 0xe0 (by omega) (by omega)).trans w0⟩

end Rv64mc.ProofF.Walk.Cut

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)

variable {V : Ent} {L : Link} {need : Nat}

/-- `O10w`'s slots lie in the frame below the saves. -/
theorem O10w.out {a : Word} (h : O10w V.sp a) : V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := by
  unfold O10w at h; omega

/-- **`Md` kept over `O10w`, the OOD sample over `O10w`, the root over `O10`** by a run within `WS` over slots in
`out` whose protected blocks include `k.toM` and the entry's: `Fix8` when `out` lies in `O10`. -/
theorem Ok.fix10_keep (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {r r' : Reg → Word} {M M' : MachineState}
    {lv lvp own : List Hole} {j oc : Nat} {out : Word → Prop} (hF : Fix8 V v k r M)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hown : ∀ b ∈ k.toM, b ∈ own)
    (hf : FrameW (WS V lvp out) M M') (hout : ∀ a, out a → O10w V.sp a) (hlvp : ∀ b ∈ k.toM ++ V.live, b ∈ lvp)
    (h2 : r' .x2 = V.sp) (hst : V.env.Static M') (hcd : M'.code = M.code) :
    Cut.Md V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M' v k ∧ Cut.OodAt V.R0 M' v.ood k.bO ∧
      ((∀ a, out a → O10 V.sp a) → Fix8 V v k r' M') := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hsp : Cut.spOf V.R0 = V.sp := hO.sp_eq
  have hfr' := hO.fr_ws (fun a ha => O10w.out (hout a ha)) hF.md.fr hf
    (fun b hb => hlvp b (List.mem_append_right _ hb)) h2 hst hcd
  have hK : ∀ y : Word, V.sp.toNat ≤ y.toNat → y.toNat < V.sp.toNat + 0x5b8 → ¬ out y →
      M'.getMem y = M.getMem y := fun y h1 _ h3 => hf y (hO.mw_frame h1 h3)
  have hB : BK M M' k.toM := fun y ⟨b, hb, hm⟩ => by
    have hi := (hH.fresh b (hown b hb)).2
    unfold InHeapB at hi
    simp only [Hole.Mem, Hole.stop] at hm
    refine hf y ?_
    rintro (h | h | h | ⟨-, -, h⟩)
    · omega
    · have := O10w.out (hout y h); omega
    · omega
    · exact h ⟨b, hlvp b (List.mem_append_left _ hb), List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have hsl : ∀ o, o < 0x620 → (Cut.sl V.R0 o).toNat = V.sp.toNat + o := fun o ho => by
    rw [hO.sl_eq]; exact hO.sl_toNat ho
  have hal16 : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hmd := hF.md.keep10 hfr' (by rw [hsp]; omega) (fun b hb => heapAt_bnd hH b (hown b (by simp [Cut.Bk.toM,
    Cut.Bk.toB, hb]))) (by rw [hsp]; exact fun y h1 h2 h3 => hK y h1 h2 fun ho => h3 (hout y ho)) hB
  have hood : Cut.OodAt V.R0 M' v.ood k.bO := hF.ood.keep
      (fun o ho => hK _ (by simp at ho; rw [hsl _ (by omega)]; omega)
      (by simp at ho; rw [hsl _ (by omega)]; omega) (fun h => by
        have := hout _ h; simp at ho; unfold O10w at this; rw [hsl _ (by omega)] at this; omega))
      (fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Cut.Bk.toM, Cut.Bk.toB, hb], hm⟩)
  refine ⟨hmd, hood, fun hout' => ⟨hmd, ?_, hood⟩⟩
  exact Rv64mc.Proof.Transcript.digest_keep hF.root fun y h1 h2 => hK y (by
    rw [toNat_alignToDword, hsl _ (by omega)] at h1; omega) (by rw [hsl _ (by omega)] at h2; omega) (fun h => by
    have := hout' y h; unfold O10 at this; rw [toNat_alignToDword, hsl _ (by omega)] at h1
    rw [hsl _ (by omega)] at h2; omega)

/-- **`committed(4)` read from a layout** whose blocks lie in the heap, its placements' header at `pa`: a length
word below `5` gives `None`; otherwise the five placements' slots are in a window, in the heap and aligned,
placement `4`'s tag's low bit `0` exactly for `None`, and `committed 4` there. -/
theorem plc10 {env : EnvH} {top : Word} {m M : MachineState} (hW : WindowsH env top m) {a pa bc : Word}
    {l : Model.LayoutRust} {bL : List Hole} (hLA : LayoutAtH M a l bc bL) (hLm : ∀ b ∈ bL, InHeapB env b)
    (hpa : a + BitVec.ofNat 64 GenF.Layouts.Layout.placements = pa) :
    ((M.getMem (pa + 16#64)).toNat < 5 → l.committed 4 = none) ∧
    (¬ (M.getMem (pa + 16#64)).toNat < 5 →
      inWindow (M.getMem (pa + 8#64)) 120 = true ∧ (M.getMem (pa + 8#64)).toNat + 120 ≤ env.alloc.top ∧
      (M.getMem (pa + 8#64)).toNat % 8 = 0 ∧
      (M.getMem (M.getMem (pa + 8#64) + 96#64) &&& 1#64 = 0#64 ↔ l.committed 4 = none) ∧
      OptPlacementAtH M (M.getMem (pa + 8#64) + 96#64) (l.committed 4)) := by
  obtain ⟨b, hv, hsub⟩ := hLA.placements
  rw [hpa] at hv
  have hlen := hv.len_eq
  obtain ⟨cap, buf, hc, hle, hlt, hpw, hbuf, hpre⟩ := hv.header
  simp only [GenF.Layouts.Vec.len, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.cap] at hlen hc hpw hbuf
  have hl64 : l.placements.length < 2 ^ 64 := by omega
  have hlw : (M.getMem (pa + 16#64)).toNat = l.placements.length := by
    rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [hlw] at h0
    simp [Model.LayoutRust.committed, List.getD, List.getElem?_eq_none (by omega : l.placements.length ≤ 4)]
  · rw [hlw] at h0
    have hpos : 4 < l.placements.length := by omega
    have he := hv.elem hpos
    simp only [GenF.Layouts.Vec.ptr] at he
    have hcm : l.committed 4 = l.placements[4] := by
      simp [Model.LayoutRust.committed, List.getD, List.getElem?_eq_getElem hpos]
    rw [hcm]
    obtain ⟨-, blk, rfl, hba, hbs⟩ := hbuf.resolve_left (by simp only [GenF.Layouts.OptionPlacement.byteSize]; omega)
    have hi := hLm blk (hsub.subset (hpre.subset (List.mem_singleton_self _)))
    unfold InHeapB at hi
    have hal := le_alignSize (GenF.Layouts.OptionPlacement.byteSize * cap)
    simp only [GenF.Layouts.OptionPlacement.byteSize] at hal hbs hpw he
    refine ⟨hW.heap (by omega) (by omega), by omega, by omega, ?_, he⟩
    rcases hpk : l.placements[4] with _ | pl <;> rw [hpk] at he
    · simp only [OptPlacementAtH, GenF.Layouts.OptionPlacement.tagOffset, BitVec.add_zero] at he
      simp [he]
    · obtain ⟨ht, -⟩ := he
      simp only [GenF.Layouts.OptionPlacement.tagOffset, BitVec.add_zero] at ht
      simp [ht]

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.Cut.Md.keep10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.Md.keep10

/-- info: 'Rv64mc.ProofF.Walk.O10w.out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.O10w.out

/-- info: 'Rv64mc.ProofF.Walk.Ok.fix10_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.fix10_keep

/-- info: 'Rv64mc.ProofF.Walk.plc10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.plc10

end Rv64mc.ProofF.Walk
