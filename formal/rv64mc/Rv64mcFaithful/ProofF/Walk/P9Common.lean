/-
  Rv64mcFaithful.ProofF.Walk.P9Common

  **What part P9 shares between its segments** (labels 840 to 907, 1003 to 1009, 1265 to 1270): the state after
  `verify_keccak` (`S863`, two-sided on the Model), the heap at a cut after a call whose drift is at most the
  budget's next entry (`heapAt_call9`), and a `Vec<E>`'s elements as a slice (`elist9`).

  ## Main definitions

  * `S863`, `O9`

  ## Main results

  * `heapAt_call9`, `elist9`, `Cut.Md.keep9`, `O9.out`, `Ok.fix9_keep`
-/

import Rv64mcFaithful.ProofF.Walk.P9Model
import Rv64mcFaithful.ProofF.Walk.P8Common
import Rv64mcFaithful.ProofF.Walk.P5C

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Label 863**: `verify_keccak` returned, by cases on the Model at the `KECCAK` row `pv`; `C8x`'s frame, claims
and point, the registers 846 to 852 loaded (`s4`, `s5`, `s7` the stream's position before the call, `s8`, `s9`,
`s10`, `s11`); where the Model has `some (o, t)`, the openings at `sp + 0x418` owning `bs`, the transcript at `t`
and the heap past the call (budget entry `9`); where `none`, the `Err` niche at `sp + 0x418`. -/
structure S863 (V : Ent) (v : Cut.V) (k : Cut.Bk) (pv : List E × List E) (lv : List Hole) (r : Reg → Word)
    (M : MachineState) : Prop where
  fix : Fix8 V v k r M
  model : Cut.RunP V.bc V.pi V.pf v
  row : v.evs[Model.opKeccakRust]? = some pv ∧ Model.keccakOutRust + Model.stateLanesRust ≤ pv.2.length
  point : Cut.PubPt V.R0 M v k.bP
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) (v.bus.claims ++ Model.tableClaimsRust v.evs ++ v.pcs) k.bC ∧
    M.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (Cut.lenT v.bus v.evs + 2))
  regs : r .x2 = V.sp ∧ r .x23 = BitVec.ofNat 64 v.t6.streamOffset ∧ r .x25 = Cut.allocW V.env ∧
    r .x20 = Cut.allocW V.env + 8#64 ∧ r .x26 = M.getMem (Cut.sl V.R0 0x50) ∧
    r .x27 = M.getMem (Cut.sl V.R0 0x48) ∧ r .x24 = M.getMem (Cut.sl V.R0 0x88) ∧
    r .x21 = M.getMem (Cut.sl V.R0 0x58)
  result : match (Model.verifyKeccakRust v.l.keccak pv.1 (Cut.out9 pv.2)).run v.t6 with
    | some (o, t) => M.getMem (V.sp + 1048#64) ≠ BitVec.ofNat 64 GenF.Layouts.ResultKeccakOpenings.Err.tag ∧
        ∃ bs, KeccakOpeningsAtH M (V.sp + 1048#64) o bs ∧ (∀ b ∈ bs, b.addr % 8 = 0) ∧
          Cut.Tr V.env V.pbs V.R0 M t ∧
          Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ bs) 9
            (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2)
    | none => M.getMem (V.sp + 1048#64) = BitVec.ofNat 64 GenF.Layouts.ResultKeccakOpenings.Err.tag ∧
        Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP) 9
          (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2)

/-- **The heap at a cut after a call** that returns the new blocks `bufs`, its drift `D` within the budget's step
from `j` to `j'`. -/
theorem heapAt_call9 {M M' : MachineState} {lv lv' own bufs : List Hole} {j j' oc τ D : Nat} {g' : LHeap}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hτ : HeapPre V.env.alloc lv [] τ M)
    (hb : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (hA' : AllocAt V.env.alloc M' g' lv') (hr : PostRel lv [] τ D lv') (hperm : lv'.Perm (bufs ++ lv))
    (hnew : ∀ b ∈ bufs, b ∉ lv) (hsp : Cut.spentTo V.bc V.pi V.pf j + D ≤ Cut.spentTo V.bc V.pi V.pf j') :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M' (own ++ bufs) j' oc := by
  obtain ⟨g, hA, -, hgτ⟩ := hτ
  have hhi := post_hi hA.1 hgτ hA'.1 hr V.env.alloc_ok.2.1
  have hp : lv'.Perm ((own ++ bufs) ++ V.live) := hperm.trans ((h.perm.append_left bufs).trans (by
    rw [← List.append_assoc]; exact List.perm_append_comm.append_right _))
  refine ⟨hp, fun b hb => ?_, (List.nodup_append.1 (hp.nodup_iff.1 (canon_nodup hA'.1.2.2.1))).1,
    ⟨g'.list.hi, ⟨g', hA', by simp, le_refl _⟩, by omega⟩, h.charged⟩
  rcases List.mem_append.1 hb with hb | hb
  · exact h.fresh b hb
  · refine ⟨fun hl => hnew b hb (h.perm.symm.subset (List.mem_append_right _ hl)), ?_⟩
    have := hA'.1.2.2.1.block b (hperm.symm.subset (List.mem_append_left _ hb))
    rw [hA'.1.1, hA'.1.2.1] at this
    unfold InHeapB; simp only [Hole.stop] at this; omega

/-- **A `Vec<E>`'s elements as a slice** at its pointer. -/
theorem elist9 {M : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole} (h : EVecAtH M a es bs) :
    EListAtH M (M.getMem (a + 8#64)) es := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, hle, -, hw, -, hel, he, -⟩ := h
  change M.getMem (a + BitVec.ofNat 64 8) = ptr at hp
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hp]
  unfold EListAtH
  simp only [GenF.Layouts.E.byteSize] at hw ⊢
  exact ⟨by omega, fun k hk => (he k hk (by omega)).1⟩

/-- **The frame slots part P9 writes**, from `sp`: the transcript (`verify_keccak`, `ring_switch`), the claims'
header (`grow_one`, the push), the openings' copy at `0x3f0` and the callees' slot at `0x418` to `0x478`. -/
def O9 (sp a : Word) : Prop :=
  (sp.toNat + 0xf8 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x260) ∨
    (sp.toNat + 0x328 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x340) ∨
    (sp.toNat + 0x3f0 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x478)

end Rv64mc.ProofF.Walk

namespace Rv64mc.ProofF.Walk.Cut

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
  LeanVM.Protocol.Compile
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK vec_move evec_move formVecs_move layout_move)
open Rv64mc.ProofF.Layout (InBlocks addN)

variable {M M' : MachineState} {R0 : Reg → Word} {env : EnvH} {bc : Model.BytecodeRust} {pi : List (BitVec 8)}
  {pf : Proof} {bbs pbs live0 : List Hole} {m0 : MachineState} {τ0 : Nat}

/-- **`Md` kept** by a memory that agrees on the frame below the saves outside P9's slots (`O9`) and on the blocks
held, with the frame re-established. -/
theorem Md.keep9 {regs regs' : Reg → Word} {v : V} {k : Bk}
    (h : Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs M v k)
    (hfr : Fr env bc pi pf bbs pbs live0 R0 m0 τ0 regs' M')
    (hsp : (spOf R0).toNat + 0x620 ≤ 2 ^ 64)
    (hbR : ∀ b ∈ k.bR, b.addr + b.size ≤ 2 ^ 64)
    (hK : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < (spOf R0).toNat + 0x5b8 → ¬ O9 (spOf R0) y →
      M'.getMem y = M.getMem y)
    (hB : BK M M' k.toM) :
    Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs' M' v k := by
  obtain ⟨-, hslot, ⟨he8, hf0⟩, ⟨p40, p60, p68⟩, hann, hrows, hrate, hhv, hbus, hxi, ⟨hevs, e30, e38, eb8⟩, hlay,
    hwd⟩ := h
  have kw : ∀ o, o + 8 ≤ 0x5b8 → (o + 8 ≤ 0xf8 ∨ (0x260 ≤ o ∧ o + 8 ≤ 0x328) ∨
      (0x340 ≤ o ∧ o + 8 ≤ 0x3f0) ∨ 0x478 ≤ o) → M'.getMem (sl R0 o) = M.getMem (sl R0 o) :=
    fun o h1 h2 => hK _ (by rw [sl_toNat' hsp (by omega)]; omega) (by rw [sl_toNat' hsp (by omega)]; omega)
      (by unfold O9; rw [sl_toNat' hsp (by omega)]; omega)
  have wk : ∀ o n, o + n ≤ 0x5b8 → ((0x260 ≤ o ∧ o + n ≤ 0x328) ∨ 0x478 ≤ o) → n % 8 = 0 →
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
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)

variable {V : Ent} {L : Link} {need : Nat}

/-- `O9`'s slots lie in the frame below the saves. -/
theorem O9.out {a : Word} (h : O9 V.sp a) : V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := by
  unfold O9 at h; omega

/-- **`Fix8` kept over `O9`** by a run within `WS` over slots in `O9` whose protected blocks include `k.toM` and the
entry's, the blocks `k.toM` held at a cut. -/
theorem Ok.fix9_keep (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {r r' : Reg → Word} {M M' : MachineState}
    {lv lvp own : List Hole} {j oc : Nat} {out : Word → Prop} (hF : Fix8 V v k r M)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hown : ∀ b ∈ k.toM, b ∈ own)
    (hf : FrameW (WS V lvp out) M M') (hout : ∀ a, out a → O9 V.sp a) (hlvp : ∀ b ∈ k.toM ++ V.live, b ∈ lvp)
    (h2 : r' .x2 = V.sp) (hst : V.env.Static M') (hcd : M'.code = M.code) : Fix8 V v k r' M' := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hsp : Cut.spOf V.R0 = V.sp := hO.sp_eq
  have hfr' := hO.fr_ws (fun a ha => O9.out (hout a ha)) hF.md.fr hf
    (fun b hb => hlvp b (List.mem_append_right _ hb)) h2 hst hcd
  have hK : ∀ y : Word, V.sp.toNat ≤ y.toNat → y.toNat < V.sp.toNat + 0x5b8 → ¬ O9 V.sp y →
      M'.getMem y = M.getMem y := fun y h1 _ h3 => hf y (hO.mw_frame h1 fun ho => h3 (hout y ho))
  have hB : BK M M' k.toM := fun y ⟨b, hb, hm⟩ => by
    have hi := (hH.fresh b (hown b hb)).2
    unfold InHeapB at hi
    simp only [Hole.Mem, Hole.stop] at hm
    refine hf y ?_
    rintro (h | h | h | ⟨-, -, h⟩)
    · omega
    · have := O9.out (hout y h); omega
    · omega
    · exact h ⟨b, hlvp b (List.mem_append_left _ hb), List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have hsl : ∀ o, o < 0x620 → (Cut.sl V.R0 o).toNat = V.sp.toNat + o := fun o ho => by
    rw [hO.sl_eq]; exact hO.sl_toNat ho
  have hal16 : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  refine ⟨hF.md.keep9 hfr' (by rw [hsp]; omega) (fun b hb => heapAt_bnd hH b (hown b (by simp [Cut.Bk.toM,
    Cut.Bk.toB, hb]))) (by rw [hsp]; exact hK) hB, ?_, ?_⟩
  · exact Rv64mc.Proof.Transcript.digest_keep hF.root fun y h1 h2 => hK y (by
      rw [toNat_alignToDword, hsl _ (by omega)] at h1; omega) (by rw [hsl _ (by omega)] at h2; omega) (by
      unfold O9; rw [toNat_alignToDword, hsl _ (by omega)] at h1; rw [hsl _ (by omega)] at h2; omega)
  · exact hF.ood.keep (fun o ho => hK _ (by simp at ho; rw [hsl _ (by omega)]; omega)
      (by simp at ho; rw [hsl _ (by omega)]; omega) (by simp at ho; unfold O9; rw [hsl _ (by omega)]; omega))
      (fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Cut.Bk.toM, Cut.Bk.toB, hb], hm⟩)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.heapAt_call9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_call9

/-- info: 'Rv64mc.ProofF.Walk.elist9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.elist9

/-- info: 'Rv64mc.ProofF.Walk.Cut.Md.keep9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.Md.keep9

/-- info: 'Rv64mc.ProofF.Walk.O9.out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.O9.out

/-- info: 'Rv64mc.ProofF.Walk.Ok.fix9_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.fix9_keep

end Rv64mc.ProofF.Walk
