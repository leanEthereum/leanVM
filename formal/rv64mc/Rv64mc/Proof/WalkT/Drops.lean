/-
  Rv64mc.Proof.WalkT.Drops

  `walk`'s three exits through drop glue, each a `Part`: the `Layout`'s drop (`e236`, template labels 236 to 239, from
  `X236` to `X201`), the bus forms' drop (`e192`, labels 192 to 196, `X192` to `X236`) and the stack claims' drop
  (`e712`, labels 712 to 716, `X712` to `X192`). Each callee writes nothing a caller sees, so `Mem` and the `Layout`
  are kept (`MemOk.call_below`, `LayW.keep`). The `Layout`'s drop asks `DropLayoutT.PreT`, which `LayW` gives
  (`dropPre`).

  ## Main results

  * `dropPre`, `e236`, `e192`, `e712`
-/

import Rv64mc.Proof.WalkT.Keep
import Rv64mc.Proof.WalkT.Exit
import Rv64mc.Proof.Runtime.DropLayoutT
import Rv64mc.Proof.Runtime.DropT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_buf)
open Rv64mc.Proof.Runtime.DropTablesT (TablesT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env} {M : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The words of the header at `a + o`, as `a + (o + k)`. -/
private theorem add_add (a : Word) (o k : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (o + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- **A vector's buffer from `VecT`**, with its length for the capacity, at the header's words `a + o + 8` and
    `a + o + 16`. -/
private theorem buf_at {a : Word} {o s : Nat} (h : VecT env M (a + BitVec.ofNat 64 o) s) :
    BufT env M (M.getMem (a + BitVec.ofNat 64 (o + 16))) (M.getMem (a + BitVec.ofNat 64 (o + 8))) s := by
  have hb := (vecT_buf h).1
  simp only [vecLen, vecPtr, Layouts.Vec.len, Layouts.Vec.ptr, add_add] at hb
  exact hb

/-- **The `Layout`'s drop's precondition** (`DropLayoutT.PreT` with `a0 = a`, `sp = s`) from `LayW`, the `Layout`
    at `a` in a window, 8-byte aligned, owned. -/
theorem dropPre {a s bc lm : Word} {nh : Nat} (hL : LayW env M a bc lm nh)
    (hw : InWin env a 96) (hal : a.toNat % 8 = 0) (ho : env.Owned M s a 96) :
    env.Owned M s a 96 ∧ InWin env a 96 ∧ a.toNat % 8 = 0 ∧
      BufT env M (M.getMem (a + 16#64)) (M.getMem (a + 8#64)) 80 ∧
      TablesT env M (M.getMem (a + 8#64)) (M.getMem (a + 16#64)).toNat ∧
      BufT env M (M.getMem (a + 40#64)) (M.getMem (a + 32#64)) 48 ∧
      BufT env M (M.getMem (a + 64#64)) (M.getMem (a + 56#64)) 48 ∧
      BufT env M (M.getMem (a + 88#64)) (M.getMem (a + 80#64)) 48 := by
  obtain ⟨⟨hT, -, hl, hTi⟩, hB1, hB2, hB3, -⟩ := hL
  have b0 := buf_at (o := 0) (s := 80) (by simpa using hT)
  have b1 := buf_at (o := 24) (s := 48) hB1.1
  have b2 := buf_at (o := 48) (s := 48) hB2.1
  have b3 := buf_at (o := 72) (s := 48) hB3.1
  simp only [Nat.reduceAdd] at b0 b1 b2 b3
  refine ⟨ho, hw, hal, b0, ?_, b1, b2, b3⟩
  have e16 : M.getMem (a + 16#64) = vecLen M a := rfl
  have e8 : M.getMem (a + 8#64) = vecPtr M a := rfl
  rw [e16, e8, hl]
  intro i hi
  obtain ⟨-, hF, -⟩ := hTi i hi
  obtain ⟨v1, v2, -⟩ := hF
  rw [show (vecPtr M a + BitVec.ofNat 64 (80 * i + 24)) + 24#64 = vecPtr M a + BitVec.ofNat 64 (80 * i + 24) +
    BitVec.ofNat 64 24 from rfl, add_add] at v2
  have c1 := buf_at (o := 80 * i + 24) (s := 24) v1
  have c2 := buf_at (o := 80 * i + 24 + 24) (s := 24) v2
  exact ⟨by simpa only [show 80 * i + 24 + 16 = 80 * i + 0x28 by omega,
      show 80 * i + 24 + 8 = 80 * i + 0x20 by omega] using c1,
    by simpa only [show 80 * i + 24 + 24 + 16 = 80 * i + 0x40 by omega,
      show 80 * i + 24 + 24 + 8 = 80 * i + 0x38 by omega] using c2⟩

/-- **The `Layout`'s drop** (labels 236 to 239): from `X236`, the drop glue of `Layout` (70), then `X201`. -/
theorem e236 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 1264 + needD ≤ need)
    (hdl : Runtime.DropLayoutT.SpecT env p L.dropGlueLayout.idx needD) : E236 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g201 : Goes env p i Q ret top rest regs m 402 X201 := houts (402, X201) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, hM⟩, lm, hLay⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  have hd := dropPre (s := top + 18446744073709550352#64) hLay (.inr ⟨by omega, by omega⟩) (by omega)
    ⟨.inr (by omega), by omega⟩
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hd
  rv_introT hR'
  rv_symT hp stop [402] with [hL, hlim] using [hdl]
  rotate_right
  · exact g201 _ _ ⟨rfl, (hM.call_below slots (by omega) hlim esp hret1_14 keep1_1 hret1_16 hret1_15).1⟩
  exacts [d1.1, d1.2, d2, d4, d5, d6, d7, d8]
/-- **The bus forms' drop** (labels 192 to 196): from `X192`, the drop glue of `Vec<Vec<Form>>` (69), then `X236`. -/
theorem e192 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 1264 + needD ≤ need)
    (hdv : Runtime.DropSliceT.DropSliceSpecT env 24 p L.dropGlueVecVecForm.idx needD) : E192 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g236 : Goes env p i Q ret top rest regs m 472 X236 := houts (472, X236) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hM⟩, lm, hLay⟩, hBf⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hR'
  rv_symT hp stop [472] with [hL, hlim] using [hdv]
  rotate_right
  · obtain ⟨hM1, hk1⟩ := hM.call_below slots (by omega) hlim esp hret1_14 keep1_1 hret1_16 hret1_15
    refine g236 _ _ ⟨⟨rfl, hM1⟩, lm, hLay.keep hret1_14.1 (fun b hb => hret1_14.getMem_below_next hnx hb id)
      (fun b h1 h2 => hk1 b (by omega)) (by omega)⟩
  exact hBf

/-- **The stack claims' drop** (labels 712 to 716): from `X712`, the drop glue of `Vec<(StackWeight, E)>` (68), then
    `X192`. -/
theorem e712 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 1264 + needD ≤ need)
    (hdv : Runtime.DropT.DropSpecT env p L.dropGlueVecTStackWeightEE.idx needD) : E712 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hM⟩, lm, hLay⟩, hBf⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hR'
  rv_symT hp stop [384] with [hL, hlim] using [hdv]
  obtain ⟨hM1, hk1⟩ := hM.call_below slots (by omega) hlim esp hret1_14 keep1_1 hret1_16 hret1_15
  have k78 := hk1 (top + 18446744073709550472#64) (by tn)
  have k80 := hk1 (top + 18446744073709550480#64) (by tn)
  refine g192 _ _ ⟨⟨⟨rfl, hM1⟩, lm, hLay.keep hret1_14.1 (fun b hb => hret1_14.getMem_below_next hnx hb id)
    (fun b h1 h2 => hk1 b (by omega)) (by omega)⟩, ?_⟩
  rw [k78, k80]
  exact hBf.mono hret1_14.1

end Rv64mc.Proof.WalkT
