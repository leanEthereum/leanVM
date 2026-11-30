/-
  Rv64mc.Proof.Layout.BuildLayoutF.OuterAExt

  `extend_trusted`'s functional contract at table `k`'s calls (labels 241, 256): its values' precondition
  (`ExtendTrustedF.ExtraC`) from `SF` and the table's values `TabV` (`extra_of`), and the values after the call
  (`xf_post`): `VP`, `XF` with the call's blocks added, `k` below the heights' number and the two captured words
  (the height at `sp + 0x1a0`, the rows at `sp + 0x148`).

  ## Main definitions

  * `VP`

  ## Main results

  * `tgt_toNat`, `vi_tgt`, `slot_keep`, `extra_of`, `xf_post`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.OuterAVal

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.BuildLayoutT (SF Off3 InB VI hP hQ hC)
open Rv64mc.Proof.Layout.ExtendTrustedT (bufHi)
open Rv64mc.Proof.Layout.FormInKeep (coordsIn_move)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.AddScaledVals (add_add)
open Rv64mc.Proof.Layout.SpecExtendFormT (keepF)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

/-- **The values at table `k`'s calls**: `XF` with `bp`, `k` below the heights' number, the height and the rows the
    captures read at `sp + 0x1a0` and `sp + 0x148`. -/
def VP (env : Env) (top : Word) (regs : Reg → Word) (bc : BytecodeRust) (rows : List (BitVec 64))
    (MT : MachineState) (B hp hl : Word) (k : Nat) (M : MachineState)
    (bp : List BusBlock × List BusBlock × List BusBlock) : Prop :=
  XF env top regs bc rows MT B hp hl M bp ∧ k < (hsOf rows).length ∧
    M.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 ((hsOf rows).getD k 0) ∧
    M.getMem (top + 18446744073709551400#64) = rows.getD k 0#64

theorem tgt_toNat (q : Bool) {top : Word} (h : 456 ≤ top.toNat) :
    (tgt q top).toNat = top.toNat - 456 ∨ (tgt q top).toNat = top.toNat - 432 := by
  cases q
  · exact .inl (top_sub rfl h)
  · exact .inr (top_sub rfl (by omega))

/-- The target's `VI` from `SF`. -/
theorem vi_tgt (q : Bool) {ret top : Word} {regs : Reg → Word} {m MT M : MachineState} {B hc hp hl : Word}
    (hS : SF env top ret regs m MT B hc hp hl M) :
    VI env (env.next MT).toNat M (hP top) (hQ top) (hC top) (tgt q top) (vecLen M (tgt q top)).toNat := by
  cases q
  · exact hS.2.2.2.2.2.1
  · exact hS.2.2.2.2.2.2.1

/-- **A frame word off the target's header kept** by `extend_trusted`. -/
theorem slot_keep {N n : Nat} {M X : MachineState} {top : Word} {r : Reg → Word} {q : Bool}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (r2 : r .x2 = top + 18446744073709551072#64)
    (r10 : r .x10 = tgt q top) (hvi : VI env N M (hP top) (hQ top) (hC top) (tgt q top) n)
    (hF : env.Frame (r .x2) (ExtendTrustedT.OutT r M) M X) {c : Word} (hc1 : 18446744073709551072 ≤ c.toNat)
    (hc2 : c.toNat + 8 ≤ 18446744073709551160 ∨ 18446744073709551208 ≤ c.toNat) :
    X.getMem (top + c) = M.getMem (top + c) := by
  have := c.isLt
  have hlay := env.layout
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  have hsp : (r .x2).toNat = top.toNat - 544 := by rw [r2]; exact top_sub rfl (by omega)
  have et := tgt_toNat q (top := top) (by omega)
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := by have := hF.1; have := hF.2.1; omega
  refine keepF hF (by omega) (.inr (by omega)) fun ho => ?_
  unfold ExtendTrustedT.OutT InRange at ho
  rw [r10] at ho
  simp only [Layouts.Vec.byteSize] at ho
  rcases ho with ho | ho
  · omega
  · unfold bufHi at ho
    rcases hvi.buf with h0 | ⟨-, h2, -⟩
    · omega
    · unfold bufHi at h2; omega

/-- **`extend_trusted`'s values' precondition at table `k`'s call `q`**: the count and the sources from the table's
    `Flushes` at `tables`' return, the captures `sp + 0x1a0`, `sp + 0x148` and the table's opcode word outside the
    call's frame. -/
theorem extra_of {M MT : MachineState} {top ret : Word} {regs r : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {k : Nat} {q : Bool} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (hS : SF env top ret regs m MT B hc hp hl M) (hk : k < 6) (hTV : TabV env MT B k)
    (r2 : r .x2 = top + 18446744073709551072#64) (r10 : r .x10 = tgt q top)
    (r11 : r .x11 = top + 18446744073709551288#64)
    (i0 : M.getMem (top + 18446744073709551288#64) = vecPtr M (src q B k))
    (i8 : M.getMem (top + 18446744073709551296#64) =
      vecPtr M (src q B k) + BitVec.ofNat 64 (24 * (vecLen M (src q B k)).toNat))
    (i16 : M.getMem (top + 18446744073709551304#64) = top + 18446744073709551488#64)
    (i24 : M.getMem (top + 18446744073709551312#64) = top + 18446744073709551400#64)
    (i32 : M.getMem (top + 18446744073709551320#64) = B + BitVec.ofNat 64 (80 * k)) :
    ExtendTrustedF.ExtraC env (fsK q k) r M := by
  have hvi := vi_tgt q hS
  obtain ⟨hM, -, -, -, ⟨hTs, hTw, hTa, hTn, hTm, hTk⟩, -⟩ := hS
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hlt : B.toNat + 480 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hTw; omega
  have eA : (B + BitVec.ofNat 64 (80 * k + 24)).toNat = B.toNat + 80 * k + 24 := toNat_add_ofNat (by omega)
  have hsv : src q B k = B + BitVec.ofNat 64 (80 * k + 24) ∨
      src q B k = B + BitVec.ofNat 64 (80 * k + 24) + 24#64 := by
    cases q
    · exact .inl rfl
    · exact .inr rfl
  have es : (src q B k).toNat + 24 ≤ B.toNat + 480 := by
    rcases hsv with h | h <;> rw [h]
    · omega
    · rw [toNat_add_ofNat (by omega), eA]; omega
  obtain ⟨-, sb, -⟩ := BuildLayoutT.src_ok hTs hk hTw hTa hTn hTm hTk hsv
  have ep : vecPtr M (src q B k) = vecPtr MT (src q B k) := by
    rw [vecPtr_eq, vecPtr_eq]; exact hTk _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have el : vecLen M (src q B k) = vecLen MT (src q B k) := by
    rw [vecLen_eq, vecLen_eq]; exact hTk _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have hF : (vecLen MT (src q B k)).toNat = (fsK q k).length ∧ ∀ i (h : i < (fsK q k).length),
      PairW.HeldIn env MT (B + BitVec.ofNat 64 (80 * k + 24)) (vecPtr MT (src q B k) + BitVec.ofNat 64 (24 * i))
        (fsK q k)[i] := by
    obtain ⟨-, -, f1, f2, f3, f4⟩ := hTV
    cases q
    · exact ⟨f1, f3⟩
    · exact ⟨f2, f4⟩
  generalize src q B k = v at sb ep el hF i0 i8
  have hsl : (vecPtr M v).toNat + 24 * (vecLen M v).toNat < 2 ^ 64 := by
    rcases sb with h0 | ⟨-, h2⟩
    · rw [h0]; have := (vecPtr M v).isLt; omega
    · have := (env.next MT).isLt; omega
  have hb : (vecPtr MT v).toNat + 24 * (vecLen MT v).toNat ≤ (env.next MT).toNat ∨ (vecLen MT v).toNat = 0 := by
    rw [← ep, ← el]; rcases sb with h0 | ⟨-, h2⟩ <;> [exact .inr h0; exact .inl h2]
  have e8 : top + 18446744073709551288#64 + 8#64 = top + 18446744073709551296#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : top + 18446744073709551288#64 + 16#64 = top + 18446744073709551304#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : top + 18446744073709551288#64 + 24#64 = top + 18446744073709551312#64 := by rw [BitVec.add_assoc]; rfl
  have e32 : top + 18446744073709551288#64 + 32#64 = top + 18446744073709551320#64 := by rw [BitVec.add_assoc]; rfl
  have hcnt : ExtendTrustedT.cnt r M = (vecLen M v).toNat := by
    unfold ExtendTrustedT.cnt; rw [r11, e8, i0, i8, toNat_add_ofNat hsl]; omega
  have et := tgt_toNat q (top := top) (by omega)
  have nout : ∀ b : Word, ((top.toNat - 544 ≤ b.toNat ∧ b.toNat < top.toNat) ∧ (b.toNat + 8 ≤ (tgt q top).toNat ∨
      (tgt q top).toNat + 24 ≤ b.toNat)) ∨ b.toNat < (env.next MT).toNat → ¬ ExtendTrustedT.OutT r M b := by
    intro b hb ho
    unfold ExtendTrustedT.OutT InRange at ho
    rw [r10] at ho
    simp only [Layouts.Vec.byteSize] at ho
    rcases ho with ho | ho
    · omega
    · unfold bufHi at ho
      rcases hvi.2.2.1 with ⟨h0, -⟩ | h0
      · omega
      · rcases hb with hb | hb
        · rcases hvi.buf with h1 | ⟨-, h1, -⟩
          · omega
          · unfold bufHi at h1; omega
        · omega
  have hsp : (r .x2).toNat = top.toNat - 544 := by rw [r2]; exact top_sub rfl (by omega)
  have q1 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
  have q2 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := top_sub rfl (by omega)
  have eT : (B + BitVec.ofNat 64 (80 * k) + 0x48#64).toNat = B.toNat + 80 * k + 72 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  refine ⟨by rw [hcnt, el]; exact hF.1, fun i hi => ?_, ?_, ?_, ?_⟩
  · obtain ⟨lo, hi', hc, hhi, -, -⟩ := hF.2 i hi
    have hiL : i < (vecLen MT v).toNat := by rw [hF.1]; exact hi
    have hN := (env.next MT).isLt
    have es' : (vecPtr MT v + BitVec.ofNat 64 (24 * i)).toNat = (vecPtr MT v).toNat + 24 * i :=
      toNat_add_ofNat (by omega)
    rw [r11, i0, ep]
    refine ⟨lo, hi', coordsIn_move hc (fun j hj => hTk _ ?_) fun b h1 h2 => hTk b (by omega), by omega, ?_⟩
    · rw [toNat_add_ofNat (by omega), es']; omega
    · rw [r10]
      rcases hvi.2.2.1 with ⟨h0, -⟩ | h0
      · exact .inl h0
      · exact .inr (.inl (by omega))
  · rw [r11, e16, i16]
    exact ⟨.inr (by omega), nout _ (.inl ⟨⟨by omega, by omega⟩, by omega⟩)⟩
  · rw [r11, e24, i24]
    exact ⟨.inr (by omega), nout _ (.inl ⟨⟨by omega, by omega⟩, by omega⟩)⟩
  · rw [r11, e32, i32]
    exact ⟨.inl (by omega), nout _ (.inr (by omega))⟩

/-- **The values after table `k`'s call `q`**: `VP` with the call's blocks added, from `SF` and `VP` at the call
    and `extend_trusted`'s functional post. -/
theorem xf_post {M X MT : MachineState} {top ret : Word} {regs r r' : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {bc : BytecodeRust} {rows : List (BitVec 64)} {k : Nat} {q : Bool}
    {bp : List BusBlock × List BusBlock × List BusBlock}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hS : SF env top ret regs m MT B hc hp hl M)
    (r2 : r .x2 = top + 18446744073709551072#64) (r10 : r .x10 = tgt q top)
    (r11 : r .x11 = top + 18446744073709551288#64)
    (i16 : M.getMem (top + 18446744073709551304#64) = top + 18446744073709551488#64)
    (i24 : M.getMem (top + 18446744073709551312#64) = top + 18446744073709551400#64)
    (i32 : M.getMem (top + 18446744073709551320#64) = B + BitVec.ofNat 64 (80 * k))
    (hF : env.Frame (r .x2) (ExtendTrustedT.OutT r M) M X)
    (hPo : ExtendTrustedF.PostF env (fsK q k) r M r' X) (hcnt : ExtendTrustedT.cnt r M = (fsK q k).length)
    (hX : VP env top regs bc rows MT B hp hl k M bp) :
    VP env top regs bc rows MT B hp hl k X (addB q bp (blksK rows k q)) := by
  have hvi := vi_tgt q hS
  have sk := fun (c : Word) => slot_keep (c := c) hlim r2 r10 hvi hF
  obtain ⟨hM, -, -, -, hTF, vP, vQ, vC, dPQ, dPC, dQC⟩ := hS
  obtain ⟨⟨g1, g2, g3, g4, g5, g6, fP, fQ, fC⟩, hkl, s1, s2⟩ := hX
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hTw := hTF.2.1
  have hTn := hTF.2.2.2.1
  have hTm := hTF.2.2.2.2.1
  have hTk := hTF.2.2.2.2.2
  have hk6 : k < 6 := by have := hsOf_length rows; omega
  obtain ⟨⟨-, hlen, hkf, -, -⟩, -⟩ := hPo.1
  have hK6 := hPo.2.1
  have hNV := hPo.2.2
  unfold ExtendTrustedF.NewV at hNV
  unfold ExtendTrustedF.Kept6 at hK6
  rw [r10] at hlen hkf hK6
  rw [hcnt] at hlen
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have hbt : (vecCap M (tgt q top)).toNat = 0 ∨ bufHi M (tgt q top) ≤ (env.next M).toNat := by
    rcases hvi.buf with h | ⟨-, h, -⟩ <;> [exact .inl h; exact .inr h]
  have hO := fun a (ho : ExtendTrustedT.OutT r M a) => BuildLayoutT.et_out r10 hbt ho
  have e16 : top + 18446744073709551288#64 + 16#64 = top + 18446744073709551304#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : top + 18446744073709551288#64 + 24#64 = top + 18446744073709551312#64 := by rw [BitVec.add_assoc]; rfl
  have e32 : top + 18446744073709551288#64 + 32#64 = top + 18446744073709551320#64 := by rw [BitVec.add_assoc]; rfl
  have hlt : B.toNat + 480 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hTw; omega
  have hnew : (∀ x : Word, (env.next M).toNat ≤ x.toNat → ¬ InB X (tgt q top) x →
      Off3 X (hP top) (hQ top) (hC top) x) → ∀ i (hi : i < (blksK rows k q).length),
      BlkR env (env.next MT).toNat X (hP top) (hQ top) (hC top)
        (vecPtr X (tgt q top) + BitVec.ofNat 64 (48 * ((vecLen M (tgt q top)).toNat + i))) (blksK rows k q)[i] := by
    intro hoffN i hi
    have hi' : i < (fsK q k).length := by simpa [blksK] using hi
    have hb := hNV i hi'
    rw [r10] at hb
    simp only [blksK, List.getElem_map]
    refine blkR_new hb hTm (by rw [r10]; exact hoffN) rfl ?_ ?_ ?_
    · rw [r11, e16, i16]; exact s1
    · rw [r11, e24, i24, s2]; simp [blkOf]
    · rw [r11, e32, i32, show (0x48#64 : Word) = BitVec.ofNat 64 72 from rfl, add_add,
        hTk _ (by rw [toNat_add_ofNat (by omega)]; omega), (hTF.1 k hk6).2.2]
      simp only [blkOf]; rw [tab_opcode hk6]
  have hlen' : (vecLen X (tgt q top)).toNat = (vecLen M (tgt q top)).toNat + (blksK rows k q).length := by
    rw [hlen]; simp [blksK]
  refine ⟨⟨g1, g2, g3, g4, g5, by rw [sk _ (by decide) (by decide)]; exact g6, ?_⟩, hkl,
    by rw [sk _ (by decide) (by decide)]; exact s1, by rw [sk _ (by decide) (by decide)]; exact s2⟩
  rw [r2] at hF
  have qP : (hP top).toNat = top.toNat - 456 := top_sub rfl (by omega)
  have qQ : (hQ top).toNat = top.toNat - 432 := top_sub rfl (by omega)
  have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
  cases q
  · have hs := BuildLayoutT.step_of (t := hP top) (o1 := hQ top) (o2 := hC top) hsp (by omega) hnx hTm (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hF hO hkf
    obtain ⟨wP, wQ, wC⟩ := vf3_step hs (fun _ _ => Iff.rfl) vQ vC dPQ dPC fP fQ fC hlen' hK6 hnew
    exact ⟨wP, wQ, wC⟩
  · have hs := BuildLayoutT.step_of (t := hQ top) (o1 := hP top) (o2 := hC top) hsp (by omega) hnx hTm (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hF hO hkf
    obtain ⟨wQ, wP, wC⟩ := vf3_step hs
      (fun _ _ => ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨a, b, c⟩⟩) vP vC dPQ.symm dQC fQ fP fC hlen' hK6
      hnew
    exact ⟨wP, wQ, wC⟩

end Rv64mc.Proof.Layout.BuildLayoutF
