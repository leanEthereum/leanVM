/-
  Rv64mc.Proof.Bus.BusLayoutW.Back

  `BusLayoutT`'s parts from the label 73 to the return re-run with the placements: each written from its size and
  offset (`loop2F`, `at146F`), the blocks' copied into their own block (`at190F`, `at214F`), the result (`finF`).
  The log, loaded into `x22` at the label 73, is kept to the result's `depth`.

  ## Main definitions

  * `dep`, `L2F`, `Inv95F`, `Inv107F`, `Inv113F`, `PostF`

  ## Main results

  * `sizesW_eq`, `loop2F`, `wordsAt_below`, `at146F`, `plW_keep`, `at190F`, `at214F`, `resF`, `finF`
-/

import Rv64mc.Proof.Bus.BusLayoutW.Front

namespace Rv64mc.Proof.Bus.BusLayoutW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Bus.BusLayoutT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Bus.BusLayout (Link tmpl)

/-- The log of the stacked sizes. -/
abbrev dep (fw : List Nat) (bs : List BusBlock) : Nat := (Model.stackOffsetsRust (sz fw bs)).2

theorem sizesW_eq (fw : List Nat) (bs : List BusBlock) : sizesW fw bs = (sz fw bs).map (BitVec.ofNat 64) := by
  simp [sizesW, fwW, lrW, sz, List.map_append, List.map_map, Function.comp_def]

/-- The second loop's head with the first placements written in `Q` (`x20`), the sizes in `P`, the offsets in `O`,
    the log in `x22`. -/
def L2F (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (fw : List Nat) (bs : List BusBlock)
    (P O : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  L2 env m top ret regs P O k R M ∧ WordsAt M P (sizesW fw bs) ∧ WordsAt M O (Model.stackOffsetsRust (sz fw bs)).1 ∧
    P.toNat + 8 * ((regs .x14).toNat + (regs .x12).toNat) ≤ (R .x20).toNat ∧
    O.toNat + 8 * ((regs .x14).toNat + (regs .x12).toNat) ≤ (R .x20).toNat ∧
    PlW M (R .x20) ((plc fw bs).take ((regs .x14).toNat + (regs .x12).toNat - 1 - k)) ∧
    R .x22 = BitVec.ofNat 64 (dep fw bs)

/-- The label 95 with every placement in `Q` (`x20`), the log in `x22`. -/
def Inv95F (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (fw : List Nat) (bs : List BusBlock)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Inv95 env m top ret regs R M ∧ PlW M (R .x20) (plc fw bs) ∧ R .x22 = BitVec.ofNat 64 (dep fw bs)

set_option rv_sym.heap true in
/-- **The second loop**, from its head: each placement `(size, offset)` written, then the split's check. -/
theorem loop2F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needS : Nat} (hass : Aborts env p L.assertFailed.idx needS)
    {Q : State rvIsa → Prop} {ret top P O : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fw : List Nat} {bs : List BusBlock} (hE : Ent env m regs fw bs)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hnS : env.stackLimit.toNat + 112 + needS ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h190 : ∀ R M, Inv95F env m top ret regs fw bs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L2F env m top ret regs fw bs P O k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 170, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (L2F env m top ret regs fw bs P O) fun k R M hIF ih => ?_
  obtain ⟨hI, hWP, hWO, hPQ, hOQ, hPl, hx22⟩ := hIF
  obtain ⟨hR2, hR8, hR9, hsv, h18, hn30, hk, hP1, hP8, hP2, hO1, hO8, hO2, hQ1, hQ2, hQ8, hQ3, h11, h10, h19, h23,
    hM⟩ := hI
  obtain ⟨hlf, -, -, -, hlb, -, -⟩ := hE
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨hsl, hF0, hS0, hc0⟩ := id hM
  have hnm := hF0.1
  have hnM := hF0.2.1
  have x16 : (R .x10 + 16#64).toNat = (R .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have x8 : (R .x19 + 8#64).toNat = (R .x19).toNat + 8 := toNat_add_ofNat (by omega)
  have x8' : (R .x23 + 8#64).toNat = (R .x23).toNat + 8 := toNat_add_ofNat (by omega)
  have xm8 := Runtime.CloneT.toNat_add_neg (t := R .x10) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have hs1 := heap_store (a := R .x10 + 18446744073709551608#64) (v := M.getMem (R .x19)) hlim hM
    (by rw [xm8]; omega) (by rw [xm8]; omega)
  have hs2 := heap_store (a := R .x10) (v := M.getMem (R .x23)) hlim hs1.1 (by omega) (by rw [hs1.2]; omega)
  have hn : (plc fw bs).length = (regs .x14).toNat + (regs .x12).toNat := by rw [plc_length]; omega
  have hj : (regs .x14).toNat + (regs .x12).toNat - 1 - k < (plc fw bs).length := by omega
  have hszl : (sz fw bs).length = (plc fw bs).length := by rw [plc_length]; simp
  have hofl : (Model.stackOffsetsRust (sz fw bs)).1.length = (plc fw bs).length := by rw [rust_len, hszl]
  have hv1 : M.getMem (R .x19) =
      BitVec.ofNat 64 ((plc fw bs)[(regs .x14).toNat + (regs .x12).toNat - 1 - k]'hj).variableCount := by
    rw [plc_get, show R .x19 = P + BitVec.ofNat 64 (8 * ((regs .x14).toNat + (regs .x12).toNat - 1 - k)) from
      BitVec.eq_of_toNat_eq (by rw [h19, toNat_add_ofNat (by omega)]), hWP.2 _ (by rw [sizesW_eq]; simp; omega)]
    simp only [sizesW_eq, List.getElem_map]
  have hv2 : M.getMem (R .x23) = ((plc fw bs)[(regs .x14).toNat + (regs .x12).toNat - 1 - k]'hj).index := by
    rw [plc_get, show R .x23 = O + BitVec.ofNat 64 (8 * ((regs .x14).toNat + (regs .x12).toNat - 1 - k)) from
      BitVec.eq_of_toNat_eq (by rw [h23, toNat_add_ofNat (by omega)]), hWO.2 _ (by omega)]
  have hPl' := plW_push (a := R .x10 + 18446744073709551608#64) (b := R .x10)
    (p := (plc fw bs)[(regs .x14).toNat + (regs .x12).toNat - 1 - k]'hj) hPl
    (by rw [xm8, List.length_take]; omega) (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
  rw [← List.take_succ_eq_append_getElem hj, ← hv1, ← hv2] at hPl'
  have hap : ∀ (X : Word) (l : List Word), X.toNat + 8 * l.length ≤ (R .x20).toNat →
      WordsAt M X l → WordsAt ((M.setMem (R .x10 + 18446744073709551608#64) (M.getMem (R .x19))).setMem (R .x10)
        (M.getMem (R .x23))) X l := fun X l hX h =>
    Multilinear.StackOffsetsW.wordsAt_apart (Multilinear.StackOffsetsW.wordsAt_apart h
      (.inr (.inr (by rw [xm8]; omega)))) (.inr (.inr (by omega)))
  have hWP' := hap P _ (by rw [sizesW_eq, List.length_map, hszl, hn]; omega) hWP
  have hWO' := hap O _ (by rw [hofl, hn]; omega) hWO
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 hsv))
  clear hsl hF0
  rv_introT hR
  rv_symT hp stop [170, 190] with [hL] using [hass]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [x16]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, hn30, by omega, hP1, hP8, ?_, hO1, hO8, ?_,
      hQ1, hQ2, hQ8, ?_, h11, ?_, ?_, ?_, hs2.1⟩, hWP', hWO', hPQ, hOQ, ?_, ?_⟩ <;> try simp only [Tactic.rf]
    · rw [hs2.2, hs1.2]; exact hP2
    · rw [hs2.2, hs1.2]; exact hO2
    · rw [hs2.2, hs1.2]; exact hQ3
    · rw [x16]; omega
    · rw [x8]; omega
    · rw [x8']; omega
    · rw [show (regs .x14).toNat + (regs .x12).toNat - 1 - (k - 1) =
        (regs .x14).toNat + (regs .x12).toNat - 1 - k + 1 by omega]; exact hPl'
    · exact hx22
  · have hk0 : k = 0 := by
      have := congrArg BitVec.toNat hc_1; rw [x16] at this; omega
    have hle := BitVec.le_def.1 hc
    refine h190 _ _ ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, h18, hn30, hle, .inr ⟨hQ1, hQ2, hQ8, ?_⟩, hs2.1⟩, ?_, ?_⟩ <;>
      simp only [Tactic.rf]
    · rw [hs2.2, hs1.2]; exact hQ3
    · rw [show (regs .x14).toNat + (regs .x12).toNat - 1 - k + 1 = (plc fw bs).length by omega,
        List.take_length] at hPl'
      exact hPl'
    · exact hx22

/-- A word list below `NEXT` kept by a callee's frame with nothing out. -/
theorem wordsAt_below {env : Env} {M X : MachineState} {top P : Word} {l : List Word}
    (hF : env.Frame top Tactic.F M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hP : l.length = 0 ∨ P.toNat + 8 * l.length ≤ (env.next M).toNat) (h : WordsAt M P l) : WordsAt X P l := by
  refine ⟨h.1, fun k hk => ?_⟩
  have h1 := h.1
  rw [hF.getMem_below_next hnx (by rw [toNat_add_ofNat (by omega)]; omega) id]
  exact h.2 k hk

set_option rv_sym.heap true in
/-- **From the label 73**: the placements' block (`alloc`), then the second loop, or none; the log into `x22`. -/
theorem at146F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needA needH needS : Nat}
    (hal : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Aborts env p L.handleError.idx needH) (hass : Aborts env p L.assertFailed.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fw : List Nat} {bs : List BusBlock} (hE : Ent env m regs fw bs)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hnA : env.stackLimit.toNat + 112 + needA ≤ top.toNat) (hnH : env.stackLimit.toNat + 112 + needH ≤ top.toNat)
    (_hnS : env.stackLimit.toNat + 112 + needS ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h190 : ∀ R M, Inv95F env m top ret regs fw bs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, ret, top⟩ :: rest, R, M⟩)
    (hl2 : ∀ P O k R M, L2F env m top ret regs fw bs P O k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 170, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv73F env m top ret regs fw bs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIF
  obtain ⟨hI, hWs, hO, hlog⟩ := hIF
  obtain ⟨hR2, hR8, hR9, hsv, h18, hn30, hP, hM⟩ := hI
  obtain ⟨hlf, -, -, -, hlb, -, -⟩ := hE
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨hsl, hF0, hS0, hc0⟩ := id hM
  have hnm := hF0.1
  have hnM := hF0.2.1
  have hs4 : (R .x18 <<< 4).toNat = 16 * (R .x18).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hn : (plc fw bs).length = (regs .x14).toNat + (regs .x12).toNat := by rw [plc_length]; omega
  have hszl : (sizesW fw bs).length = (regs .x14).toNat + (regs .x12).toNat := by simp; omega
  have hofl : (Model.stackOffsetsRust (sz fw bs)).1.length = (regs .x14).toNat + (regs .x12).toNat := by
    rw [rust_len]; simp; omega
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 hsv))
  rv_introT hR
  rv_symT hp stop [170, 190] with [hL] using [hal, hhe, hass]
  · have hn0 : (regs .x14).toNat + (regs .x12).toNat = 0 := by rw [← h18, hc_1]; rfl
    refine h190 _ _ ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, ?_, hn30, BitVec.le_def.1 hc, .inl hn0, hM⟩, ?_, ?_⟩ <;>
      simp only [Tactic.rf]
    · rw [hn0]; rfl
    · exact ⟨by rw [hn, hn0]; exact BitVec.isLt _, fun j hj => absurd hj (by omega)⟩
    · exact hlog
  · have hn0 : (R .x18).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    obtain ⟨hP1, hP8, hP2, hO1, hO8, hO2⟩ := hP.resolve_left (by omega)
    have hM2 := memOk_call hlim hM hret2_14 hret2_15 hret2_19 fun a h => h.elim
    have hn2 := hret2_14.1
    have hE2 := hret2_14.2.1
    rw [hs4] at hret2_18
    have e8 : (r2 .x10 + 8#64).toNat = (r2 .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e8s : (r2 .x10 + 8#64 + R .x18 <<< 4).toNat = (r2 .x10).toNat + 8 + 16 * (R .x18).toNat := by
      rw [BitVec.toNat_add, e8, hs4]; omega
    refine hl2 (R .x19) (M.getMem (top + 18446744073709551512#64)) ((R .x18).toNat - 1) _ _
      ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, hn30, by omega, hP1, hP8, by omega, hO1, hO8, by omega, ?_, ?_, hret2_17,
        ?_, ?_, ?_, ?_, ?_, hM2⟩, wordsAt_below hret2_14 hnM (.inr (by omega)) hWs,
        wordsAt_below hret2_14 hnM (.inr (by omega)) hO, ?_, ?_, ?_, ?_⟩ <;> simp only [Tactic.rf]
    · omega
    · omega
    · omega
    · rw [e8s]; omega
    · rw [e8]; omega
    · omega
    · omega
    · omega
    · omega
    · rw [show (regs .x14).toNat + (regs .x12).toNat - 1 - ((R .x18).toNat - 1) = 0 by omega, List.take_zero]
      exact ⟨by simpa using BitVec.isLt _, fun j hj => absurd hj (by simp)⟩
    · exact hlog

/-- Placements below `NEXT` kept by a callee's frame, apart from what it may write. -/
theorem plW_keep {env : Env} {M X : MachineState} {top Q : Word} {out : Word → Prop} {ps : List Model.PlacementRust}
    (hF : env.Frame top out M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hQ : ps.length = 0 ∨ Q.toNat + 16 * ps.length ≤ (env.next M).toNat)
    (hout : ∀ a : Word, Q.toNat ≤ a.toNat → a.toNat < Q.toNat + 16 * ps.length → ¬ out a) (h : PlW M Q ps) :
    PlW X Q ps := by
  refine ⟨h.1, fun j hj => ?_⟩
  have h1 := h.1
  have e0 : (Q + BitVec.ofNat 64 (16 * j)).toNat = Q.toNat + 16 * j := toNat_add_ofNat (by omega)
  have e8 : (Q + BitVec.ofNat 64 (16 * j + 8)).toNat = Q.toNat + 16 * j + 8 := toNat_add_ofNat (by omega)
  rw [hF.getMem_below_next hnx (by rw [e0]; omega) (hout _ (by rw [e0]; omega) (by rw [e0]; omega)),
    hF.getMem_below_next hnx (by rw [e8]; omega) (hout _ (by rw [e8]; omega) (by rw [e8]; omega))]
  exact h.2 j hj

/-- The label 107 with every placement in `Q` (`x20`), the log in `x22`. -/
def Inv107F (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (fw : List Nat) (bs : List BusBlock)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Inv107 env m top ret regs R M ∧ PlW M (R .x20) (plc fw bs) ∧ R .x22 = BitVec.ofNat 64 (dep fw bs)

set_option rv_sym.heap true in
/-- **From the label 95**: the blocks' placements' block (`alloc`), or none; the placements kept. -/
theorem at190F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needA needH : Nat}
    (hal : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fw : List Nat} {bs : List BusBlock} (hE : Ent env m regs fw bs)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hnA : env.stackLimit.toNat + 112 + needA ≤ top.toNat) (hnH : env.stackLimit.toNat + 112 + needH ≤ top.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h214 : ∀ R M, Inv107F env m top ret regs fw bs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 214, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv95F env m top ret regs fw bs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIF
  obtain ⟨hI, hPl, hx22⟩ := hIF
  obtain ⟨hR2, hR8, hR9, hsv, h18, h21, hn30, hle, hQ, hM⟩ := hI
  obtain ⟨hlf, -, -, -, hlb, -, -⟩ := hE
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨hsl, hF0, hS0, hc0⟩ := id hM
  have hnm := hF0.1
  have hnM := hF0.2.1
  have hsub : R .x18 - regs .x12 = regs .x14 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by omega))]; omega)
  have hs4 : (regs .x14 <<< 4).toNat = 16 * (regs .x14).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hn : (plc fw bs).length = (regs .x14).toNat + (regs .x12).toNat := by rw [plc_length]; omega
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 hsv))
  rv_introT hR
  rv_symT hp stop [214] with [hL] using [hal, hhe]
  · rw [hsub, hs4]; omega
  · rw [hsub, hs4] at hret1_18
    have hM1 := memOk_call hlim hM hret1_14 hret1_15 hret1_19 fun a h => h.elim
    have hn1 := hret1_14.1
    have hPl1 := plW_keep hret1_14 hnM (by rw [hn]; rcases hQ with h | ⟨-, -, -, h⟩ <;> omega)
      (fun _ _ _ h => h) hPl
    refine h214 _ _ ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, hsub, hsub, ?_, h21, hn30, ?_, ?_, hret1_17, hM1⟩, hPl1, ?_⟩ <;>
      simp only [Tactic.rf]
    · rw [hsub, hs4]
    · exact hQ.imp_right fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by omega⟩
    · rcases Nat.eq_zero_or_pos (regs .x14).toNat with h0 | h0
      · exact .inl h0
      · obtain ⟨h1, h2, h3, h4⟩ := hQ.resolve_left (by omega)
        exact .inr ⟨by omega, by omega, hret1_17, by omega⟩
    · exact hx22
  · have h0 : regs .x14 = 0#64 := by rw [← hsub, hc]; simp
    refine h214 _ _ ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, hsub, ?_, ?_, h21, hn30, hQ, .inl ?_, ?_, hM⟩, hPl, ?_⟩ <;>
      try simp only [Tactic.rf]
    · rw [h0]
    · rw [hsub, hs4]
    · rw [h0]; rfl
    · rfl
    · exact hx22

/-- The label 113 with the framework's placements in `Q` (`x20`), the blocks' in `T` (`x18`), the log in `x22`. -/
def Inv113F (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (fw : List Nat) (bs : List BusBlock)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Inv113 env m top ret regs R M ∧ PlW M (R .x20) ((plc fw bs).take fw.length) ∧
    PlW M (R .x18) ((plc fw bs).drop fw.length) ∧ R .x22 = BitVec.ofNat 64 (dep fw bs)

set_option rv_sym.heap true in
/-- **From the label 107**: the blocks' placements copied into their block (`memcpy`), as placements. -/
theorem at214F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needM : Nat} (hcp : MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fw : List Nat} {bs : List BusBlock} (hE : Ent env m regs fw bs)
    (hnM : env.stackLimit.toNat + 112 + needM ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h226 : ∀ R M, Inv113F env m top ret regs fw bs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 226, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv107F env m top ret regs fw bs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 214, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIF
  obtain ⟨hI, hPl, hx22⟩ := hIF
  obtain ⟨hR2, hR8, hR9, hsv, hR23, hR24, h19, h21, hn30, hQ, hT, hT8, hM⟩ := hI
  obtain ⟨hlf, -, -, -, hlb, -, -⟩ := hE
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have e112 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  obtain ⟨hsl, hF0, hS0, hc0⟩ := id hM
  have hnm := hF0.1
  have hnM := hF0.2.1
  have hn : (plc fw bs).length = (regs .x14).toNat + (regs .x12).toNat := by rw [plc_length]; omega
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR23 (And.intro hR24 hsv))))
  rv_introT hR
  have hs4 : (regs .x12 <<< 4).toNat = 16 * (regs .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hsrc := (R .x20 + regs .x12 <<< 4).isLt
  have hQT : (regs .x14).toNat = 0 ∨ (0 < (regs .x14).toNat ∧
      (R .x20 + regs .x12 <<< 4).toNat = (R .x20).toNat + 16 * (regs .x12).toNat ∧
      0x10000000 ≤ (R .x20).toNat ∧ (R .x20).toNat + 16 * ((regs .x14).toNat + (regs .x12).toNat) ≤ (R .x18).toNat ∧
      (env.next m).toNat ≤ (R .x18).toNat ∧ (R .x18).toNat + 16 * (regs .x14).toNat ≤ (env.next M).toNat) := by
    rcases Nat.eq_zero_or_pos (regs .x14).toNat with h0 | h0
    · exact .inl h0
    · obtain ⟨h1, -, -, h4⟩ := hQ.resolve_left (by omega)
      obtain ⟨t1, t2, -, t4⟩ := hT.resolve_left (by omega)
      exact .inr ⟨h0, by rw [BitVec.toNat_add, hs4]; omega, h1, t1, t2, t4⟩
  have hdl : ((plc fw bs).drop fw.length).length = (regs .x14).toNat := by rw [List.length_drop]; omega
  have htl : ((plc fw bs).take fw.length).length = (regs .x12).toNat := by rw [List.length_take]; omega
  rv_symT hp stop [226] with [hL] using [hcp]
  · rcases hQT with h0 | ⟨-, e, q1, q2, q3, q4⟩
    · exact .inl (by omega)
    · refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), by rw [inWindow_iff, e]; omega, .inl ?_⟩
      show (R .x20 + regs .x12 <<< 4).toNat + _ ≤ _
      rw [e]; omega
  · have hM1 := memOk_call hlim hM hret1_14 hret1_15 hret1_19 fun b hb => .inl (by
      have := Runtime.VecHdrT.copyOut_in (P := R .x18) (by exact rfl) (by exact h19) hT8 hb
      have := hret1_14.1
      rcases hQT with h0 | ⟨-, -, -, -, q3, q4⟩
      · omega
      · omega)
    have hn1 := hret1_14.1
    have hTk : PlW m1 (R .x18) ((plc fw bs).drop fw.length) := by
      rcases hQT with h0 | ⟨hb0, e, q1, q2, q3, q4⟩
      · exact ⟨by rw [hdl, h0]; simpa using BitVec.isLt _, fun j hj => absurd hj (by omega)⟩
      · have hQ8 : (R .x20).toNat % 8 = 0 := (hQ.resolve_left (by omega)).2.2.1
        have hd := plW_drop fw.length hPl
        rw [show R .x20 + BitVec.ofNat 64 (16 * fw.length) = R .x20 + regs .x12 <<< 4 from
          BitVec.eq_of_toNat_eq (by rw [e, toNat_add_ofNat (by omega)]; omega)] at hd
        exact plW_copy hT8 (by rw [e]; omega) (by rw [hdl]; omega) hd
          fun k hk => hret1_17 k (by rw [h19]; omega)
    have hQk : PlW m1 (R .x20) ((plc fw bs).take fw.length) := by
      refine plW_keep hret1_14 hnM ?_ (fun b hb1 hb2 hb => ?_) (plW_take _ hPl)
      · rw [htl]; rcases hQ with h | ⟨-, -, -, h⟩ <;> omega
      · have := Runtime.VecHdrT.copyOut_in (P := R .x18) (by exact rfl) (by exact h19) hT8 hb
        rw [htl] at hb2
        rcases hQT with h0 | ⟨-, -, -, q2, -, -⟩
        · omega
        · omega
    refine h226 _ _ ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, h21, hn30, ?_, ?_, hM1⟩, hQk, hTk, ?_⟩ <;>
      simp only [Tactic.rf]
    · exact hQ.imp_right fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by omega⟩
    · rcases hT with h0 | ⟨-, h2, h3, h4⟩
      · exact .inl h0
      · exact .inr ⟨by omega, h2, h3, by omega⟩
    · exact hx22

/-- **The functional postcondition**: `BusLayoutT`'s, the framework's placements, the blocks' and the depth of
    `Model.busLayoutRust`. -/
def PostF (env : Env) (fw : List Nat) (bs : List BusBlock) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ PlW m' (vecPtr m' (regs .x10)) (Model.busLayoutRust fw bs).framework ∧
    PlW m' (vecPtr m' (regs .x10 + 24#64)) (Model.busLayoutRust fw bs).tables ∧
    m'.getMem (regs .x10 + 48#64) = BitVec.ofNat 64 (Model.busLayoutRust fw bs).depth

/-- **The result's seven stores** over the placements' blocks: `BusLayoutT.fin`'s facts, the placements and the
    depth read back. -/
theorem resF {env : Env} {m M : MachineState} {top ret : Word} {regs R : Reg → Word} {fw : List Nat}
    {bs : List BusBlock} (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) (hW : Windows env top m)
    (hown : env.Owned m top (regs .x10) 56) (hwin : InWin env (regs .x10) 56) (hal : (regs .x10).toNat % 8 = 0)
    (hM : MemOk env m top ret regs M) (h21 : (R .x21).toNat = (regs .x14).toNat + (regs .x12).toNat)
    (hn30 : (regs .x14).toNat + (regs .x12).toNat < 2 ^ 30)
    (hQ : (regs .x14).toNat + (regs .x12).toNat = 0 ∨ (0x10000000 ≤ (R .x20).toNat ∧
      (env.next m).toNat ≤ (R .x20).toNat ∧ (R .x20).toNat % 8 = 0 ∧
      (R .x20).toNat + 16 * ((regs .x14).toNat + (regs .x12).toNat) ≤ (env.next M).toNat))
    (hT : (regs .x14).toNat = 0 ∨ (0x10000000 ≤ (R .x18).toNat ∧ (env.next m).toNat ≤ (R .x18).toNat ∧
      (R .x18).toNat % 8 = 0 ∧ (R .x18).toNat + 16 * (regs .x14).toNat ≤ (env.next M).toNat))
    (hPQ : PlW M (R .x20) ((plc fw bs).take fw.length)) (hPT : PlW M (R .x18) ((plc fw bs).drop fw.length))
    (hlf : fw.length = (regs .x12).toNat) (hlb : bs.length = (regs .x14).toNat) (v : Word) :
    let X := res M (regs .x10) (R .x18) (regs .x14) v (R .x21) (R .x20) (regs .x12) (regs .x14)
    env.Frame top (Spec.Whir.SretOut 56 regs m) m X ∧ env.Static X ∧
    BufT env X (X.getMem (rvCapAt (regs .x10))) (X.getMem (rvPtrAt (regs .x10))) 16 ∧
    (X.getMem (rvCapAt (regs .x10))).toNat * 16 < 2 ^ 63 ∧
    ((regs .x12).toNat = 0 ∨ env.Fresh m X (R .x20) ((regs .x12).toNat * 16)) ∧
    BufT env X (X.getMem (rvCapAt (regs .x10 + 24#64))) (X.getMem (rvPtrAt (regs .x10 + 24#64))) 16 ∧
    (X.getMem (rvCapAt (regs .x10 + 24#64))).toNat * 16 < 2 ^ 63 ∧
    ((regs .x14).toNat = 0 ∨ env.Fresh m X (R .x18) ((regs .x14).toNat * 16)) ∧
    PlW X (R .x20) (Model.busLayoutRust fw bs).framework ∧ PlW X (R .x18) (Model.busLayoutRust fw bs).tables ∧
    X.getMem (regs .x10 + 48#64) = v ∧ vecPtr X (regs .x10) = R .x20 ∧ vecPtr X (regs .x10 + 24#64) = R .x18 := by
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hwin' := hwin
  unfold InWin at hwin'
  have h56 := hown.2
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  intro X
  obtain ⟨-, f, t, -, n, r0, r8, r16, r24, r32, r40⟩ := res_ok (v32 := R .x18) (v40 := regs .x14) (v48 := v)
    (v0 := R .x21) (v8 := R .x20) (v16 := regs .x12) (v24 := regs .x14) hlim rfl hown hwin hal hM
  have p32 : regs .x10 + 24#64 + 8#64 = regs .x10 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have p40 : regs .x10 + 24#64 + 16#64 = regs .x10 + 40#64 := by rw [BitVec.add_assoc]; rfl
  have e : ∀ k, k ≤ 48 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := e 24 (by omega)
  obtain ⟨v1, l1, q1⟩ := vecT_of (env := env) (Runtime.MemsetT.InWin.sub hwin (Nat.le_refl _) (by omega)) hal r0 r8 r16
    (by omega) (by omega) (by
      rcases hQ with h0 | ⟨h1, -, h3, h4⟩
      · exact .inl (by omega)
      · exact .inr ⟨h1, by rw [n]; omega, h3⟩)
  obtain ⟨v2, l2, q2⟩ := vecT_of (env := env) (c := regs .x14) (P := R .x18) (l := regs .x14)
    (Runtime.MemsetT.InWin.sub hwin (by omega) (by omega)) (by omega) r24 (by rw [p32, r32]) (by rw [p40, r40])
    (Nat.le_refl _) (by omega) (hT.imp_right fun ⟨h1, _, h3, h4⟩ => ⟨h1, by rw [n]; omega, h3⟩)
  have hsep : ∀ c, c ≤ 48 → ∀ (B : Word) (l : Nat), l = 0 ∨ ((env.next m).toNat ≤ B.toNat ∧
      B.toNat + 16 * l ≤ (env.next M).toNat) →
      l = 0 ∨ (regs .x10 + BitVec.ofNat 64 c).toNat + 8 ≤ B.toNat ∨
        B.toNat + 16 * l ≤ (regs .x10 + BitVec.ofNat 64 c).toNat := fun c hc B l hB => by
    rw [e c hc]; rcases hB with h | ⟨h1, h3⟩
    · exact .inl h
    · rcases hown.1 with h | h <;> omega
  have hap : ∀ (B : Word) (ps : List Model.PlacementRust), (ps.length = 0 ∨ ((env.next m).toNat ≤ B.toNat ∧
      B.toNat + 16 * ps.length ≤ (env.next M).toNat)) → PlW M B ps → PlW X B ps := fun B ps hB h => by
    simp only [X, res]
    refine plW_apart (plW_apart (plW_apart (plW_apart (plW_apart (plW_apart (plW_apart h ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact hsep 32 (by omega) B _ hB
    · exact hsep 40 (by omega) B _ hB
    · exact hsep 48 (by omega) B _ hB
    · simpa using hsep 0 (by omega) B _ hB
    · exact hsep 8 (by omega) B _ hB
    · exact hsep 16 (by omega) B _ hB
    · exact hsep 24 (by omega) B _ hB
  have htl : ((plc fw bs).take fw.length).length = (regs .x12).toNat := by
    rw [List.length_take, plc_length]; omega
  have hdl : ((plc fw bs).drop fw.length).length = (regs .x14).toNat := by
    rw [List.length_drop, plc_length]; omega
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  refine ⟨f, t, v1.2.1.2.2.1, v1.2.1.2.2.2, ?_, v2.2.1.2.2.1, v2.2.1.2.2.2, ?_, ?_, ?_, ?_, q1, q2⟩
  · rcases Nat.eq_zero_or_pos (regs .x12).toNat with h0 | h0
    · exact .inl h0
    · obtain ⟨-, h2, -, h4⟩ := hQ.resolve_left (by omega)
      exact .inr ⟨h2, by rw [n]; omega⟩
  · rcases hT with h0 | ⟨-, h2, -, h4⟩
    · exact .inl h0
    · exact .inr ⟨h2, by rw [n]; omega⟩
  · show PlW X (R .x20) ((plc fw bs).take fw.length)
    refine hap _ _ ?_ hPQ
    rw [htl]; rcases hQ with h0 | ⟨-, h2, -, h4⟩
    · exact .inl (by omega)
    · exact Or.elim (Nat.eq_zero_or_pos (regs .x12).toNat) .inl fun _ => .inr ⟨h2, by omega⟩
  · show PlW X (R .x18) ((plc fw bs).drop fw.length)
    refine hap _ _ ?_ hPT
    rw [hdl]; rcases hT with h0 | ⟨-, h2, -, h4⟩
    · exact .inl h0
    · exact .inr ⟨h2, by omega⟩
  · simp only [X, res]
    rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [e 24 (by omega), e 48 (by omega)]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e 16 (by omega), e 48 (by omega)]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e 8 (by omega), e 48 (by omega)]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [e 48 (by omega)]; omega)), MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **The return**, from the label 113: the result's seven words, the saved registers. -/
theorem finF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fw : List Nat} {bs : List BusBlock} (hE : Ent env m regs fw bs)
    (hk : ∀ r' m', HoldsT.post env (PostF env fw bs) (Spec.Whir.SretOut 56) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) :
    ∀ R M, Inv113F env m top ret regs fw bs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 226, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIF
  obtain ⟨hI, hPQ, hPT, hx22⟩ := hIF
  obtain ⟨hR2, hR8, hR9, hsv, hR23, hR24, h21, hn30, hQ, hT, hM⟩ := hI
  obtain ⟨hown, hwin, hal, -, -⟩ := hpre
  obtain ⟨hlf, -, -, -, hlb, -, -⟩ := hE
  rw [h2] at hown
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hwin' := hwin
  unfold InWin at hwin'
  have h56 := hown.2
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have hq := fun v => resF (fw := fw) (bs := bs) hlim hW hown hwin hal hM h21 hn30 hQ hT hPQ hPT hlf hlb v
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR23 (And.intro hR24 hsv))))
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hM.1
  have hc0 := hM.2.2.2
  have hsep : (regs .x10).toNat + 56 ≤ top.toNat - 80 ∨ top.toNat ≤ (regs .x10).toNat := by
    rcases hown.1 with h3 | h3 <;> omega
  have hdep : R .x22 = BitVec.ofNat 64 (Model.busLayoutRust fw bs).depth := hx22
  clear hM hQ hT hPQ hPT hx22
  rv_introT hR
  rv_symT hp with [_hL]
  · exact (hq (R .x22)).1
  · exact (hq (R .x22)).2.1
  · exact (hq (R .x22)).2.2.1
  · exact (hq (R .x22)).2.2.2.1
  · exact (hq (R .x22)).2.2.2.2.1
  · exact (hq (R .x22)).2.2.2.2.2.1
  · exact (hq (R .x22)).2.2.2.2.2.2.1
  · exact (hq (R .x22)).2.2.2.2.2.2.2.1
  · exact (hq (R .x22)).2.2.2.2.2.2.2.2.1.1
  · rw [(hq (R .x22)).2.2.2.2.2.2.2.2.2.2.2.1]; exact (hq (R .x22)).2.2.2.2.2.2.2.2.1.2
  · exact (hq (R .x22)).2.2.2.2.2.2.2.2.2.1.1
  · rw [(hq (R .x22)).2.2.2.2.2.2.2.2.2.2.2.2]; exact (hq (R .x22)).2.2.2.2.2.2.2.2.2.1.2

end Rv64mc.Proof.Bus.BusLayoutW
