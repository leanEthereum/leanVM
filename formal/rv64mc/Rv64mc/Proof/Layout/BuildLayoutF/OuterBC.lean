/-
  Rv64mc.Proof.Layout.BuildLayoutF.OuterBC

  `build_layout`'s outer loop from `pull`'s `extend_trusted`'s return with the values (pc 514): `count_columns` of
  the table's tag, its slice table `k`'s count columns (`CountColumnsWinT`'s postcondition, `CountColumnsPost`), and
  `reserve(count, n)`, to the inner loop's head (`IIF k n 0`, pc 544) or, with no count columns, label 208 (`P208F`,
  pc 416). The values (`BV`: `log_bytecode`, the three vectors holding `midOf rows k`, the height and the row in the
  frame) are kept by `count_columns` (`BV.keep`) and by `reserve`, which may move `count`'s blocks into a fresh
  buffer (`rs_vals`). The calls are sealed as `BuildLayoutT.OuterC`'s with the values (`cc_sealedF`, `rs_sealedF`).

  ## Main definitions

  * `BV`, `CPreF`, `CcPostF`, `RsPostF`

  ## Main results

  * `cc_eq`, `BV.keep`, `rs_vals`, `cc_sealedF`, `rs_sealedF`, `pcF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.OuterBSt

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT (SF SFc TB Kb InB Off3 VI hP hQ hC CPre CcPost RsPost sf_call rs_post up1)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Layout.ExtendTrustedT (bufHi)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Spec.Layout.Table (CountColumnsPost)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

theorem cc_eq {k : Nat} (hk : k < 6) : countColumnsRust.getD k [] = (tablesRust.getD k default).countColumns := by
  unfold TableRust.countColumns; rw [opcode_eq k hk]

/-- **The values from pc 514 to the inner loop**: `log_bytecode`, the three vectors holding `midOf rows k`, the
    height and the row in the frame. -/
def BV (env : Env) (top : Word) (bc : BytecodeRust) (rows : List (BitVec 64)) (k : Nat) (MT M : MachineState) :
    Prop :=
  M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 (lbOf bc.len) ∧
    V3F env (env.next MT).toNat M (hP top) (hQ top) (hC top) (midOf rows k) ∧ SW top rows k M

/-- **`BV` kept** by a memory agreeing below `NEXT` and on the frame, `NEXT` no lower. -/
theorem BV.keep {top ret : Word} {regs : Reg → Word} {m MT M X : MachineState} {B hc hp hl : Word}
    {bc : BytecodeRust} {rows : List (BitVec 64)} {k : Nat} (h : BV env top bc rows k MT M)
    (hS : SF env top ret regs m MT B hc hp hl M) (hK : Kb (env.next M).toNat M X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hfr : ∀ c : Word, 18446744073709551072 ≤ c.toNat → X.getMem (top + c) = M.getMem (top + c)) :
    BV env top bc rows k MT X := by
  obtain ⟨hlb, ⟨vP, vQ, vC⟩, s1, s2⟩ := h
  obtain ⟨⟨cP, pP, lP⟩, ⟨cQ, pQ, lQ⟩, ⟨cC, pC, lC⟩⟩ := hdr_eq (M := M) (M' := X) fun c h1 _ => hfr c h1
  obtain ⟨-, -, -, -, -, iP, iQ, iC, -⟩ := hS
  exact ⟨(hfr _ (by decide)).trans hlb, ⟨vP.keepK iP hK hn cP pP cQ pQ cC pC pP lP,
    vQ.keepK iQ hK hn cP pP cQ pQ cC pC pQ lQ, vC.keepK iC hK hn cP pP cQ pQ cC pC pC lC⟩,
    (hfr _ (by decide)).trans s1, (hfr _ (by decide)).trans s2⟩

/-- **`BV` after `reserve(count, n)`**: kept below `NEXT` and on the frame but `count`'s capacity and pointer;
    `count`'s blocks, if its buffer grew, copied into the fresh one. -/
theorem rs_vals {M X MT : MachineState} {top ret : Word} {regs r r' : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {bc : BytecodeRust} {rows : List (BitVec 64)} {k : Nat}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hS : SF env top ret regs m MT B hc hp hl M) (r10 : r .x10 = hC top)
    (hF : env.Frame (top + 18446744073709551072#64) (GrowOut r M) M X) (hR : ReservePost env 48 r M r' X)
    (hV' : VecT env X (hC top) 48) (hB : BV env top bc rows k MT M) : BV env top bc rows k MT X := by
  have hM := hS.1
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
  have q8 : (hC top + 8#64).toNat = top.toNat - 400 := by rw [toNat_add_ofNat (by omega), qC]; omega
  have hO : ∀ a, GrowOut r M a → (hC top).toNat ≤ a.toNat ∧ a.toNat < (hC top).toNat + 24 := fun a ho => by
    unfold GrowOut at ho; rw [r10, rvCapAt_eq, rvPtrAt_eq] at ho
    rcases ho with rfl | rfl <;> omega
  have hag : Kb (env.next M).toNat M X := fun x hx => hF.2.2 x fun hw => by
    rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | h1
    · omega
    · omega
    · subst h1; omega
    · have := hO x h1; omega
  have hrd : ∀ c : Word, 18446744073709551072 ≤ c.toNat → ¬ GrowOut r M (top + c) →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => hF.2.2 _ fun hw => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    have := hF.2.1
    rcases hw with ⟨-, h3⟩ | ⟨-, h3⟩ | h3 | h3
    · omega
    · omega
    · rw [h3] at e; omega
    · exact h2 h3
  have hgo : ∀ c : Word, 18446744073709551072 ≤ c.toNat → (c.toNat < 18446744073709551208 ∨
      18446744073709551224 ≤ c.toNat) → ¬ GrowOut r M (top + c) := fun c h1 h2 ho => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
    unfold GrowOut at ho; rw [r10, rvCapAt_eq, rvPtrAt_eq] at ho
    rcases ho with h | h <;> have h' := congrArg BitVec.toNat h
    · rw [e, qC] at h'; omega
    · rw [e, q8] at h'; omega
  obtain ⟨hlen, hfit, hgrow⟩ := hR
  rw [r10] at hlen hfit hgrow
  have hn := hF.1
  have vCi := hS.2.2.2.2.2.2.2.1
  by_cases hfi : (r .x11).toNat ≤ (vecCap M (hC top)).toNat - (vecLen M (hC top)).toNat
  · obtain ⟨e1, e2⟩ := hfit hfi
    refine hB.keep hS hag hn fun c h1 => ?_
    by_cases ho : GrowOut r M (top + c)
    · unfold GrowOut at ho; rw [r10, rvCapAt_eq, rvPtrAt_eq] at ho
      rcases ho with h | h <;> rw [h]
      · rw [← vecCap_eq, ← vecCap_eq]; exact e1
      · exact e2
    · exact hrd c h1 ho
  have hrd' : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551208 →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => hrd c h1 (hgo c h1 (.inl h2))
  have a8 : ∀ c d : Word, top + c + d = top + (c + d) := fun c d => BitVec.add_assoc _ _ _
  have cP : vecCap X (hP top) = vecCap M (hP top) := by rw [vecCap_eq, vecCap_eq]; exact hrd' _ (by decide) (by decide)
  have pP : vecPtr X (hP top) = vecPtr M (hP top) := by
    rw [vecPtr_eq, vecPtr_eq, a8]; exact hrd' _ (by decide) (by decide)
  have lP : vecLen X (hP top) = vecLen M (hP top) := by
    rw [vecLen_eq, vecLen_eq, a8]; exact hrd' _ (by decide) (by decide)
  have cQ : vecCap X (hQ top) = vecCap M (hQ top) := by rw [vecCap_eq, vecCap_eq]; exact hrd' _ (by decide) (by decide)
  have pQ : vecPtr X (hQ top) = vecPtr M (hQ top) := by
    rw [vecPtr_eq, vecPtr_eq, a8]; exact hrd' _ (by decide) (by decide)
  have lQ : vecLen X (hQ top) = vecLen M (hQ top) := by
    rw [vecLen_eq, vecLen_eq, a8]; exact hrd' _ (by decide) (by decide)
  obtain ⟨g0, ⟨gf1, gf2⟩, gb⟩ := hgrow hfi
  simp only [rvCapAt_eq, rvPtrAt_eq] at g0 gf1 gf2 gb
  rw [← vecPtr_eq] at gf1 gf2 gb
  rw [← vecCap_eq] at g0 gf2 gb
  have hoff : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M (hP top) (hQ top) (hC top) x →
      Off3 X (hP top) (hQ top) (hC top) x := fun x hx ⟨o1, o2, _⟩ =>
    ⟨by rw [InB.congr cP pP]; exact o1, by rw [InB.congr cQ pQ]; exact o2, fun ⟨h1, _⟩ => by omega⟩
  obtain ⟨hlb, ⟨vP, vQ, vC⟩, s1, s2⟩ := hB
  obtain ⟨-, -, -, -, -, iP, iQ, iC, -⟩ := hS
  have cell : ∀ {h : Word} {n : Nat}, VI env (env.next MT).toNat M (hP top) (hQ top) (hC top) h n →
      vecPtr X h = vecPtr M h → ∀ j, j < n → ∀ o, o < 6 →
        X.getMem (vecPtr X h + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 (8 * o)) =
          M.getMem (vecPtr M h + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 (8 * o)) := by
    intro h n hv hp j hj o ho
    rw [hp]
    obtain ⟨e, hlt⟩ := VI.word_lt (j := j) hv hj ho
    exact hag _ (by rw [e]; exact hlt)
  refine ⟨(hrd' _ (by decide) (by decide)).trans hlb,
    ⟨⟨by rw [lP]; exact vP.1, VB.move vP.2 (fun j hj o ho => cell iP pP j (by rw [vP.1]; exact hj) o ho)
      (fun x hx _ => hag x hx) hn hoff⟩,
    ⟨by rw [lQ]; exact vQ.1, VB.move vQ.2 (fun j hj o ho => cell iQ pQ j (by rw [vQ.1]; exact hj) o ho)
      (fun x hx _ => hag x hx) hn hoff⟩,
    ⟨by rw [hlen]; exact vC.1, VB.move vC.2 (fun j hj o ho => ?_) (fun x hx _ => hag x hx) hn hoff⟩⟩,
    (hrd _ (by decide) (hgo _ (by decide) (.inr (by decide)))).trans s1,
    (hrd _ (by decide) (hgo _ (by decide) (.inr (by decide)))).trans s2⟩
  have hjc : j < (vecLen M (hC top)).toNat := by rw [vC.1]; exact hj
  have hcn := iC.2.1
  have hl := iC.1.2.2
  rcases iC.buf with h0 | ⟨b1, b2, b3⟩
  · omega
  have c18 : (vecPtr X (hC top)).toNat % 8 = 0 := by
    rcases PairFormT.vecT_bufCap hV' with h0 | ⟨-, -, c3⟩
    · omega
    · exact c3
  have hbig := (env.next X).isLt
  unfold bufHi at b2
  have ea : ∀ (P : Word) (c : Nat),
      P + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 (8 * c) = P + BitVec.ofNat 64 (48 * j + 8 * c) :=
    fun P c => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ea, ea]
  have hjo : 48 * j + 8 * o + 8 ≤ (vecCap M (hC top)).toNat * 48 := by omega
  exact ExtendTrustedT.word_of_grown gb b3 c18 (by omega)
    (by have := Nat.mul_le_mul_right 48 (show (vecCap M (hC top)).toNat ≤ (vecCap X (hC top)).toNat by omega); omega)
    hjo (by omega)

/-- At `count_columns`' and `reserve`'s calls, sealed: `CPre` and `BV`. -/
@[irreducible] def CPreF (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState) (B hc hp hl : Word)
    (bc : BytecodeRust) (rows : List (BitVec 64)) (k : Nat) (res : Bool) (r : Reg → Word) (M : MachineState) :
    Prop :=
  CPre env top ret regs m MT B hc hp hl res r M ∧ BV env top bc rows k MT M

/-- After `count_columns`, sealed: `CcPost`, `BV`, the slice the count columns of the table `a0` names. -/
@[irreducible] def CcPostF (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState)
    (B hc hp hl : Word) (bc : BytecodeRust) (rows : List (BitVec 64)) (k : Nat) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (X : MachineState) : Prop :=
  CcPost env top ret regs m MT B hc hp hl r M r' X ∧ BV env top bc rows k MT X ∧ CountColumnsPost env r M r' X

/-- After `reserve(count, n)`, sealed: `RsPost` and `BV`. -/
@[irreducible] def RsPostF (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState)
    (B hc hp hl : Word) (bc : BytecodeRust) (rows : List (BitVec 64)) (k : Nat) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (X : MachineState) : Prop :=
  RsPost env top ret regs m MT B hc hp hl r M r' X ∧ BV env top bc rows k MT X

theorem cc_sealedF {p : Lprog (Op Reg) Reg} {j needC : Nat} {ret top : Word} {regs : Reg → Word}
    {m MT : MachineState} {B hc hp hl : Word} {bc : BytecodeRust} {rows : List (BitVec 64)} {k : Nat}
    (hcc : CountColumnsWinT.SpecT env p j needC) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needC (CPreF env top ret regs m MT B hc hp hl bc rows k false)
      (CcPostF env top ret regs m MT B hc hp hl bc rows k) (Stop := AbortStop) := by
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', trivial, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  have hcp := hpre.1.2.2.2.2.1
  unfold CPreF at hcp
  obtain ⟨hcp, hB⟩ := hcp
  unfold CPre at hcp
  obtain ⟨r2, -, hS, hnm⟩ := hcp
  refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
  unfold CcPostF CcPost
  rw [← hpre.1.1.2, r2] at hf
  obtain ⟨hSX, rd⟩ := sf_call hlim htop hS hnm hf hc' hst fun _ h => h.elim
  have hlay := env.layout
  have hnx := hS.1.1.2.1
  have hK : Kb (env.next M').toNat M' m' := BuildLayoutT.Kb.frame hf (Nat.le_refl _) hnx fun a ho => ho.elim
  refine ⟨⟨hSX, hP'.2⟩, hB.keep hS hK hf.1 fun c h1 => rd _ ?_ id, hP'.1⟩
  have := c.isLt
  rw [BitVec.toNat_add]; omega

theorem rs_sealedF {p : Lprog (Op Reg) Reg} {j needR : Nat} {ret top : Word} {regs : Reg → Word}
    {m MT : MachineState} {B hc hp hl : Word} {bc : BytecodeRust} {rows : List (BitVec 64)} {k : Nat}
    (hres : Runtime.ReserveT.ReserveSpecT env 8 48 p j needR) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needR (CPreF env top ret regs m MT B hc hp hl bc rows k true)
      (RsPostF env top ret regs m MT B hc hp hl bc rows k) GrowOut AbortStop := by
  have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  refine Isa.TContract.mono hres (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CPreF at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold CPre at hcp
    obtain ⟨r2, r10, hS, -⟩ := hcp
    have vC := hS.2.2.2.2.2.2.2.1
    obtain ⟨hw, ⟨-, hal, hb, hcap⟩, hl⟩ := vC.1
    unfold ReservePre GrowPre Env.Owned
    rw [r10 rfl, r2, hsp, qC]
    refine ⟨⟨⟨.inr (by omega), by simp only [Layouts.Vec.byteSize]; omega⟩,
      ⟨⟨.inr (by omega), by simp only [Layouts.RawVecInner.byteSize]; omega⟩, by decide, by decide,
      by decide, ?_, hcap⟩, hl⟩, vC.1⟩
    rcases hb with h | ⟨-, h2, -⟩
    · exact .inl h
    · exact .inr h2
  · have hcp := hpre.1.2.2.2.2.1
    unfold CPreF at hcp
    obtain ⟨hcp, hB⟩ := hcp
    unfold CPre at hcp
    obtain ⟨r2, r10, hS, hnm⟩ := hcp
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold RsPostF RsPost
    rw [← hpre.1.1.2, r2] at hf
    have hV2 := hP'.2
    rw [r10 rfl] at hV2
    exact ⟨rs_post hlim htop hS hnm (r10 rfl) hf hc' hst hP'.1 hV2, rs_vals hlim htop hS (r10 rfl) hf hP'.1 hV2 hB⟩

set_option rv_sym.heap true in
/-- **From `pull`'s `extend_trusted`'s return with the values** (pc 514): `count_columns`, `reserve(count, n)`, then
    the inner loop's head (pc 544, `IIF k n 0`) or, with no count columns, label 208 (pc 416, `P208F`). -/
theorem pcF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR : Nat} (hnC : 544 + needC ≤ need) (hnR : 544 + needR ≤ need)
    (hcc : CountColumnsWinT.SpecT env p L.countColumns.idx needC)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 48 p L.vecBusBlock_Reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List (BitVec 64)}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) {k : Nat}
    (h544 : ∀ n R M, IIF env top ret regs m bc rows k n 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 544, ret, top⟩ :: rest, R, M⟩)
    (h416 : ∀ R M, P208F env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 416, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TBF2 env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨MT, B, hcx, hq, hl, r2, r27, r21, r9, r20, r22, hk, hSF, hnm, hX⟩, hsw⟩
  obtain ⟨hXS, hlb, hV3⟩ := xf_iff.1 hX
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hSF.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hk6 : k < 6 := by have := hSF.2.2.2.1.2.1; omega
  have hTw := hSF.2.2.2.2.1.2.1
  have hTa := hSF.2.2.2.2.1.2.2.1
  have hBlt : B.toNat + 480 < 2 ^ 64 := hTw.lt
  have w72 : inWindow (R .x22 + 72#64) 8 = true ∧ (R .x22 + 72#64).toNat % 8 = 0 := by
    rw [r22]
    exact hTw.dword_add (k := 72) hWM hTa (toNat_add_ofNat (by omega)) (by omega) (by omega)
  have hop : M.getMem (R .x22 + 72#64) = BitVec.ofNat 64 k := by
    rw [r22, owner_word (M := M) (nC := (vecLen M (hC top)).toNat) hSF hk6 (Kb.refl _ _), opcode_eq k hk6]
  have hpre : CPreF env top ret regs m MT B hcx hq hl bc rows k false R M := by
    unfold CPreF CPre; exact ⟨⟨r2, fun h => absurd h (by decide), hSF, hnm⟩, hlb, hV3, hsw⟩
  replace hpre := fun _ : True => hpre
  replace hop := fun _ : True => hop
  replace hXS := fun _ : True => hXS
  clear hlb hV3 hsw hX
  rv_introT r2
  rv_symT hp stop [544, 416] with [hL, hnC, hnR] using [cc_sealedF (ret := ret) (regs := regs) (m := m) (MT := MT)
    (B := B) (hc := hcx) (hp := hq) (hl := hl) (bc := bc) (rows := rows) (k := k) hcc hlim htl,
    rs_sealedF (ret := ret) (regs := regs) (m := m) (MT := MT) (B := B) (hc := hcx) (hp := hq) (hl := hl) (bc := bc)
    (rows := rows) (k := k) hres hlim htl]
  · exact w72.1
  · have h := hpre trivial
    unfold CPreF CPre at h ⊢
    exact ⟨⟨by rw [up1, Tactic.rf_get_x2], fun h => absurd h (by decide), h.1.2.2⟩, h.2⟩
  · unfold CcPostF CcPost at hret1_16
    unfold CPreF CPre
    exact ⟨⟨by rw [up1, Tactic.rf_get_x2], fun _ => by rw [up1, Tactic.rf_get_x10], hret1_16.1.1, hnm⟩,
      hret1_16.2.1⟩
  all_goals
    unfold CcPostF CcPost at hret1_16
    unfold RsPostF RsPost at hret2_16
    obtain ⟨⟨hS2, hl2, hc2⟩, hB2⟩ := hret2_16
    obtain ⟨⟨-, hsl⟩, -, hccf⟩ := hret1_16
    rw [up1, Tactic.rf_get_x11] at hc2
    have el : MachineState.getMem m2 (top + 18446744073709551224#64) = vecLen m2 (hC top) := by
      rw [vecLen_eq, BitVec.add_assoc]; rfl
    have ep : MachineState.getMem m2 (top + 18446744073709551216#64) = vecPtr m2 (hC top) := by
      rw [vecPtr_eq, BitVec.add_assoc]; rfl
    unfold CountColumnsPost at hccf
    rw [up1, Tactic.rf_get_x10, hop trivial, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), cc_eq hk6] at hccf
    obtain ⟨hcl1, hcw⟩ := hccf m2 hS2.1.2.2.1
    have hcs6 : (tablesRust.getD k default).countColumns.length < 2 ^ 64 := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with h | h | h | h | h | h <;> subst h <;>
        decide
    have hn1 : (r1 .x11).toNat = (tablesRust.getD k default).countColumns.length := by
      rw [hcl1, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt hcs6]
    obtain ⟨hlb2, ⟨vP2, vQ2, vC2⟩, hsw2⟩ := hB2
  · have hn0 : (tablesRust.getD k default).countColumns = [] := by
      rw [← List.length_eq_zero_iff, ← hn1, ‹r1 .x11 = 0#64›]; rfl
    have hkh : k < (hsOf rows).length := by rw [← (hXS trivial).2.1]; exact hk
    have eB := midOf_succ rows hkh
    rw [hn0, List.map_nil, List.append_nil] at eB
    refine h416 _ _ ⟨MT, B, hcx, hq, hl, (vecLen m2 (hC top)).toNat, by rw [Tactic.rf_get_x2],
      by rw [Tactic.rf_get_x27, r27], by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9],
      by rw [Tactic.rf_get_x20, r20], hk, hnm, by rw [Tactic.rf_get_x18, el]; simp, Nat.le_refl _,
      hS2.2.2.2.2.2.2.2.1.1.2.2, hS2, hXS trivial, hlb2, ?_, ?_, ?_, ?_⟩
    · rw [eB]; exact vP2
    · rw [eB]; exact vQ2
    · rw [eB]; exact vC2.2
    · rw [eB]; exact vC2.1
  · have hn0 : (r1 .x11).toNat ≠ 0 := fun h => ‹¬r1 .x11 = 0#64› (BitVec.eq_of_toNat_eq h)
    refine h544 (r1 .x11).toNat _ _ ⟨MT, B, hcx, hq, hl, r1 .x10, (vecLen m2 (hC top)).toNat,
      by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27], by rw [Tactic.rf_get_x21, r21],
      by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x22, r22], hk, hnm, hS2, rfl,
      by rw [hl2]; exact hc2, by omega, by rw [Tactic.rf_get_x18, el]; simp, ?_, by rw [Tactic.rf_get_x24]; simp,
      by rw [Tactic.rf_get_x23]; simp, fun i hi => hsl i hi, hXS trivial, hlb2, vP2, vQ2, ?_, vC2.1, hn1,
      fun M' hM' => ?_, hsw2⟩
    · rw [Tactic.rf_get_x8, ep, el, BuildLayoutT.shl48, Nat.add_zero]
    · simp only [List.take_zero, List.map_nil, List.append_nil]; exact vC2.2
    · have := hccf M' hM'
      rw [hcl1] at this
      exact this.2

end Rv64mc.Proof.Layout.BuildLayoutF
