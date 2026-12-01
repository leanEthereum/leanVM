/-
  Rv64mc.Proof.Keccak.OpenW.Inner

  The loop over a lane's weights in `keccak::open`'s functional proof (`Proof/Keccak/OpenW`), `OpenT.Inner`'s parts
  re-run with values: the weight's load (`p284W`, weight `64 j + e` of the claim's weights), its product with the
  lane's scale added into the row (`p288W`, `rowIn_succ`; at the lane's end `rowMid_succ`), the loop (`innerW`) and
  its exit (`p314W`: the next lane, the next segment after `rowMid_full`, or the row's copy).

  ## Main results

  * `i_keep`, `i_wt`, `i_add`, `i_mul`, `i_cur`, `p284W`, `p288W`, `innerW`, `p314W`
-/

import Rv64mc.Proof.Keccak.OpenW.Defs

namespace Rv64mc.Proof.Keccak.OpenW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Keccak.OpenT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

/-- **`VS` and `VLoop` kept** by a memory agreeing below `NEXT`, from `top` on and on the frame outside the row. -/
theorem i_keep {env : Env} {top : Word} {regs R : Reg → Word} {slot S Z W : List E} {v' : E}
    {t' : Model.TState} {M X : MachineState} (hV : VS env top regs slot v' t' M) (hL : VLoop env top S Z W R M)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTb : (regs .x11).toNat + Layouts.Transcript.byteSize < 2 ^ 64)
    (hq : ProofSafe env M top (regs .x11)) (htop : 1296 ≤ top.toNat)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hh : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat → X.getMem b = M.getMem b)
    (hf : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < top.toNat - 1128 ∨ top.toNat - 104 ≤ a.toNat) →
      X.getMem a = M.getMem a) :
    VS env top regs slot v' t' X ∧ VLoop env top S Z W R X := by
  have r : ∀ (c : Word) (k : Nat), c.toNat + k = 18446744073709551616 → 1136 ≤ k → k ≤ 1296 →
      X.getMem (top + c) = M.getMem (top + c) := fun c k hck hk1 hk =>
    hf _ (by rw [fr (top := top) hck (by omega)]; omega) (by rw [fr (top := top) hck (by omega)]; omega)
  have hel : ∀ {a : Word} {xs : List E}, EListAt M a (xs.map Model.limbs) → env.Live M a (16 * xs.length) →
      EListAt X a (xs.map Model.limbs) ∧ env.Live X a (16 * xs.length) := fun {a xs} he hl =>
    ⟨he.keep fun b hb => hh b (.inl (by
      unfold Env.Live at hl; unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb; omega)),
      by unfold Env.Live at hl ⊢; omega⟩
  obtain ⟨hT1, hmu, h1, h2, hF⟩ := hV
  obtain ⟨⟨s1, s2, s3⟩, ⟨z1, z2, z3⟩, ⟨w1, w2, w3⟩⟩ := hL
  have e384 := r 18446744073709550384#64 1232 (by decide) (by decide) (by decide)
  have e392 := r 18446744073709550392#64 1224 (by decide) (by decide) (by decide)
  have e400 := r 18446744073709550400#64 1216 (by decide) (by decide) (by decide)
  have e408 := r 18446744073709550408#64 1208 (by decide) (by decide) (by decide)
  have hs := hel s1 s3
  have hz := hel z1 z3
  have hw := hel w1 w3
  have e352 := fr (top := top) (c := 18446744073709550352#64) (k := 1264) (by decide) (by omega)
  refine ⟨⟨tr_hi hT1 hTb hT hq hn hh, muW_hi hmu (by rw [e352]; have := top.isLt; omega) hn
      (fun b hb => hh b (.inl hb)) (fun b hb1 hb2 => hf b (by omega) (by omega)),
    by rw [r _ 1272 (by decide) (by decide) (by decide)]; exact h1,
    by rw [r _ 1280 (by decide) (by decide) (by decide)]; exact h2,
    by unfold FstW at hF ⊢; rw [r _ 1200 (by decide) (by decide) (by decide)]; exact hF⟩,
    ⟨by rw [e384]; exact hs.1, by rw [e400]; exact s2, by rw [e384]; exact hs.2⟩, ⟨hz.1, z2, hz.2⟩,
    ⟨by rw [e392]; exact hw.1, by rw [e408]; exact w2, by rw [e392]; exact hw.2⟩⟩

/-- **Weight `k` of a list of `E`s at `a`**, as the inner loop's cursor addresses it (`+ 8`, and `-8`). -/
theorem i_wt {M : MachineState} {a : Word} {W : List E} {k : Nat} (h : EListAt M a (W.map Model.limbs))
    (hk : k < W.length) :
    M.getMem (a + BitVec.ofNat 64 (16 * k + 8) + 18446744073709551608#64) = (Model.limbs (W.getD k 0)).1 ∧
      M.getMem (a + BitVec.ofNat 64 (16 * k + 8)) = (Model.limbs (W.getD k 0)).2 := by
  obtain ⟨hb, he⟩ := h
  simp only [List.length_map, Layouts.E.byteSize] at hb he
  have hk' := he k hk
  unfold EAt at hk'
  simp only [List.getElem_map, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero] at hk'
  rw [List.getD_eq_getElem _ _ hk]
  have e1 : a + BitVec.ofNat 64 (16 * k + 8) + 18446744073709551608#64 = a + BitVec.ofNat 64 (16 * k) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
      simp only [BitVec.toNat_ofNat]; omega)
  have e2 : a + BitVec.ofNat 64 (16 * k + 8) = a + BitVec.ofNat 64 (16 * k) + 8#64 :=
    BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (k := 8) (by rw [toNat_add_ofNat (by omega)]; omega),
        toNat_add_ofNat (by omega)]; omega)
  rw [e1, e2]
  exact hk'

set_option rv_sym.heap true in
/-- The weight's load with values (instructions 142, 143): weight `64 j + e` of the claim's weights. -/
theorem p284W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {S Z W slot : List E} {v' : E} {t' : Model.TState}
    (hW : Windows env top m) {s r : Word} {j e : Nat}
    (hok : ∀ R M, ILW env ret top regs m S Z W slot v' t' s r j e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IInvW env ret top regs m S Z W slot v' t' s r j e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hV, hL, hJ, h23, h24, hRow⟩
  obtain ⟨h2, he, hr0, hrl, h26, hen, h27, h18, h21, h25, hsl, hF⟩ := hI
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hWM : Windows env top M := hW.after hc0 hn0
  obtain ⟨⟨w0, a0⟩, ⟨w8, a8⟩⟩ := wt_win (k := (M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e)
    (d := 18446744073709551608#64) hF.2.2.2.2.1 hWM (by omega) (by decide)
  have hwl : (M.getMem (top + 18446744073709550408#64)).toNat = W.length := by
    rw [hL.2.2.2.1]; have := hL.2.2.1.1; simp only [List.length_map, Layouts.E.byteSize] at this
    simp only [BitVec.toNat_ofNat]; omega
  have hidx : (M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e = 64 * j + e := by
    rw [hwl, hJ.1]; omega
  have hwt := i_wt (k := (M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e) hL.2.2.1 (by omega)
  have hg : W.getD ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e) 0 = W.getD (64 * j + e) 0 := by
    rw [hidx]
  rw [hg] at hwt
  have hR := And.intro h2 h27
  rv_introT hR
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro h26 (And.intro hen (And.intro h18
    (And.intro h21 (And.intro h25 (And.intro hsl (And.intro hF (And.intro hV (And.intro hL (And.intro hJ
    (And.intro h23 (And.intro h24 (And.intro hRow hwt))))))))))))))))
  clear he hr0 hrl h26 hen h18 h21 h25 hsl hF hB hV hL hJ h23 h24 hRow hwt
  rv_symT hp stop [288]
  all_goals try (first | with_reducible exact w0 | with_reducible exact w8)
  obtain ⟨he, hr0, hrl, h26, hen, h18, h21, h25, hsl, hF, hV, hL, hJ, h23, h24, hRow, hwt⟩ := hX.down
  apply hok
  exact ⟨⟨⟨rfl, he, hr0, hrl, h26, hen, rfl, h18, h21, h25, hsl, hF⟩, hV, hL, hJ, h23, h24, hRow⟩, hwt.1, hwt.2⟩

/-- The product's limbs `xor` a row entry's: the limbs of their sum. -/
theorem i_add (a b : E) :
    ((Model.limbs a).1 ^^^ (Model.limbs b).1 = (Model.limbs (a + b)).1) ∧
      ((Model.limbs a).2 ^^^ (Model.limbs b).2 = (Model.limbs (a + b)).2) := by
  rw [← Model.eAdd_eq]; exact ⟨rfl, rfl⟩

/-- `E::mul`'s result on two elements' limbs: the limbs of their product. -/
theorem i_mul (a b : E) :
    Model.eMul ((Model.limbs a).1, (Model.limbs a).2) ((Model.limbs b).1, (Model.limbs b).2) =
      Model.limbs (a * b) := by
  rw [← Model.eMul_eq]

/-- Two cursors `16` apart on the weights agree only at equal offsets (no wrap). -/
theorem i_cur {w : Word} {x y : Nat} (hx : x + 16 < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : w + BitVec.ofNat 64 x + 16#64 = w + BitVec.ofNat 64 y) : x + 16 = y := by
  rw [step16, BitVec.add_right_inj] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

set_option rv_sym.heap true in
/-- **A weight times the lane's scale added into the row, with values** (instructions 144 to 156): the row after
    `e + 1` weights (`rowIn_succ`), back to the loop's head, or out of the lane (157) after its last weight
    (`rowMid_succ`). -/
theorem p288W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 1296 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {S Z W slot : List E} {v' : E} {t' : Model.TState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) {s r : Word} {j e : Nat}
    (hloop : ∀ R M, IInvW env ret top regs m S Z W slot v' t' s r j (e + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ R M, IXW env ret top regs m S Z W slot v' t' s r j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ILW env ret top regs m S Z W slot v' t' s r j e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hI, hV, hLp, hJ, h23, h24, hRow, hx19⟩, h12, h13⟩
  obtain ⟨h2, he, hr0, hrl, h26, hen, h27, h18, h21, h25, hsl, hF⟩ := hI
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have htop : 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have he64 : e < 64 := by omega
  obtain ⟨t8, t0⟩ := row_toNat (top := top) (c := 18446744073709550496#64) (d := 18446744073709551608#64) (k := 1120)
    (e := e) (by decide) (by decide) (by omega) (by omega)
  obtain ⟨w8, a8⟩ := frame_dw (a := top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) +
    18446744073709551608#64) hW hlim (by omega) (by omega) (by omega)
  obtain ⟨w0, a0⟩ := frame_dw (a := top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) hW hlim (by omega)
    (by omega) (by omega)
  have hTb : (regs .x11).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := hC.tO.1.2
  have hq : ProofSafe env M top (regs .x11) := VerifyLayerW.proofSafe_of_owned hB.2.2.1
  have hwl : (M.getMem (top + 18446744073709550408#64)).toNat = W.length := by
    rw [hLp.2.2.2.1]; have := hLp.2.2.1.1; simp only [List.length_map, Layouts.E.byteSize] at this
    simp only [BitVec.toNat_ofNat]; omega
  have hWl : W.length < 2 ^ 60 := by
    have := hLp.2.2.1.1; simp only [List.length_map, Layouts.E.byteSize] at this; omega
  have hlo : (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64).toNat =
      top.toNat - 1128 + 16 * e := by omega
  have hhi : (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)).toNat = top.toNat - 1120 + 16 * e := by
    omega
  obtain ⟨g0, g8⟩ := rowAt_get hRow htop he64 hlo hhi
  have hR := And.intro h2 (And.intro h27 (And.intro h18 (And.intro h25 (And.intro h12 (And.intro h13
    (And.intro h23 h24))))))
  rv_introT hR
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro h26 (And.intro hen (And.intro h21
    (And.intro hsl (And.intro hF (And.intro hV (And.intro hLp (And.intro hJ (And.intro hRow
    (And.intro g0 (And.intro g8 (And.intro hlo (And.intro hhi (And.intro hwl (And.intro hWl hx19))))))))))))))))))
  clear he hr0 hrl h26 hen h21 hsl hF hB hV hLp hJ hRow g0 g8 hlo hhi hwl hWl hx19
  rv_symT hp stop [284, 314] with [hL, hlim] using [hmul]
  all_goals
    obtain ⟨he, hr0, hrl, h26, hen, h21, hsl, hF, hV, hLp, hJ, hRow, g0, g8, hlo, hhi, hwl, hWl, hx19⟩ := hX.down
    rw [i_mul, g0, g8, (i_add _ _).1, (i_add _ _).2]
    obtain ⟨hB1, rd⟩ := base_none hF.2.2.2.2.2.2.2.1 hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
    have rd2 : ∀ (X8 X0 : Word) (a : Word), top.toNat - 1296 ≤ a.toNat →
        (a.toNat < top.toNat - 1128 ∨ top.toNat - 104 ≤ a.toNat) →
        ((m1.setMem (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
          (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0).getMem a = M.getMem a :=
      fun X8 X0 a h1 h2 => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
        exact rd a h1
    have hh2 : ∀ (X8 X0 : Word) (b : Word), b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat →
        ((m1.setMem (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
          (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0).getMem b = M.getMem b :=
      fun X8 X0 b hb => by
        have hlay := env.layout
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
        exact keep1_2 b (by
          rw [fr (top := top) (c := 18446744073709550320#64) (k := 1296) (by decide) htop]; omega)
    have hn2 : ∀ X8 X0 : Word, (env.next M).toNat ≤ (env.next ((m1.setMem (top + 18446744073709550496#64 +
        BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
        (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0)).toNat := fun X8 X0 => by
      have hlay := env.layout
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
      exact hret1_14.1
    have hrw : ∀ (X8 X0 c : Word) (k : Nat), c.toNat + k = 18446744073709551616 → 1136 ≤ k → k ≤ 1296 →
        ((m1.setMem (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
          (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0).getMem (top + c) = M.getMem (top + c) :=
      fun X8 X0 c k hck hk1 hk2 => rd2 X8 X0 _ (by rw [fr (top := top) hck (by omega)]; omega)
        (by rw [fr (top := top) hck (by omega)]; omega)
    have bF : ∀ X8 X0 : Word, FrK env ret top regs m s
        ((m1.setMem (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
          (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0) := fun X8 X0 =>
      frk_keep' hF (base_slot' (base_slot' hB1 hC.tO hlim hnx (by omega) (by omega)) hC.tO hlim hnx (by omega)
        (by omega)) htop (hn2 X8 X0) (rd2 X8 X0)
    have hVL := fun X8 X0 => i_keep hV hLp hT hTb hq htop (hn2 X8 X0) (hh2 X8 X0) (rd2 X8 X0)
    have hrow1 := rowAt_set (x := (rowIn S Z W (regs .x15).toNat s.toNat j e).getD e 0 +
      scaleOf S Z (regs .x15).toNat s.toNat j * W.getD (64 * j + e) 0)
      (lo := top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64)
      (hi := top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e))
      (rowAt_keep hRow htop fun a h1 _ => rd a (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)) htop hlo hhi
    have hset : (rowIn S Z W (regs .x15).toNat s.toNat j e).set e
        ((rowIn S Z W (regs .x15).toNat s.toNat j e).getD e 0 +
          scaleOf S Z (regs .x15).toNat s.toNat j * W.getD (64 * j + e) 0) =
        rowIn S Z W (regs .x15).toNat s.toNat j (e + 1) := by
      rw [rowIn_succ, elF, chunkOf_getD _ _ _ he64]
    rw [hset] at hrow1
    have hX19 : ∀ X8 X0 : Word, X19 top s R
        ((m1.setMem (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
          (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0) := fun X8 X0 => by
      unfold X19 at hx19 ⊢; rw [hrw _ _ _ 1232 (by decide) (by decide) (by decide)]; exact hx19
  · apply hloop
    have hne : e + 1 ≠ min r.toNat 64 := fun h => hc (by
      rw [step16, show 16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e) + 8 + 16 =
        16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + min r.toNat 64) + 8 by omega])
    refine ⟨⟨rfl, he, hr0, ?_, h26, by omega, ?_, ?_, ?_, ?_, hsl, bF _ _⟩, (hVL _ _).1, (hVL _ _).2, hJ,
      rfl, rfl, hrow1, hX19 _ _⟩
    · rw [hrw _ _ _ 1208 (by decide) (by decide) (by decide)]; exact hrl
    · rw [hrw _ _ _ 1224 (by decide) (by decide) (by decide), hrw _ _ _ 1208 (by decide) (by decide) (by decide)]
      show _ + _ + 16#64 = _
      rw [step16, show 16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e) + 8 + 16 =
        16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + (e + 1)) + 8 by omega]
    · rw [hrw _ _ _ 1224 (by decide) (by decide) (by decide), hrw _ _ _ 1208 (by decide) (by decide) (by decide)]
      rfl
    · rw [hrw _ _ _ 1224 (by decide) (by decide) (by decide), hrw _ _ _ 1208 (by decide) (by decide) (by decide)]
      exact h21
    · show _ + _ + 16#64 = _
      rw [step16, show 16 * e + 16 = 16 * (e + 1) by omega]
  · apply hout
    have hend : e + 1 = min r.toNat 64 := by
      have := i_cur (by omega) (by omega) hc
      omega
    have hjl : j < (W.length + 63) / 64 := by have := hJ.1; omega
    have hmid : rowMid S Z W (regs .x15).toNat s.toNat (j + 1) = rowIn S Z W (regs .x15).toNat s.toNat j (e + 1) := by
      rw [rowMid_succ _ _ _ _ _ _ hjl, show min 64 (W.length - 64 * j) = e + 1 by have := hJ.1; omega]
    refine ⟨⟨rfl, he, hr0, ?_, h26, ?_, hsl, bF _ _⟩, (hVL _ _).1, (hVL _ _).2, hJ, by rw [hmid]; exact hrow1, hX19 _ _⟩
    · rw [hrw _ _ _ 1208 (by decide) (by decide) (by decide)]; exact hrl
    · rw [hrw _ _ _ 1224 (by decide) (by decide) (by decide), hrw _ _ _ 1208 (by decide) (by decide) (by decide)]
      exact h21

set_option rv_sym.heap true in
/-- **The loop over a lane's weights with values** (`Total.loop` on the lane's weights left). -/
theorem innerW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 1296 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {S Z W slot : List E} {v' : E} {t' : Model.TState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) {s r : Word} {j : Nat}
    (hout : ∀ R M, IXW env ret top regs m S Z W slot v' t' s r j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ e, IInvW env ret top regs m S Z W slot v' t' s r j e R M ∧ min r.toNat 64 - e = k) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => ∃ e, IInvW env ret top regs m S Z W slot v' t' s r j e R M ∧ min r.toNat 64 - e = k)
    fun _ R M ⟨e, hI, _⟩ ih => ?_
  exact p284W env p i L hp hW (p288W env p i L hp hL hnM hmul hstk hal hW hC hT
    (fun R' M' h => ih (min r.toNat 64 - (e + 1)) R' M' (by have := h.1.2.2.2.2.2.1; omega) ⟨e + 1, h, rfl⟩)
    hout) R M hI

set_option rv_sym.heap true in
/-- **Out of a lane with values** (instructions 157 to 162): the next lane (119) after `j + 1` lanes, the next
    segment (105) after the last lane (`rowMid_full`), or the row's copy (163) after the last segment. -/
theorem p314W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {S Z W slot : List E} {v' : E} {t' : Model.TState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {s r : Word} {j : Nat}
    (hmid : ∀ R M, MInvW env ret top regs m S Z W slot v' t' s (R .x26) (j + 1) R M ∧ (R .x26).toNat < r.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, OInvW env ret top regs m S Z W slot v' t' (s + 1#64) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, F326V env ret top regs m S Z W slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IXW env ret top regs m S Z W slot v' t' s r j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, he, hr0, hrl, h26, h21, hsl, hF⟩, hV, hLp, hJ, hRow, hx19⟩
  obtain ⟨hsc, hsg, h70, htg, htw, hw0, hwl, hB, hK, hS, h1⟩ := hF
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hr1 : 0 < r.toNat := Nat.pos_of_ne_zero fun h => hr0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have e1 : (s + 1#64).toNat = s.toNat + 1 := by
    have := (regs .x16).isLt
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rv_introT h2
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro h26 (And.intro h21 (And.intro hsl
    (And.intro hsc (And.intro hsg (And.intro h70 (And.intro htg (And.intro htw (And.intro hw0 (And.intro hwl
    (And.intro hB (And.intro hK (And.intro hS (And.intro h1 (And.intro hV (And.intro hLp (And.intro hJ
    (And.intro hRow hx19)))))))))))))))))))))
  clear he hr0 hrl h26 h21 hsl hsc hsg h70 htg htw hw0 hwl hB hK hS h1 hV hLp hJ hRow hx19
  rv_symT hp stop [238, 210, 326] with [hlim]
  all_goals obtain ⟨he, hr0, hrl, h26, h21, hsl, hsc, hsg, h70, htg, htw, hw0, hwl, hB, hK, hS, h1, hV, hLp, hJ,
    hRow, hx19⟩ := hX.down
  · apply hmid
    have hx : (R .x26).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    refine ⟨⟨⟨rfl, he, rfl, hc, by show (R .x26).toNat ≤ _; omega, ?_, hsl, ⟨hsc, hsg, h70, htg, htw, hw0, hwl, hB,
      hK, hS, h1⟩⟩, hV, hLp, ⟨by have := hJ.1; show _ = _ + (R .x26).toNat; omega, hJ.2.1, hJ.2.2⟩, hRow, hx19⟩,
      by show (R .x26).toNat < _; omega⟩
    show R .x21 = _
    rw [h21, show (M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + min r.toNat 64 =
      (M.getMem (top + 18446744073709550408#64)).toNat - (R .x26).toNat by omega]
    rfl
  · apply hnext
    have hne : (s + 1#64).toNat ≠ (regs .x16).toNat := fun h => hc (by rw [h70, hK]; exact BitVec.eq_of_toNat_eq h)
    have hx : (R .x26).toNat = 0 := by rw [hc_1]; rfl
    refine ⟨⟨rfl, ?_, by omega, by omega, hsl, htg, htw, hw0, hwl, hB, hK, hS, h1⟩, hV, hLp, ?_⟩
    · show M.getMem _ = _
      exact h70
    · rw [e1, ← rowMid_full _ _ _ _ _ (j + 1) (by have := hJ.1; omega)]
      exact hRow
  · apply hfin
    have hx : (R .x26).toNat = 0 := by rw [hc_1]; rfl
    have hcnt : (regs .x16).toNat = s.toNat + 1 := by
      rw [← e1, ← hK, ← hc, h70]
    refine ⟨⟨rfl, hB, hS, h1⟩, hV, ?_⟩
    rw [hcnt, ← rowMid_full _ _ _ _ _ (j + 1) (by have := hJ.1; omega)]
    exact hRow

end Rv64mc.Proof.Keccak.OpenW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.i_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.i_keep

/-- info: 'Rv64mc.Proof.Keccak.OpenW.i_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.i_wt

/-- info: 'Rv64mc.Proof.Keccak.OpenW.i_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.i_add

/-- info: 'Rv64mc.Proof.Keccak.OpenW.i_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.i_mul

/-- info: 'Rv64mc.Proof.Keccak.OpenW.i_cur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.i_cur

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p284W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p284W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p288W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p288W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.innerW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.innerW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p314W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p314W
