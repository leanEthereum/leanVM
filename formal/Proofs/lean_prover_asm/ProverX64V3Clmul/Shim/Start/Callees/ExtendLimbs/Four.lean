module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Two
public meta import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Cuts

/-!
# `Vec<F192>::extend_trusted`: four elements at a time (`.LBB6_7`)

From `four` before quadruple `j` of `R`, the quadruple is copied (96 bytes, three vector moves);
then `four` before quadruple `j + 1`, or after the last one `one` at element `R` (when `R < n`) or
`fin` (`four_loop`, by induction on the quadruples left).
-/

namespace ProverX64V3Clmul.Shim.Start.ExtendLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees
open ProverX64V3Clmul.Prove.DecodeClosure7Map

set_option Elab.async false

@[expose] public section

/-- **The four-element loop's test**: `R - 4 j - 4` is zero exactly when quadruple `j` is the
last. -/
theorem m4_zero_iff {m : Nat} (hm : m < 2 ^ 64) :
    -BitVec.ofNat 64 4 + BitVec.ofNat 64 m = 0 ↔ m = 4 := by
  rw [neg_add_eq_zero]
  exact ⟨fun h ↦ (ofNat_inj (by norm_num) hm h).symm, fun h ↦ by rw [h]⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {vs : List UInt8}
  {m0 : MachineData}

/-- **`four`'s environment**. -/
theorem four_regs {R j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH four (PF rt σ vs m0 R j) g st) :
    (four.envAt k g st.data).regions = loopRs m0 (24 * (4 * j)) 96 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h22, h23⟩ := hA.p
  show [(g 17, 56), (g 5, 24), (g 22, 96), (g 23, 96)] = _
  rw [hA.fixed.base_eq, show g 5 = vecA m0 from hA.fixed.regs .rdi, h22, h23,
    show 24 * (4 * j) = 96 * j by omega]

/-- **From `four` before quadruple `j`**: the quadruple copied; `four` before quadruple `j + 1`,
`one` at element `R`, or `fin`. -/
theorem four_step (F : Facts rt S σ vs m0) (hp : Placed code k) {R j : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutE σ S m0 vs) NoH four (PF rt σ vs m0 R j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH four
        (PF rt σ vs m0 R (j + 1)) g' st') ∨
      (∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH one (PO rt σ vs m0 R) g' st') ∨
      ∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH fin (PE rt σ vs m0) g' st') st := by
  have hr := four_regs hA
  obtain ⟨hC, hle, hR, hR4, h20, h21, h25, h24, h26, h27, h28, h22, h23⟩ := hA.p
  have hN := F.N_eq
  have hn : nOf vs = vs.length / 24 := rfl
  have hlt := F.n_lt
  have hc : 24 * (4 * j) + 96 ≤ vs.length := by omega
  have h4 : g 4 = srcB m0 := hA.fixed.regs .rsi
  have hlast : ∀ {b : Bool}, ((SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551612) (.var 28))
      (.lit 0)).not).eval (four.envAt k g st.data) = b → (b = true ↔ R - 4 * j ≠ 4) := fun h ↦ by
    rw [ne_test _ _ h]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (g 28) ≠ BitVec.ofNat 64 0 ↔ _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [lit_m4, h28]
    exact not_congr (m4_zero_iff (by omega))
  have hrest : ∀ {b : Bool}, ((SBool.cmp .eq .W64 (.var 21) (.var 25)).not).eval
      (four.envAt k g st.data) = b → (b = true ↔ nOf vs ≠ R) := fun h ↦ by
    rw [ne_test _ _ h]
    show g 21 ≠ g 25 ↔ _
    rw [h21, h25]
    exact not_congr ⟨fun h ↦ ofNat_inj (by omega) (by omega) h, fun h ↦ by rw [h]⟩
  have hx := fourW1
  refine At2.walk hp hA wFour ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc1, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc1, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc1, hpc⟩ ↦ ?_, trivial⟩
  · -- more quadruples
    have e := (hlast hc1.1).mp rfl
    have hok := fourFourOk
    have hx0 := fourFourW
    refine .done _ (.inl ⟨_, into_four F hA hm hpc hok (fun a h ↦ loop_cov F hr hc (by decide) h)
      ⟨loop_copy F hA hr hc (by decide) hC hm (lim_of hok) hx0 (by omega), by omega, hR, hR4, h20,
        h21, h25, h24, ?_, h27, ?_, ?_, ?_⟩⟩)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 96) (g 26) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h26, ← ofNat_add']
      congr 1
      omega
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (g 28) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [lit_m4, h28, show R - 4 * j = 4 + (R - 4 * (j + 1)) by omega, ofNat_add']
      ring
    · show BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 96) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h22, addr_add]
      congr 2
    · show BinOp.apply .add .W64 (g 23) (BitVec.ofNat 64 96) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h23]
      generalize dstB m0 = D
      rw [addr_add]
      congr 2
  · -- the last quadruple, elements left: `one` at `R`
    have e1 := (hrest hc1.1).mp rfl
    have e2 : R - 4 * j = 4 := by
      by_contra hne
      exact Bool.false_ne_true ((hlast hc1.2.1).mpr hne)
    have hok := fourOneOk
    refine .done _ (.inr (.inl ⟨_, into_one F hA hm hpc hok (fun a h ↦ loop_cov F hr hc (by decide) h)
      ⟨loop_copy F hA hr hc (by decide) hC hm (lim_of hok) hx (by omega), by omega, by omega, h20,
        h21, h24, h25, ?_, ?_⟩⟩))
    · show (elemAt (.var 4) (.var 25)).eval _ = _
      rw [elemAt_eval]
      show g 4 + g 25 * _ = _
      rw [h4, h25, src_elem]
    · show (elemAt (.var 20) (.var 24)).eval _ = _
      rw [elemAt_eval]
      show g 20 + g 24 * _ = _
      rw [h20, h24, dst_elem]
  · -- the last quadruple, the last elements: `fin`
    have e1 : nOf vs = R := by
      by_contra hne
      exact Bool.false_ne_true ((hrest hc1.1).mpr hne)
    have e2 : R - 4 * j = 4 := by
      by_contra hne
      exact Bool.false_ne_true ((hlast hc1.2.1).mpr hne)
    have hok := fourFinOk
    refine .done _ (.inr (.inr ⟨_, into_fin F hA hm hpc hok (fun a h ↦ loop_cov F hr hc (by decide) h)
      ⟨loop_copy F hA hr hc (by decide) hC hm (lim_of hok) hx (by omega), ?_⟩⟩))
    rw [e1]
    exact h24

/-- **The four-element loop**: from `four` before quadruple `j`, `one` at `R` or `fin`. -/
theorem four_loop (F : Facts rt S σ vs m0) (hp : Placed code k) {R : Nat} :
    ∀ d j g st, R - 4 * j = d →
      At2 k m0 48 (OutE σ S m0 vs) NoH four (PF rt σ vs m0 R j) g st →
      Eventually (step1 Host.exe) (fun st' ↦
        (∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH one (PO rt σ vs m0 R) g' st') ∨
        ∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH fin (PE rt σ vs m0) g' st') st := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j g st hd hA
    have hle := hA.p.2.1
    refine Eventually.bind (four_step F hp hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, hA1⟩ | h
    · exact ih _ (by omega) (j + 1) g1 st1 rfl hA1
    · exact .done _ h

end

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
