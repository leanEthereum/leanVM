module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.One
public meta import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Cuts

/-!
# `Vec<F192>::extend_trusted`: two elements at a time (`.LBB6_13`)

From `two` before pair `j` of the loop entered at `i0` (`n - i0` even), the pair is copied; then
`two` before pair `j + 1`, or `fin` when it was the last (`two_loop`, by induction on the elements
left). The loop's test compares `i0 - n` with `-2 (j + 1)` (`last_iff`).
-/

namespace ProverX64V3Clmul.Shim.Start.ExtendLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees
open ProverX64V3Clmul.Prove.DecodeClosure7Map

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- `cmpq` with `jne`: the branch is taken when the two differ. -/
theorem ne_test (x y : Sym) {b : Bool} (h : (SBool.cmp .eq .W64 x y).not.eval env = b) :
    b = true ↔ x.eval env ≠ y.eval env := by
  rw [← h]
  show (!CmpOp.apply .eq .W64 (x.eval env) (y.eval env)) = true ↔ _
  simp only [CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]

end

/-- The literal `2^64 - 2`, as `-2`. -/
theorem lit_m2 : BitVec.ofNat 64 18446744073709551614 = -BitVec.ofNat 64 2 :=
  (congrArg (BitVec.ofNat 64) (by norm_num : (18446744073709551614 : Nat) = 2 ^ 64 - 2)).trans
    (ofNat_neg_lit (by norm_num))

/-- The literal `2^64 - 4`, as `-4`. -/
theorem lit_m4 : BitVec.ofNat 64 18446744073709551612 = -BitVec.ofNat 64 4 :=
  (congrArg (BitVec.ofNat 64) (by norm_num : (18446744073709551612 : Nat) = 2 ^ 64 - 4)).trans
    (ofNat_neg_lit (by norm_num))

/-- **The two-element loop's test**: `i0 - n = -2 - 2 j` exactly when pair `j` is the last. -/
theorem last_iff {i0 j n : Nat} (hn : n < 2 ^ 64) (hle : i0 + 2 * j + 2 ≤ n) :
    BitVec.ofNat 64 i0 - BitVec.ofNat 64 n = -BitVec.ofNat 64 2 + -BitVec.ofNat 64 (2 * j) ↔
      n = i0 + 2 * j + 2 := by
  constructor
  · intro h
    refine ofNat_inj hn (by omega) ?_
    rw [ofNat_add', ofNat_add']
    linear_combination -h
  · intro h
    subst h
    rw [ofNat_add', ofNat_add']
    ring

/-- `a - (-2 - b)` as a word: `a + b + 2`. -/
theorem sub_m2 (a b : Nat) :
    BitVec.ofNat 64 a - (-BitVec.ofNat 64 2 + -BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b + 2) := by
  rw [ofNat_add', ofNat_add']
  ring

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {vs : List UInt8}
  {m0 : MachineData}

/-- A loop cut's dirty ranges and its leaf's writes to its chunk, in the frame and the
destination. -/
theorem loop_cov (F : Facts rt S σ vs m0) {env : Env} {o w : Nat}
    (hr : env.regions = loopRs m0 o w) (how : o + w ≤ vs.length) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 48)) || (q.1 == 3 && decide (q.2.2 ≤ w))) = true)
    {a : BitVec 64} (h : InLim env L a) : InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a := by
  refine cov_of F (by rw [hr]; rfl) (fun b n hb ↦ ?_) hL h
  rw [hr] at hb
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.2.symm, o, hb.1.symm, how⟩

/-- **A chunk copied** by a leaf from a loop cut at element `c`, `w` bytes: `Com` for `c'`, with
`24 c' = 24 c + w`. -/
theorem loop_copy (F : Facts rt S σ vs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH A P g st) {c c' w : Nat}
    (hr : (A.envAt k g st.data).regions = loopRs m0 (24 * c) w) (hc : 24 * c + w ≤ vs.length)
    (hd : A.dirty.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 48)) || (q.1 == 3 && decide (q.2.2 ≤ w))) = true)
    (hC : Com rt σ vs m0 c st.data) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hlim : writesWithin Sy [(3, 0, w)] = true)
    (hx : ∀ t < w, findWrite 3 t Sy.mem = some (.load 2 (t / 8 * 8) 8, t % 8))
    (hc' : 24 * c' = 24 * c + w) : Com rt σ vs m0 c' st'.data := by
  have hb3 : (A.envAt k g st.data).regions[3]? = some (dstB m0 + BitVec.ofNat 64 (24 * c), w) := by
    rw [hr]; rfl
  refine com_step F hA hm hlim hC (fun a h ↦ loop_cov F hr hc (by simp) h) ?_
  rw [hc']
  exact copy_bytes F hm hA.wf hlim hc (by rw [hr]; rfl) hb3 (fun a h ↦ lim3_in F hb3 hc h) hx
    (src_at F hA fun a h ↦ loop_cov F hr hc hd h) hC.2.2.2

/-- **`two`'s environment**. -/
theorem two_regs {i0 j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH two (PT rt σ vs m0 i0 j) g st) :
    (two.envAt k g st.data).regions = loopRs m0 (24 * (i0 + 2 * j)) 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h22, h23⟩ := hA.p
  show [(g 17, 56), (g 5, 24), (g 22, 48), (g 23, 48)] = _
  rw [hA.fixed.base_eq, show g 5 = vecA m0 from hA.fixed.regs .rdi, h22, h23]

/-- **From `two` before pair `j`**: the pair copied; `two` before pair `j + 1` or `fin`. -/
theorem two_step (F : Facts rt S σ vs m0) (hp : Placed code k) {i0 j : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutE σ S m0 vs) NoH two (PT rt σ vs m0 i0 j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH two
        (PT rt σ vs m0 i0 (j + 1)) g' st') ∨ ∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH fin (PE rt σ vs m0) g' st')
      st := by
  have hr := two_regs hA
  obtain ⟨hC, hle, hpar, h21, h24, h25, h26, h27, h28, h29, h22, h23⟩ := hA.p
  have hN := F.N_eq
  have hn : nOf vs = vs.length / 24 := rfl
  have hlt := F.n_lt
  have hc : 24 * (i0 + 2 * j) + 48 ≤ vs.length := by omega
  have hX : (Sym.bin .add .W64 (.lit 18446744073709551614) (.var 29)).eval (two.envAt k g st.data) =
      -BitVec.ofNat 64 2 + -BitVec.ofNat 64 (2 * j) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (g 29) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [lit_m2, h29]
  have hlast : ∀ {b : Bool}, ((SBool.cmp .eq .W64 (.var 25)
      (.bin .add .W64 (.lit 18446744073709551614) (.var 29))).not).eval (two.envAt k g st.data) = b →
      (b = true ↔ nOf vs ≠ i0 + 2 * j + 2) := fun h ↦ by
    rw [ne_test _ _ h, hX]
    show g 25 ≠ _ ↔ _
    rw [h25]
    exact not_congr (last_iff (by omega) hle)
  refine At2.walk hp hA wTwo ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc1, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc1, hpc⟩ ↦ ?_, trivial⟩
  · -- more pairs: `two` before pair `j + 1`
    have e := (hlast hc1.1).mp rfl
    have hok := twoTwoOk
    have hx := twoTwoW
    refine .done _ (.inl ⟨_, into_two F hA hm hpc hok (fun a h ↦ loop_cov F hr hc (by decide) h)
      ⟨loop_copy F hA hr hc (by decide) hC hm (lim_of hok) hx (by omega), by omega,
        hpar, h21, h24, h25, h26, h27, ?_, ?_, ?_, ?_⟩⟩)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 28) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h28, ← ofNat_add']
      congr 1
      omega
    · exact hX.trans (by rw [show 2 * (j + 1) = 2 + 2 * j by omega, ofNat_add']; ring)
    · show BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 48) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h22, addr_add]
      congr 2
    · show BinOp.apply .add .W64 (g 23) (BitVec.ofNat 64 48) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h23]
      generalize dstB m0 = D
      rw [addr_add]
      congr 2
  · -- the last pair: `fin`
    have e : nOf vs = i0 + 2 * j + 2 := by
      by_contra hne
      exact Bool.false_ne_true ((hlast hc1.1).mpr hne)
    have hok := twoFinOk
    have hx := twoFinW
    refine .done _ (.inr ⟨_, into_fin F hA hm hpc hok (fun a h ↦ loop_cov F hr hc (by decide) h)
      ⟨loop_copy F hA hr hc (by decide) hC hm (lim_of hok) hx (by omega), ?_⟩⟩)
    show BinOp.apply .sub .W64 (g 24) ((Sym.bin .add .W64 (.lit 18446744073709551614) (.var 29)).eval _) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show (Sym.bin .add .W64 (.lit 18446744073709551614) (.var 29)).eval (two.envAt k g st.data) =
      _ from hX, h24, e, sub_m2, show lenN m0 + i0 + 2 * j + 2 = lenN m0 + (i0 + 2 * j + 2) by omega]

/-- **The two-element loop**: from `two` before pair `j`, `fin`. -/
theorem two_loop (F : Facts rt S σ vs m0) (hp : Placed code k) {i0 : Nat} :
    ∀ d j g st, nOf vs - (i0 + 2 * j) = d →
      At2 k m0 48 (OutE σ S m0 vs) NoH two (PT rt σ vs m0 i0 j) g st →
      Eventually (step1 Host.exe)
        (fun st' ↦ ∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH fin (PE rt σ vs m0) g' st') st := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j g st hd hA
    have hle := hA.p.2.1
    refine Eventually.bind (two_step F hp hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, hA1⟩ | hf
    · exact ih _ (by omega) (j + 1) g1 st1 rfl hA1
    · exact .done _ hf

end

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
