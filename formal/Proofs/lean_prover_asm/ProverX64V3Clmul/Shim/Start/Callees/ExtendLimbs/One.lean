module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Entry
public meta import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Cuts

/-!
# `Vec<F192>::extend_trusted`: one element (`.LBB6_9`)

From `one` before element `i` (even): when `n` is odd, element `i` is copied; then `fin` when it was
the last, else `two` (at `i` or `i + 1`). An even `n` with `i + 1 = n` is dead: `i` is even.
-/

namespace ProverX64V3Clmul.Shim.Start.ExtendLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Bus.X64.LayoutTables.Extend (eqv_test)
open ProverX64V3Clmul.Prove.DecodeClosure7Map

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- `testb $1, x` with `je`: the branch is taken when `x` is even. -/
theorem par_test (x : Sym) {b : Bool}
    (h : (SBool.cmp .eq .W8 (.bin .and .W8 x (.lit 1)) (.lit 0)).eval env = b) :
    b = true ↔ (x.eval env).toNat % 2 = 0 := by
  rw [← h]
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (x.eval env) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = true ↔ _
  generalize x.eval env = y
  have e1 : low .W8 (BitVec.ofNat 64 1) = 1#8 := by decide
  have e0 : low .W8 (BitVec.ofNat 64 0) = 0#8 := by decide
  have e2 : ∀ v : BitVec 8, low .W8 (ext .W8 v) = v := fun v ↦ by
    apply BitVec.eq_of_toNat_eq
    simp only [low, ext, Width.bits, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide)), Nat.mod_eq_of_lt v.isLt]
  simp only [CmpOp.apply, BinOp.apply, e2, e1, e0, beq_iff_eq]
  rw [BitVec.toNat_eq, BitVec.toNat_and, show (1#8).toNat = 1 from rfl,
    show (0#8).toNat = 0 from rfl, Nat.and_one_is_mod]
  show (y.setWidth 8).toNat % 2 = 0 ↔ _
  rw [BitVec.toNat_setWidth]
  omega

/-- `x == y + 1` for words of `a < 2^64` and `b + 1 < 2^64`. -/
theorem succ_test {x y : Sym} {a b : Nat} (hx : x.eval env = BitVec.ofNat 64 a)
    (hy : y.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b + 1 < 2 ^ 64) {c : Bool}
    (h : (SBool.cmp .eq .W64 x (.bin .add .W64 y (.lit 1))).eval env = c) : c = true ↔ a = b + 1 := by
  rw [eqv_test _ _ h, hx]
  show BitVec.ofNat 64 a = BinOp.apply .add .W64 (y.eval env) (BitVec.ofNat 64 1) ↔ _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hy, ← ofNat_add']
  exact ⟨fun h ↦ ofNat_inj ha hb h, fun h ↦ by rw [h]⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {vs : List UInt8}
  {m0 : MachineData}

/-- **`one`'s environment**: its regions, the frame, the `Vec`, element `i`'s chunks. -/
theorem one_regs {i : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH one (PO rt σ vs m0 i) g st) :
    (one.envAt k g st.data).regions = loopRs m0 (24 * i) 24 := by
  obtain ⟨-, -, -, -, -, -, -, h22, h23⟩ := hA.p
  show [(g 17, 56), (g 5, 24), (g 22, 24), (g 23, 24)] = _
  rw [hA.fixed.base_eq, show g 5 = vecA m0 from hA.fixed.regs .rdi, h22, h23]

/-- `one`'s source cut: its dirty ranges and a write to its chunk in the frame and the
destination. -/
theorem one_cov (F : Facts rt S σ vs m0) {i : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH one (PO rt σ vs m0 i) g st) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 48)) || (q.1 == 3 && decide (q.2.2 ≤ 24))) = true)
    {a : BitVec 64} (h : InLim (one.envAt k g st.data) L a) :
    InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a := by
  have hr := one_regs hA
  have hi := hA.p.2.1
  have hN := F.N_eq
  have hn : nOf vs = vs.length / 24 := rfl
  refine cov_of F (by rw [hr]; rfl) (fun b n hb ↦ ?_) hL h
  rw [hr] at hb
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.2.symm, 24 * i, hb.1.symm, by omega⟩

/-- **Element `i` copied** by a leaf from `one` whose writes are element `i`'s chunk. -/
theorem one_copy (F : Facts rt S σ vs m0) {i : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 48 (OutE σ S m0 vs) NoH one (PO rt σ vs m0 i) g st)
    (hm : Match (one.envAt k g st.data) Sy st'.data) (hlim : writesWithin Sy [(3, 0, 24)] = true)
    (hx : ∀ t < 24, findWrite 3 t Sy.mem = some (.load 2 (t / 8 * 8) 8, t % 8)) :
    Com rt σ vs m0 (i + 1) st'.data := by
  have hr := one_regs hA
  obtain ⟨hC, hi, -⟩ := hA.p
  have hN := F.N_eq
  have hn : nOf vs = vs.length / 24 := rfl
  have hc : 24 * i + 24 ≤ vs.length := by omega
  have hb3 : (one.envAt k g st.data).regions[3]? = some (dstB m0 + BitVec.ofNat 64 (24 * i), 24) := by
    rw [hr]; rfl
  refine com_step F hA hm hlim hC (fun a h ↦ one_cov F hA (by decide) h) ?_
  rw [show 24 * (i + 1) = 24 * i + 24 by omega]
  exact copy_bytes F hm hA.wf hlim hc (by rw [hr]; rfl) hb3 (fun a h ↦ lim3_in F hb3 hc h) hx
    (src_at F hA fun a h ↦ one_cov F hA (by decide) h) hC.2.2.2

/-- No copy: `Com` kept across a leaf that writes nothing. -/
theorem one_keep (F : Facts rt S σ vs m0) {i : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 48 (OutE σ S m0 vs) NoH one (PO rt σ vs m0 i) g st)
    (hm : Match (one.envAt k g st.data) Sy st'.data) (hlim : writesWithin Sy [] = true) :
    Com rt σ vs m0 i st'.data := by
  obtain ⟨hC, -⟩ := hA.p
  have hso := hm.sameOutside_within hA.wf hlim
  refine com_step F hA hm hlim hC (fun a h ↦ absurd h (by rintro ⟨_, h, _⟩; cases h)) ?_
  intro t ht
  rw [hso _ (by rintro ⟨_, h, _⟩; cases h)]
  exact hC.2.2.2 t ht

omit [Host] in
/-- The edge's write check. -/
theorem lim_of {σs : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at hok
  exact hok.1.1.2


/-- **From `one` before element `i`**: `two` (at `i` or `i + 1`) or `fin`. -/
theorem one_step (F : Facts rt S σ vs m0) (hp : Placed code k) {i : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutE σ S m0 vs) NoH one (PO rt σ vs m0 i) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ i0 g', At2 k m0 48 (OutE σ S m0 vs) NoH two
        (PT rt σ vs m0 i0 0) g' st') ∨ ∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH fin (PE rt σ vs m0) g' st')
      st := by
  obtain ⟨hC, hi, hie, h20, h21, h24, h25, h22, h23⟩ := hA.p
  have hN := F.N_eq
  have hn : nOf vs = vs.length / 24 := rfl
  have hlt := F.n_lt
  have hlen : lenN m0 + nOf vs < 2 ^ 64 := by have := F.room; have := F.cap; omega
  have h4 : g 4 = srcB m0 := hA.fixed.regs .rsi
  have hc1 : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 25) (.lit 1))).eval
      (one.envAt k g st.data) = c → (c = true ↔ nOf vs = i + 1) :=
    fun h ↦ succ_test (x := .var 21) (y := .var 25) (env := one.envAt k g st.data) h21 h25
      (by omega) (by omega) h
  have hc2 : ∀ {c : Bool}, (SBool.cmp .eq .W8 (.bin .and .W8 (.var 21) (.lit 1)) (.lit 0)).eval
      (one.envAt k g st.data) = c → (c = true ↔ nOf vs % 2 = 0) := fun h ↦ by
    rw [par_test _ h]
    show (g 21).toNat % 2 = 0 ↔ _
    rw [h21, toNat_ofNat_lt (by omega)]
  refine At2.walk hp hA wOne ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `i + 1 = n` with `n` even: dead, `i` is even
    exfalso
    have e1 := (hc1 hc.1).mp rfl
    have e2 := (hc2 hc.2.1).mp rfl
    omega
  · -- `n` even, more to come: `two` at `i`, nothing copied
    have e1 : nOf vs ≠ i + 1 := fun h ↦ absurd ((hc1 hc.1).mpr h) Bool.false_ne_true
    have e2 := (hc2 hc.2.1).mp rfl
    have hok := oneTwoOk
    refine .done _ (.inl ⟨i, _, into_two F hA hm hpc hok (fun a h ↦ one_cov F hA (by decide) h)
      ⟨one_keep F hA hm (lim_of hok), by omega, by omega, h21, h24, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩⟩)
    · show BinOp.apply .sub .W64 (g 25) (g 21) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h25, h21]
    · show (elemAt (.var 4) (.var 25)).eval _ = _
      rw [elemAt_eval]
      show g 4 + g 25 * _ = _
      rw [h4, h25, src_elem]
    · show (elemAt (.var 20) (.var 24)).eval _ = _
      rw [elemAt_eval]
      show g 20 + g 24 * _ = _
      rw [h20, h24, dst_elem]
    · show BitVec.ofNat 64 0 = _
      rw [Nat.mul_zero, BitVec.neg_zero]
    · show (elemAt (.var 4) (.var 25)).eval _ = _
      rw [elemAt_eval]
      show g 4 + g 25 * _ = _
      rw [Nat.mul_zero, Nat.add_zero, h4, h25, src_elem]
    · show (elemAt (.var 20) (.var 24)).eval _ = _
      rw [elemAt_eval]
      show g 20 + g 24 * _ = _
      rw [Nat.mul_zero, Nat.add_zero, h20, h24, dst_elem]
  · -- `n` odd, the last: element `i` copied, `fin`
    have e1 := (hc1 hc.1).mp rfl
    have hok := oneFinOk
    have hx := oneFinW
    refine .done _ (.inr ⟨_, into_fin F hA hm hpc hok (fun a h ↦ one_cov F hA (by decide) h)
      ⟨by rw [e1]; exact one_copy F hA hm (lim_of hok) hx, ?_⟩⟩)
    show BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h24, ← ofNat_add', e1, Nat.add_assoc]
  · -- `n` odd, more to come: element `i` copied, `two` at `i + 1`
    have e1 : nOf vs ≠ i + 1 := fun h ↦ absurd ((hc1 hc.1).mpr h) Bool.false_ne_true
    have e2 : nOf vs % 2 ≠ 0 := fun h ↦ absurd ((hc2 hc.2.1).mpr h) Bool.false_ne_true
    have hok := oneTwoOk'
    have hx := oneTwoW'
    have h25' : (Sym.bin .add .W64 (.var 25) (.lit 1)).eval (one.envAt k g st.data) =
        BitVec.ofNat 64 (i + 1) := by
      show BinOp.apply .add .W64 (g 25) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h25, ← ofNat_add']
    have h24' : (Sym.bin .add .W64 (.var 24) (.lit 1)).eval (one.envAt k g st.data) =
        BitVec.ofNat 64 (lenN m0 + (i + 1)) := by
      show BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h24, ← ofNat_add', Nat.add_assoc]
    refine .done _ (.inl ⟨i + 1, _, into_two F hA hm hpc hok (fun a h ↦ one_cov F hA (by decide) h)
      ⟨one_copy F hA hm (lim_of hok) hx, by omega, by omega, h21, h24', ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩⟩)
    · show BinOp.apply .sub .W64 ((Sym.bin .add .W64 (.var 25) (.lit 1)).eval _) (g 21) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h25', h21]
    · show (elemAt (.var 4) _).eval _ = _
      rw [elemAt_eval, h25']
      show g 4 + _ = _
      rw [h4, src_elem]
    · show (elemAt (.var 20) _).eval _ = _
      rw [elemAt_eval, h24']
      show g 20 + _ = _
      rw [h20, dst_elem]
    · show BitVec.ofNat 64 0 = _
      rw [Nat.mul_zero, BitVec.neg_zero]
    · show (elemAt (.var 4) _).eval _ = _
      rw [elemAt_eval, h25']
      show g 4 + _ = _
      rw [Nat.mul_zero, Nat.add_zero, h4, src_elem]
    · show (elemAt (.var 20) _).eval _ = _
      rw [elemAt_eval, h24']
      show g 20 + _ = _
      rw [Nat.mul_zero, Nat.add_zero, h20, dst_elem]

end

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
