module

public import ProverAsm.Bus.X64.Rms.Pair
public import ProverAsm.Bus.X64.Rms.Body.W9
public meta import ProverAsm.Bus.X64.Rms.Body.W9
public meta import ProverAsm.Bus.X64.Rms.Block

/-!
# `round_message_scalar`'s window: a pair's end

From `c474` the pair's summand is added to the accumulators (`accInv_step`, `summand_eq`): the next
pair (`h0`) or, the block's last pair done, the block's end (`e715`, `QE`).
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Coarsen (add64 eq64)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

@[expose] public section

/-- **The block's end**: the accumulators the block's terms. -/
def QE (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (p0 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RunInv R fullPairs index identity eq values m0 p0 g d ∧ BlkW eq p0 g ∧
    AccInv Fh0 g (sumAt eq values p0 (g 33).toNat)

end

public section

theorem fc474_acc : ∀ k < 4, ∀ c < 3, ∀ w < 2, ghostOf Fc474 (.acc k c w) = ghostOf Fh0 (.acc k c w) := by
  heavy_decide

theorem new9 : Fh0.all (fun q => ((σAt w9.S0 h0 60).lookup q.1).isSome) = true := by heavy_decide

theorem new9e : Fh0.all (fun q => ((σAt w9.S0 e715 60).lookup q.1).isSome) = true := by heavy_decide

theorem fh0_has : ∀ k < 4, ∀ c < 3, ∀ w < 2, (ghostOf Fh0 (.acc k c w)).isSome := by heavy_decide

/-- The accumulators read only their facts' ghosts. -/
theorem accInv_same {F F' : List (Nat × Fact RD)} {g : Nat → BitVec 64} {S : Nat → E}
    (h : ∀ k < 4, ∀ c < 3, ∀ w < 2, ghostOf F' (.acc k c w) = ghostOf F (.acc k c w)) (hI : AccInv F g S) :
    AccInv F' g S := by
  intro k hk c hc
  obtain ⟨j0, j1, e0, e1, hv⟩ := hI k hk c hc
  exact ⟨j0, j1, by rw [h k hk c hc 0 (by decide), e0], by rw [h k hk c hc 1 (by decide), e1], hv⟩

theorem accInv_ext {F : List (Nat × Fact RD)} {g : Nat → BitVec 64} {S S' : Nat → E}
    (h : ∀ k < 4, S k = S' k) (hI : AccInv F g S) : AccInv F g S' := by
  intro k hk c hc
  obtain ⟨j0, j1, e0, e1, hv⟩ := hI k hk c hc
  exact ⟨j0, j1, e0, e1, by rw [hv, h k hk]⟩

/-- **A pair's summand**: the block's terms one more. -/
theorem sumAt_succ (eq : SplitEq) (values : Array E) {p0 p : Nat} (hp : p0 ≤ p) {k : Nat} (hk : k < 4) :
    sumAt eq values p0 p k + incr (pairR eq values p) k = sumAt eq values p0 (p + 1) k := by
  simp only [sumAt, eq.blockSum_succ (termR values) hp, add4]
  congr 1
  have := summand_eq 5 6 values p (eq.lo.getD (p % 2 ^ eq.loBits) 0) (Fin.ofNat 4 k)
  rw [termR, this]
  simp [pairR, Nat.mod_eq_of_lt hk]

end

public section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

/-- Where a pair's end goes. -/
@[expose] def PairEnd (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (p0 p : Nat) (g0 : Nat → BitVec 64) (st : MachineState) : Prop :=
  ∃ g, (AtR k S m0 h0 (QH R fullPairs index identity eq values m0 p0 (p + 1)) g st ∧ g 42 = g0 42) ∨
    (AtR k S m0 e715 (QE R fullPairs index identity eq values m0 p0) g st ∧ g 42 = g0 42 ∧ (g 33).toNat = p + 1)

/-- **A pair's end**: its summand added; the next pair, or the block's end. -/
theorem c474_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {p0 p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 c474 (QB R fullPairs index identity eq values m0 p0 p Fc474) g st) :
    Eventually (step1 Host.exe) (PairEnd (k := k) (S := S) R fullPairs index identity eq values m0 p0 p g) st := by
  obtain ⟨hK, hsz, hlo, h20, h21, hF, hacc⟩ := hA.p.2
  have hp56 := pos_small hI hK
  have hl := pair_loads hI hS rfl hA hsz hlo h20 h21
  have hacc' := accInv_same fc474_acc hacc
  have hsum : ∀ (σ : List (Nat × Sym)), factsOk R0 σ Fc474 Fh0 (accSpec R0) = true →
      Fh0.all (fun q => (σ.lookup q.1).isSome) = true →
      AccInv Fh0 (gOf σ (c474.envAt k g st.data)) (sumAt eq values p0 (p + 1)) := fun σ hf hn =>
    accInv_ext (fun k hk => sumAt_succ eq values hK.le hk)
      (accInv_step (R := pairR eq values p) (arith_ok 5 6 _ _) (σ := σ) (F' := Fh0)
        (by rw [factsOk_pair, accSpec_pair]; exact hf) hF hl hacc'
        (fun q hq _ _ _ _ => List.all_eq_true.mp hn q hq) fh0_has)
  have e33 : g 33 = g 60 + 1#64 ↔ (g 33).toNat = p + 1 := by
    rw [← hK.cur]
    constructor
    · intro h; rw [h, BitVec.toNat_add]; simp; rw [hK.cur]; omega
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_add, hK.cur]; simp; omega
  refine At2.walk hp hA (cuts := [h0.i, 715]) (jt := jt) w9 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next pair
    have c := hc.1
    beta_reduce at c
    change (!CmpOp.apply .eq .W64 (g 33) (BinOp.apply .add .W64 (g 60) (BitVec.ofNat 64 1))) = true at c
    rw [eq64, add64] at c
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at c
    have hne : (g 33).toNat ≠ p + 1 := fun h => c (e33.mpr h)
    have hlt := hK.lt
    have ht := t474_180
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hlk, hkp⟩ := ht
    set σ := σAt w9.S0 h0 60
    set env := c474.envAt k g st.data
    have kv : ∀ j ∈ allG, gOf σ env j = g j := fun j hj => by rw [keeps_eval hkp hj]; rfl
    have g60 : gOf σ env 60 = g 60 + 1#64 := by
      rw [lkAll_eval hlk (j := 60) (T := .bin .add .W64 (.var 60) (.lit 1)) (by simp)]
      show BinOp.apply .add .W64 (g 60) (BitVec.ofNat 64 1) = _
      rw [add64]
    refine .done _ ⟨_, .inl ⟨rstep (B := h0) hI hS hA rfl rfl (fun q hq => by simpa [c474, mkL, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc edge9 (fresh2_none (by decide)) (fun q hq => by cases hq)
      ⟨⟨hK.run.congr fun j hj => kv j (invG_allG j hj), hK.w.congr kv, ?_, by have := hK.le; omega, ?_, ?_, ?_⟩,
        hsum σ facts9 new9⟩, kv 42 (by decide)⟩⟩
    · rw [g60, BitVec.toNat_add, hK.cur]; simp; omega
    · rw [kv 33 (by decide)]; omega
    · rw [lkAll_eval hlk (j := 61) (T := .bin .add .W64 (.lit 8) (.var 61)) (by simp)]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 61) = _
      rw [add64, hK.r9]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [lkAll_eval hlk (j := 63) (T := .bin .add .W64 (.lit 192) (.var 63)) (by simp), kv 39 (by decide)]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 63) = _
      rw [add64, hK.rbx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  · -- the block's end
    have c := hc.1
    beta_reduce at c
    change (!CmpOp.apply .eq .W64 (g 33) (BinOp.apply .add .W64 (g 60) (BitVec.ofNat 64 1))) = false at c
    rw [eq64, add64] at c
    simp only [Bool.not_eq_false', beq_iff_eq] at c
    have h33 := e33.mp c
    set σ := σAt w9.S0 e715 60
    set env := c474.envAt k g st.data
    have kv : ∀ j ∈ allG, gOf σ env j = g j := fun j hj => by rw [keeps_eval t474_715 hj]; rfl
    refine .done _ ⟨_, .inr ⟨rstep (B := e715) hI hS hA rfl rfl (fun q hq => by simpa [c474, mkL, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc edge9e (fresh2_none (by decide)) (fun q hq => by cases hq)
      ⟨hK.run.congr fun j hj => kv j (invG_allG j hj), hK.w.congr kv, ?_⟩, kv 42 (by decide),
      by rw [kv 33 (by decide), h33]⟩⟩
    rw [kv 33 (by decide), h33]
    exact hsum σ facts9e new9e

end

end ProverAsm.Bus.X64.Rms
