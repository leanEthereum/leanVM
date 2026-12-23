module

public import ProverAsm.Bus.X64.Rms.PairEnd
public import ProverAsm.Bus.X64.Rms.End.W1
public import ProverAsm.Bus.X64.Rms.End.W2
public meta import ProverAsm.Bus.X64.Rms.Block

/-!
# `round_message_scalar`'s window: a block's end

At the block's end (`e715`) the code checks the block's index against `hi`'s length (a panic
otherwise), reduces the block's sums and reads `hi[block]` (`x802`, region 5), then multiplies the
sums by it (`c834`, `c875`). `QX`: the run's invariant with its totals `T` and run's sums `Sr` named
(`RunCore`), and the facts over `endArith` of `hi[block]`, the block's sums, `Sr` and `T`.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Coarsen (add64 ult64)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

@[expose] public section

/-- A block's end's arithmetic: `hi[block]`, the block's sums from `p0` to `e`, the run's sums
`Sr`, the totals `T`. -/
def endA (eq : SplitEq) (values : Array E) (p0 e : Nat) (T Sr : Msg) : Arith RB :=
  endArith 5 (eq.hi.getD (p0 / 2 ^ eq.loBits) 0) (sumAt eq values p0 e) (fun k => Sr (Fin.ofNat 4 k))
    (fun k => T (Fin.ofNat 4 k))

/-- **A block's end** from `p0` to `e`, with the facts `F`. -/
def QX (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (p0 e j' : Nat) (T Sr : Msg) (F : List (Nat × Fact RB)) (g : Nat → BitVec 64)
    (_ : MachineData) : Prop :=
  RunCore R fullPairs index identity eq values m0 p0 j' T Sr g ∧ BlkW eq p0 g ∧ (g 33).toNat = e ∧
    p0 / 2 ^ eq.loBits < eq.hi.size ∧ g 105 = hiA m0 + BitVec.ofNat 64 (24 * (p0 / 2 ^ eq.loBits)) ∧
    FactsHold (endA eq values p0 e T Sr) F g

/-- `endA` past `hi[block]`'s load. -/
def endAN (eq : SplitEq) (values : Array E) (p0 e : Nat) (T Sr : Msg) : Arith RB :=
  endArithN (eq.hi.getD (p0 / 2 ^ eq.loBits) 0) (sumAt eq values p0 e) (fun k => Sr (Fin.ofNat 4 k))
    (fun k => T (Fin.ofNat 4 k))

/-- The ghosts `QX` reads but its facts'. -/
def qxG : List Nat := allG ++ [105]

end

public section

theorem σE_keys {Sy : SState} {B : Cut2} {p fresh : Nat} (h : B.rs.length ≤ p) :
    ∀ q ∈ σE Sy B p fresh, fresh ≤ q.1 := by
  intro q hq
  simp only [σE, List.mem_append] at hq
  rcases hq with hq | hq
  · simp [σNew, List.drop_eq_nil_of_le h] at hq
  · exact σAt_keys q hq

/-- `hi[block]`'s address, as the code computes it. -/
theorem hiAt_val [Kraken.Labels] {env : Env} {a : BitVec 64} {b : Nat} (h40 : env.vars 40 = a)
    (h45 : (env.vars 45).toNat = b) : hiAt.eval env = a + BitVec.ofNat 64 (24 * b) := by
  show BinOp.apply .add .W64 (env.vars 40) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.vars 45)
    (BinOp.apply .mul .W64 (env.vars 45) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [add64, h40, mul24, h45]

theorem xsD_one {A : Type} (R : Arith A) (g : Nat → BitVec 64) (a : A) (m i : Nat) :
    xsD (Lf.val R g) (lims R [a] m i) = lwk m (R.val a i) := by
  rw [xsD_lims]; simp [Arith.sum]

theorem qx_next {R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq} {values : Array E}
    {m0 : MachineData} {p0 e j' : Nat} {T Sr : Msg} {F F' : List (Nat × Fact RB)} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : ∀ j ∈ qxG, g' j = g j)
    (hX : QX R fullPairs index identity eq values m0 p0 e j' T Sr F g d)
    (hF : FactsHold (endA eq values p0 e T Sr) F' g') :
    QX R fullPairs index identity eq values m0 p0 e j' T Sr F' g' d' := by
  obtain ⟨hC, hW, h33, hb, h105, -⟩ := hX
  have ha : ∀ j ∈ allG, g' j = g j := fun j hj => h j (List.mem_append_left _ hj)
  exact ⟨hC.congr fun j hj => ha j (invG_allG j hj), hW.congr ha, by rw [ha 33 (by decide)]; exact h33, hb,
    by rw [h 105 (by decide)]; exact h105, hF⟩

theorem qxG_lt : ∀ j ∈ qxG, j < 300 := by decide +kernel

end

public section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

/-- Where the block's end goes. -/
@[expose] def BEnd (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (p0 : Nat) (g0 : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtStop st ∨ ∃ g j' T Sr, AtR k S m0 x802 (QX R fullPairs index identity eq values m0 p0 (g0 33).toNat j' T Sr Fx802) g st ∧
    g 42 = g0 42

/-- **The block's end**: `hi`'s length checked, the block's sums reduced, `hi[block]` read. -/
theorem e715_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 736 ≤ S)
    {p0 : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 e715 (QE R fullPairs index identity eq values m0 p0) g st) :
    Eventually (step1 Host.exe) (BEnd (k := k) (S := S) R fullPairs index identity eq values m0 p0 g) st := by
  have hS' : 728 ≤ S := by omega
  obtain ⟨hR, hW, hacc⟩ := hA.p.2
  obtain ⟨j', T, Sr, hC, hT, hSr⟩ := hR.core
  have hB := hC.lb
  have hAd : ∀ q ∈ e715.dirty, q = (0, 0, 728) := fun q hq => by simpa [e715, mkL, dirtyB] using hq
  refine At2.walk hp hA (cuts := [x802.i, p953.i]) (jt := jt) w715 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (p953_step hp (to_pnc hI hS hA rfl hAd rfl hm hpc e715_953 rfl)).mono fun _ h => .inl h
  · have c := hc.1
    beta_reduce at c
    change (!CmpOp.apply .ult .W64 (g 45) (g 31)) = false at c
    rw [ult64, hB.hiN, hW.blk] at c
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c
    have ht := t715_802
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hl, hkp⟩ := ht
    set σ := σE w715.S1 x802 5 37
    set env := e715.envAt k g st.data
    have kv : ∀ j ∈ allG, gOf σ env j = g j := fun j hj => by rw [keeps_eval hkp hj]; rfl
    have g105 : gOf σ env 105 = hiA m0 + BitVec.ofNat 64 (24 * (p0 / 2 ^ eq.loBits)) := by
      rw [lkAll_eval hl (j := 105) (T := hiAt) (by simp)]
      exact hiAt_val hB.hiP hW.blk
    have hf := fixed_next (env := env) hA.fixed rfl (edge_low e715_802)
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hdrop : x802.rs.drop 5 = [(105, 24)] := rfl
    have hred := redOk_lanes (env := env) hacc red715
    refine .done _ (.inr ⟨_, j', T, Sr, rstep (B := x802) hI hS' hA rfl rfl hAd (List.mem_singleton_self _) rfl rfl rfl
      hm hpc e715_802
      (fresh_obj hI hS' hk hf rfl rfl (by decide) (by decide) rfl (by
        rw [hdrop]; intro q hq; simp only [List.mem_singleton] at hq; subst hq
        refine ⟨?_, by decide⟩
        rw [g105]
        exact obj_sub hI (o := (hiA m0, 24 * eq.hi.size)) (by simp [objs]) (t := 24 * (p0 / 2 ^ eq.loBits))
          (by simp only; omega) (by decide)))
      (fun q hq => by
        simp only [x802, mkL, List.mem_singleton] at hq
        subst hq
        show hiAt.eval (x802.envAt k (gOf σ env) st'.data) = (x802.envAt k (gOf σ env) st'.data).base 5 + BitVec.ofInt 64 0
        rw [base_of (j := 105) (n := 24) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, g105]
        exact hiAt_val (by show gOf σ env 40 = _; rw [kv 40 (by decide)]; exact hB.hiP)
          (by show (gOf σ env 45).toNat = _; rw [kv 45 (by decide)]; exact hW.blk))
      ⟨hC.congr fun j hj => kv j (invG_allG j hj), hW.congr kv, by rw [kv 33 (by decide)], c, g105, ?_⟩,
      kv 42 (by decide)⟩)
    -- the facts: the block's sums reduced, the run's sums, the totals
    intro q hq
    simp only [Fx802, List.mem_append, List.mem_map] at hq
    rcases hq with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · show gOf σ env a.1 = xsD _ (lims _ [RB.s a.2.1] a.2.2 0)
      rw [xsD_one, hred a ha]; rfl
    · show gOf σ env a.1 = xsD _ (lims _ [RB.t a.2.1] a.2.2 0)
      rw [xsD_one, kv a.1 (invG_allG _ (runSumAt_invG a ha)), hSr a ha]
      rfl
    · show gOf σ env a.1 = xsD _ (lims _ [RB.u a.2.1] a.2.2 0)
      rw [xsD_one, kv a.1 (invG_allG _ (totAt_invG a ha)), hT a ha]
      rfl

/-- **`hi[block]` read**: the first half of the products. -/
theorem x802_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {p0 e j' : Nat} {T Sr : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 x802 (QX R fullPairs index identity eq values m0 p0 e j' T Sr Fx802) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtR k S m0 c834
      (QX R fullPairs index identity eq values m0 p0 e j' T Sr Fc834) g' st' ∧ g' 42 = g 42) st := by
  have hX := hA.p.2
  obtain ⟨-, -, -, hblk, g105, hF⟩ := id hX
  refine At2.walk hp hA (cuts := [c834.i]) (jt := jt) we1 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set σ := σE we1.S0 c834 5 300
  have low : ∀ j < 300, gOf σ (x802.envAt k g st.data) j = g j := fun j hj =>
    gOf_none (lookup_none_of_keys (σE_keys (by decide)) hj)
  have hl : ∀ r o q, (endA eq values p0 e T Sr).load r o = some q →
      (x802.envAt k g st.data).load r o 8 = lwk q.2.1 ((endA eq values p0 e T Sr).val q.1 q.2.2) := by
    intro r o q h
    simp only [endA, endArith] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, ho, h8⟩ := hc
      cases h
      rw [ld hI hS hA (o := (hiA m0, 24 * eq.hi.size)) (by simp [objs]) (t := 24 * (p0 / 2 ^ eq.loBits) + o)
        (by simp only; omega)
        (by rw [base_of (j := 105) (n := 24) rfl, g105, off, BitVec.add_assoc, ← BitVec.ofNat_add]),
        show 24 * (p0 / 2 ^ eq.loBits) + o = 24 * (p0 / 2 ^ eq.loBits) + 8 * (o / 8) by omega,
        es_word hI.hiV.2 (by simpa using hblk) (by omega)]
      show _ = lwk (o / 8) (eq.hi.getD (p0 / 2 ^ eq.loBits) 0)
      simp [Array.getD, hblk]
    · cases h
  refine .done _ ⟨_, rstep (B := c834) hI hS hA rfl rfl (fun q hq => by simpa [x802, mkL, dirtyB] using hq)
    (List.mem_singleton_self _) rfl rfl rfl hm hpc edgeE1 (fresh2_none (by decide)) (fun q hq => by cases hq)
    (qx_next (fun j hj => low j (qxG_lt j hj)) hX
      (factsOk_inv (endArith_ok 5 _ _ _ _) (R := endA eq values p0 e T Sr) factsE1 hF hl)),
    low 42 (by decide)⟩

/-- **The second half of the products.** -/
theorem c834_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {p0 e j' : Nat} {T Sr : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 c834 (QX R fullPairs index identity eq values m0 p0 e j' T Sr Fc834) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtR k S m0 c875
      (QX R fullPairs index identity eq values m0 p0 e j' T Sr Fc875) g' st' ∧ g' 42 = g 42) st := by
  have hX := hA.p.2
  obtain ⟨-, -, -, -, -, hF⟩ := id hX
  refine At2.walk hp hA (cuts := [c875.i]) (jt := jt) we2 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set σ := σE we2.S0 c875 5 340
  have low : ∀ j < 340, gOf σ (c834.envAt k g st.data) j = g j := fun j hj =>
    gOf_none (lookup_none_of_keys (σE_keys (by decide)) hj)
  refine .done _ ⟨_, rstep (B := c875) hI hS hA rfl rfl (fun q hq => by simpa [c834, mkL, dirtyB] using hq)
    (List.mem_singleton_self _) rfl rfl rfl hm hpc edgeE2 (fresh2_none (by decide)) (fun q hq => by cases hq)
    (qx_next (fun j hj => low j (by have := qxG_lt j hj; omega)) hX
      (factsOk_inv (endArithN_ok _ _ _ _) (R := endAN eq values p0 e T Sr) factsE2 hF (fun _ _ _ h => by cases h))),
    low 42 (by decide)⟩

end

end ProverAsm.Bus.X64.Rms
