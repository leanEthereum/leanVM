module

public import ProverAsm.Bus.X64.FoldWindow.H7

/-!
# `fold_scalar`'s window: a half's head

`h8_step`: a half of four scalars (RAX); with a front run and a row left in it, to the row's fold
(`r18`); else the front dropped, to the next run (`n22`). The iterator done while the slot needs a row
is not a state the window reaches (`QH.not_done`).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Coarsen (eq64 ult64)
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

@[expose] public section

/-- At the next run: no front, R13 the position, a half of four scalars. -/
def QN (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k0 j, QH n id values r base m0 k0 j 2 g d ∧ flag (g 34) = 2 ∧ g 35 = g 37 ∧ (g 48).toNat = 4 ∧
    (g 38).toNat ≠ 2

/-- At a row's fold: a front with a row left, a half of four scalars. -/
def QR (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k0 j, QH n id values r base m0 k0 j (flag (g 34)) g d ∧ flag (g 34) ≠ 2 ∧ (g 35).toNat < (g 36).toNat ∧
    (g 48).toNat = 4

end

public section

section
variable [Host] {k S n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

omit [Host] in
/-- A half's four scalars: `min 4` of a slot's scalars left. -/
theorem half4 {k0 j fl : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : QH n identity values r base m0 k0 j fl g d) :
    (if CmpOp.apply .ult .W64 (g 45) (BitVec.ofNat 64 4) = true then g 45 else BitVec.ofNat 64 4).toNat = 4 := by
  rw [minLit _ (by decide)]
  have := h.left; have := h.more; have := h.sl.sz; omega

/-- **A half's head**: to the row's fold, or the next run. -/
theorem h8_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH h8 (fun g d => Bs S n m0 g d ∧ Q8 n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (At2 k m0 440 (Out S n m0) NoH n22 (fun g d => Bs S n m0 g d ∧ QN n identity values r base m0 g d) g' st' ∨
      At2 k m0 440 (Out S n m0) NoH r18 (fun g d => Bs S n m0 g d ∧ QR n identity values r base m0 g d) g' st') ∧
      K3 g g') st := by
  obtain ⟨hB, k0, j, hq⟩ := hA.p
  have hf := hA.fixed
  have hv : ∀ i, (h8.envAt k g st.data).vars i = g i := fun _ => rfl
  have e8 := eq8_lit (g 34) (show 2 < 256 by decide)
  have b2 := beq_lit (g 38) (show 2 < 2 ^ 64 by decide)
  have hk1 : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σH8n.lookup j == none) = true := by decide
  have hk2 : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σH8r.lookup j == none) = true := by decide
  have h18n := edgeOk2_low eH8n
  have h18r := edgeOk2_low eH8r
  -- to the next run, the front dropped
  have toN : ∀ st' : MachineState, Match (h8.envAt k g st.data) wH8.S0 st'.data → st'.pc = Host.addrOf (k + n22.i) →
      (flag (g 34) = 2 ∨ (g 36).toNat ≤ (g 35).toNat) → (g 38).toNat ≠ 2 →
      ∃ g', At2 k m0 440 (Out S n m0) NoH n22 (fun g d => Bs S n m0 g d ∧ QN n identity values r base m0 g d) g' st' ∧
        K3 g g' :=
    fun st' hm hpc hfr h38 => by
    let env := h8.envAt k g st.data
    obtain ⟨-, -, -, h27⟩ := hB.keep (σ := σH8n) (env := env) rfl h18n hk1
    have hkeep38 : gOf σH8n env 38 = g 38 := gOf_keep rfl
    refine ⟨_, lstep hI hS hA rfl rfl rfl rfl hm hpc (A := h8) (B := n22) (σ := σH8n) (p := 12)
      (Q' := QN n identity values r base m0) eH8n hk1 (fresh2_none (by decide)) (fun _ => al0_ok rfl h27)
      (fun q hq => by cases hq) fun hk => ⟨k0, j, ?_, ?_, rfl, half4 hq, by rw [hkeep38]; exact h38⟩, k3_keep (by decide)⟩
    · have hkeep : ∀ i ∈ sG ++ [36, 37, 38, 39, 40, 41, 42], gOf σH8n env i = g i := gOf_keepAll rfl (by decide)
      obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf hk
      exact hq.keep (fun i hi => hkeep i (by simp [hi])) hd hs
        (hq.it.none hfr fun i hi => hkeep i (by simp at hi ⊢; omega))
    · show flag (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 2)) = 2
      rw [flag_merge]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wH8 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no front: the next run
    have c1 := hc.1
    have c2 := hc.2.1
    simp only [SBool.eval, Sym.eval, hv, e8, decide_eq_true_eq] at c2
    simp only [SBool.eval, Sym.eval, hv, eq64, b2, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    exact .done _ ((toN st' hm hpc (.inl c2) c1).imp fun _ h => ⟨.inl h.1, h.2⟩)
  · -- no front, the iterator done
    have c1 := hc.1
    have c2 := hc.2.1
    simp only [SBool.eval, Sym.eval, hv, e8, decide_eq_true_eq] at c2
    simp only [SBool.eval, Sym.eval, hv, eq64, b2, Bool.not_eq_false', decide_eq_true_eq] at c1
    exact (hq.not_done (.inl c2) c1).elim
  · -- a row of the front: its fold
    have c1 := hc.1
    have c2 := hc.2.1
    simp only [SBool.eval, Sym.eval, hv, e8, decide_eq_false_iff_not] at c2
    simp only [SBool.eval, Sym.eval, hv, ult64, decide_eq_true_eq] at c1
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σH8r) (env := h8.envAt k g st.data) rfl h18r hk2
    have hkeep : ∀ i ∈ sG ++ itG ++ [34], gOf σH8r (h8.envAt k g st.data) i = g i := gOf_keepAll rfl (by decide)
    have f34 : gOf σH8r (h8.envAt k g st.data) 34 = g 34 := hkeep 34 (by simp)
    obtain ⟨-, -, -, hvx⟩ := hq.it
    obtain ⟨h41, h42⟩ := hvx c2
    refine .done _ ⟨_, .inr (lstep hI hS hA rfl rfl rfl rfl hm hpc (A := h8) (B := r18) (σ := σH8r) (p := 12)
      (Q' := QR n identity values r base m0) eH8r hk2 (fresh2_none (by decide)) (fun _ q hq' => ?_)
      (alignC_ok hI rfl hlb) fun hk => ⟨k0, j, ?_, by rw [f34]; exact c2,
        by rw [hkeep 35 (by simp [itG]), hkeep 36 (by simp [itG])]; exact c1, half4 hq⟩), k3_keep (by decide)⟩
    · simp only [r18, al1, al0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · exact al0_ok (c := r18) rfl h27 _ (List.mem_singleton_self _)
      · show gOf σH8r (h8.envAt k g st.data) 41 = (r18.envAt k _ st'.data).base 10 + BitVec.ofInt 64 0
        rw [base_rs (rs := rs1) rfl (by decide), hkeep 41 (by simp [itG]), show rs1[10].1 = 25 from rfl,
          hkeep 25 (by simp [sG]), h41,
          hq.b1.2.1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · show gOf σH8r (h8.envAt k g st.data) 42 = (r18.envAt k _ st'.data).base 11 + BitVec.ofInt 64 0
        rw [base_rs (rs := rs1) rfl (by decide), hkeep 42 (by simp [itG]), show rs1[11].1 = 26 from rfl,
          hkeep 26 (by simp [sG]), h42,
          hq.b1.2.2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf hk
      rw [f34]
      exact hq.keep (fun i hi => hkeep i (by simp [hi])) hd hs (hq.it.congr fun i hi => hkeep i (by simp [hi]))
  · -- the front used up, the iterator done
    have c1 := hc.1
    have c2 := hc.2.1
    simp only [SBool.eval, Sym.eval, hv, eq64, b2, decide_eq_true_eq] at c1
    simp only [SBool.eval, Sym.eval, hv, ult64, decide_eq_false_iff_not, Nat.not_lt] at c2
    exact (hq.not_done (.inr c2) c1).elim
  · -- the front used up: the next run
    have c1 := hc.1
    have c2 := hc.2.1
    simp only [SBool.eval, Sym.eval, hv, eq64, b2, decide_eq_false_iff_not] at c1
    simp only [SBool.eval, Sym.eval, hv, ult64, decide_eq_false_iff_not, Nat.not_lt] at c2
    exact .done _ ((toN st' hm hpc (.inr c2) c1).imp fun _ h => ⟨.inl h.1, h.2⟩)

end

end

end ProverAsm.Bus.X64.FoldWindow
