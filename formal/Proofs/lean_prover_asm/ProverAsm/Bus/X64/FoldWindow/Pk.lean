module

public import ProverAsm.Bus.X64.FoldWindow.N22

/-!
# `fold_scalar`'s window: the peeked run

`pk_step`: run `ν` peeked (region 12): when it starts at or before the position, the front its rows to
its end or the window's (covered, `next_in`), the next run `ν + 1`; else the front the rows to its
start or the window's end (not covered, `next_gap`), the run still peeked. Either way to the row's fold.
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Coarsen (eq64 ult64)
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

@[expose] public section

/-- The executor's `min a b`. -/
def minS (a b : Sym) : Sym := .ite (.cmp .ult .W64 a b) a b

end

public section

theorem minS_eval [Kraken.Labels] {env : Env} (a b : Sym) :
    ((minS a b).eval env).toNat = min (a.eval env).toNat (b.eval env).toNat := by
  show (if CmpOp.apply .ult .W64 (a.eval env) (b.eval env) = true then a.eval env else b.eval env).toNat = _
  rw [ult64]
  by_cases h : (a.eval env).toNat < (b.eval env).toNat
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

/-- `x ≤ y`, as the code tests it. -/
theorem le64 (x y : BitVec 64) :
    (CmpOp.apply .ult .W64 x y || CmpOp.apply .eq .W64 x y) = decide (x.toNat ≤ y.toNat) := by
  rw [ult64, eq64]
  by_cases h : x.toNat < y.toNat
  · simp only [h, decide_true, Bool.true_or]; exact (decide_eq_true (by omega)).symm
  · by_cases he : x = y
    · subst he; simp
    · have : x.toNat ≠ y.toNat := fun h' => he (BitVec.eq_of_toNat_eq h')
      rw [show (x == y) = false from beq_eq_false_iff_ne.mpr he]
      simp only [h, decide_false, Bool.false_or]
      exact (decide_eq_false (by omega)).symm

/-- The row's fold's aliases: the callees' return slot, the rows' `Vec` and the challenge. -/
theorem r18_al [Host] {k : Nat} {g : Nat → BitVec 64} {d : MachineData} (h27 : g 27 = g 17 - BitVec.ofNat 64 8)
    (h41 : g 41 = g 25) (h42 : g 42 = g 26) :
    ∀ q ∈ r18.aliases, q.1.eval (r18.envAt k g d) = (r18.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [r18, al1, al0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact al0_ok (c := r18) rfl h27 _ (List.mem_singleton_self _)
  · show g 41 = (r18.envAt k g d).base 10 + BitVec.ofInt 64 0
    rw [base_rs (rs := rs1) rfl (by decide), show rs1[10].1 = 25 from rfl, h41,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show g 42 = (r18.envAt k g d).base 11 + BitVec.ofInt 64 0
    rw [base_rs (rs := rs1) rfl (by decide), show rs1[11].1 = 26 from rfl, h42,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

section
variable [Host] {k S n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- **Run `ν`'s start and end**, loaded from region 12 at its address. -/
theorem run_loads (hI : Inp S identity values r base n m0) {d : MachineData} (hM : Mem S n m0 d) {env : Env}
    (h0 : env.mem0 = d.dmem) {ν : Nat} (hν : ν < identity.length) (hb : env.base 12 = runA m0 ν) :
    env.load 12 0 8 = BitVec.ofNat 64 identity[ν].1 ∧ env.load 12 8 8 = BitVec.ofNat 64 identity[ν].2 := by
  refine ⟨?_, ?_⟩
  · rw [load_obj hI hM h0 runs_obj (t := 16 * ν) (by simp only; omega)
      (by rw [hb, runA, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]), word_of_usizeAt ((hI.runs.2 ν hν).1)]
  · rw [load_obj hI hM h0 runs_obj (t := 16 * ν + 8) (by simp only; omega)
      (by rw [hb, runA, BitVec.add_assoc, ← BitVec.ofNat_add]), word_of_usizeAt ((hI.runs.2 ν hν).2)]

omit [Host] in
/-- **A front**: the facts at a row's fold. -/
theorem qr_mk {k0 j fl ν : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hq : QH n identity values r base m0 k0 j fl g d)
    (hd : Done values r identity base m0 k0 d') (hs : Staged values r identity g (base + k0) j d')
    (he : ∀ i ∈ sG ++ [35, 48], g' i = g i) (hfl : flag (g' 34) ≤ 1) (hcur : (g 35).toNat = base + k0 + j)
    (hlt : (g 35).toNat < (g' 36).toNat) (h37 : g' 37 = g' 36) (hE : (g' 36).toNat ≤ base + n)
    (hcov : ∀ row, base + k0 + j ≤ row → row < (g' 36).toNat → (Covered identity row ↔ flag (g' 34) = 1))
    (hpk : (g' 38).toNat ≠ 2) (hruns : (g' 37).toNat < base + n → Ahead identity (g' 37).toNat ν)
    (hpo : PeekOk identity m0 ν (g' 38).toNat (g' 39) (g' 40)) (h41 : g' 41 = vA m0) (h42 : g' 42 = xA m0)
    (h48 : (g 48).toNat = 4) :
    QR n identity values r base m0 g' d' := by
  have e35 : (g' 35).toNat = (g 35).toNat := by rw [he 35 (by simp)]
  refine ⟨k0, j, hq.keep (fun i hi => he i (by simp [hi])) hd hs ⟨ν, ⟨by omega, fun h => by omega,
      fun _ => ⟨hfl, by rw [e35, hcur], by omega, by rw [h37], hE, hcov⟩, fun h => absurd h hpk,
      fun _ h => hruns h⟩, hpo, fun _ => ⟨h41, h42⟩⟩, by omega, by rw [e35]; exact hlt,
    by rw [he 48 (by simp)]; exact h48⟩

omit [Host] in
theorem pkG_of {g : Nat → BitVec 64} {i : Nat} (h : i ≠ 39) : pkG g i = g i := by simp [pkG, h]

/-- **The peeked run**: a front from it or before it, to the row's fold. -/
theorem pk_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH pk (fun g d => Bs S n m0 g d ∧ QP n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 440 (Out S n m0) NoH r18 (fun g d => Bs S n m0 g d ∧ QR n identity values r base m0 g d) g' st' ∧
      K3 g g') st := by
  obtain ⟨hB, k0, j, hq, f34, h3537, h48, h38, h47⟩ := hA.p
  have hf := hA.fixed
  let env := pk.envAt k g st.data
  have hEv : endS.eval env = BitVec.ofNat 64 (base + n) := endE_eval hI hf
  have hEn : (BitVec.ofNat 64 (base + n)).toNat = base + n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := wend_lt hI; omega)]
  have hpos : (g 37).toNat = base + k0 + j := hq.it.pos (.inl rfl)
  have hrl := hq.row_left
  have h35 : (g 35).toNat = base + k0 + j := by rw [h3537]; exact hpos
  obtain ⟨ν, ok, po, -⟩ := hq.it
  obtain ⟨hν, h47ν, h40⟩ : ν < identity.length ∧ g 47 = runA m0 ν ∧ g 40 = runA m0 (ν + 1) := by
    rcases po.2.2.2 h38 with h | ⟨-, h9, -⟩
    · exact h
    · exact absurd h9 h47
  have hah : Ahead identity (base + k0 + j) ν := by
    have := ok.runs (by rw [pkG_of (by decide)]; omega) (by rw [pkG_of (by decide)]; omega)
    rwa [pkG_of (by decide), hpos] at this
  have hf' : Fixed m0 440 (pkG g) := hf.of_low fun i hi => pkG_of (by omega)
  have hb12 : env.base 12 = runA m0 ν := by rw [base_rs (rs := pk.rs) rfl (by decide)]; exact h47ν
  obtain ⟨l0, l8⟩ := run_loads hI hB.mem (env := env) rfl hν hb12
  have hs0 := (hI.runs.2 ν hν).1.1
  have he0 := (hI.runs.2 ν hν).2.1
  have hend := hah.2.2 hν
  have hl0 : (env.load 12 0 8).toNat = identity[ν].1 := by rw [l0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs0]
  have hl8 : (env.load 12 8 8).toNat = identity[ν].2 := by rw [l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he0]
  have mE : ∀ o, ((minS endS (.load 12 o 8)).eval env).toNat = min (base + n) (env.load 12 o 8).toNat := fun o => by
    rw [minS_eval]; show min (endS.eval env).toNat _ = _; rw [hEv, hEn]; rfl
  have hsl := sorted_lt hI.sorted hν
  obtain ⟨l0', l8'⟩ := rows_loads hI (c := pk) rfl hB
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wPk ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- inside the run, its front empty: not reached
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .ult .W64 (g 35) ((minS endS (.load 12 8 8)).eval env)) = true at c1
    change (CmpOp.apply .ult .W64 (env.load 12 0 8) (g 35) || CmpOp.apply .eq .W64 (env.load 12 0 8) (g 35)) = true at c2
    rw [ult64, mE, hl8] at c1
    rw [le64, hl0] at c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at c1 c2
    omega
  · -- inside the run: a covered front
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .ult .W64 (g 35) ((minS endS (.load 12 8 8)).eval env)) = false at c1
    change (CmpOp.apply .ult .W64 (env.load 12 0 8) (g 35) || CmpOp.apply .eq .W64 (env.load 12 0 8) (g 35)) = true at c2
    rw [ult64, mE, hl8] at c1
    rw [le64, hl0] at c2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1 c2
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σPkr) (env := env) rfl (edgeOk2_low ePkr) (by decide)
    have hkp : ∀ i ∈ sG ++ [35, 40, 47, 48], gOf σPkr env i = g i := gOf_keepAll rfl (by decide)
    have e36 : (gOf σPkr env 36).toNat = min (base + n) identity[ν].2 := by
      rw [gOf_lookup (T := minS endS (.load 12 8 8)) rfl, mE, hl8]
    have e41 : gOf σPkr env 41 = vA m0 := by rw [gOf_lookup (T := .load 8 0 8) rfl]; exact l0'
    have e42 : gOf σPkr env 42 = xA m0 := by rw [gOf_lookup (T := .load 8 8 8) rfl]; exact l8'
    have f1 : flag (gOf σPkr env 34) = 1 := by
      show flag (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 1)) = 1; rw [flag_merge]; rfl
    refine .done _ ⟨_, lstep hI hS hA rfl rfl rfl rfl hm hpc (A := pk) (B := r18) (σ := σPkr) (p := 12)
      (Q' := QR n identity values r base m0) ePkr (by decide) (fresh2_none (by decide))
      (fun _ => r18_al h27 (e41.trans ((hkp 25 (by simp [sG])).trans ((pkG_of (by decide)).symm.trans hq.b1.2.1)).symm)
        (e42.trans ((hkp 26 (by simp [sG])).trans ((pkG_of (by decide)).symm.trans hq.b1.2.2)).symm))
      (alignC_ok hI rfl hlb) fun hk => ?_, k3_keep (by decide)⟩
    obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf' hk
    refine qr_mk (g' := gOf σPkr env) (ν := ν + 1) hq hd hs (fun i hi => (hkp i (List.mem_append.mpr
      ((List.mem_append.mp hi).imp id fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))).trans (pkG_of (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, sG] at hi; omega)).symm)
      (by rw [f1]) h35 (by show (g 35).toNat < _; rw [e36]; omega) rfl (by rw [e36]; omega) (fun row h1 h2 => ?_)
      (by rw [gOf_lookup (T := .lit 0) rfl]; simp [Sym.eval]) (fun h => ?_)
      ⟨by rw [gOf_lookup (T := .lit 0) rfl]; simp [Sym.eval], hν, fun _ => (hkp 40 (by simp)).trans h40,
        fun h => absurd h (by rw [gOf_lookup (T := .lit 0) rfl]; simp [Sym.eval])⟩ e41 e42 h48
    · rw [f1]; simp only [iff_true]
      rw [e36] at h2
      exact next_in hν (by omega) (by omega) (by omega)
    · rw [show gOf σPkr env 37 = gOf σPkr env 36 from rfl, e36] at h ⊢
      rw [show min (base + n) identity[ν].2 = identity[ν].2 by omega]
      exact ahead_in hI.sorted hah hν
  · -- not reached: R15 is 1
    have c1 := hc.1
    change CmpOp.apply .eq .W64 (g 38) (BitVec.ofNat 64 2) = true at c1
    rw [eq64, beq_lit _ (by decide)] at c1
    simp only [decide_eq_true_eq] at c1
    omega
  · -- before the run, its front empty: not reached
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    change (!CmpOp.apply .ult .W64 (g 35) ((minS endS (.load 12 0 8)).eval env)) = true at c2
    change (CmpOp.apply .ult .W64 (env.load 12 0 8) (g 35) || CmpOp.apply .eq .W64 (env.load 12 0 8) (g 35)) = false at c3
    rw [ult64, mE, hl0] at c2
    rw [le64, hl0] at c3
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_false_iff_not] at c2 c3
    omega
  · -- before the run: an uncovered front
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .ult .W64 (g 35) ((minS endS (.load 12 0 8)).eval env)) = false at c1
    change (CmpOp.apply .ult .W64 (env.load 12 0 8) (g 35) || CmpOp.apply .eq .W64 (env.load 12 0 8) (g 35)) = false at c2
    rw [ult64, mE, hl0] at c1
    rw [le64, hl0] at c2
    simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at c1 c2
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σPkr') (env := env) rfl (edgeOk2_low ePkr') (by decide)
    have hkp : ∀ i ∈ sG ++ [35, 38, 40, 47, 48], gOf σPkr' env i = g i := gOf_keepAll rfl (by decide)
    have e36 : (gOf σPkr' env 36).toNat = min (base + n) identity[ν].1 := by
      rw [gOf_lookup (T := minS endS (.load 12 0 8)) rfl, mE, hl0]
    have e41 : gOf σPkr' env 41 = vA m0 := by rw [gOf_lookup (T := .load 8 0 8) rfl]; exact l0'
    have e42 : gOf σPkr' env 42 = xA m0 := by rw [gOf_lookup (T := .load 8 8 8) rfl]; exact l8'
    have f0 : flag (gOf σPkr' env 34) = 0 := by rw [gOf_lookup (T := .lit 0) rfl]; rfl
    have e39 : gOf σPkr' env 39 = runA m0 ν := by
      rw [gOf_lookup (T := .ptr 12 0) rfl]
      show env.base 12 + BitVec.ofInt 64 0 = _
      rw [hb12, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    refine .done _ ⟨_, lstep hI hS hA rfl rfl rfl rfl hm hpc (A := pk) (B := r18) (σ := σPkr') (p := 12)
      (Q' := QR n identity values r base m0) ePkr' (by decide) (fresh2_none (by decide))
      (fun _ => r18_al h27 (e41.trans ((hkp 25 (by simp [sG])).trans ((pkG_of (by decide)).symm.trans hq.b1.2.1)).symm)
        (e42.trans ((hkp 26 (by simp [sG])).trans ((pkG_of (by decide)).symm.trans hq.b1.2.2)).symm))
      (alignC_ok hI rfl hlb) fun hk => ?_, k3_keep (by decide)⟩
    obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf' hk
    have h38' : (gOf σPkr' env 38).toNat = 1 := by rw [hkp 38 (by simp)]; exact h38
    refine qr_mk (g' := gOf σPkr' env) (ν := ν) hq hd hs (fun i hi => (hkp i (List.mem_append.mpr
      ((List.mem_append.mp hi).imp id fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))).trans (pkG_of (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, sG] at hi; omega)).symm)
      (by rw [f0]; decide) h35 (by show (g 35).toNat < _; rw [e36]; omega) rfl (by rw [e36]; omega) (fun row h1 h2 => ?_)
      (by rw [h38']; decide) (fun h => ?_)
      ⟨by rw [h38']; decide, hν.le, fun h => by rw [h38'] at h; exact absurd h (by decide),
        fun _ => .inl ⟨hν, e39, (hkp 40 (by simp)).trans h40⟩⟩ e41 e42 h48
    · rw [f0]; simp only [Nat.zero_ne_one, iff_false]
      rw [e36] at h2
      exact next_gap hI.sorted hah hν h1 (by omega)
    · rw [show gOf σPkr' env 37 = gOf σPkr' env 36 from rfl, e36] at h ⊢
      exact ahead_gap hI.sorted hah hν (by omega) (by omega)

end

end

end ProverAsm.Bus.X64.FoldWindow
