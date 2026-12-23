module

public import ProverAsm.Bus.X64.Sort.QsK.Turn

/-!
# The 16-byte quicksorts: the partition's loops

`turn_step`: from a turn's cut, to the next turn's cut or to the partition's end (`fs`, `fe`). The unrolled loop's
first turn goes to its second (`step_t1`); the second to the first while two elements remain before the end, else to
the tail loop, on an element or, at the end, on the copy (`step_t2`); the tail loop's turn on an element to the next
(`step_tE`), on the copy to the partition's end (`step_tC`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-! ## The loops' values -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_nx32 : nx32.eval E = E.vars 44 + BitVec.ofNat 64 32 := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (E.vars 44) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.add_comm _ _

theorem ev_gap32 : gap32.eval E = E.vars 44 + BitVec.ofNat 64 16 := by
  show BinOp.apply .add .W64 (nx32.eval E) (BitVec.ofNat 64 (2 ^ 64 - 16)) = _
  rw [ev_nx32]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 32 + BitVec.ofNat 64 (2 ^ 64 - 16) = BitVec.ofNat 64 16 by decide]

theorem ev_nx16 : nx16.eval E = E.vars 44 + BitVec.ofNat 64 16 := by
  show BinOp.apply .add .W64 (E.vars 44) (BitVec.ofNat 64 16) = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ev_endA : endA.eval E = E.vars 20 + E.vars 38 := by
  show BinOp.apply .add .W64 (E.vars 20) (E.vars 38) = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ev_x37 (s : Shape) (nx e : Sym) : (x37 s nx e).eval E =
    if nx.eval E = e.eval E then E.base 0 + BitVec.ofInt 64 s.copyO else nx.eval E := by
  show (if (SBool.cmp .eq .W64 nx e).eval E then _ else _) = _
  rw [ev_eq]
  by_cases h : nx.eval E = e.eval E <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> rfl

theorem ev_unrC : unrC.eval E = decide ((E.vars 44 + BitVec.ofNat 64 32).toNat < (E.vars 32).toNat) := by
  show CmpOp.apply .ult .W64 (nx32.eval E) (E.vars 32) = _
  rw [Coarsen.ult64, ev_nx32]

theorem ev_tlC : tlC.eval E = !decide (E.vars 44 = E.vars 39) := by
  show (!(SBool.cmp .eq .W64 (.var 44) (.var 39)).eval E) = _
  rw [ev_eq]
  rfl

/-- A ghost an edge gives as `x`. -/
theorem gOf_of {σ' : List (Nat × Sym)} {j : Nat} {x : Sym} (h : sv σ' j = x) : gOf σ' E j = x.eval E := by
  show (sv σ' j).eval E = _
  rw [h]

end

/-- Offsets from a base. -/
theorem ofs_inj {b : BitVec 64} {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64)
    (h : b + BitVec.ofNat 64 a = b + BitVec.ofNat 64 c) : a = c :=
  (ofNat_inj ha hc).mp (add_left_cancel h)

/-- Where a turn goes. -/
def TurnNext [Host] {s : Shape} (C : Code s) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T)
    (m0 : MachineData) (k : Nat) (eq : Bool) (st : MachineState) : Prop :=
  (∃ κ same g, κ ≤ 3 ∧ AtK s k S σ xs m0 (turnCut s eq κ same) (PT C rt S L σ xs m0 eq κ same) g st) ∨
    ∃ zero g, AtK s k S σ xs m0 (fnC s eq zero) (PFn C rt S L σ xs m0 eq zero) g st

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData} {s : Shape}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The next element's address at a turn's cut: the gap's plus `16`, but at the second turn of the unrolled loop. -/
theorem turn_g44 (C : Code s) {eq : Bool} {κ : Nat} {same : Bool} (hκ : κ ≤ 3)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtK s k S σ xs m0 (turnCut s eq κ same) P g st)
    {σc : RtState} {pre : List T} {p : T} {ys M : List T} {gi kk : Nat}
    (hT : TurnSt C rt S L σ xs m0 eq κ g st.data σc pre p ys M gi kk) :
    g 44 = g 20 + BitVec.ofNat 64 (16 * (gi + if κ = 1 then 1 else 2)) := by
  by_cases h2 : 2 ≤ κ
  · rw [(hT.tail h2).2, hT.gap, ite_eq_right (by omega : ¬κ = 1), BitVec.add_assoc]
    show g 20 + (BitVec.ofNat 64 (16 * (gi + 1)) + BitVec.ofNat 64 16) = _
    rw [← BitVec.ofNat_add]
    exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
  · have hl : (turnCut s eq κ same).S.aliases.lookup (.var 44) = some (1, if κ = 1 then 0 else 16) := by
      show (turnCut s eq κ same).aliases.lookup _ = _
      obtain rfl | rfl : κ = 0 ∨ κ = 1 := by omega
      all_goals cases eq <;> cases same <;> simp [turnCut, t1, t2, m1, m2, e1, e2, turn]
    have h := hA.m.aliases _ _ _ hl
    have r1 : ((turnCut s eq κ same).envAt k g st.data).regions[1]? = some (g 31, if κ = 3 then 16 else 32) := by
      show ((turnCut s eq κ same).regions g)[1]? = _
      rw [Cut.regions_get, turnCut_rs s eq κ same hκ]; rfl
    rw [Env.base_eq r1] at h
    show g 44 = _
    rw [show g 44 = _ from h, hT.gap]
    obtain rfl | rfl : κ = 0 ∨ κ = 1 := by omega
    · show g 20 + BitVec.ofNat 64 (16 * (gi + 1)) + BitVec.ofInt 64 16 = g 20 + BitVec.ofNat 64 (16 * (gi + 2))
      rw [BitVec.add_assoc, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
    · show g 20 + BitVec.ofNat 64 (16 * (gi + 1)) + BitVec.ofInt 64 0 = g 20 + BitVec.ofNat 64 (16 * (gi + 1))
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]


omit [Host] in
theorem turnCut_i1 (s : Shape) (eq same : Bool) : (turnCut s eq 1 same).i = (t2 s eq true).i := by cases eq <;> rfl

omit [Host] in
theorem turnCut_i0 (s : Shape) (eq same : Bool) : (turnCut s eq 0 same).i = (t1 s eq true).i := by cases eq <;> rfl

omit [Host] in
theorem turnCut_itt (s : Shape) (eq same : Bool) {κ : Nat} (hκ : 2 ≤ κ) :
    (turnCut s eq κ same).i = (tt s eq false true).i := by
  unfold turnCut; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; cases eq <;> cases decide (κ = 3) <;> rfl

omit [Host] in
theorem turnCut_tt (s : Shape) (eq same : Bool) {κ : Nat} (hκ : 2 ≤ κ) :
    turnCut s eq κ same = tt s eq (decide (κ = 3)) same := by
  unfold turnCut; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

open Classical in
/-- **The unrolled loop's first turn** to its second. -/
theorem step_t1 (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S)
    (hp : Placed C.code k) {eq same : Bool}
    (hA : AtK s k S σ xs m0 (turnCut s eq 0 same) (PT C rt S L σ xs m0 eq 0 same) g st) :
    Eventually (step1 Host.exe) (TurnNext C rt S L σ xs m0 k eq) st := by
  obtain ⟨σc, pre, p, ys, M, gi, kk, hT, hsame⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := C.wT1 eq same
  have g44 := turn_g44 C (by omega) hA hT
  simp only [show ¬(0 = 1) from by omega, ↓reduceIte] at g44
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    simp only [t1Ok, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1]; trivial
  intro st' ⟨hm, _, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  simp only [t1Ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hst, hall'⟩ := h
  rw [hst] at hpc
  set same' := decide (kk + (if Qf C.Le eq p (M.getD (gi + 1) default) then 1 else 0) = gi + 1) with hs'
  have hh := List.all_eq_true.mp hall' same' (by cases same' <;> simp)
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨he, h31⟩, h44⟩, hk⟩ := hh
  have k32 := keeps_eq hk (E := (turnCut s eq 0 same).envAt k g st.data) (j := 32) (by simp)
  have k38 := keeps_eq hk (E := (turnCut s eq 0 same).envAt k g st.data) (j := 38) (by simp)
  have hr0 := hT.room0 rfl
  refine .done _ (.inl ⟨1, same', _, by omega, turn_to C hs hpre hS (κ := 0) (by omega) hA hT hsame hm (κ' := 1)
    (by omega) (by rw [turnCut_i1]; exact hpc) he (by simp [hs']) ?_ ?_ (fun _ => ?_) (fun h => absurd h (by omega))
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
    (fun _ => by omega) (fun h => absurd h (by omega))⟩)
  · show gOf (σOf (t2 s eq same') lf.S) _ 31 = _
    rw [gOf_of h31]; exact g44
  · show gOf (σOf (t2 s eq same') lf.S) _ 44 = gOf (σOf (t2 s eq same') lf.S) _ 31 + _
    rw [gOf_of h44, gOf_of h31]
    simp only [↓reduceIte]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show gOf (σOf (t2 s eq same') lf.S) _ 32 = _ ∧ gOf (σOf (t2 s eq same') lf.S) _ 38 = _
    rw [k32, k38]; exact hT.ends (by omega)

end

end

end ProverAsm.Bus.X64.Sort.QsK
