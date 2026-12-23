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

/-- Where a turn goes: a turn with fewer elements from the gap on, or the partition's end; ghost 21 `n`. -/
def TurnNext [Host] {s : Shape} (C : Code s) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T)
    (m0 : MachineData) (k : Nat) (eq : Bool) (μ : Nat) (n : BitVec 64) (st : MachineState) : Prop :=
  (∃ κ same g μ', μ' < μ ∧ κ ≤ 3 ∧
    AtK s k S σ xs m0 (turnCut s eq κ same) (PT C rt S L σ xs m0 eq κ same μ') g st ∧ g 21 = n) ∨
    ∃ zero g, AtK s k S σ xs m0 (fnC s eq zero) (PFn C rt S L σ xs m0 eq zero) g st ∧ g 21 = n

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
    (hp : Placed C.code k) {eq same : Bool} {μ : Nat}
    (hA : AtK s k S σ xs m0 (turnCut s eq 0 same) (PT C rt S L σ xs m0 eq 0 same μ) g st) :
    Eventually (step1 Host.exe) (TurnNext C rt S L σ xs m0 k eq μ (g 21)) st := by
  obtain ⟨σc, pre, p, ys, M, gi, kk, hT, hsame, hμ⟩ := hA.p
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
  refine .done _ (.inl ⟨1, same', _, _, by have := hT.cyc.hg; omega, by omega,
    turn_to C hs hpre hS (κ := 0) (by omega) hA hT hsame hm (κ' := 1)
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


/-- A turn's addresses below `2^64`: `v + 16 (m + 1)`, the slice after the pivot `m` elements. -/
theorem turn_bound (C : Code s) (hpre : Pre C.Le rt S L σ xs m0) {eq : Bool} {κ : Nat} {σc : RtState}
    {pre : List T} {p : T} {ys M : List T} {gi kk : Nat} {d : MachineData}
    (hT : TurnSt C rt S L σ xs m0 eq κ g d σc pre p ys M gi kk) :
    (g 20).toNat + 16 * (ys.length + 1) < 2 ^ 64 ∧ ys.length + 1 < 2 ^ 59 := by
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen : pre.length + (ys.length + 1) = xs.length := by simpa using hT.part.perm.length_eq
  rw [hT.part.v, off, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
theorem ofs_toNat {b : BitVec 64} {a : Nat} (h : b.toNat + a < 2 ^ 64) : (b + BitVec.ofNat 64 a).toNat = b.toNat + a :=
  toNat_add_ofNat _ _ h

open Classical in
/-- **The unrolled loop's second turn**: to its first while two elements remain before the end, else to the tail
loop, on the element or, at the end, on the copy. -/
theorem step_t2 (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S)
    (hp : Placed C.code k) {eq same : Bool} {μ : Nat}
    (hA : AtK s k S σ xs m0 (turnCut s eq 1 same) (PT C rt S L σ xs m0 eq 1 same μ) g st) :
    Eventually (step1 Host.exe) (TurnNext C rt S L σ xs m0 k eq μ (g 21)) st := by
  obtain ⟨σc, pre, p, ys, M, gi, kk, hT, hsame, hμ⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := C.wT2 eq same
  set E := (turnCut s eq 1 same).envAt k g st.data with hE
  have g44 := turn_g44 C (by omega) hA hT
  simp only [↓reduceIte] at g44
  obtain ⟨e32, e38⟩ := hT.ends (by omega)
  have hr1 := hT.room1 (.inl rfl)
  obtain ⟨hb, hb59⟩ := turn_bound C hpre hT
  have hgi := hT.cyc.hg
  have b0 : E.base 0 = g 17 := Env.base_eq (b := g 17) (n := s.F + 8) (by
    show ((turnCut s eq 1 same).regions g)[0]? = _; rw [Cut.regions_get, turnCut_rs0 s eq 1 same (by omega)]; rfl)
  -- the values
  have v_nx32 : nx32.eval E = g 20 + BitVec.ofNat 64 (16 * (gi + 3)) := by
    rw [ev_nx32]; show g 44 + _ = _; rw [g44, addr_add]; exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
  have v_gap32 : gap32.eval E = g 20 + BitVec.ofNat 64 (16 * (gi + 2)) := by
    rw [ev_gap32]; show g 44 + _ = _; rw [g44, addr_add]; exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
  have v_endA : endA.eval E = g 20 + BitVec.ofNat 64 (16 * (ys.length + 1)) := by
    rw [ev_endA]; show g 20 + g 38 = _; rw [e38]
  have nx_end : nx32.eval E = endA.eval E ↔ gi + 2 = ys.length := by
    rw [v_nx32, v_endA]
    constructor
    · intro h; have := ofs_inj (by omega) (by omega) h; omega
    · intro h; exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold t2Ok at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold t2Ok at h
  set kk' := kk + (if Qf C.Le eq p (M.getD (gi + 1) default) then 1 else 0) with hkk'
  set same' := decide (kk' = gi + 1) with hs'
  have hsame' : same' = true ↔ kk' = gi + 1 := by simp [hs']
  cases hst : lf.stop with
  | «at» i =>
    rw [hst] at hpc h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hi, hcd⟩, hall'⟩ | ⟨⟨hi, hcd⟩, hall'⟩
    · -- to the first turn
      subst hi
      have hu := condB_eval hc hcd
      rw [ev_unrC] at hu
      have hlt : (g 44 + BitVec.ofNat 64 32).toNat < (g 32).toNat := of_decide_eq_true hu
      have v1 : g 44 + BitVec.ofNat 64 32 = g 20 + BitVec.ofNat 64 (16 * (gi + 3)) := by rw [← v_nx32, ev_nx32]; rfl
      rw [v1, e32, ofs_toNat (by omega), ofs_toNat (by omega)] at hlt
      have hh := List.all_eq_true.mp hall' same' (by cases same' <;> simp)
      simp only [Bool.and_eq_true, beq_iff_eq] at hh
      obtain ⟨⟨⟨he, h31⟩, h44⟩, hk⟩ := hh
      have k32 := keeps_eq hk (E := E) (j := 32) (by simp)
      have k38 := keeps_eq hk (E := E) (j := 38) (by simp)
      refine .done _ (.inl ⟨0, same', _, _, by have := hT.cyc.hg; omega, by omega,
        turn_to C hs hpre hS (κ := 1) (by omega) hA hT hsame hm (κ' := 0)
        (by omega) (by rw [turnCut_i0]; exact hpc) he hsame' ?_ ?_ (fun _ => ?_) (fun h => absurd h (by omega))
        (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) (fun _ => by omega)
        (fun h => by omega) (fun h => absurd h (by omega))⟩)
      · show gOf (σOf (t1 s eq same') lf.S) _ 31 = _
        rw [gOf_of h31]; exact v_gap32
      · show gOf (σOf (t1 s eq same') lf.S) _ 44 = gOf (σOf (t1 s eq same') lf.S) _ 31 + _
        rw [gOf_of h44, gOf_of h31, v_nx32, v_gap32]
        simp only [show ¬(0 = 1) from by omega, ↓reduceIte]
        rw [show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add]
        exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
      · show gOf (σOf (t1 s eq same') lf.S) _ 32 = _ ∧ gOf (σOf (t1 s eq same') lf.S) _ 38 = _
        rw [k32, k38]; exact ⟨e32, e38⟩
    · -- to the tail loop
      subst hi
      have hu := condB_eval hc hcd
      rw [ev_unrC] at hu
      have hge : ¬(g 44 + BitVec.ofNat 64 32).toNat < (g 32).toNat := of_decide_eq_false hu
      have v1 : g 44 + BitVec.ofNat 64 32 = g 20 + BitVec.ofNat 64 (16 * (gi + 3)) := by rw [← v_nx32, ev_nx32]; rfl
      rw [v1, e32, ofs_toNat (by omega), ofs_toNat (by omega)] at hge
      set κ' := if gi + 2 = ys.length then 3 else 2 with hκ'
      have hκ'2 : 2 ≤ κ' := by rw [hκ']; split <;> omega
      have hh := List.all_eq_true.mp hall' (decide (κ' = 3)) (by cases decide (κ' = 3) <;> simp)
      have hh := List.all_eq_true.mp hh same' (by cases same' <;> simp)
      simp only [Bool.and_eq_true, beq_iff_eq] at hh
      obtain ⟨⟨⟨⟨he, h31⟩, h44⟩, h37⟩, h39⟩ := hh
      rw [← turnCut_tt s eq same' hκ'2] at he h31 h44 h37 h39
      have he' : tEdge C.cntOk (turnCut s eq 1 same) (turnCut s eq κ' same') eq same (decide (1 = 3)) (kOf s eq 1)
          (kOf s eq κ') lf = true := by
        rw [show kOf s eq κ' = .var 30 by unfold kOf; rw [ite_eq_right (by omega)]]; exact he
      refine .done _ (.inl ⟨κ', same', _, _, by have := hT.cyc.hg; omega,
        by rw [hκ']; split <;> omega, turn_to C hs hpre hS (κ := 1) (by omega) hA hT
        hsame hm (κ' := κ') (by rw [hκ']; split <;> omega) (by rw [turnCut_itt s eq same' hκ'2]; exact hpc) he'
        hsame' ?_ ?_ (fun h => absurd h (by omega)) (fun _ => ?_) (fun h => ?_) (fun h => ?_)
        (fun h => absurd h (by omega)) (fun h => ?_) (fun h => ?_)⟩)
      · rw [gOf_of h31]; exact v_gap32
      · rw [gOf_of h44, gOf_of h31, v_nx32, v_gap32, ite_eq_right (by omega),
          show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add]
        exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
      · rw [gOf_of h39]; exact v_endA
      · rw [gOf_of h37, ev_x37, ite_eq_right (fun he => by rw [nx_end] at he; rw [hκ'] at h; split at h <;> omega),
          gOf_of h31, v_nx32, v_gap32, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add]
        exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
      · rw [gOf_of h37, ev_x37, ite_eq_left (nx_end.mpr (by rw [hκ'] at h; split at h <;> omega)), b0]
      · rcases h with h | h <;> rw [hκ'] at h <;> split at h <;> omega
      · rw [hκ'] at h; split at h <;> omega
  | _ => rw [hst] at h; exact absurd h (by simp)


open Classical in
/-- **The tail loop's turn**: on an element to the next turn (on the copy at the end); on the copy to the
partition's end. -/
theorem step_tt (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S)
    (hp : Placed C.code k) {eq same : Bool} {κ μ : Nat} (h2 : 2 ≤ κ) (h3 : κ ≤ 3)
    (hA : AtK s k S σ xs m0 (turnCut s eq κ same) (PT C rt S L σ xs m0 eq κ same μ) g st) :
    Eventually (step1 Host.exe) (TurnNext C rt S L σ xs m0 k eq μ (g 21)) st := by
  obtain ⟨σc, pre, p, ys, M, gi, kk, hT, hsame, hμ⟩ := hA.p
  have hA' := hA
  rw [turnCut_tt s eq same h2] at hA'
  obtain ⟨lv, hw, hall⟩ := C.wTT eq (decide (κ = 3)) same
  set E := (turnCut s eq κ same).envAt k g st.data with hE
  have g44 := turn_g44 C h3 hA hT
  rw [ite_eq_right (by omega : ¬κ = 1)] at g44
  obtain ⟨e39, -⟩ := hT.tail h2
  obtain ⟨hb, hb59⟩ := turn_bound C hpre hT
  have hgi := hT.cyc.hg
  have hkg := hT.cyc.hk
  have b0 : E.base 0 = g 17 := Env.base_eq (b := g 17) (n := s.F + 8) (by
    show ((turnCut s eq κ same).regions g)[0]? = _; rw [Cut.regions_get, turnCut_rs0 s eq κ same h3]; rfl)
  have hend : g 44 = g 39 ↔ κ = 3 := by
    rw [g44, e39]
    constructor
    · intro h
      have := ofs_inj (by omega) (by omega) h
      by_contra h'
      have := hT.room1 (.inr (by omega)); omega
    · intro h; have := hT.room3 h; exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
  have v_nx16 : nx16.eval E = g 20 + BitVec.ofNat 64 (16 * (gi + 3)) := by
    rw [ev_nx16]; show g 44 + _ = _; rw [g44, addr_add]; exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
  refine At2.walk hp hA' (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold ttOk at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | stuck _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  rw [← turnCut_tt s eq same h2] at hm hc
  have h := List.all_eq_true.mp hall lf hlf
  unfold ttOk at h
  have htl : tlC.eval E = decide (κ ≠ 3) := by
    rw [ev_tlC]; show (!decide (g 44 = g 39)) = _
    by_cases h' : κ = 3 <;> simp [h', hend]
  set kk' := kk + (if Qf C.Le eq p (if κ = 3 then ys.getD 0 default else M.getD (gi + 1) default) then 1 else 0)
    with hkk'
  cases hst : lf.stop with
  | «at» i =>
    rw [hst] at hpc h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hi, hcd⟩, hall'⟩ | ⟨⟨hi, hcd⟩, hall'⟩
    · -- to the next turn
      subst hi
      have hu := condB_eval hc hcd
      rw [htl] at hu
      have hκ2 : κ = 2 := by have := of_decide_eq_true hu; omega
      subst hκ2
      have hr1 := hT.room1 (.inr rfl)
      set same' := decide (kk' = gi + 1) with hs'
      have hsame' : same' = true ↔ kk' = gi + 1 := by simp [hs']
      set κ' := if gi + 2 = ys.length then 3 else 2 with hκ'
      have hκ'2 : 2 ≤ κ' := by rw [hκ']; split <;> omega
      have hh := List.all_eq_true.mp hall' (decide (κ' = 3)) (by cases decide (κ' = 3) <;> simp)
      have hh := List.all_eq_true.mp hh same' (by cases same' <;> simp)
      simp only [Bool.and_eq_true, beq_iff_eq] at hh
      obtain ⟨⟨⟨⟨he, h31⟩, h44⟩, h37⟩, hk⟩ := hh
      rw [← turnCut_tt s eq same' hκ'2, ← turnCut_tt s eq same h2] at he
      rw [← turnCut_tt s eq same' hκ'2] at h31 h44 h37 hk
      have he' : tEdge C.cntOk (turnCut s eq 2 same) (turnCut s eq κ' same') eq same (decide (2 = 3)) (kOf s eq 2)
          (kOf s eq κ') lf = true := by
        rw [show kOf s eq κ' = .var 30 by unfold kOf; rw [ite_eq_right (by omega)]]; exact he
      have k39 := keeps_eq hk (E := E) (j := 39) (by simp)
      have hne : nx16.eval E = (Sym.var 39).eval E ↔ gi + 2 = ys.length := by
        rw [v_nx16]; show _ = g 39 ↔ _; rw [e39]
        constructor
        · intro h; have := ofs_inj (by omega) (by omega) h; omega
        · intro h; exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
      refine .done _ (.inl ⟨κ', same', _, _, by have := hT.cyc.hg; omega,
        by rw [hκ']; split <;> omega, turn_to C hs hpre hS (κ := 2) (by omega) hA hT
        hsame hm (κ' := κ') (by rw [hκ']; split <;> omega) (by rw [turnCut_itt s eq same' hκ'2]; exact hpc) he'
        hsame' ?_ ?_ (fun h => absurd h (by omega)) (fun _ => ?_) (fun h => ?_) (fun h => ?_)
        (fun h => absurd h (by omega)) (fun h => ?_) (fun h => ?_)⟩)
      · rw [gOf_of h31]; show g 44 = _; rw [g44]
      · rw [gOf_of h44, gOf_of h31, v_nx16, ite_eq_right (by omega),
          show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl]
        show _ = g 44 + _
        rw [g44, addr_add]
        exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
      · rw [k39]; exact e39
      · rw [gOf_of h37, ev_x37, ite_eq_right (fun he => by rw [hne] at he; rw [hκ'] at h; split at h <;> omega),
          gOf_of h31, v_nx16, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl]
        show _ = g 44 + _
        rw [g44, addr_add]
        exact congrArg (g 20 + BitVec.ofNat 64 ·) (by omega)
      · rw [gOf_of h37, ev_x37, ite_eq_left (hne.mpr (by rw [hκ'] at h; split at h <;> omega)), b0]
      · rcases h with h | h <;> rw [hκ'] at h <;> split at h <;> omega
      · rw [hκ'] at h; split at h <;> omega
    · -- to the partition's end
      subst hi
      have hu := condB_eval hc hcd
      rw [htl] at hu
      have hκ3 : κ = 3 := by have := of_decide_eq_false hu; simpa using this
      subst hκ3
      set zero := decide (kk' = 0) with hz
      have he := List.all_eq_true.mp hall' zero (by cases zero <;> simp)
      rw [← turnCut_tt s eq same h2] at he
      exact .done _ (.inr ⟨zero, _, fin_to C hs hpre hS hA hT hsame hm (by cases eq <;> exact hpc) he
        (by simp [hz, kk'])⟩)
  | stuck _ =>
    -- the count below `n`: no panic
    exfalso
    rw [hst] at h
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨-, c, hcm, hcb, hcc⟩ := h
    have hcv := condsOk_mem hc hcm
    cases hy : ultN c.1 with
    | none => rw [hy] at hcc; cases hcc
    | some y =>
      rw [hy] at hcc
      have hpb : p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64 := by
        have := hT.part.mem pre.length (by simp)
        rw [List.getElem_append_right (by omega)] at this
        simp only [Nat.sub_self, List.getElem_cons_zero] at this
        exact ⟨this.1.1, this.2.1⟩
      obtain ⟨hx0, hx1, hxl0, hxl1⟩ := turn_x C hpre h3 hA hT
      have hk30 : (Sym.var 30).eval E = BitVec.ofNat 64 kk := by
        have := hT.cnt; unfold kOf at this; rw [ite_eq_right (by omega)] at this; exact this
      have hcn := C.hcnt E eq _ _ _ y p _ hcc hT.piv hx0 hx1 hxl0 hxl1 hpb.1 hpb.2
      rw [hk30] at hcn
      have hyv : (y.eval E).toNat ≤ kk + 1 := by
        rcases hcn with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
          exact Nat.mod_le _ _
        · rw [h1, BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans (by omega)
      have h21 : E.vars 21 = BitVec.ofNat 64 (ys.length + 1) := hT.part.n
      rw [ultN_eq hy] at hcv
      have : (SBool.cmp .ult .W64 y (.var 21)).eval E = true := by
        show CmpOp.apply .ult .W64 (y.eval E) (E.vars 21) = true
        rw [Coarsen.ult64, h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [decide_eq_true_eq]; omega
      rw [this] at hcv
      simp at hcb
      rw [hcb] at hcv
      cases hcv
  | _ => rw [hst] at h; exact absurd h (by simp)


/-- **The partition's loops**: from a turn's cut, the partition's end. -/
theorem part_loop (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S)
    (hp : Placed C.code k) {eq : Bool} :
      ∀ (μ κ : Nat) (same : Bool) (g : Nat → BitVec 64) (st : MachineState), κ ≤ 3 →
      AtK s k S σ xs m0 (turnCut s eq κ same) (PT C rt S L σ xs m0 eq κ same μ) g st →
      Eventually (step1 Host.exe)
        (fun st => ∃ zero g', AtK s k S σ xs m0 (fnC s eq zero) (PFn C rt S L σ xs m0 eq zero) g' st ∧
          g' 21 = g 21) st := by
  intro μ
  induction μ using Nat.strong_induction_on with
  | _ μ ih =>
    intro κ same g st hκ hA
    have hstep : Eventually (step1 Host.exe) (TurnNext C rt S L σ xs m0 k eq μ (g 21)) st := by
      obtain rfl | rfl | h2 : κ = 0 ∨ κ = 1 ∨ 2 ≤ κ := by omega
      · exact step_t1 C hs hpre hS hp hA
      · exact step_t2 C hs hpre hS hp hA
      · exact step_tt C hs hpre hS hp h2 hκ hA
    refine hstep.bind fun st' h => ?_
    rcases h with ⟨κ', same', g', μ', hlt, hκ', hA', h21⟩ | h
    · exact (ih μ' hlt κ' same' g' st' hκ' hA').mono fun _ ⟨z, g'', h, e⟩ => ⟨z, g'', h, e.trans h21⟩
    · exact .done _ h

end

end

end ProverAsm.Bus.X64.Sort.QsK
