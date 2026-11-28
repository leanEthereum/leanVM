/-
  LeanVM.Guest.Emit.CallSim

  The soundness steps of the emitter's calls, loop tails and returns: the run through `emitCall`,
  `emitTail`, `emitDispatch` and `retCopies`, and the claims of `call`, `callIf`, `dispatch` and
  `ret`.
-/

module

public import LeanVM.Guest.Emit.RunSim
public import LeanVM.Guest.Local.CallSound

/-!
# Calls, loop tails and returns

The run through each piece of a call's lowering (`Emit/Emit.lean`), from a state it simulates
(`Sim`) to the state after it, the code agreeing with a later state (`Agrees`, `Grows`):

* `sim_put`: one emitted instruction other than a `JUMP`: the code's instruction there holds, the
  run one offset on; `code_jump`, a `JUMP`'s code. `need_eq`: a test the code passed.
* `derefsFrom_sim`: the stores and loads through a callee frame pointer.
* `emitCall_sim`: a call's lowering, its return registers its own (`form` bit `2` clear): the
  condition is a word of `K`; when it is not zero, the callee entered at the frame `pv` the
  arguments were stored into (`CallFrame`), its contract (`FunSpecLtReached`) returning the run
  with its postcondition, the returned words those of the frame; the run at the state after.
* `retCopies_sim`: a return's copies, the returned words then the frame's return area.

The callee's precondition is the hypothesis `hP` on the frame the call sets up (`CallFrame`), the
callee's contract `hC`: discharging them from the program's checks is the glue's.
-/

namespace LeanVM.Guest.EmitFacts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.Emit

public section

variable {E : Env}

/-! ## The scope through the freshness bookkeeping -/

theorem sc_freshW (c : ℕ) (st : Emit.St) : (freshW c st).sc = st.sc := by
  unfold freshW; cases bit st.may c <;> rfl

theorem sc_rdC (c : ℕ) (st : Emit.St) : (rdC c st).sc = st.sc := by
  unfold rdC; cases bit st.must c <;> rfl

theorem sc_freshL : ∀ (cs : List ℕ) (st : Emit.St), (freshL cs st).sc = st.sc
  | [], _ => rfl
  | c :: cs, st => (sc_freshL cs (freshW c st)).trans (sc_freshW c st)

theorem sc_rdL : ∀ (cs : List ℕ) (st : Emit.St), (rdL cs st).sc = st.sc
  | [], _ => rfl
  | c :: cs, st => (sc_rdL cs (rdC c st)).trans (sc_rdC c st)

theorem sc_wArith (a b c : ℕ) (st : Emit.St) : (wArith a b c st).sc = st.sc := by
  unfold wArith
  split
  · rfl
  · exact sc_freshW _ _
  · exact sc_freshW _ _
  · exact sc_freshW _ _
  · rfl

theorem sc_wSet (o : ℕ) (k : Imm) (st : Emit.St) : (wSet o k st).sc = st.sc := by
  unfold wSet; cases bit st.may o <;> cases availSet st.sc o k <;> rfl

theorem sc_wDeref (o : ℕ) (st : Emit.St) : (wDeref o st).sc = st.sc := by
  unfold wDeref; cases bit st.must o <;> cases bit st.may o <;> rfl

theorem sc_eff (i : EInstr) (st : Emit.St) : (eff i st).sc = st.sc := by
  cases i with
  | xor => exact sc_wArith _ _ _ _
  | mul => exact sc_wArith _ _ _ _
  | set => exact sc_wSet _ _ _
  | deref o1 o2 o3 m =>
    cases m
    · exact (sc_wDeref _ _).trans (sc_rdC _ _)
    · exact sc_rdC _ _
    · exact sc_rdC _ _
  | slot => exact (sc_wDeref _ _).trans (sc_rdC _ _)
  | jump => exact ((sc_rdC _ _).trans (sc_rdC _ _)).trans (sc_rdC _ _)
  | keccak => exact (sc_freshL _ _).trans (sc_rdL _ _)
  | fail => rfl

theorem put_sc (i : EInstr) (st : Emit.St) : (put i st).sc = st.sc := sc_eff i st

theorem put_pc (i : EInstr) (st : Emit.St) : (put i st).pc = st.pc + 1 := by
  show Nat.succ (eff i st).pc = _
  rw [(keeps_eff i st).2.1]

theorem put_out (i : EInstr) (st : Emit.St) : (put i st).out = i :: st.out := by
  show i :: (eff i st).out = _
  rw [(keeps_eff i st).1]

/-! ## The run through emitted instructions -/

/-- The run at a state is at any state that keeps its output and scope. -/
theorem Sim.keep {st st' : Emit.St} {k : ℕ} (h : Sim E st k) (hk : Keeps st st') (hs : st'.sc = st.sc) :
    Sim E st' k :=
  ⟨h.le, by rw [hk.2.1]; exact h.safe, by rw [hs]; exact h.scope, by rw [hk.2.1, hk.1]; exact h.pc⟩

/-- **A test the code passed**: an agreeing later state, the test true and the state kept. -/
theorem need_eq {st fin : Emit.St} {b : Bool} {w : ℕ} (hA : Agrees E fin) (hg : Grows (need b w st) fin) :
    b = true ∧ need b w st = st := by
  cases b
  · exfalso
    obtain ⟨new, ho, -⟩ := hg
    apply hA.no_fail w
    rw [ho]
    simp [need, push]
  · exact ⟨rfl, rfl⟩

/-- **The code at the next emitted instruction**: one `instrOk` accepts. -/
theorem code_put {st fin : Emit.St} {i : EInstr} (hA : Agrees E fin) (hg : Grows (put i st) fin)
    (hpc : st.pc = st.out.length) : ∃ ins, E.code[st.pc]? = some ins ∧ instrOk E.X ins i = true := by
  apply (hA.of_grows hg).1 st.pc i
  rw [put_out, List.reverse_cons, hpc, List.getElem?_append_right (by simp)]
  simp

/-- **One emitted instruction other than a `JUMP`**: the code's there holds, and the run is at
the state after it with a step fewer. -/
theorem put_sim (hE : EnvOk E) {st fin : Emit.St} {k : ℕ} {i : EInstr} (hS : Sim E st k)
    (hA : Agrees E fin) (hg : Grows (put i st) fin) (hj : ∀ a b c, i ≠ .jump a b c) :
    ∃ ins k', E.code[st.pc]? = some ins ∧ instrOk E.X ins i = true ∧ k = k' + 1 ∧
      Guest.Holds E.L (E.X.entry + st.pc) E.fp ins ∧ Sim E (put i st) k' := by
  obtain ⟨ins, hw, hok⟩ := code_put hA hg hS.pc
  have hj' : ins.isJump = false := by
    cases ins with
    | jump a b c =>
      cases i <;> simp [instrOk] at hok
      exact absurd rfl (hj _ _ _)
    | _ => rfl
  obtain ⟨k', rfl, hO, hs⟩ := step_plain hE.fetch hw hj' hS.safe
  refine ⟨ins, k', hw, hok, rfl, holds_of_insHolds hj' (hO ins hw), ⟨by have := hS.le; omega, ?_, ?_, ?_⟩⟩
  · rw [put_pc, ← Nat.add_assoc]; exact hs
  · rw [put_sc]; exact hS.scope
  · rw [put_pc, put_out, hS.pc]; rfl

theorem instrOk_jump {X : Emit.Ctx} {ins : OffsetInstruction} {a b c : ℕ}
    (h : instrOk X ins (.jump a b c) = true) : ins = .jump a b c := by
  cases ins with
  | jump x y z =>
    simp only [instrOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  | _ => simp [instrOk] at h

theorem instrOk_deref {X : Emit.Ctx} {ins : OffsetInstruction} {a b c : ℕ} {m : DerefMode}
    (h : instrOk X ins (.deref a b c m) = true) : ins = .deref a b c m := by
  cases ins with
  | deref o1 o2 o3 m' =>
    simp only [instrOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hm⟩ := h
    cases m <;> cases m' <;> simp_all [modeEq]
  | _ => simp [instrOk] at h

/-- `g^e` by its bits, as `gpOk` reads them. -/
theorem gpOk_sound {X : Emit.Ctx} (hp : X.pows.Ok) {k0 e : ℕ} (h : gpOk X k0 e = true) :
    OffsetInstruction.immediateWord k0 0 = ofK (addressOfIndex e) := by
  unfold gpOk at h
  by_cases h1 : k0 = 1
  · subst h1
    simp only [show Nat.beq 1 1 = true from rfl, Bool.cond_true, Nat.beq_eq] at h
    subst h
    rw [gpow_zero']
    exact imm_of_ofBits K.ofBits_one
  · rw [show Nat.beq k0 1 = false from Bool.eq_false_iff.mpr fun h' ↦ h1 (Nat.eq_of_beq_eq_true h'), Bool.cond_false] at h
    split at h
    · rename_i e' he
      rw [Nat.beq_eq] at h
      subst h
      exact imm_of_ofBits (PowTree.find_ok hp he)
    · cases h

theorem instrOk_set {X : Emit.Ctx} (hp : X.pows.Ok) {ins : OffsetInstruction} {o : ℕ} {k : Imm}
    (h : instrOk X ins (.set o k) = true) :
    ∃ k0 k1, ins = .set o k0 k1 ∧ ImmIs X (OffsetInstruction.immediateWord k0 k1) k := by
  cases ins with
  | set o' k0 k1 =>
    simp only [instrOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨k0, k1, rfl, ?_⟩
    cases k with
    | lit a b =>
      simp only [immOk, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | gp e =>
      simp only [immOk, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact gpOk_sound hp h
    | pc t =>
      simp only [immOk, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact gpOk_sound hp h
    | entry f =>
      simp only [immOk, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · rename_i e he
        exact ⟨e, he, gpOk_sound hp h⟩
      · cases h
    | halt =>
      simp only [immOk, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact gpOk_sound hp h
  | _ => simp [instrOk] at h

/-- **A `SET` the run passed**: its cell holds the word its immediate denotes. -/
theorem set_sim (hE : EnvOk E) {st fin : Emit.St} {k : ℕ} {o : ℕ} {im : Imm} (hS : Sim E st k)
    (hA : Agrees E fin) (hg : Grows (put (.set o im) st) fin) :
    ∃ k' w, k = k' + 1 ∧ E.L.read (E.fp * addressOfIndex o) = some w ∧ ImmIs E.X w im ∧
      Sim E (put (.set o im) st) k' := by
  obtain ⟨ins, k', -, hok, rfl, hh, hS'⟩ := put_sim hE hS hA hg (fun _ _ _ h ↦ EInstr.noConfusion h)
  obtain ⟨k0, k1, rfl, him⟩ := instrOk_set hE.pows hok
  exact ⟨k', _, rfl, hh, him, hS'⟩

/-- **A `DEREF` the run passed**: it holds at its pc. -/
theorem deref_sim (hE : EnvOk E) {st fin : Emit.St} {k : ℕ} {a b c : ℕ} {m : DerefMode} (hS : Sim E st k)
    (hA : Agrees E fin) (hg : Grows (put (.deref a b c m) st) fin) :
    ∃ k', k = k' + 1 ∧ Guest.Holds E.L (E.X.entry + st.pc) E.fp (.deref a b c m) ∧
      Sim E (put (.deref a b c m) st) k' := by
  obtain ⟨ins, k', -, hok, rfl, hh, hS'⟩ := put_sim hE hS hA hg (fun _ _ _ h ↦ EInstr.noConfusion h)
  obtain rfl := instrOk_deref hok
  exact ⟨k', rfl, hh, hS'⟩

/-- **A `JUMP` the state emits next** is the code's. -/
theorem code_jump {st fin : Emit.St} {k : ℕ} {oc od of : ℕ} (hS : Sim E st k) (hA : Agrees E fin)
    (hg : Grows (put (.jump oc od of) st) fin) : E.code[st.pc]? = some (.jump oc od of) := by
  obtain ⟨ins, hw, hok⟩ := code_put hA hg hS.pc
  rw [hw, instrOk_jump hok]

/-- **Stores or loads through a frame pointer**, `DEREF fp[nfp]·g^(o + i) ↔ fp[cs[i]]`. -/
theorem derefsFrom_sim (hE : EnvOk E) (nfp : ℕ) : ∀ (o : ℕ) (cs : List ℕ) {st fin : Emit.St} {k : ℕ},
    Sim E st k → Agrees E fin → Grows (derefsFrom nfp o cs st) fin →
    ∃ k', k' ≤ k ∧ Sim E (derefsFrom nfp o cs st) k' ∧
      ∀ i (hi : i < cs.length), ∃ pc, Guest.Holds E.L pc E.fp (.deref nfp (o + i) cs[i] .cell)
  | o, [], st, fin, k, hS, _, _ => ⟨k, le_rfl, hS, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | o, c :: cs, st, fin, k, hS, hA, hg => by
    have g1 : Grows (put (.deref nfp o c .cell) st) fin := (grows_derefsFrom nfp (o + 1) cs _).trans hg
    obtain ⟨k1, rfl, hh, hS1⟩ := deref_sim hE hS hA g1
    obtain ⟨k2, hk2, hS2, hall⟩ := derefsFrom_sim hE nfp (o + 1) cs hS1 hA hg
    refine ⟨k2, by omega, hS2, fun i hi ↦ ?_⟩
    cases i with
    | zero => exact ⟨_, by simpa using hh⟩
    | succ i =>
      obtain ⟨pc, h⟩ := hall i (by simpa using hi)
      exact ⟨pc, by rw [show o + (i + 1) = o + 1 + i by omega]; simpa using h⟩

/-- A `DEREF fp[q]·g^o ↔ fp[c]` that held: the word at `o` of the frame `fp[q]` is `fp[c]`'s. -/
theorem deref_cell {κ : ℕ} {L : MemoryImage κ} {fp : K} {pc q o c : ℕ} (h : Guest.Holds L pc fp (.deref q o c .cell)) :
    ∃ p v, L.read (fp * addressOfIndex q) = some p ∧ IsInK p ∧ L.read (fp * addressOfIndex c) = some v ∧
      L.read (p.limb 0 * addressOfIndex o) = some v := by
  obtain ⟨p, v3, hp, hpK, h3, h4⟩ := h
  exact ⟨p, v3, hp, hpK, h3, h4⟩

/-- The run at the offset after a state's next instruction is at the state after it. -/
theorem Sim.put_at {st : Emit.St} {k k' : ℕ} {i : EInstr} (h : Sim E st k) (hk : k' ≤ E.Kb)
    (hs : SafeReached guestProgram E.L k' ⟨addressOfIndex (E.X.entry + st.pc + 1), E.fp⟩) : Sim E (put i st) k' :=
  ⟨hk, by rw [put_pc, ← Nat.add_assoc]; exact hs, by rw [put_sc]; exact h.scope, by rw [put_pc, put_out, h.pc]; rfl⟩

/-! ## A call -/

/-- **A callee frame as a call sets it up**: `fp[nfp]` holds the word `w` of the frame `pv`, the
arguments' words are at `2, 3, …` of it, and, for a loop callee (`loop`), `w` after them. -/
structure CallFrame (E : Env) (nfp : ℕ) (args : List ℕ) (loop : Bool) (pv : K) : Prop where
  ptr : ∃ w, E.L.read (E.fp * addressOfIndex nfp) = some w ∧ IsInK w ∧ w.limb 0 = pv ∧
    (loop = true → E.L.read (pv * addressOfIndex (2 + args.length)) = some w)
  stored : ∀ i (hi : i < args.length), ∃ v, E.L.read (E.fp * addressOfIndex args[i]) = some v ∧
    E.L.read (pv * addressOfIndex (2 + i)) = some v

/-- **A call's lowering, run** (`emitCall`, its return registers its own: `form` bit `2` clear):
the condition `fp[oc]` is a word of `K`; when it is not zero, the callee at its entry, entered at
the frame `pv` the call set up (`CallFrame`, which gives its precondition `P`), returns by its
contract with `Q pv`, the arguments' and returned cells' words those of the frame; the run is at
the state after. -/
theorem emitCall_sim (hE : EnvOk E) {form : ℕ} {f : String} {nfp en oc : ℕ} {args rets : List ℕ}
    {st fin : Emit.St} {k : ℕ} (hS : Sim E st k) (hA : Agrees E fin)
    (hg : Grows (emitCall form f nfp en oc args rets st) fin) (hnt : Nat.beq (Nat.land form 2) 2 = false)
    {P Q : K → Prop} (hC : ∀ e, entryOf E.X f = some e → FunSpecLtReached guestProgram E.L E.Kb e P Q)
    (hP : ∀ pv, CallFrame E nfp args (Nat.beq (Nat.land form 1) 1) pv → P pv) :
    ∃ c k', has oc = true ∧ E.L.read (E.fp * addressOfIndex oc) = some c ∧ IsInK c ∧
      (c ≠ 0 → ∃ pv, Q pv ∧ args.map (wd E.L E.fp) = frameWords E.L pv 2 args.length ∧
        rets.map (wd E.L E.fp) = frameWords E.L pv (2 + args.length) rets.length) ∧
      Sim E (emitCall form f nfp en oc args rets st) k' := by
  have hcall : emitCall form f nfp en oc args rets st = derefsFrom nfp (2 + args.length) rets
      (put (.jump oc en nfp) (put (.deref nfp 0 0 .pc) (put (.deref nfp 1 0 .fp)
        (bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (2 + args.length) nfp .cell)
          (derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))))
         else derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))))))) := by
    unfold emitCall; rw [hnt]; rfl
  rw [hcall]
  rw [hcall] at hg
  generalize hs1 : need (has oc) 51 st = s1 at hg
  generalize hs2 : put (.set en (.entry f)) s1 = s2 at hg
  generalize hs3 : freshW nfp s2 = s3 at hg
  generalize hs4 : derefsFrom nfp 2 args s3 = s4 at hg
  generalize hs5 : (bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (2 + args.length) nfp .cell) s4
    else s4) = s5 at hg
  generalize hs6 : put (.deref nfp 1 0 .fp) s5 = s6 at hg
  generalize hs7 : put (.deref nfp 0 0 .pc) s6 = s7 at hg
  generalize hs8 : put (.jump oc en nfp) s7 = s8 at hg ⊢
  have g8 : Grows s8 fin := (grows_derefsFrom nfp (2 + args.length) rets s8).trans hg
  have g7 : Grows s7 fin := (grows_put (.jump oc en nfp) s7).trans (hs8 ▸ g8)
  have g6 : Grows s6 fin := (grows_put (.deref nfp 0 0 .pc) s6).trans (hs7 ▸ g7)
  have g5 : Grows s5 fin := (grows_put (.deref nfp 1 0 .fp) s5).trans (hs6 ▸ g6)
  have g4 : Grows s4 fin := (grows_cond (c := Nat.beq (Nat.land form 1) 1) (grows_put (.deref nfp (2 + args.length) nfp .cell) s4) (Grows.refl s4)).trans (hs5 ▸ g5)
  have g3 : Grows s3 fin := (grows_derefsFrom nfp 2 args s3).trans (hs4 ▸ g4)
  have g2 : Grows s2 fin := (keeps_freshW nfp s2).grows.trans (hs3 ▸ g3)
  have g1 : Grows s1 fin := (grows_put (.set en (.entry f)) s1).trans (hs2 ▸ g2)
  -- the test, the entry, the arguments
  obtain ⟨hoc, e1⟩ := need_eq hA (hs1 ▸ g1)
  rw [e1] at hs1
  subst hs1
  obtain ⟨k2, w, rfl, hen, ⟨e, he, rfl⟩, hS2⟩ := set_sim hE hS hA (hs2 ▸ g2)
  rw [hs2] at hS2
  have hS3 : Sim E s3 k2 := hs3 ▸ hS2.keep (keeps_freshW nfp s2) (sc_freshW nfp s2)
  obtain ⟨k4, hk4, hS4, hst⟩ := derefsFrom_sim hE nfp 2 args hS3 hA (hs4 ▸ g4)
  rw [hs4] at hS4
  obtain ⟨k5, hk5, hS5, hself⟩ : ∃ k5, k5 ≤ k4 ∧ Sim E s5 k5 ∧ (Nat.beq (Nat.land form 1) 1 = true →
      ∃ pc, Guest.Holds E.L pc E.fp (.deref nfp (2 + args.length) nfp .cell)) := by
    cases hb : Nat.beq (Nat.land form 1) 1
    · rw [hb, Bool.cond_false] at hs5
      subst hs5
      exact ⟨k4, le_rfl, hS4, fun h ↦ absurd h (by simp)⟩
    · rw [hb, Bool.cond_true] at hs5
      subst hs5
      obtain ⟨k5, rfl, hh, hS5⟩ := deref_sim hE hS4 hA g5
      exact ⟨k5, by omega, hS5, fun _ ↦ ⟨_, hh⟩⟩
  -- the return registers
  obtain ⟨k6, rfl, hfp, hS6⟩ := deref_sim hE hS5 hA (hs6 ▸ g6)
  rw [hs6] at hS6
  obtain ⟨k7, rfl, hpc, hS7⟩ := deref_sim hE hS6 hA (hs7 ▸ g7)
  rw [hs7] at hS7
  obtain ⟨p, hp, hpK, hret⟩ := call_extra hpc hfp
  -- the jump
  have hw := code_jump hS7 hA (hs8 ▸ g8)
  obtain ⟨k1, c, d, f', rfl, -, hc, hd, hf', hcK, -, -, hs⟩ := step_jump hE.fetch hw hS7.safe
  obtain rfl := Option.some.inj (hd.symm.trans hen)
  obtain rfl := Option.some.inj (hf'.symm.trans hp)
  have hframe : CallFrame E nfp args (Nat.beq (Nat.land form 1) 1) (f'.limb 0) := by
    refine ⟨⟨f', hp, hpK, rfl, fun hb ↦ ?_⟩, fun i hi ↦ ?_⟩
    · obtain ⟨pc, hh⟩ := hself hb
      obtain ⟨p', v, hp', -, hv, h4⟩ := deref_cell hh
      obtain rfl := Option.some.inj (hp'.symm.trans hp)
      obtain rfl := Option.some.inj (hv.symm.trans hp)
      exact h4
    · obtain ⟨pc, hh⟩ := hst i hi
      obtain ⟨p', v, hp', -, hv, h4⟩ := deref_cell hh
      obtain rfl := Option.some.inj (hp'.symm.trans hp)
      exact ⟨v, hv, h4⟩
  have hto : E.X.entry + s7.pc + 1 = E.X.entry + s6.pc + 2 := by rw [← hs7, put_pc]; omega
  obtain ⟨k8, hk8, hS8, hQ⟩ : ∃ k8, k8 ≤ k1 ∧ Sim E s8 k8 ∧ (c ≠ 0 → Q (f'.limb 0)) := by
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte] at hs
      exact ⟨k1, le_rfl, hs8 ▸ hS7.put_at (by have := hS7.le; omega) hs, fun h ↦ absurd hc0 h⟩
    · simp only [hc0, ↓reduceIte, limb_ofK0] at hs
      obtain ⟨k2', hk2', r, hr, hQ, hs2⟩ := hC e he (f'.limb 0) k1 (by have := hS7.le; omega) (hP _ hframe) hs
      rw [hret] at hr
      obtain rfl := Option.some.inj hr
      rw [← hto] at hs2
      exact ⟨k2', hk2'.le, hs8 ▸ hS7.put_at (by have := hS7.le; omega) hs2, fun _ ↦ hQ⟩
  -- the returned words
  obtain ⟨k9, -, hS9, hld⟩ := derefsFrom_sim hE nfp (2 + args.length) rets hS8 hA hg
  refine ⟨c, k9, hoc, hc, hcK, fun hc0 ↦ ⟨f'.limb 0, hQ hc0, ?_, ?_⟩, hS9⟩
  · exact words_eq fun i hi ↦ hframe.stored i hi
  · refine words_eq fun i hi ↦ ?_
    obtain ⟨pc, hh⟩ := hld i hi
    obtain ⟨p', v, hp', -, hv, h4⟩ := deref_cell hh
    obtain rfl := Option.some.inj (hp'.symm.trans hp)
    exact ⟨v, hv, h4⟩

/-! ## Plumbing, pops and the call's claim -/

/-- **The run through plumbing** (the plumbing's step lemma, a hypothesis here). -/
def PlumbsSim (E : Env) : Prop :=
  ∀ (ps : List Plumb) (st fin : Emit.St) (k : ℕ), Sim E st k → Agrees E fin → Grows (plumbs ps st) fin →
    ∃ k', k' ≤ k ∧ Sim E (plumbs ps st) k'

theorem Sim.pop {st : Emit.St} {k : ℕ} (h : Sim E st k) : Sim E (Emit.pop st).2 k :=
  h.keep (keeps_pop st) (by unfold Emit.pop; cases st.sites <;> rfl)

/-- A state that emitted a `fail` agrees with no code. -/
theorem push_fail_absurd {st : Emit.St} {w : ℕ} (hA : Agrees E (push (.fail w) st)) : False :=
  hA.no_fail w (by simp [push])

/-- **What a call of `f` with `na` arguments and `nr` returns may assume of its callee**: a
contract from `P` to `Q` at `f`'s entry, `Q` at a frame giving the call relation on the frame's
words, and `P` at any frame a call sets up (`CallFrame`), the facts `Kn` known and the call's scope
holding. -/
def CalleeOk (E : Env) (Kn : Prop) (f : String) (na nr : ℕ) : Prop :=
  ∃ P Q : K → Prop, (∀ e, entryOf E.X f = some e → FunSpecLtReached guestProgram E.L E.Kb e P Q) ∧
    (∀ pv, Q pv → E.CR f (frameWords E.L pv 2 na) (frameWords E.L pv (2 + na) nr)) ∧
    ∀ (sc : Scope) (nfp : ℕ) (args : List ℕ) (loop : Bool) (pv : K), Kn → ScopeHolds E sc →
      args.length = na → CallFrame E nfp args loop pv → P pv

theorem land_one_two (x : ℕ) : Nat.beq (Nat.land (Nat.land x 1) 2) 2 = false := by
  show Nat.beq ((x &&& 1) &&& 2) 2 = false
  rw [Nat.and_assoc, show (1 &&& 2 : ℕ) = 0 from rfl, Nat.and_zero]
  rfl

/-- The words of the cells of values `vs`: their values. -/
theorem map_σ (vs : List Core.V) : vs.map E.σ = (cellsOf E.loc vs).map (wd E.L E.fp) := by
  simp only [cellsOf, List.map_map]
  rfl

/-- **A call's claim**: its callee's contract given (`CalleeOk`), the plumbing's run. -/
theorem stmtSim_call (hE : EnvOk E) (hpl : PlumbsSim E) {Kn : Prop} {f : String} {args rets : List Core.V}
    (hcal : CalleeOk E Kn f args.length rets.length) : StmtSim E Kn (.call f args rets) := by
  intro st k hKn hS hA N hN
  obtain ⟨P, Q, hspec, hrel, hpre⟩ := hcal
  revert hA hN
  simp only [Env.S, emitS]
  generalize hp : Emit.pop st = p
  obtain ⟨s, st0⟩ := p
  dsimp only
  have hS0 : Sim E st0 k := by have := hS.pop; rw [hp] at this; exact this
  have hpl0 := hpl s.pre st0
  generalize plumbs s.pre st0 = st1 at hpl0
  cases hc : s.cells with
  | nil => intro hA; exact (push_fail_absurd hA).elim
  | cons nfp cs =>
    cases cs with
    | nil => intro hA; exact (push_fail_absurd hA).elim
    | cons en cs' =>
      dsimp only
      intro hA hN
      obtain ⟨k1, -, hS1⟩ := hpl0 _ k hS0 hA (grows_emitCall _ _ _ _ _ _ _ st1)
      obtain ⟨c, k', hone, hc, -, hcall, hSf⟩ := emitCall_sim hE hS1 hA (Grows.refl _) (land_one_two s.form) hspec
        fun pv hf ↦ hpre st1.sc nfp _ _ pv hKn hS1.scope (cellsOf_length _ _) hf
      have hc0 : c ≠ 0 := by
        have h1 := hS1.scope.one hone
        unfold CellIs at h1
        rw [Option.some.inj (hc.symm.trans h1)]
        exact gp_ne_zero 0 E.fp
      obtain ⟨pv, hQ, ha, hr⟩ := hcall hc0
      refine ⟨?_, hN k' hSf⟩
      rw [map_σ, map_σ, ha, hr, cellsOf_length, cellsOf_length]
      exact hrel pv hQ

/-! ## A return -/

theorem instrOk_mul {X : Emit.Ctx} {ins : OffsetInstruction} {a b c : ℕ}
    (h : instrOk X ins (.mul a b c) = true) : ins = .mul a b c ∨ ins = .mul b a c := by
  cases ins with
  | mul x y z =>
    simp only [instrOk, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact .inl rfl
    · exact .inr rfl
  | _ => simp [instrOk] at h

theorem frameWords_succ {κ : ℕ} (L : MemoryImage κ) (fp : K) (o n : ℕ) :
    frameWords L fp o (n + 1) = wd L fp o :: frameWords L fp (o + 1) n := by
  apply List.ext_getElem (by simp [frameWords])
  intro i h1 h2
  cases i with
  | zero => simp only [frameWords, List.getElem_map, List.getElem_range, List.getElem_cons_zero, Nat.add_zero]
  | succ i =>
    simp only [frameWords, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
    rw [show o + (i + 1) = o + 1 + i by omega]

/-- One copy of a returned cell into the return area. -/
theorem retCopy_sim (hE : EnvOk E) {c o : ℕ} {st fin : Emit.St} {k : ℕ} (hS : Sim E st k) (hA : Agrees E fin)
    (hg : Grows (bif Nat.beq c o then st else put (.mul c st.sc.one o) (need (has st.sc.one) 83 st)) fin) :
    ∃ k1, k1 ≤ k ∧ Sim E (bif Nat.beq c o then st else put (.mul c st.sc.one o) (need (has st.sc.one) 83 st)) k1 ∧
      wd E.L E.fp c = wd E.L E.fp o := by
  cases hb : Nat.beq c o
  · rw [hb, Bool.cond_false] at hg
    rw [Bool.cond_false]
    obtain ⟨h1, e1⟩ := need_eq hA ((grows_put _ _).trans hg)
    rw [e1] at hg ⊢
    obtain ⟨ins, k1, -, hok, rfl, hh, hS1⟩ := put_sim hE hS hA hg (fun _ _ _ h ↦ EInstr.noConfusion h)
    have hone := wd_one (hS.scope.one h1)
    refine ⟨k1, by omega, hS1, ?_⟩
    rcases instrOk_mul hok with rfl | rfl
    · obtain ⟨vA, vB, hA', hB', hC'⟩ := hh
      rw [wd_of hC', ← wd_of hA', ← wd_of hB', hone, mul_one]
    · obtain ⟨vA, vB, hA', hB', hC'⟩ := hh
      rw [wd_of hC', ← wd_of hA', ← wd_of hB', hone, one_mul]
  · rw [Bool.cond_true]
    exact ⟨k, le_rfl, hS, by rw [Nat.eq_of_beq_eq_true hb]⟩

theorem retCopies_cons (o c : ℕ) (cs : List ℕ) (st : Emit.St) : retCopies o (c :: cs) st =
    retCopies (o + 1) cs (bif Nat.beq c o then st else put (.mul c st.sc.one o) (need (has st.sc.one) 83 st)) := by
  rw [retCopies]

/-- **A return's copies**: the returned cells' words are then the frame's from `o`. -/
theorem retCopies_sim (hE : EnvOk E) : ∀ (o : ℕ) (cs : List ℕ) {st fin : Emit.St} {k : ℕ},
    Sim E st k → Agrees E fin → Grows (retCopies o cs st) fin →
    ∃ k', k' ≤ k ∧ Sim E (retCopies o cs st) k' ∧ cs.map (wd E.L E.fp) = frameWords E.L E.fp o cs.length
  | o, [], st, fin, k, hS, _, _ => ⟨k, le_rfl, hS, by simp [frameWords]⟩
  | o, c :: cs, st, fin, k, hS, hA, hg => by
    rw [retCopies_cons] at hg ⊢
    obtain ⟨k1, hk1, hS1, hw⟩ := retCopy_sim hE hS hA ((grows_retCopies (o + 1) cs _).trans hg)
    obtain ⟨k2, hk2, hS2, hws⟩ := retCopies_sim hE (o + 1) cs hS1 hA hg
    refine ⟨k2, by omega, hS2, ?_⟩
    rw [List.map_cons, List.length_cons, frameWords_succ, hw, hws]

/-- **A return's claim**, outside `main`: the returned words are the frame's from `2 + np`, and the
run, taking the `JUMP` to the frame's return registers with fewer steps than `Kb`, gives `kret` of
them (`Local.RetW`: the words the return area's, back to the caller, the bounds after). -/
theorem stmtSim_ret (hE : EnvOk E) (hpl : PlumbsSim E) (hmain : E.X.main = false) {Kn : Prop} {vs : List Core.V}
    (hkret : ∀ k' < E.Kb, ∀ r, retRegs E.L E.fp = some r → SafeReached guestProgram E.L k' r →
      E.kret (frameWords E.L E.fp (2 + E.np) vs.length)) : StmtSim E Kn (.ret vs) := by
  intro st k hKn hS hA N _
  revert hA
  simp only [Env.S, emitS, hmain]
  generalize hp : Emit.pop st = p
  obtain ⟨s, st0⟩ := p
  dsimp only
  intro hA
  have hS0 : Sim E st0 k := by have := hS.pop; rw [hp] at this; exact this
  generalize hs1 : plumbs s.pre st0 = s1 at hA
  generalize hs2 : retCopies (Nat.add 2 E.np) (cellsOf E.loc vs) s1 = s2 at hA
  generalize hs3 : plumbs s.mid s2 = s3 at hA
  have g3 : Grows s3 (put (.jump s3.sc.one 0 1) (need (has s3.sc.one) 82 s3)) :=
    ((Grows.refl s3).need (has s3.sc.one) 82).put (.jump s3.sc.one 0 1)
  have g2 : Grows s2 _ := (show Grows s2 s3 by rw [← hs3]; exact grows_plumbs _ _).trans g3
  have g1 : Grows s1 _ := (show Grows s1 s2 by rw [← hs2]; exact grows_retCopies _ _ _).trans g2
  obtain ⟨k1, -, hS1⟩ := hpl s.pre st0 _ k hS0 hA (by rw [hs1]; exact g1)
  rw [hs1] at hS1
  obtain ⟨k2, -, hS2, hws⟩ := retCopies_sim hE (Nat.add 2 E.np) (cellsOf E.loc vs) hS1 hA (by rw [hs2]; exact g2)
  rw [hs2] at hS2
  obtain ⟨k3, -, hS3⟩ := hpl s.mid s2 _ k2 hS2 hA (by rw [hs3]; exact g3)
  rw [hs3] at hS3
  obtain ⟨h1, e1⟩ := need_eq hA (grows_put _ _)
  rw [e1] at hA
  have hw := code_jump hS3 hA (Grows.refl _)
  have hone := hS3.scope.one h1
  unfold CellIs at hone
  obtain ⟨k4, d, f', rfl, -, hd, hf', -, -, hs⟩ :=
    step_taken hE.fetch hw hone (gp_ne_zero 0 E.fp) hS3.safe
  have hr : retRegs E.L E.fp = some ⟨d.limb 0, f'.limb 0⟩ := retRegs_eq_some_iff.mpr ⟨d, f', by simpa using hd, by simpa using hf', rfl⟩
  have := hkret k4 (by have := hS3.le; omega) _ hr hs
  show E.kret (vs.map E.σ)
  rw [map_σ, hws, cellsOf_length]
  exact this

end

end LeanVM.Guest.EmitFacts
