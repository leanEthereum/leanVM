/-
  LeanVM.Guest.Emit.AtomSim

  The straight-line part of the emitter's soundness walk: an emitted instruction's meaning from
  the code's, one instruction's step, the plumbing and the atoms.
-/

module

public import LeanVM.Guest.Emit.RunSim
import LeanVM.Guest.TrieFacts
import LeanVM.Guest.Emit.SelOk
import LeanVM.Parameters.Field
import Mathlib.Algebra.CharP.Two

/-!
# Straight-line code

* **What an emitted instruction says** (`instrOk_esem`): the code's instruction agreeing with it
  (`instrOk`, operands of `XOR` up to permutation and of `MUL` up to order, a `SET`'s symbolic
  immediate resolved by the powers, `immOk_spec`) and holding where the run passed it, the emitted
  one's relation holds on its own cells (`ESem`).
* **One instruction** (`step_put`): the run at a state whose next emitted instruction is not a
  `JUMP` passes it, which then says its `ESem`, and goes on at the next offset with a step fewer.
* A `need` before an agreeing state passed (`need_true`).
-/

namespace LeanVM.Guest.EmitFacts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.Emit

@[expose] public section

/-! ## Immediates -/

theorem ofBits_one : K.ofBits 1 = addressOfIndex 0 := by
  rw [gpow_zero']
  rfl

theorem gpOk_spec {X : Emit.Ctx} (hp : X.pows.Ok) {k0 e : ℕ} (h : gpOk X k0 e = true) :
    K.ofBits k0 = addressOfIndex e := by
  unfold gpOk at h
  cases h1 : Nat.beq k0 1
  · rw [h1] at h
    simp only [Bool.cond_false] at h
    split at h
    · rename_i e' he
      rw [Nat.beq_eq] at h
      subst h
      exact PowTree.find_ok hp he
    · exact absurd h Bool.false_ne_true
  · rw [h1] at h
    simp only [Bool.cond_true, Nat.beq_eq] at h h1
    subst h h1
    exact ofBits_one

theorem immOk_spec {X : Emit.Ctx} (hp : X.pows.Ok) {k0 k1 : ℕ} {k : Imm} (h : immOk X k0 k1 k = true) :
    ImmIs X (OffsetInstruction.immediateWord k0 k1) k := by
  cases k with
  | lit a b =>
    simp only [immOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | gp e =>
    simp only [immOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact imm_of_ofBits (gpOk_spec hp h)
  | pc t =>
    simp only [immOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact imm_of_ofBits (gpOk_spec hp h)
  | entry f =>
    simp only [immOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i e he
      exact ⟨e, he, imm_of_ofBits (gpOk_spec hp h)⟩
    · exact absurd h Bool.false_ne_true
  | halt =>
    simp only [immOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact imm_of_ofBits (gpOk_spec hp h)

/-! ## An emitted instruction's meaning -/

theorem modeEq_eq {m m' : DerefMode} (h : modeEq m m' = true) : m = m' := by
  cases m <;> cases m' <;> first | rfl | exact absurd h (by decide)

/-- **An emitted instruction says its relation** where the run passed the code's instruction that
agrees with it. -/
theorem instrOk_esem {E : Env} (hp : E.X.pows.Ok) {pc : ℕ} {ins : OffsetInstruction} {e : EInstr}
    (h : instrOk E.X ins e = true) (hh : InsHolds E.L E.fp pc ins) : ESem E pc e := by
  cases ins with
  | xor a b c =>
    cases e with
    | xor x y z =>
      obtain ⟨vA, vB, hA, hB, hC⟩ := hh
      simp only [instrOk, perm3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
        ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
      · exact ⟨vA, vB, hA, hB, hC⟩
      · exact ⟨vB, vA, hB, hA, by rw [add_comm]; exact hC⟩
      · exact ⟨vA, vA + vB, hA, hC, by rw [char2]; exact hB⟩
      · exact ⟨vB, vA + vB, hB, hC, by rw [add_comm vA vB, char2]; exact hA⟩
      · exact ⟨vA + vB, vA, hC, hA, by rw [add_comm (vA + vB) vA, char2]; exact hB⟩
      · exact ⟨vA + vB, vB, hC, hB, by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]; exact hA⟩
    | _ => simp [instrOk] at h
  | mul a b c =>
    cases e with
    | mul x y z =>
      simp only [instrOk, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
      · exact hh
      · obtain ⟨vA, vB, hA, hB, hC⟩ := hh
        exact ⟨vB, vA, hB, hA, (mul_comm vA vB) ▸ hC⟩
    | _ => simp [instrOk] at h
  | set o k0 k1 =>
    cases e with
    | set o' k =>
      simp only [instrOk, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, hk⟩ := h
      exact ⟨_, hh, immOk_spec hp hk⟩
    | _ => simp [instrOk] at h
  | deref o1 o2 o3 m =>
    cases e with
    | deref p1 p2 p3 m' =>
      simp only [instrOk, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hm⟩ := h
      obtain rfl := modeEq_eq hm
      exact hh
    | slot x first d =>
      simp only [instrOk, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hm⟩ := h
      obtain rfl := modeEq_eq hm
      exact hh
    | _ => simp [instrOk] at h
  | jump oc od of =>
    cases e with
    | jump x y z =>
      simp only [instrOk, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact hh
    | _ => simp [instrOk] at h
  | keccak m0 m1 m2 m3 t b8 cap out mode =>
    cases e with
    | keccak n0 n1 n2 n3 t' b8' cap' out' mode' =>
      simp only [instrOk, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
      subst h0 h1 h2 h3 h4 h5 h6 h7
      obtain rfl := kmodeEq_eq h8
      exact hh
    | _ => simp [instrOk] at h

/-! ## One instruction -/

/-- The emitted instruction at a state's offset. -/
theorem agrees_put {E : Env} {i : EInstr} {st st' : Emit.St} (hag : Agrees E st') (hg : Grows (put i st) st')
    (hpc : st.pc = st.out.length) : ∃ ins, E.code[st.pc]? = some ins ∧ instrOk E.X ins i = true := by
  have hag' := hag.of_grows hg
  apply hag'.1 st.pc i
  rw [put_out, List.reverse_cons, hpc, List.getElem?_append_right (by simp)]
  simp

/-- An emitted instruction that is not a `JUMP`. -/
def plainI : EInstr → Bool
  | .jump .. => false
  | .fail _ => false
  | _ => true

theorem isJump_of_plain {X : Emit.Ctx} {ins : OffsetInstruction} {i : EInstr} (hi : plainI i = true)
    (h : instrOk X ins i = true) : ins.isJump = false := by
  cases ins with
  | jump => cases i <;> simp_all [instrOk, plainI]
  | _ => rfl

/-- **The run through one emitted plain instruction**: it held, and the run goes on at the next
offset with a step fewer. -/
theorem step_put {E : Env} (hE : EnvOk E) {i : EInstr} (hi : plainI i = true) {st st' : Emit.St} {k : ℕ}
    (hag : Agrees E st') (hg : Grows (put i st) st') (hpc : st.pc = st.out.length)
    (hs : SafeReached guestProgram E.L k ⟨addressOfIndex (E.X.entry + st.pc), E.fp⟩) :
    ∃ k', k = k' + 1 ∧ ESem E (E.X.entry + st.pc) i ∧
      SafeReached guestProgram E.L k' ⟨addressOfIndex (E.X.entry + (put i st).pc), E.fp⟩ := by
  obtain ⟨ins, hw, hok⟩ := agrees_put hag hg hpc
  obtain ⟨k', rfl, hoff, hs'⟩ := step_plain hE.fetch hw (isJump_of_plain hi hok) hs
  refine ⟨k', rfl, instrOk_esem hE.pows hok (hoff ins hw), ?_⟩
  rw [put_pc, ← Nat.add_assoc]
  exact hs'

/-! ## The scope -/

theorem keeps_sc_freshW (c : ℕ) (st : Emit.St) : (freshW c st).sc = st.sc := by
  unfold freshW; cases has c <;> cases bit st.may c <;> rfl

theorem keeps_sc_rdC (c : ℕ) (st : Emit.St) : (rdC c st).sc = st.sc := by
  unfold rdC; cases bit st.must c <;> rfl

theorem keeps_sc_freshL : ∀ (cs : List ℕ) (st : Emit.St), (freshL cs st).sc = st.sc
  | [], _ => rfl
  | c :: cs, st => (keeps_sc_freshL cs (freshW c st)).trans (keeps_sc_freshW c st)

theorem keeps_sc_rdL : ∀ (cs : List ℕ) (st : Emit.St), (rdL cs st).sc = st.sc
  | [], _ => rfl
  | c :: cs, st => (keeps_sc_rdL cs (rdC c st)).trans (keeps_sc_rdC c st)

theorem keeps_sc_wArith (a b c : ℕ) (st : Emit.St) : (wArith a b c st).sc = st.sc := by
  unfold wArith
  split <;> first | rfl | exact keeps_sc_freshW _ _

theorem keeps_sc_wSet (o : ℕ) (k : Imm) (st : Emit.St) : (wSet o k st).sc = st.sc := by
  unfold wSet; cases bit st.must o <;> cases bit st.may o <;> cases availSet st.sc o k <;> rfl

theorem keeps_sc_wDeref (o : ℕ) (st : Emit.St) : (wDeref o st).sc = st.sc := by
  unfold wDeref; cases bit st.must o <;> cases bit st.may o <;> rfl

theorem keeps_sc_wDerefL : ∀ (cs : List ℕ) (st : Emit.St), (wDerefL cs st).sc = st.sc
  | [], _ => rfl
  | c :: cs, st => (keeps_sc_wDerefL cs (wDeref c st)).trans (keeps_sc_wDeref c st)

theorem eff_sc (i : EInstr) (st : Emit.St) : (eff i st).sc = st.sc := by
  cases i with
  | xor => exact keeps_sc_wArith _ _ _ _
  | mul => exact keeps_sc_wArith _ _ _ _
  | set => exact keeps_sc_wSet _ _ _
  | deref o1 o2 o3 m =>
    cases m
    · exact (keeps_sc_wDeref _ _).trans (keeps_sc_rdC _ _)
    · exact keeps_sc_rdC _ _
    · exact keeps_sc_rdC _ _
  | slot => exact (keeps_sc_freshW _ _).trans (keeps_sc_rdC _ _)
  | jump => exact ((keeps_sc_rdC _ _).trans (keeps_sc_rdC _ _)).trans (keeps_sc_rdC _ _)
  | keccak => exact (keeps_sc_wDerefL _ _).trans (keeps_sc_rdL _ _)
  | fail => rfl

theorem getF_setF_cases {α : Type} {t : Trie α} {a b : α} {d n m : ℕ} (h : getF (setF a d t n) m = some b) :
    (m = n ∧ b = a) ∨ getF t m = some b := by
  rw [getF_eq, setF_eq] at h
  rcases Trie.get_set h with h' | h'
  · exact Or.inl h'
  · exact Or.inr (by rw [getF_eq]; exact h')

/-- **Emitting an instruction that held keeps the scope holding**: a `DEREF` of mode `cell` is filed
under its frame side, which its relation gives. -/
theorem ScopeHolds.put {E : Env} {st : Emit.St} (h : ScopeHolds E st.sc) {i : EInstr} (hi : ∃ pc, ESem E pc i) :
    ScopeHolds E (put i st).sc := by
  have h' : ScopeHolds E (push i (eff i st)).sc := by
    show ScopeHolds E (eff i st).sc
    rw [eff_sc]; exact h
  cases i with
  | deref o1 o2 o3 m =>
    cases m
    · refine ⟨h'.fp, h'.avail, fun d l hl q hq ↦ ?_, h'.fa, h'.bnd⟩
      have hl' : getF (setF ((o1, o2) :: (getF (push (EInstr.deref o1 o2 o3 .cell)
          (eff (EInstr.deref o1 o2 o3 .cell) st)).sc.loads o3).getD []) indexDepth
          (push (EInstr.deref o1 o2 o3 .cell) (eff (EInstr.deref o1 o2 o3 .cell) st)).sc.loads o3) d = some l := hl
      rcases getF_setF_cases hl' with ⟨rfl, rfl⟩ | hl
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact hi
        · cases ho : getF (push (EInstr.deref o1 o2 d .cell) (eff (EInstr.deref o1 o2 d .cell) st)).sc.loads d with
          | none => rw [ho] at hq; simp at hq
          | some l' => rw [ho] at hq; exact h'.loads d l' ho q hq
      · exact h'.loads d l hl q hq
    · exact h'
    · exact h'
  | _ => exact h'

/-- Filing an instruction that held keeps the scope holding. -/
theorem ScopeHolds.file {E : Env} {sc : Scope} (h : ScopeHolds E sc) {c : ℕ} {i : EInstr}
    (hi : ∃ pc, ESem E pc i) : ScopeHolds E { sc with avail := setF i indexDepth sc.avail c } := by
  refine ⟨h.fp, fun c' e he ↦ ?_, h.loads, h.fa, h.bnd⟩
  have he' : getF (setF i indexDepth sc.avail c) c' = some e := he
  rcases getF_setF_cases he' with ⟨-, rfl⟩ | he
  · exact hi
  · exact h.avail c' e he

theorem Imm.beq_eq {k k' : Imm} (h : Imm.beq k k' = true) : k = k' := by
  cases k <;> cases k' <;> simp_all [Imm.beq, Nat.beq_eq]

/-- A dominating `SET` the scope files: its cell holds its immediate. -/
theorem ScopeHolds.availSet {E : Env} {sc : Scope} (h : ScopeHolds E sc) {o : ℕ} {k : Imm}
    (ha : availSet sc o k = true) : ∃ w, E.L.read (E.fp * addressOfIndex o) = some w ∧ ImmIs E.X w k := by
  unfold Emit.availSet at ha
  split at ha
  · rename_i o' k' he
    simp only [Bool.and_eq_true, Nat.beq_eq] at ha
    obtain ⟨rfl, hk⟩ := ha
    obtain rfl := Imm.beq_eq hk
    obtain ⟨pc, hs⟩ := h.avail _ _ he
    exact hs
  · exact absurd ha Bool.false_ne_true

/-- **A cell the scope checks to hold `1`.** -/
theorem ScopeHolds.one {E : Env} {sc : Scope} (h : ScopeHolds E sc) {c : ℕ} (hc : holds sc c 1 = true) :
    CellIs E.L E.fp c (.gp 0) := by
  simp only [holds, Bool.and_eq_true, Bool.or_eq_true] at hc
  rcases hc.2 with ha | ha
  · obtain ⟨w, hr, hw⟩ := h.availSet ha
    show _ = some (Sym.val _ _)
    rw [hr, show w = _ from hw, Sym.val, gpow_zero', ofK_one, imm_one]
  · obtain ⟨w, hr, hw⟩ := h.availSet ha.2
    show _ = some (Sym.val _ _)
    rw [hr, show w = _ from hw, Sym.val]

/-- **A cell the scope checks to hold `0`.** -/
theorem ScopeHolds.zero {E : Env} {sc : Scope} (h : ScopeHolds E sc) {c : ℕ} (hc : holds sc c 0 = true) :
    CellIs E.L E.fp c .zero := by
  simp only [holds, Bool.and_eq_true, Bool.or_eq_true] at hc
  rcases hc.2 with ha | ha
  · obtain ⟨w, hr, hw⟩ := h.availSet ha
    show _ = some (Sym.val _ _)
    rw [hr, show w = _ from hw, Sym.val, imm_zero]
  · simp at ha

/-- **A cell the scope checks to hold the frame pointer.** -/
theorem ScopeHolds.fpOk {E : Env} (hE : EnvOk E) {sc : Scope} (h : ScopeHolds E sc) {c : ℕ}
    (hc : fpOk E.X sc c = true) : CellIs E.L E.fp c (.fpg 0) := by
  simp only [Emit.fpOk, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hc
  rcases hc.2 with rfl | ⟨hm, h1⟩
  · exact h.fp hc.1
  · have e1 := h.one h1
    show _ = some (Sym.val _ _)
    rw [e1, Sym.val, Sym.val, hE.main hm, one_mul]

/-- **A cell the scope checks to hold `g^e`.** -/
theorem ScopeHolds.holdsGp {E : Env} (hE : EnvOk E) {sc : Scope} (h : ScopeHolds E sc) {c e : ℕ}
    (hc : holdsGp E.X sc c e = true) : CellIs E.L E.fp c (.gp e) := by
  unfold Emit.holdsGp at hc
  split at hc
  · rename_i o e' he
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨pc, w, hr, hw⟩ := h.avail _ _ he
    show _ = some (Sym.val _ _)
    rw [hr, show w = _ from hw, Sym.val]
  · rename_i o k0 k1 he
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, hg⟩ := hc
    obtain ⟨pc, w, hr, hw⟩ := h.avail _ _ he
    show _ = some (Sym.val _ _)
    rw [hr, show w = _ from hw, Sym.val, imm_of_ofBits (gpOk_spec hE.pows hg)]
  · exact absurd hc Bool.false_ne_true

/-- **A cell the scope knows a `SET` of `g^e` in** (`gpOf`). -/
theorem ScopeHolds.gpOf {E : Env} (hp : E.X.pows.Ok) {sc : Scope} (h : ScopeHolds E sc) {c e : ℕ}
    (hc : gpOf E.X sc c = some e) : CellIs E.L E.fp c (.gp e) := by
  unfold Emit.gpOf at hc
  split at hc
  · rename_i o e' he
    cases ho : Nat.beq o c <;> simp only [ho, Bool.cond_true, Bool.cond_false, Option.some.injEq, reduceCtorEq] at hc
    obtain rfl := Nat.eq_of_beq_eq_true ho
    subst hc
    obtain ⟨pc, w, hr, hw⟩ := h.avail _ _ he
    show _ = some (Sym.val _ _)
    rw [hr, show w = _ from hw, Sym.val]
  · rename_i o k0 k1 he
    cases ho : (Nat.beq o c && Nat.beq k1 0) <;> simp only [ho, Bool.cond_true, Bool.cond_false, reduceCtorEq] at hc
    simp only [Bool.and_eq_true, Nat.beq_eq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    have hg : gpOk E.X k0 e = true := by
      unfold gpOk
      cases h1 : Nat.beq k0 1 <;> simp only [h1, Bool.cond_true, Bool.cond_false, Option.some.injEq] at hc ⊢
      · rw [hc]; exact Nat.beq_refl e
      · subst hc; rfl
    obtain ⟨pc, w, hr, hw⟩ := h.avail _ _ he
    show _ = some (Sym.val _ _)
    rw [hr, show w = _ from hw, Sym.val, imm_of_ofBits (gpOk_spec hp hg)]
  · cases hc

/-- Filing a bound that holds keeps the scope holding. -/
theorem ScopeHolds.fileBnd {E : Env} {sc : Scope} (h : ScopeHolds E sc) {c n : ℕ}
    (hb : ∃ e < n, CellIs E.L E.fp c (.gp e)) : ScopeHolds E { sc with bnd := setF n indexDepth sc.bnd c } := by
  refine ⟨h.fp, h.avail, h.loads, h.fa, fun c' n' h' ↦ ?_⟩
  have h'' : getF (setF n indexDepth sc.bnd c) c' = some n' := h'
  rcases getF_setF_cases h'' with ⟨rfl, rfl⟩ | h''
  · exact hb
  · exact h.bnd c' n' h''

/-! ## The simulation through plain steps -/

theorem sim_pop {E : Env} {st : Emit.St} {k : ℕ} (hs : Sim E st k) : Sim E (pop st).2 k := by
  unfold pop
  cases st.sites with
  | nil => exact hs
  | cons s ss => exact ⟨hs.le, hs.run, hs.scope, hs.pc⟩

/-- **The run through one emitted plain instruction, simulated**, no chain pending: it held, and the
run is at the state after it. -/
theorem sim_put {E : Env} (hE : EnvOk E) {i : EInstr} (hi : plainI i = true) {st st' : Emit.St} {k : ℕ}
    (hag : Agrees E st') (hg : Grows (put i st) st') (hs : Sim E st k) (hc : st.chain = []) :
    ∃ k', k = k' + 1 ∧ ESem E (E.X.entry + st.pc) i ∧ Sim E (put i st) k' := by
  obtain ⟨k', rfl, he, hs'⟩ := step_put hE hi hag hg hs.pc (hs.safe hc)
  refine ⟨k', rfl, he, ⟨by have := hs.le; omega, RunAt.of_safe (by rw [put_chain]; exact hc) hs',
    hs.scope.put ⟨_, he⟩, ?_⟩⟩
  rw [put_pc, put_out, hs.pc]
  rfl

theorem Sim.keeps {E : Env} {st st' : Emit.St} {k : ℕ} (h : Sim E st k) (hk : Keeps st st')
    (hsc : st'.sc = st.sc) : Sim E st' k := by
  refine ⟨h.le, ?_, hsc ▸ h.scope, by rw [hk.2.1, hk.1]; exact h.pc⟩
  have hr := h.run
  unfold RunAt at hr ⊢
  rw [hk.2.2.2, hk.2.1]
  exact hr

theorem Sim.withSc {E : Env} {st : Emit.St} {k : ℕ} (h : Sim E st k) {sc : Scope} (hsc : ScopeHolds E sc) :
    Sim E { st with sc := sc } k :=
  ⟨h.le, h.run, hsc, h.pc⟩

/-! ## The plumbing -/

theorem cellIs_selfFp {E : Env} {pc pc' q o : ℕ} (h1 : ESem E pc (.deref q 0 0 .fp)) (h2 : ESem E pc' (.deref q 0 o .cell)) :
    CellIs E.L E.fp o (.fpg 0) := by
  obtain ⟨p, v3, hp, -, -, hs⟩ := h1
  obtain ⟨p', v3', hp', -, h3', hs'⟩ := h2
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  show _ = some (Sym.val _ _)
  rw [h3', Sym.val, gpow_zero', mul_one]
  rfl

theorem fpg_mul_gp (fp : K) (e1 e2 : ℕ) :
    ofK (fp * addressOfIndex e1) * ofK (addressOfIndex e2) = ofK (fp * addressOfIndex (e1 + e2)) := by
  rw [← ofK_mul, mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]

/-- A `MUL` of a frame address cell by a power of `g`: a frame address. -/
theorem cellIs_mulFpg {E : Env} {pc a b c e1 e2 : ℕ} (h : ESem E pc (.mul a b c)) (ha : CellIs E.L E.fp a (.fpg e1))
    (hb : CellIs E.L E.fp b (.gp e2)) : CellIs E.L E.fp c (.fpg (e1 + e2)) := by
  obtain ⟨vA, vB, hA, hB, hC⟩ := h
  have e1' := Option.some.inj (hA.symm.trans ha)
  have e2' := Option.some.inj (hB.symm.trans hb)
  show _ = some (Sym.val _ _)
  rw [hC, e1', e2', Sym.val, Sym.val, Sym.val, fpg_mul_gp]

/-- `emitFa`'s test. -/
noncomputable def faCond (X : Emit.Ctx) (st : Emit.St) (src k base e : ℕ) : Bool :=
  (Nat.beq src base && holdsGp X st.sc k e) ||
    (match getF st.sc.fa src with
      | some (b', e', w) => w && Nat.beq b' base && Nat.blt e' e && holdsGp X st.sc k (Nat.sub e e')
      | none => false)

theorem emitFa_some {X : Emit.Ctx} {src k p : ℕ} {st : Emit.St} {base e : ℕ} {w : Bool}
    (h : getF st.sc.fa p = some (base, e, w)) :
    emitFa X src k p st = (fun st2 : Emit.St ↦ { st2 with sc := { st2.sc with fa := setF (base, e, true) indexDepth st2.sc.fa p } })
      (setAvail p (.mul src k p) (put (.mul src k p) (need (faCond X st src k base e) 19 st))) := by
  unfold emitFa
  rw [h]
  rfl

theorem emitFa_none {X : Emit.Ctx} {src k p : ℕ} {st : Emit.St} (h : getF st.sc.fa p = none) :
    emitFa X src k p st = push (.fail 19) st := by
  unfold emitFa
  rw [h]

/-- **One piece of plumbing**: the run passes it, the scope holding after. -/
theorem sim_plumb1 {E : Env} (hE : EnvOk E) (p : Plumb) {st fin : Emit.St} {k : ℕ} (hs : Sim E st k)
    (hc : st.chain = []) (hag : Agrees E fin) (hg : Grows (plumb1 E.X p st) fin) :
    ∃ k' ≤ k, Sim E (plumb1 E.X p st) k' ∧ (plumb1 E.X p st).chain = [] := by
  cases p with
  | const c k0 k1 =>
    have hg' := (keeps_setAvail c _ _).grows.trans hg
    obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg' hs hc
    exact ⟨k', by omega, hs'.withSc (hs'.scope.file ⟨_, he⟩), by
      show (put _ st).chain = []; rw [put_chain, hc]⟩
  | gp c e =>
    have hg' := (keeps_setAvail c _ _).grows.trans hg
    obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg' hs hc
    exact ⟨k', by omega, hs'.withSc (hs'.scope.file ⟨_, he⟩), by
      show (put _ st).chain = []; rw [put_chain, hc]⟩
  | selfFp q o =>
    have hs0 := hs.keeps (keeps_freshW q st) (keeps_sc_freshW q st)
    have hc0 : (freshW q st).chain = [] := by rw [(keeps_freshW q st).2.2.2, hc]
    have hgB : Grows (put (.deref q 0 o .cell) (put (.deref q 0 0 .fp) (freshW q st))) fin :=
      hg.congr_left rfl rfl rfl
    have hgA := (grows_put _ _).trans hgB
    obtain ⟨k1, rfl, he1, hs1⟩ := sim_put hE rfl hag hgA hs0 hc0
    have hc1 : (put (.deref q 0 0 .fp) (freshW q st)).chain = [] := by rw [put_chain, hc0]
    obtain ⟨k2, rfl, he2, hs2⟩ := sim_put hE rfl hag hgB hs1 hc1
    have hc2 : (put (.deref q 0 o .cell) (put (.deref q 0 0 .fp) (freshW q st))).chain = [] := by
      rw [put_chain, hc1]
    refine ⟨k2, by omega, ?_, hc2⟩
    have ho := cellIs_selfFp he1 he2
    exact hs2.withSc ⟨fun _ ↦ ho, hs2.scope.avail, hs2.scope.loads, hs2.scope.fa, hs2.scope.bnd⟩
  | fa src kc p =>
    have hp1 : plumb1 E.X (.fa src kc p) st = emitFa E.X src kc p st := rfl
    rw [hp1] at hg ⊢
    cases hfa : getF st.sc.fa p with
    | none =>
      rw [emitFa_none hfa] at hg
      exact absurd (by obtain ⟨new, ho, -⟩ := hg; rw [ho]; simp [push]) (hag.no_fail 19)
    | some v =>
      obtain ⟨base, e, w⟩ := v
      rw [emitFa_some hfa] at hg ⊢
      have hgS : Grows (setAvail p (.mul src kc p) (put (.mul src kc p) (need (faCond E.X st src kc base e) 19 st)))
          fin := hg.congr_left rfl rfl rfl
      have hgP := (keeps_setAvail p (.mul src kc p) _).grows.trans hgS
      have hbt : faCond E.X st src kc base e = true := need_true hag ((grows_put _ _).trans hgP)
      have hb := hbt
      rw [hbt] at hgP hgS ⊢
      have hs0 : Sim E (need true 19 st) k := hs
      obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hgP hs0 hc
      have hbase := (hs.scope.fa p base e w hfa).1
      have hp : CellIs E.L E.fp p (.fpg e) := by
        simp only [faCond, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hb
        rcases hb with ⟨rfl, hk⟩ | hb
        · have := cellIs_mulFpg he hbase (hs.scope.holdsGp hE hk)
          rwa [Nat.zero_add] at this
        · split at hb
          · rename_i b' e' w' hsrc
            simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hb
            obtain ⟨⟨⟨rfl, rfl⟩, hlt⟩, hk⟩ := hb
            have := cellIs_mulFpg he ((hs.scope.fa src b' e' true hsrc).2 (Or.inl rfl)) (hs.scope.holdsGp hE hk)
            rwa [Nat.sub_eq, Nat.add_sub_cancel' (Nat.le_of_lt hlt)] at this
          · exact absurd hb (by simp)
      refine ⟨k', by omega, ?_, by show (put _ (need true 19 st)).chain = []; rw [put_chain]; exact hc⟩
      have hsc := hs'.scope.file (c := p) ⟨_, he⟩
      refine hs'.withSc ⟨hsc.fp, hsc.avail, hsc.loads, fun p' b2 e2 w2 h2 ↦ ?_, hsc.bnd⟩
      have h2' : getF (setF (base, e, true) indexDepth (put (.mul src kc p) (need true 19 st)).sc.fa p) p' =
          some (b2, e2, w2) := h2
      rcases getF_setF_cases h2' with ⟨rfl, he2⟩ | h2
      · cases he2
        exact ⟨hbase, fun _ ↦ hp⟩
      · exact hs'.scope.fa p' b2 e2 w2 h2

/-- **The plumbing**: the run passes it, the scope holding after. -/
theorem sim_plumbs {E : Env} (hE : EnvOk E) : ∀ (ps : List Plumb) {st fin : Emit.St} {k : ℕ}, Sim E st k →
    st.chain = [] → Agrees E fin → Grows (plumbs E.X ps st) fin →
    ∃ k' ≤ k, Sim E (plumbs E.X ps st) k' ∧ (plumbs E.X ps st).chain = []
  | [], _, _, k, hs, hc, _, _ => ⟨k, le_rfl, hs, hc⟩
  | p :: ps, st, fin, k, hs, hc, hag, hg => by
    have hg1 : Grows (plumb1 E.X p st) fin := (grows_plumbs E.X ps _).trans hg
    obtain ⟨k1, hk1, hs1, hc1⟩ := sim_plumb1 hE p hs hc hag hg1
    obtain ⟨k2, hk2, hs2, hc2⟩ := sim_plumbs hE ps hs1 hc1 hag hg
    exact ⟨k2, by omega, hs2, hc2⟩

/-! ## The atoms' relations from their instructions' -/

section Atoms

variable {E : Env} {pc : ℕ}

/-- An `XOR` over three cells in any order gives the sum in the order a statement names them. -/
theorem perm3_wd {x y z p q r : ℕ} (h : perm3 x y z p q r = true)
    (he : wd E.L E.fp z = wd E.L E.fp x + wd E.L E.fp y) : wd E.L E.fp r = wd E.L E.fp p + wd E.L E.fp q := by
  simp only [perm3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
  · exact he
  · rw [he, add_comm]
  · rw [he, char2]
  · rw [he, add_comm (wd E.L E.fp x), char2]
  · rw [he, add_comm, char2]
  · rw [he, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem holds_add {d a b : Core.V} {x y z : ℕ} (hp : perm3 x y z (cellOf E.loc a) (cellOf E.loc b) (cellOf E.loc d) = true)
    (h : ESem E pc (.xor x y z)) : (Core.Atom.add d a b).Holds E.L.read E.σ :=
  perm3_wd hp (wd_xor (pc := pc) h)

theorem holds_mul {d a b : Core.V} {x y : ℕ}
    (hp : (x = cellOf E.loc a ∧ y = cellOf E.loc b) ∨ (x = cellOf E.loc b ∧ y = cellOf E.loc a))
    (h : ESem E pc (.mul x y (cellOf E.loc d))) : (Core.Atom.mul d a b).Holds E.L.read E.σ := by
  have h' := wd_mul (pc := pc) h
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h'
  · exact h'.trans (mul_comm _ _)

/-- `fp[d] = fp[s] · fp[one]` with `fp[one] = 1`: one word. -/
theorem wd_copy {s one d : ℕ} (h1 : CellIs E.L E.fp one (.gp 0)) (h : ESem E pc (.mul s one d)) :
    wd E.L E.fp d = wd E.L E.fp s := by
  have e := wd_mul (pc := pc) h
  rw [e, wd_one h1, mul_one]

theorem holds_copy {d s : Core.V} {one : ℕ} (h1 : CellIs E.L E.fp one (.gp 0))
    (h : ESem E pc (.mul (cellOf E.loc s) one (cellOf E.loc d))) : (Core.Atom.copy d s).Holds E.L.read E.σ :=
  wd_copy h1 h

theorem holds_copy_same {d s : Core.V} (h : cellOf E.loc d = cellOf E.loc s) :
    (Core.Atom.copy d s).Holds E.L.read E.σ := by
  show wd E.L E.fp _ = wd E.L E.fp _
  rw [h]

/-- `assert a == b` as a copy of either into the other. -/
theorem holds_assertEq {a b : Core.V} {x z one : ℕ} (h1 : CellIs E.L E.fp one (.gp 0))
    (hxz : (x = cellOf E.loc a ∧ z = cellOf E.loc b) ∨ (x = cellOf E.loc b ∧ z = cellOf E.loc a))
    (h : ESem E pc (.mul x one z)) : (Core.Atom.assertEq a b).Holds E.L.read E.σ := by
  have e := wd_copy h1 h
  show wd E.L E.fp _ + wd E.L E.fp _ = 0
  rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [e, CharTwo.add_self_eq_zero]
  · rw [e, CharTwo.add_self_eq_zero]

theorem holds_load {d p : Core.V} {off : ℕ} (h : ESem E pc (.deref (cellOf E.loc p) off (cellOf E.loc d) .cell)) :
    (Core.Atom.load d p off).Holds E.L.read E.σ :=
  load_deref (pc := pc) h

theorem holds_touch {t p : Core.V} (h : ESem E pc (.deref (cellOf E.loc p) 0 (cellOf E.loc t) .cell)) :
    (Core.Atom.touch t p).Holds E.L.read E.σ :=
  load_deref (pc := pc) h

theorem holds_assertNe {x i p : Core.V} {pc' : ℕ} {u v : ℕ}
    (hp : (u = cellOf E.loc x ∧ v = cellOf E.loc i) ∨ (u = cellOf E.loc i ∧ v = cellOf E.loc x))
    (hm : ESem E pc (.mul u v (cellOf E.loc p))) (hs : ESem E pc' (.set (cellOf E.loc p) (.lit 1 0))) :
    (Core.Atom.assertNe x i p).Holds E.L.read E.σ := by
  obtain ⟨w, hr, hw⟩ := hs
  have hw' : w = 1 := hw.trans imm_one
  refine ⟨(holds_mul (d := p) hp hm : _), ?_⟩
  show wd E.L E.fp _ = 1
  rw [wd_of hr, hw']

theorem holds_rangeCheck {x y t1 t2 k : Core.V} {pc' pc'' u v : ℕ}
    (hp : (u = cellOf E.loc x ∧ v = cellOf E.loc y) ∨ (u = cellOf E.loc y ∧ v = cellOf E.loc x))
    (h1 : ESem E pc (.deref (cellOf E.loc x) 0 (cellOf E.loc t1) .cell)) (hm : ESem E pc' (.mul u v (cellOf E.loc k)))
    (h2 : ESem E pc'' (.deref (cellOf E.loc y) 0 (cellOf E.loc t2) .cell)) :
    (Core.Atom.rangeCheck x y t1 t2 k).Holds E.L.read E.σ :=
  ⟨load_deref (pc := pc) h1, (holds_mul (d := k) hp hm : _), load_deref (pc := pc'') h2⟩

theorem holds_assertInK {a b : Core.V} {oc : ℕ} (h : ESem E pc (.jump oc (cellOf E.loc a) (cellOf E.loc b))) :
    (Core.Atom.assertInK a b).Holds E.L.read E.σ :=
  (inK_jump (L := E.L) h).2

/-- A `KECCAK` in the mode `mode` on the cells of `ins` and `outs`: their values in its relation. -/
theorem keccak_holdsM {ins outs : List Core.V} {mode : KeccakMode} {m0 m1 m2 m3 t b8 cap out : ℕ}
    (hi : cellsOf E.loc ins = keccakIns m0 m1 m2 m3 t b8 cap)
    (ho : cellsOf E.loc outs = keccakOuts out mode.cellCount)
    (h : ESem E pc (.keccak m0 m1 m2 m3 t b8 cap out mode)) :
    ins.length = 13 ∧ outs.length = mode.cellCount ∧
      KeccakCellsRelation (Core.cells13 (ins.map E.σ)) (Core.cells13 (outs.map E.σ)) mode := by
  have hk := keccak_cells (pc := pc) h
  have eI : ins.map E.σ = (keccakIns m0 m1 m2 m3 t b8 cap).map (wd E.L E.fp) := by
    rw [← hi, cellsOf, List.map_map]; rfl
  have eO : outs.map E.σ = (keccakOuts out mode.cellCount).map (wd E.L E.fp) := by
    rw [← ho, cellsOf, List.map_map]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg List.length hi
    rwa [cellsOf, List.length_map, keccakIns_eq] at this
  · have := congrArg List.length ho
    rwa [cellsOf, List.length_map, keccakOuts_length] at this
  · rw [eI, eO]
    exact hk

theorem holds_keccak {ins outs : List Core.V} {iO oO : Bool} {m0 m1 m2 m3 t b8 cap out : ℕ} {oc : KeccakOutputCells}
    (hi : cellsOf E.loc ins = keccakIns m0 m1 m2 m3 t b8 cap) (ho : cellsOf E.loc outs = keccakOuts out oc.cellCount)
    (h : ESem E pc (.keccak m0 m1 m2 m3 t b8 cap out (.cells iO oO oc))) :
    (Core.Atom.keccak ins outs iO oO).Holds E.L.read E.σ := by
  obtain ⟨h1, h2, h3⟩ := keccak_holdsM hi ho h
  exact ⟨h1, oc, h2, h3⟩

theorem holds_keccakMode {ins outs : List Core.V} {mode : KeccakMode} {m0 m1 m2 m3 t b8 cap out : ℕ}
    (hi : cellsOf E.loc ins = keccakIns m0 m1 m2 m3 t b8 cap)
    (ho : cellsOf E.loc outs = keccakOuts out mode.cellCount)
    (h : ESem E pc (.keccak m0 m1 m2 m3 t b8 cap out mode)) :
    (Core.Atom.keccakMode ins outs mode).Holds E.L.read E.σ :=
  keccak_holdsM hi ho h

end Atoms

/-! ## The valuation is the certificate's -/

/-- The cells from value `k` on, read exactly. -/
theorem locTrie_getF : ∀ (cs : List ℕ) (k : ℕ) (t : Trie ℕ) (x : ℕ), k + cs.length < 2 ^ indexDepth →
    getF (locTrieFrom cs k t) x = if k ≤ x ∧ x < k + cs.length then cs[x - k]? else getF t x
  | [], k, t, x, _ => by simp [locTrieFrom]
  | c :: cs, k, t, x, h => by
    simp only [locTrieFrom, natSeq_eq, Trie.seq_eq]
    rw [locTrie_getF cs (k + 1) _ x (by simp at h; omega), getF_eq, setF_eq,
      get_set_eq c indexDepth t k x (by simp at h; omega), ← getF_eq]
    simp only [List.length_cons]
    by_cases hx : x = k
    · subst hx; simp
    · by_cases hr : k + 1 ≤ x ∧ x < k + 1 + cs.length
      · have h2 : k ≤ x ∧ x < k + (cs.length + 1) := ⟨by omega, by omega⟩
        simp only [hr, h2, and_self, ↓reduceIte]
        rw [show x - k = (x - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
      · have h2 : ¬ (k ≤ x ∧ x < k + (cs.length + 1)) := by omega
        simp only [hr, h2, hx, ↓reduceIte]

/-- **A value's cell in the emitter's trie is the choices'.** -/
theorem cellOf_locTrie {locs : List ℕ} (h : locs.length < 2 ^ indexDepth) (v : Core.V) :
    cellOf (locTrieFrom locs 0 .nil) v = locs.getD v.idx 0 := by
  unfold cellOf
  rw [locTrie_getF locs 0 .nil v.idx (by simpa using h)]
  by_cases hv : v.idx < locs.length
  · simp [hv, List.getD_eq_getElem?_getD]
  · simp only [Nat.zero_le, true_and, Nat.zero_add, hv, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp [getF_eq]

/-- **The walk's valuation is the certificate's** when the emitter reads the certificate's cells
(`EmitAt`'s `A.locs = (certOf j).locs`). -/
theorem Env.σ_eq_valG {E : Env} {C : Cert} (hloc : E.loc = locTrieFrom C.locs 0 .nil)
    (h : C.locs.length < 2 ^ indexDepth) : E.σ = valG E.L E.fp C := by
  funext v
  show wd E.L E.fp (cellOf E.loc v) = wd E.L E.fp (C.locs.getD v.idx 0)
  rw [hloc, cellOf_locTrie h]

/-! ## The atoms' steps -/

/-- The run at a state whose next emitted instruction is plain passes it. -/
theorem step_at {E : Env} (hE : EnvOk E) {i : EInstr} (hi : plainI i = true) {st t fin : Emit.St} {k : ℕ}
    (hag : Agrees E fin) (hg : Grows t fin) (ho : t.out = i :: st.out) (hpc : st.pc = st.out.length)
    (hs : SafeReached guestProgram E.L k ⟨addressOfIndex (E.X.entry + st.pc), E.fp⟩) :
    ∃ k', k = k' + 1 ∧ ESem E (E.X.entry + st.pc) i ∧
      SafeReached guestProgram E.L k' ⟨addressOfIndex (E.X.entry + st.pc + 1), E.fp⟩ := by
  obtain ⟨ins, hw, hok⟩ : ∃ ins, E.code[st.pc]? = some ins ∧ instrOk E.X ins i = true := by
    apply (hag.of_grows hg).1 st.pc i
    rw [ho, List.reverse_cons, hpc, List.getElem?_append_right (by simp)]
    simp
  obtain ⟨k', rfl, hoff, hs'⟩ := step_plain hE.fetch hw (isJump_of_plain hi hok) hs
  exact ⟨k', rfl, instrOk_esem hE.pows hok (hoff ins hw), hs'⟩

/-- The run at a state whose next emitted instruction is a `JUMP` on a zero cell falls through. -/
theorem step_jump0 {E : Env} (hE : EnvOk E) {oc od of : ℕ} {st t fin : Emit.St} {k : ℕ}
    (hag : Agrees E fin) (hg : Grows t fin) (ho : t.out = .jump oc od of :: st.out) (hpc : st.pc = st.out.length)
    (h0 : CellIs E.L E.fp oc .zero)
    (hs : SafeReached guestProgram E.L k ⟨addressOfIndex (E.X.entry + st.pc), E.fp⟩) :
    ∃ k', k = k' + 1 ∧ ESem E (E.X.entry + st.pc) (.jump oc od of) ∧
      SafeReached guestProgram E.L k' ⟨addressOfIndex (E.X.entry + st.pc + 1), E.fp⟩ := by
  obtain ⟨ins, hw, hok⟩ : ∃ ins, E.code[st.pc]? = some ins ∧ instrOk E.X ins (.jump oc od of) = true := by
    apply (hag.of_grows hg).1 st.pc _
    rw [ho, List.reverse_cons, hpc, List.getElem?_append_right (by simp)]
    simp
  cases ins with
  | jump a b c =>
    simp only [instrOk, Bool.and_eq_true, Nat.beq_eq] at hok
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hok
    obtain ⟨k', rfl, hoff, hs'⟩ := step_zero hE.fetch hw h0 hs
    exact ⟨k', rfl, hoff _ hw, hs'⟩
  | _ => simp [instrOk] at hok

/-- The simulation after one plain emitted instruction pushed, or put with its scope effect. -/
theorem sim_next {E : Env} {st t : Emit.St} {k' : ℕ} (hk : k' ≤ E.Kb) (hc : t.chain = [])
    (hpc : t.pc = st.pc + 1) (ho : t.out.length = st.out.length + 1) (hspc : st.pc = st.out.length)
    (hsc : ScopeHolds E t.sc)
    (hs : SafeReached guestProgram E.L k' ⟨addressOfIndex (E.X.entry + st.pc + 1), E.fp⟩) : Sim E t k' :=
  ⟨hk, RunAt.of_safe hc (by rw [hpc, ← Nat.add_assoc]; exact hs), hsc, by rw [hpc, ho, hspc]⟩

/-- **One plain emitted instruction pushed**: it held, and the run is at the state after it. -/
theorem sim_push {E : Env} (hE : EnvOk E) {i : EInstr} (hi : plainI i = true) {st fin : Emit.St} {k : ℕ}
    (hag : Agrees E fin) (hg : Grows (push i st) fin) (hs : Sim E st k) (hc : st.chain = []) :
    ∃ k', k = k' + 1 ∧ ESem E (E.X.entry + st.pc) i ∧ Sim E (push i st) k' := by
  obtain ⟨k', rfl, he, hs'⟩ := step_at hE hi hag hg rfl hs.pc (hs.safe hc)
  exact ⟨k', rfl, he, sim_next (by have := hs.le; omega) hc rfl (by simp [push]) hs.pc hs.scope hs'⟩

/-- **A `JUMP` on a zero cell put**: its cells are in `K`, and the run is at the state after it. -/
theorem sim_put_jump0 {E : Env} (hE : EnvOk E) {oc od of : ℕ} {st fin : Emit.St} {k : ℕ}
    (hag : Agrees E fin) (hg : Grows (put (.jump oc od of) st) fin) (hs : Sim E st k) (hc : st.chain = [])
    (h0 : CellIs E.L E.fp oc .zero) :
    ∃ k', k = k' + 1 ∧ ESem E (E.X.entry + st.pc) (.jump oc od of) ∧ Sim E (put (.jump oc od of) st) k' := by
  obtain ⟨k', rfl, he, hs'⟩ := step_jump0 hE hag hg (put_out _ _) hs.pc h0 (hs.safe hc)
  refine ⟨k', rfl, he, sim_next (by have := hs.le; omega) (by rw [put_chain, hc]) (put_pc _ _)
    (by rw [put_out]; rfl) hs.pc (hs.scope.put ⟨_, he⟩) hs'⟩

theorem cond_of_agrees {E : Env} {b : Bool} {t st fin : Emit.St} {w : ℕ} (hag : Agrees E fin)
    (hg : Grows (bif b then t else push (.fail w) st) fin) : b = true := by
  cases b
  · exact absurd (by obtain ⟨new, ho, -⟩ := hg; rw [ho]; simp [push]) (hag.no_fail w)
  · rfl

theorem keeps_sc_destW (loc : Trie ℕ) (d : Core.Dest) (st : Emit.St) : (destW loc d st).sc = st.sc := by
  cases d
  · exact keeps_sc_freshL _ _
  · rfl

theorem keeps_sc_hintW (loc : Trie ℕ) (h : Core.Hint) (st : Emit.St) : (hintW loc h st).sc = st.sc := by
  cases h <;> first | exact keeps_sc_destW _ _ _ | exact keeps_sc_freshL _ _ | exact keeps_sc_freshW _ _

/-- A frame address filed: its base holds the frame pointer, and under `E.Q` the address its word. -/
theorem ScopeHolds.fileNew {E : Env} {sc : Scope} (h : ScopeHolds E sc) {p fpc r0 : ℕ}
    (hb : CellIs E.L E.fp fpc (.fpg 0)) (hP : E.Q → CellIs E.L E.fp p (.fpg r0)) :
    ScopeHolds E { sc with fa := setF (fpc, r0, false) indexDepth sc.fa p } := by
  refine ⟨h.fp, h.avail, h.loads, fun p' b e w h2 ↦ ?_, h.bnd⟩
  have h2' : getF (setF (fpc, r0, false) indexDepth sc.fa p) p' = some (b, e, w) := h2
  rcases getF_setF_cases h2' with ⟨rfl, he⟩ | h2
  · cases he
    exact ⟨hb, fun h ↦ hP (h.resolve_left Bool.false_ne_true)⟩
  · exact h.fa p' b e w h2

/-- The simulation at a state with the same output, offset and chain, its scope holding. -/
theorem Sim.keepsSc {E : Env} {st st' : Emit.St} {k : ℕ} (h : Sim E st k) (hk : Keeps st st')
    (hsc : ScopeHolds E st'.sc) : Sim E st' k := by
  refine ⟨h.le, ?_, hsc, by rw [hk.2.1, hk.1]; exact h.pc⟩
  have hr := h.run
  unfold RunAt at hr ⊢
  rw [hk.2.2.2, hk.2.1]
  exact hr

/-- An atom's step: it holds, and the run is at the state after its instructions, no chain
pending. -/
def AtomStep (E : Env) (a : Core.Atom) (t : Emit.St) (k : ℕ) : Prop :=
  atomQ E.Q E.L.read E.σ a ∧ ∃ k' ≤ k, Sim E t k' ∧ t.chain = []

theorem AtomStep.of_put {E : Env} {a : Core.Atom} {i : EInstr} {st : Emit.St} {k k' : ℕ} (hk : k = k' + 1)
    (ha : a.Holds E.L.read E.σ) (hs : Sim E (put i st) k') (hc : st.chain = []) : AtomStep E a (put i st) k :=
  ⟨atomQ_of_holds ha, k', by omega, hs, by rw [put_chain, hc]⟩

/-- Filing a bound that holds keeps an atom's step. -/
theorem AtomStep.fileBnd {E : Env} {a : Core.Atom} {st : Emit.St} {k : ℕ} (h : AtomStep E a st k) {c n : ℕ}
    (hb : ∃ e < n, CellIs E.L E.fp c (.gp e)) : AtomStep E a (fileBnd c n st) k := by
  obtain ⟨hq, k', hk, hs, hc⟩ := h
  exact ⟨hq, k', hk, hs.withSc (hs.scope.fileBnd hb), hc⟩

/-- **A range check's bound, filed** (`fileRange`): the check's word bounded whenever its bound cell
holds a power of `g` the scope knows. -/
theorem AtomStep.fileRange {E : Env} {a : Core.Atom} {st : Emit.St} {k : ℕ} (h : AtomStep E a st k) {x c : ℕ}
    (hr : ∀ K, gpOf E.X st.sc c = some K → K < 2 ^ 32 → ∃ e < Nat.succ K, CellIs E.L E.fp x (.gp e)) :
    AtomStep E a (fileRange E.X x c st) k := by
  unfold Emit.fileRange
  split
  · rename_i K hK
    cases hb : Nat.blt K (2 ^ 32)
    · exact h
    · exact h.fileBnd (hr K hK (Nat.blt_eq.mp hb))
  · exact h

/-- **A copy's bound, filed** (`copyBnd`): `d` holding `s`'s word. -/
theorem AtomStep.copyBnd {E : Env} {a : Core.Atom} {st : Emit.St} {k : ℕ} (h : AtomStep E a st k) {d s : ℕ}
    (hw : wd E.L E.fp d = wd E.L E.fp s) : AtomStep E a (copyBnd d s st) k := by
  unfold Emit.copyBnd
  split
  · rename_i n hn
    obtain ⟨-, k', -, hs, -⟩ := id h
    obtain ⟨e, he, hc⟩ := hs.scope.bnd s n hn
    refine h.fileBnd ⟨e, he, cellIs_of_wd ?_⟩
    rw [hw]
    exact wd_cellIs hc
  · exact h

theorem perm3_refl (a b c : ℕ) : perm3 a b c a b c = true := by simp [perm3]

/-- **An atom's instructions**, its plumbing done, no chain pending: the atom holds and the run
passes them, its relation guarded as `atomQ E.Q`. A folded load reads its frame address's word from
the scope (`ScopeHolds.fa` under `E.Q`); a frame address's own word is `hPa`, which the deferral
gives (`blockSim_cons_fa`). -/
theorem sim_emitAtom {E : Env} (hE : EnvOk E) (s : Site) (a : Core.Atom) {st fin : Emit.St} {k : ℕ}
    (hs : Sim E st k) (hc : st.chain = []) (hag : Agrees E fin) (hg : Grows (emitAtom E.X E.loc s a st) fin)
    (hPa : ∀ p run r0 rs, a = .frameAddr p run → cellsOf E.loc run = r0 :: rs → E.Q →
      CellIs E.L E.fp (cellOf E.loc p) (.fpg r0)) :
    AtomStep E a (emitAtom E.X E.loc s a st) k := by
  cases a with
  | const d x =>
    simp only [emitAtom] at hg ⊢
    cases hf : Nat.beq s.form 1 <;> simp only [hf, Bool.cond_true, Bool.cond_false] at hg ⊢
    · have hg' := (keeps_fileUnless _ _ _ _).grows.trans hg
      obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg' hs hc
      have he' := he
      obtain ⟨w, hr, hw⟩ := he'
      have hx : wd E.L E.fp (cellOf E.loc d) = x := by
        rw [wd_of hr, show w = _ from hw]
        exact (eq_imm_of_limbs rfl rfl).symm
      unfold setConst fileUnless
      cases Nat.beq s.form 4
      · exact ⟨hx, k', by omega, hs'.withSc (hs'.scope.file ⟨_, he⟩), (put_chain _ st).trans hc⟩
      · exact ⟨hx, k', by omega, hs', (put_chain _ st).trans hc⟩
    · have hb := need_true hag hg
      rw [hb]
      obtain ⟨w, hr, hw⟩ := hs.scope.availSet hb
      refine ⟨?_, k, le_rfl, hs, hc⟩
      show wd E.L E.fp (cellOf E.loc d) = x
      rw [wd_of hr, show w = _ from hw]
      exact (eq_imm_of_limbs rfl rfl).symm
  | add d a b =>
    simp only [emitAtom] at hg ⊢
    cases hf : Nat.beq s.form 1 <;> simp only [hf, Bool.cond_true, Bool.cond_false] at hg ⊢
    · unfold putArith at hg ⊢
      cases hm : (bit st.must (cellOf E.loc d) &&
          !idemNew st.sc (cellOf E.loc d) (.xor (cellOf E.loc a) (cellOf E.loc b) (cellOf E.loc d))) <;>
        simp only [hm, Bool.cond_true, Bool.cond_false] at hg ⊢
      · have hg' := (keeps_fileUnless _ _ _ _).grows.trans hg
        obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg' hs hc
        unfold fileUnless
        cases Nat.beq s.form 4
        · exact ⟨holds_add (perm3_refl _ _ _) he, k', by omega, hs'.withSc (hs'.scope.file ⟨_, he⟩),
            by show (put _ st).chain = []; rw [put_chain, hc]⟩
        · exact AtomStep.of_put rfl (holds_add (perm3_refl _ _ _) he) hs' hc
      · obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg hs hc
        exact AtomStep.of_put rfl (holds_add (perm3_refl _ _ _) he) hs' hc
    · have hb := need_true hag hg
      rw [hb]
      refine ⟨?_, k, le_rfl, hs, hc⟩
      unfold availXor at hb
      split at hb
      · rename_i x y z hx
        obtain ⟨pc, he⟩ := hs.scope.avail _ _ hx
        exact holds_add hb he
      · exact absurd hb Bool.false_ne_true
  | mul d a b =>
    simp only [emitAtom] at hg ⊢
    cases hf : Nat.beq s.form 1 <;> simp only [hf, Bool.cond_true, Bool.cond_false] at hg ⊢
    · unfold putArith at hg ⊢
      cases hm : (bit st.must (cellOf E.loc d) &&
          !idemNew st.sc (cellOf E.loc d) (.mul (cellOf E.loc a) (cellOf E.loc b) (cellOf E.loc d))) <;>
        simp only [hm, Bool.cond_true, Bool.cond_false] at hg ⊢
      · have hg' := (keeps_fileUnless _ _ _ _).grows.trans hg
        obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg' hs hc
        unfold fileUnless
        cases Nat.beq s.form 4
        · exact ⟨holds_mul (Or.inl ⟨rfl, rfl⟩) he, k', by omega, hs'.withSc (hs'.scope.file ⟨_, he⟩),
            by show (put _ st).chain = []; rw [put_chain, hc]⟩
        · exact AtomStep.of_put rfl (holds_mul (Or.inl ⟨rfl, rfl⟩) he) hs' hc
      · obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg hs hc
        exact AtomStep.of_put rfl (holds_mul (Or.inl ⟨rfl, rfl⟩) he) hs' hc
    · have hb := need_true hag hg
      rw [hb]
      refine ⟨?_, k, le_rfl, hs, hc⟩
      unfold availMul at hb
      split at hb
      · rename_i x y z hx
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hb
        obtain ⟨rfl, hxy⟩ := hb
        obtain ⟨pc, he⟩ := hs.scope.avail _ _ hx
        exact holds_mul hxy he
      · exact absurd hb Bool.false_ne_true
  | copy d s' =>
    simp only [emitAtom] at hg ⊢
    cases hq : Nat.beq (cellOf E.loc d) (cellOf E.loc s') <;> simp only [hq, Bool.cond_true, Bool.cond_false] at hg ⊢
    · have hg0 := (keeps_copyBnd _ _ _).grows.trans hg
      have hb := need_true hag ((grows_put _ _).trans hg0)
      rw [hb] at hg0 ⊢
      obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg0 hs hc
      have hcp := holds_copy (hs.scope.one hb) he
      exact (AtomStep.of_put rfl hcp hs' hc).copyBnd hcp
    · exact ⟨holds_copy_same (Nat.eq_of_beq_eq_true hq), k, le_rfl, hs, hc⟩
  | load d p off =>
    simp only [emitAtom] at hg ⊢
    cases hf1 : Nat.beq s.form 1 <;> simp only [hf1, Bool.cond_true, Bool.cond_false] at hg ⊢
    · cases hf2 : Nat.beq s.form 2 <;> simp only [hf2, Bool.cond_true, Bool.cond_false] at hg ⊢
      · obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg hs hc
        exact ⟨fun _ ↦ holds_load he, k', by omega, hs', (put_chain _ _).trans hc⟩
      · cases hfa : getF st.sc.fa (cellOf E.loc p) with
        | none =>
          rw [hfa] at hg
          exact absurd (by obtain ⟨new, ho, -⟩ := hg; rw [ho]; simp [push]) (hag.no_fail 17)
        | some v =>
          obtain ⟨b, e, w⟩ := v
          rw [hfa] at hg
          dsimp only at hg ⊢
          obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg hs hc
          refine ⟨fun hQ ↦ ?_, k', by omega, hs', (put_chain _ _).trans hc⟩
          have hpv := (hs.scope.fa _ _ _ _ hfa).2 (Or.inr hQ)
          have hb := (hs.scope.fa _ _ _ _ hfa).1
          obtain ⟨pv, v3, hpr, hpK, h3, hrd⟩ := he
          obtain rfl := Option.some.inj (hpr.symm.trans hb)
          show IsInK (wd E.L E.fp (cellOf E.loc p)) ∧
            E.L.read ((wd E.L E.fp (cellOf E.loc p)).limb 0 * addressOfIndex off) = some (wd E.L E.fp (cellOf E.loc d))
          rw [wd_of hpv, Sym.val]
          refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
          have e1 : (ofK (E.fp * addressOfIndex e)).limb 0 * addressOfIndex off = E.fp * addressOfIndex (e + off) := by
            rw [limb_ofK0, mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]
          have e2 : (Sym.val E.fp (.fpg 0)).limb 0 * addressOfIndex (Nat.add e off) = E.fp * addressOfIndex (e + off) := by
            rw [Sym.val, limb_ofK0, gpow_zero', mul_one]; rfl
          rw [e1, ← e2, wd_of h3]
          exact hrd
    · have hb := need_true hag hg
      rw [hb]
      refine ⟨fun _ ↦ ?_, k, le_rfl, hs, hc⟩
      unfold availLoad at hb
      split at hb
      · rename_i l hl
        obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp hb
        simp only [Bool.and_eq_true, Nat.beq_eq] at hqe
        obtain ⟨pc, he⟩ := hs.scope.loads _ _ hl q hq
        rw [hqe.1, hqe.2] at he
        exact holds_load he
      · exact absurd hb Bool.false_ne_true
  | assertEq a b =>
    simp only [emitAtom] at hg ⊢
    have hb := need_true hag ((grows_put _ _).trans hg)
    rw [hb] at hg ⊢
    obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg hs hc
    exact AtomStep.of_put rfl (holds_assertEq (hs.scope.one hb) (Or.inl ⟨rfl, rfl⟩) he) hs' hc
  | assertNe x i p =>
    simp only [emitAtom] at hg ⊢
    have hg' := (keeps_setAvail _ _ _).grows.trans hg
    cases hf : Nat.beq s.form 1 <;> simp only [hf, Bool.cond_true, Bool.cond_false] at hg' ⊢
    · have hg1 := (grows_push _ _).trans hg'
      obtain ⟨k1, rfl, hm, hs1⟩ := sim_put hE rfl hag hg1 hs hc
      obtain ⟨k2, rfl, hse, hs2⟩ := sim_push hE rfl hag hg' hs1 (by rw [put_chain, hc])
      refine ⟨holds_assertNe (Or.inl ⟨rfl, rfl⟩) hm hse, k2, by omega,
        hs2.withSc (hs2.scope.file ⟨_, hse⟩), (put_chain _ st).trans hc⟩
    · have hg1 := (grows_put _ _).trans hg'
      obtain ⟨k1, rfl, hse, hs1⟩ := sim_put hE rfl hag hg1 hs hc
      obtain ⟨k2, rfl, hm, hs2⟩ := sim_put hE rfl hag hg' hs1 (by rw [put_chain, hc])
      refine ⟨holds_assertNe (Or.inl ⟨rfl, rfl⟩) hm hse, k2, by omega,
        hs2.withSc (hs2.scope.file ⟨_, hse⟩), (put_chain _ _).trans ((put_chain _ st).trans hc)⟩
  | rangeCheck x y t1 t2 kk =>
    simp only [emitAtom] at hg ⊢
    have hg3 := (keeps_setAvail _ _ _).grows.trans ((keeps_fileRange _ _ _ _).grows.trans hg)
    have hg2 := (grows_put _ _).trans hg3
    have hg1 := (grows_put _ _).trans hg2
    obtain ⟨k1, rfl, h1, hs1⟩ := sim_put hE rfl hag hg1 hs hc
    have hc1 : (put (.deref (cellOf E.loc x) 0 (cellOf E.loc t1) .cell) st).chain = [] := by rw [put_chain, hc]
    obtain ⟨k2, rfl, hm, hs2⟩ := sim_put hE rfl hag hg2 hs1 hc1
    have hc2 : (put (.mul (cellOf E.loc y) (cellOf E.loc x) (cellOf E.loc kk))
        (put (.deref (cellOf E.loc x) 0 (cellOf E.loc t1) .cell) st)).chain = [] := (put_chain _ _).trans hc1
    obtain ⟨k3, rfl, h2, hs3⟩ := sim_put hE rfl hag hg3 hs2 hc2
    refine AtomStep.fileRange ⟨atomQ_of_holds (holds_rangeCheck (Or.inr ⟨rfl, rfl⟩) h1 hm h2), k3, by omega,
      hs3.withSc (hs3.scope.file (c := cellOf E.loc t2) ⟨_, hm⟩), (put_chain _ _).trans hc2⟩ fun K hK hK32 ↦ ?_
    have hkc : wd E.L E.fp (cellOf E.loc kk) = ofK (addressOfIndex K) :=
      wd_cellIs ((hs3.scope.file ⟨_, hm⟩).gpOf hE.pows hK)
    obtain ⟨e, he, hx⟩ := range_bound hE.le hK32 (load_deref h1)
      (by rw [← hkc, wd_mul (pc := E.X.entry + (put (.deref (cellOf E.loc x) 0 (cellOf E.loc t1) .cell) st).pc) hm,
        mul_comm]) (load_deref h2)
    exact ⟨e, by omega, cellIs_of_wd hx⟩
  | assertInK a b =>
    simp only [emitAtom] at hg ⊢
    have hb := need_true hag ((grows_put _ _).trans hg)
    rw [hb] at hg ⊢
    obtain ⟨k', rfl, he, hs'⟩ := sim_put_jump0 hE hag hg hs hc (hs.scope.zero hb)
    exact AtomStep.of_put rfl (holds_assertInK he) hs' hc
  | keccak ins outs iO oO =>
    simp only [emitAtom] at hg ⊢
    unfold emitKeccak at hg ⊢
    generalize hI : cellsOf E.loc ins = I at hg ⊢
    generalize hO : cellsOf E.loc outs = O at hg ⊢
    split at hg
    · rename_i m0 m1 m2 m3 t x5 x6 x7 b8 c x10 x11 x12 o os
      have hb := cond_of_agrees hag hg
      rw [hb] at hg ⊢
      simp only [Bool.cond_true] at hg ⊢
      simp only [Bool.and_eq_true, beqN_eq, beq_iff_eq, kIns_eq, kOuts_eq] at hb
      split at hg
      · rename_i mode hmo
        obtain ⟨oc, rfl, hoc⟩ := cellsMode_some hmo
        obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg hs hc
        refine AtomStep.of_put rfl (holds_keccak (hI.trans hb.1) ?_ he) hs' hc
        rw [hO, hb.2, hoc]
      · exact absurd (by obtain ⟨new, ho, -⟩ := hg; rw [ho]; simp [push]) (hag.no_fail 21)
    · exact absurd (by obtain ⟨new, ho, -⟩ := hg; rw [ho]; simp [push]) (hag.no_fail 20)
  | keccakMode ins outs mode =>
    simp only [emitAtom] at hg ⊢
    unfold emitKeccak at hg ⊢
    generalize hI : cellsOf E.loc ins = I at hg ⊢
    generalize hO : cellsOf E.loc outs = O at hg ⊢
    split at hg
    · rename_i m0 m1 m2 m3 t x5 x6 x7 b8 c x10 x11 x12 o os
      have hb := cond_of_agrees hag hg
      rw [hb] at hg ⊢
      simp only [Bool.cond_true] at hg ⊢
      simp only [Bool.and_eq_true, beqN_eq, beq_iff_eq, kIns_eq, kOuts_eq] at hb
      split at hg
      · rename_i mode' hmo
        obtain ⟨rfl, hoc⟩ := modeAt_some hmo
        obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg hs hc
        refine AtomStep.of_put rfl (holds_keccakMode (hI.trans hb.1) ?_ he) hs' hc
        rw [hO, hb.2, hoc]
      · exact absurd (by obtain ⟨new, ho, -⟩ := hg; rw [ho]; simp [push]) (hag.no_fail 21)
    · exact absurd (by obtain ⟨new, ho, -⟩ := hg; rw [ho]; simp [push]) (hag.no_fail 20)
  | frameAddr p run =>
    simp only [emitAtom] at hg ⊢
    generalize hR : cellsOf E.loc run = R at hg ⊢
    cases R with
    | nil => exact absurd (by obtain ⟨new, ho, -⟩ := hg; rw [ho]; simp [push]) (hag.no_fail 16)
    | cons r0 rs =>
      dsimp only at hg ⊢
      have hb := cond_of_agrees hag hg
      rw [hb] at hg ⊢
      simp only [Bool.cond_true] at hg ⊢
      simp only [Bool.and_eq_true] at hb
      have hrun : ∀ k (hk : k < run.length), cellOf E.loc run[k] = r0 + k := by
        have := hb.2
        rw [← hR, runCells_cellsOf] at this
        exact runAt_sound this
      have hcell : CellIs E.L E.fp (cellOf E.loc p) (.fpg r0) → (Core.Atom.frameAddr p run).Holds E.L.read E.σ := by
        intro hpv
        show IsInK (wd E.L E.fp (cellOf E.loc p)) ∧ ∀ (k : ℕ) (hk : k < run.length) (w : Parameters.E),
          E.L.read ((wd E.L E.fp (cellOf E.loc p)).limb 0 * addressOfIndex k) = some w →
            w = wd E.L E.fp (cellOf E.loc run[k])
        rw [wd_of hpv, Sym.val]
        refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, fun k hk w hw ↦ ?_⟩
        rw [limb_ofK0, mul_assoc, addressOfIndex, addressOfIndex, ← pow_add, ← addressOfIndex] at hw
        rw [hrun k hk]
        exact (wd_of hw).symm
      unfold Emit.fileFa at hg ⊢
      cases hfa : getF st.sc.fa (cellOf E.loc p) with
      | some v =>
        obtain ⟨b, e, w⟩ := v
        rw [hfa] at hg
        dsimp only at hg ⊢
        have hbe := need_true hag hg
        rw [hbe]
        simp only [Bool.and_eq_true, Nat.beq_eq] at hbe
        obtain ⟨rfl, rfl⟩ := hbe
        exact ⟨fun hQ ↦ hcell ((hs.scope.fa _ _ _ _ hfa).2 (Or.inr hQ)), k, le_rfl, hs, hc⟩
      | none =>
        dsimp only
        exact ⟨fun hQ ↦ hcell (hPa p run r0 rs rfl hR hQ), k, le_rfl,
          hs.keepsSc ⟨rfl, rfl, rfl, rfl⟩ (hs.scope.fileNew (hs.scope.fpOk hE hb.1) (hPa p run r0 rs rfl hR)), hc⟩
  | hint h =>
    simp only [emitAtom]
    exact ⟨trivial, k, le_rfl, hs.keeps (keeps_hintW _ _ _) (keeps_sc_hintW _ _ _),
      (keeps_hintW _ _ _).2.2.2.trans hc⟩
  | touch t p =>
    simp only [emitAtom] at hg ⊢
    obtain ⟨k', rfl, he, hs'⟩ := sim_put hE rfl hag hg hs hc
    exact AtomStep.of_put rfl (holds_touch he) hs' hc

/-! ## An atom statement -/

/-- An atom other than a frame address, whose word the block may write later. -/
def PlainAtom (a : Core.Atom) : Prop := (∀ p run, a ≠ .frameAddr p run) ∧ True

/-- The atom statement's emitter run: its site popped, its plumbing, its instructions. -/
theorem S_atom {E : Env} {a : Core.Atom} {st : Emit.St} (h : (st.chain.isEmpty && !st.tail) = true) :
    E.S (.atom a) st = emitAtom E.X E.loc (pop st).1 a (plumbs E.X (pop st).1.pre (pop st).2) := by
  show emitS E.X E.loc E.fs E.np (.atom a) (need _ 45 st) = _
  rw [need_eq h]
  rfl

/-- **An atom statement's claim**, for an atom other than a frame address (a load folded through
one reads the scope's promise, `ScopeHolds.fa` under `E.Q`). -/
theorem stmtSim_atom {E : Env} (hE : EnvOk E) {Kn : Prop} {a : Core.Atom} (ha : PlainAtom a) :
    StmtSim E Kn (.atom a) := by
  intro st k _ hs hag N hN
  have hb : (st.chain.isEmpty && !st.tail) = true :=
    need_true hag (grows_emitS E.X E.loc E.fs E.np (.atom a) _)
  have hc : st.chain = [] := by
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hb
    exact hb.1
  have e := S_atom (E := E) (a := a) hb
  rw [e] at hag hN
  have hs0 := sim_pop hs
  have hc0 : (pop st).2.chain = [] := (keeps_pop st).2.2.2.trans hc
  obtain ⟨k1, hk1, hs1, hc1⟩ := sim_plumbs hE (pop st).1.pre hs0 hc0 hag (grows_emitAtom _ _ _ _ _)
  obtain ⟨hh, k2, hk2, hs2, -⟩ := sim_emitAtom hE (pop st).1 a hs1 hc1 hag (Grows.refl _)
    (fun p run _ _ h ↦ absurd h (ha.1 p run))
  exact ⟨hh, hN k2 hs2⟩

/-! ## The final state agrees -/

/-- **`lockstep` pairs every emitted instruction with the code's at its offset.** -/
theorem lockstep_spec {X : Emit.Ctx} : ∀ {code : List OffsetInstruction} {es : List EInstr},
    lockstep X code es = true → ∀ (i : ℕ) (e : EInstr), es[i]? = some e →
      ∃ ins : OffsetInstruction, code[i]? = some ins ∧ instrOk X ins e = true
  | [], [], _, _, _, he => by simp at he
  | [], _ :: _, h, _, _, _ => by simp [lockstep] at h
  | _ :: _, [], h, _, _, _ => by simp [lockstep] at h
  | c :: cs, e :: es, h, i, e', he => by
    simp only [lockstep, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst he
      exact ⟨c, rfl, h.1⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at he ⊢
      exact lockstep_spec h.2 i e' he

/-- **The emitter's final state agrees with the code**: its output is the code (`emitOk`), and its
jump-table obligations hold where the program's table is in memory (`tablesOk`). -/
theorem agrees_run {E : Env} {cf : Core.Fn} {A : Choices} {jt : Trie ℕ}
    (hok : emitOk E.X cf A E.code = true) (ht : tablesOk E.X jt cf A = true)
    (hjt : ∀ s t, jt.get s = some t → E.L.read (addressOfIndex s) = some (ofK (addressOfIndex t))) :
    Agrees E (Emit.run E.X cf A) := by
  refine ⟨fun i e he ↦ lockstep_spec hok i e he, fun p hp ↦ ?_⟩
  have := List.all_eq_true.mp ht p hp
  split at this
  · rename_i pc hpc
    refine ⟨pc, hpc, hjt _ _ ?_⟩
    rw [← getF_eq]
    exact beq_iff_eq.mp this
  · exact absurd this Bool.false_ne_true

/-- The emitter's run is the walk's block run of the body from its initial state. -/
theorem run_eq_B {E : Env} {cf : Core.Fn} {A : Choices} (hloc : E.loc = locTrieFrom A.locs 0 .nil)
    (hfs : E.fs = A.fs) (hnp : E.np = cf.params.length) :
    Emit.run E.X cf A = E.B cf.body (init cf.params.length E.X.main A.fp0 A.sites) := by
  rw [Env.B, hloc, hfs, hnp]
  rfl

end

end LeanVM.Guest.EmitFacts
