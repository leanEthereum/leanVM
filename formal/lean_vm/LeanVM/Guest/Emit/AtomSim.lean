/-
  LeanVM.Guest.Emit.AtomSim

  The straight-line part of the emitter's soundness walk: an emitted instruction's meaning from
  the code's, one instruction's step, the plumbing and the atoms.
-/

module

public import LeanVM.Guest.Emit.RunSim
public import LeanVM.Guest.TrieFacts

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

theorem outEq_eq {o o' : KeccakOutputCells} (h : outEq o o' = true) : o = o' := by
  cases o <;> cases o' <;> first | rfl | exact absurd h (by decide)

/-- **An emitted instruction says its relation** where the run passed the code's instruction that
agrees with it. -/
theorem instrOk_esem {E : Env} (hp : E.X.pows.Ok) {pc : ℕ} {ins : OffsetInstruction} {e : EInstr}
    (h : instrOk E.X ins e = true) (hh : InsHolds E.L E.fp pc ins) : ESem E pc e := by
  cases ins with
  | xor a b c =>
    cases e with
    | xor x y z =>
      obtain ⟨vA, vB, hA, hB, hC⟩ := hh
      exact perm3_sound h hA hB hC
    | _ => simp [instrOk] at h
  | mul a b c =>
    cases e with
    | mul x y z =>
      simp only [instrOk, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
      · exact wd_mul (pc := pc) hh
      · exact (wd_mul (pc := pc) hh).trans (mul_comm _ _)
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
  | keccak m0 m1 m2 m3 t b8 cap out iO oO oc =>
    cases e with
    | keccak n0 n1 n2 n3 t' b8' cap' out' iO' oO' oc' =>
      simp only [instrOk, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
      subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      obtain rfl := outEq_eq h10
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
  unfold freshW; cases bit st.may c <;> rfl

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
  unfold wSet; cases bit st.may o <;> cases availSet st.sc o k <;> rfl

theorem keeps_sc_wDeref (o : ℕ) (st : Emit.St) : (wDeref o st).sc = st.sc := by
  unfold wDeref; cases bit st.must o <;> cases bit st.may o <;> rfl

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
  | slot => exact (keeps_sc_wDeref _ _).trans (keeps_sc_rdC _ _)
  | jump => exact ((keeps_sc_rdC _ _).trans (keeps_sc_rdC _ _)).trans (keeps_sc_rdC _ _)
  | keccak => exact (keeps_sc_freshL _ _).trans (keeps_sc_rdL _ _)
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
    · refine ⟨h'.fp, h'.avail, fun d l hl q hq ↦ ?_, h'.fa⟩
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
  refine ⟨h.fp, fun c' e he ↦ ?_, h.loads, h.fa⟩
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
  perm3_wd hp h

theorem holds_mul {d a b : Core.V} {x y : ℕ}
    (hp : (x = cellOf E.loc a ∧ y = cellOf E.loc b) ∨ (x = cellOf E.loc b ∧ y = cellOf E.loc a))
    (h : ESem E pc (.mul x y (cellOf E.loc d))) : (Core.Atom.mul d a b).Holds E.L.read E.σ := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.trans (mul_comm _ _)

/-- `fp[d] = fp[s] · fp[one]` with `fp[one] = 1`: one word. -/
theorem wd_copy {s one d : ℕ} (h1 : CellIs E.L E.fp one (.gp 0)) (h : ESem E pc (.mul s one d)) :
    wd E.L E.fp d = wd E.L E.fp s := by
  have e : wd E.L E.fp d = wd E.L E.fp s * wd E.L E.fp one := h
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

/-- `assert a == b` as an `XOR` into the zero cell. -/
theorem holds_assertEq_xor {a b : Core.V} {x y z : ℕ} (h0 : CellIs E.L E.fp z .zero)
    (hxy : (x = cellOf E.loc a ∧ y = cellOf E.loc b) ∨ (x = cellOf E.loc b ∧ y = cellOf E.loc a))
    (h : ESem E pc (.xor x y z)) : (Core.Atom.assertEq a b).Holds E.L.read E.σ := by
  have e : wd E.L E.fp z = wd E.L E.fp x + wd E.L E.fp y := h
  rw [wd_zero h0] at e
  show wd E.L E.fp _ + wd E.L E.fp _ = 0
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact e.symm
  · rw [add_comm]; exact e.symm

theorem holds_assertEq_same {a b : Core.V} (h : cellOf E.loc a = cellOf E.loc b) :
    (Core.Atom.assertEq a b).Holds E.L.read E.σ := by
  show wd E.L E.fp _ + wd E.L E.fp _ = 0
  rw [h, CharTwo.add_self_eq_zero]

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

theorem holds_keccak {ins outs : List Core.V} {iO oO : Bool} {m0 m1 m2 m3 t b8 cap out : ℕ} {oc : KeccakOutputCells}
    (hi : cellsOf E.loc ins = keccakIns m0 m1 m2 m3 t b8 cap) (ho : cellsOf E.loc outs = keccakOuts out oc.cellCount)
    (h : ESem E pc (.keccak m0 m1 m2 m3 t b8 cap out iO oO oc)) :
    (Core.Atom.keccak ins outs iO oO).Holds E.L.read E.σ := by
  have hk := keccak_cells (pc := pc) h
  have eI : ins.map E.σ = (keccakIns m0 m1 m2 m3 t b8 cap).map (wd E.L E.fp) := by
    rw [← hi, cellsOf, List.map_map]; rfl
  have eO : outs.map E.σ = (keccakOuts out oc.cellCount).map (wd E.L E.fp) := by
    rw [← ho, cellsOf, List.map_map]; rfl
  refine ⟨?_, oc, ?_, ?_⟩
  · have := congrArg List.length hi
    rwa [cellsOf, List.length_map, keccakIns_eq] at this
  · have := congrArg List.length ho
    rwa [cellsOf, List.length_map, keccakOuts_length] at this
  · rw [eI, eO]
    exact hk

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

end

end LeanVM.Guest.EmitFacts
