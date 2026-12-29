module

public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Kit
public import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter

/-!
# The descent to the next leaf

After an entry above the leaves the iterator goes to the first leaf of the next child: one level at a time up to a
multiple of eight levels, then eight levels in a round. The code is there twice, in the search for the first
coefficient and in the loop after it, so each lemma has the cuts as parameters and one check.

`Sl D T p h rem`: the word at `p` is a child of height `h`, before its subtree. `R` is what the descent does not
change: a fact of the ghosts `js`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut add_neg8 sb_not c_zero c_lt8 c_and7 add_one sub_toNat)
open ProverX64V3Clmul.Bus.LeafCoordFromIter

@[expose] public section

/-- **A child's word.** -/
def Sl (D : DataMem) (T : List Blk) (p : BitVec 64) (h : Nat) (rem : List Ent) : Prop :=
  InT T p 8 ∧ ∃ c : BitVec 64, UsizeAt D p c.toNat ∧ Dn D T c h rem

/-- The word that a walk loads, and the word after it in the child. -/
abbrev ldS : Sym := .load 4 0 8
abbrev ldN : Sym := .bin .add .W64 ldS (.lit 544)

/-- The check of a step of eight: one load, one leaf. -/
def ldCk (A B : Cut2) (o : Nat) : Bool :=
  match run code (jumpTable code) cuts (pk A (.var 50) o 8).i (pk A (.var 50) o 8).S with
  | some [⟨[], S0, .at i⟩] => decide (i = B.i ∧ A.rs.length = 4 ∧ B.rs.length = 4) && pkCk 272 A (.var 50) o 8 &&
    rdOk 272 A B (.var 50) o 8 [(50, ldS)] S0
  | _ => false

/-- Eight levels less. -/
abbrev less8 : Sym := .bin .add .W64 (.lit 18446744073709551608) (.var 48)

/-- The check of the last of the eight: to the first one or to `E`. -/
def endCk8 (A B E : Cut2) (σB σE : List (Nat × Sym)) : Bool :=
  match run code (jumpTable code) cuts (pk A (.var 50) 544 8).i (pk A (.var 50) 544 8).S with
  | some [⟨[(c0, true)], S0, .at i0⟩, ⟨[(c1, false)], S1, .at i1⟩] =>
    decide (c0 = .not (.cmp .eq .W64 less8 (.lit 0)) ∧ c1 = c0 ∧ i0 = B.i ∧ i1 = E.i ∧ A.rs.length = 4 ∧
      B.rs.length = 4 ∧ E.rs.length = 4) && pkCk 272 A (.var 50) 544 8 && rdOk 272 A B (.var 50) 544 8 σB S0 &&
      rdOk 272 A E (.var 50) 544 8 σE S1
  | _ => false

end

public section

variable [Host] {z : Pm} {k : Nat} {T : List Blk} {D : DataMem} {bl : List Blk} {Q : DataMem → Prop}
  {A B E : Cut2} {R : (Nat → BitVec 64) → Prop} {js : List Nat} {g : Nat → BitVec 64} {st : MachineState} {h o : Nat}
  {rem : List Ent} {a : BitVec 64}

omit [Host] in
theorem Sl.of_dn (hT : Blks T) (hd : Dn D T a (h + 1) rem) : Sl D T (off a 544) h rem :=
  let ⟨h1, c, h2, h3⟩ := hd.down hT
  ⟨h1.part (by decide) (by decide), c, h2, h3⟩

omit [Host] in
theorem Dn.ne (hT : Blks T) (hd : Dn D T a h rem) : a ≠ 0 := by
  obtain ⟨k, n, par, r, hx, rfl, -⟩ := hd
  obtain ⟨b, keys, edges⟩ := n
  exact (hT _ (hx.at.2 _ (by rw [node_blocks]; exact List.mem_cons_self))).1

/-- **One load of a child**, on the way. -/
theorem ld_step (r : Rd z k T D bl Q) (hck : ldCk A B o = true) (hR : Dep js R) (hj : 50 ∉ js ∧ 60 ∉ js)
    (hA : AtF z k A (fun _ ↦ bl) (fun g d ↦ (R g ∧ Sl D T (off (g 50) o) h rem) ∧ Q d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k B (fun _ ↦ bl)
      (fun g d ↦ (R g ∧ Dn D T (g 50) h rem) ∧ Q d) g' st2) st := by
  unfold ldCk at hck
  split at hck
  swap
  · cases hck
  rename_i S0 i hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨rfl, hl, hlB⟩, c1⟩, c2⟩ := hck
  obtain ⟨⟨hRg, hi, c, hu, hd⟩, hQ⟩ := AtO.fact hA
  obtain ⟨g', hA', h60, hne, hU, -⟩ := r.open hA c1 (a := off (g 50) o) rfl (by decide) hi
  have hv := hU 0 c.toNat (by decide) (by rw [show off (off (g 50) o) 0 = _ from BitVec.add_zero _]; exact hu)
  refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
    .done _ ⟨_, r.leaf hl hQ hA' h60 hm hpc c2 hlB ⟨hR.go hRg hne ?_, ?_⟩⟩, trivial⟩
  · refine List.all_eq_true.mpr fun j hj' ↦ ?_
    have h1 : j ≠ 60 := fun e ↦ hj.2 (e ▸ hj')
    have h2 : j ≠ 50 := fun e ↦ hj.1 (e ▸ hj')
    simp [h1, h2]
  · rw [gOf_some (v := ldS) rfl, BitVec.eq_of_toNat_eq hv]
    exact hd

/-- **The last of eight levels.** -/
theorem end_step {σB σE : List (Nat × Sym)} {q : Nat} (r : Rd z k T D bl Q) (hck : endCk8 A B E σB σE = true)
    (hR : Dep js R) (h1 : noG σB js = true) (h2 : noG σE js = true)
    {X : (Nat → BitVec 64) → Prop} (hX : ∀ e, X (gOf σE e)) (e2 : σB.lookup 48 = some less8)
    (e3 : σE.lookup 50 = some ldS)
    (hA : AtF z k A (fun _ ↦ bl) (fun g d ↦ ((R g ∧ (g 48).toNat = 8 * (q + 1)) ∧ Dn D T (g 50) (8 * q + 1) rem) ∧ Q d)
      g st) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (0 < q ∧ ∃ g', AtF z k B (fun _ ↦ bl) (fun g d ↦ ((R g ∧ (g 48).toNat = 8 * q) ∧
        ((σB.lookup 50 = some ldS → Dn D T (g 50) (8 * q) rem) ∧
          (σB.lookup 50 = some ldN → Sl D T (g 50) (8 * q - 1) rem))) ∧ Q d) g' st2) ∨
      (q = 0 ∧ ∃ g', AtF z k E (fun _ ↦ bl) (fun g d ↦ (X g ∧
        R g ∧ Dn D T (g 50) 0 rem) ∧ Q d) g' st2)) st := by
  unfold endCk8 at hck
  split at hck
  swap
  · cases hck
  rename_i c0 S0 i0 c1 S1 i1 hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨rfl, rfl, rfl, rfl, hl, hlB, hlE⟩, k1⟩, k2⟩, k3⟩ := hck
  obtain ⟨⟨⟨hRg, h48⟩, hdn⟩, hQ⟩ := AtO.fact hA
  obtain ⟨hi, c, hu, hd⟩ := Sl.of_dn r.hT hdn
  obtain ⟨g', hA', h60, hne, hU, -⟩ := r.open hA k1 (a := off (g 50) 544) rfl (by decide) hi
  have hv := BitVec.eq_of_toNat_eq
    (hU 0 c.toNat (by decide) (by rw [show off (off (g 50) 544) 0 = _ from BitVec.add_zero _]; exact hu))
  have hv48 : (less8.eval ((pk A (.var 50) 544 8).envAt k g' st.data)).toNat = 8 * q := by
    refine (add_neg8 (x := g' 48) ?_).trans ?_ <;> rw [hne 48 (by decide), h48] <;> omega
  have hc : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 less8 (.lit 0))).eval
      ((pk A (.var 50) 544 8).envAt k g' st.data) = b → (q = 0 ↔ b = false) := fun {b} hb ↦ by
    rw [sb_not] at hb
    have := tz_eval (v := less8) (b := !b) (by rw [← hb, Bool.not_not])
    rw [hv48] at this
    rw [show q = 0 ↔ 8 * q = 0 by omega, this]
    cases b <;> simp
  refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ .done _ (.inl ⟨?_, _, r.leaf hl hQ hA' h60 hm hpc k2 hlB
      ⟨⟨hR.go hRg hne h1, ?_⟩, ?_, ?_⟩⟩), fun st1 ⟨hm, hcd, hpc⟩ ↦ .done _ (.inr ⟨(hc hcd.1).mpr rfl, _,
        r.leaf hl hQ hA' h60 hm hpc k3 hlE ⟨hX _, hR.go hRg hne h2, ?_⟩⟩), trivial⟩
  · exact Nat.pos_of_ne_zero fun h ↦ Bool.noConfusion ((hc hcd.1).mp h)
  · rw [gOf_some e2]
    exact hv48
  · intro e
    rw [gOf_some e, hv]
    exact hd
  · intro e
    have hq : 0 < q := Nat.pos_of_ne_zero fun h ↦ Bool.noConfusion ((hc hcd.1).mp h)
    rw [gOf_some e]
    refine (show ldN.eval _ = off c 544 from
      (congrArg (BinOp.apply .add .W64 · (BitVec.ofNat 64 544)) hv).trans add_off) ▸ ?_
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
    exact Sl.of_dn r.hT hd
  · obtain rfl := (hc hcd.1).mpr rfl
    rw [gOf_some e3, hv]
    exact hd

omit [Host] in
theorem Dep.and {n : Nat} {v : Nat} (hR : Dep js R) : Dep (n :: js) fun g ↦ R g ∧ (g n).toNat = v :=
  fun g g' h ⟨h1, h2⟩ ↦
    ⟨hR g g' (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)) h1, by rw [h n List.mem_cons_self]; exact h2⟩

/-- **Six of the eight levels**, from the second to the eighth. -/
theorem six (r : Rd z k T D bl Q) {U : Nat → Cut2} (hck : ∀ j, 1 ≤ j → j < 7 → ldCk (U j) (U (j + 1)) 544 = true)
    (hR : Dep js R) (hj : 50 ∉ js ∧ 60 ∉ js) {q : Nat} : ∀ n j : Nat, 1 ≤ j → j + n = 7 →
      ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtF z k (U j) (fun _ ↦ bl) (fun g d ↦ (R g ∧ Dn D T (g 50) (q + n) rem) ∧ Q d) g st →
      Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k (U 7) (fun _ ↦ bl)
        (fun g d ↦ (R g ∧ Dn D T (g 50) q rem) ∧ Q d) g' st2) st
  | 0, j, _, h, _, _, hA => by
    obtain rfl : j = 7 := h
    exact .done _ ⟨_, hA⟩
  | n + 1, j, h1, h, _, _, hA => by
    refine Eventually.bind (ld_step (h := q + n) r (hck j h1 (by omega)) hR hj (AtO.wk hA fun _ h ↦
      ⟨⟨h.1.1, Sl.of_dn r.hT h.1.2⟩, h.2⟩)) fun _ ⟨g', h'⟩ ↦ ?_
    exact six r hck hR hj n (j + 1) (by omega) (by omega) h'

/-- **The rounds of eight levels** from a child's word, to its first leaf. -/
theorem rounds_sl (r : Rd z k T D bl Q) {U : Nat → Cut2} {σE : List (Nat × Sym)}
    (hck0 : ldCk (U 0) (U 1) 0 = true) (hck : ∀ j, 1 ≤ j → j < 7 → ldCk (U j) (U (j + 1)) 544 = true)
    (hckE : endCk8 (U 7) (U 0) E [(50, ldN), (48, less8)] σE = true) (hR : Dep js R)
    (hj : 50 ∉ js ∧ 60 ∉ js) (hj' : 48 ∉ js ∧ 60 ∉ js) (h2 : noG σE js = true)
    {X : (Nat → BitVec 64) → Prop} (hX : ∀ e, X (gOf σE e)) (e3 : σE.lookup 50 = some ldS) :
    ∀ (q : Nat) {g : Nat → BitVec 64} {st : MachineState},
      AtF z k (U 0) (fun _ ↦ bl) (fun g d ↦ ((R g ∧ (g 48).toNat = 8 * (q + 1)) ∧ Sl D T (g 50) (8 * q + 7) rem) ∧ Q d)
        g st →
      Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k E (fun _ ↦ bl)
        (fun g d ↦ (X g ∧ R g ∧ Dn D T (g 50) 0 rem) ∧ Q d) g' st2) st := by
  have hj8 : 50 ∉ 48 :: js ∧ 60 ∉ 48 :: js := by simp [hj.1, hj.2]
  have hn : noG [(50, ldN), (48, less8)] js = true := List.all_eq_true.mpr fun i hi ↦ by
    have h1 : i ≠ 60 := fun e ↦ hj.2 (e ▸ hi)
    have h2 : i ≠ 50 := fun e ↦ hj.1 (e ▸ hi)
    have h3 : i ≠ 48 := fun e ↦ hj'.1 (e ▸ hi)
    simp [h1, List.lookup_cons, beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3]
  have key : ∀ (q : Nat) {g : Nat → BitVec 64} {st : MachineState},
      AtF z k (U 0) (fun _ ↦ bl) (fun g d ↦ ((R g ∧ (g 48).toNat = 8 * (q + 1)) ∧ Sl D T (g 50) (8 * q + 7) rem) ∧ Q d)
        g st →
      Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k (U 7) (fun _ ↦ bl)
        (fun g d ↦ ((R g ∧ (g 48).toNat = 8 * (q + 1)) ∧ Dn D T (g 50) (8 * q + 1) rem) ∧ Q d) g' st2) st :=
    fun q {g st} hA ↦ by
      have hA := AtO.wk (P' := fun g d ↦ ((R g ∧ (g 48).toNat = 8 * (q + 1)) ∧ Sl D T (off (g 50) 0)
        (8 * q + 7) rem) ∧ Q d) hA fun _ h ↦ ⟨⟨h.1.1, by
          rw [show off (g 50) 0 = g 50 from BitVec.add_zero _]; exact h.1.2⟩, h.2⟩
      refine Eventually.bind (ld_step r hck0 hR.and hj8 hA) fun _ ⟨g1, h1⟩ ↦ ?_
      exact six (q := 8 * q + 1) r hck hR.and hj8 6 1 (Nat.le_refl _) rfl h1
  intro q
  induction q with
  | zero =>
    intro g st hA
    refine Eventually.bind (key 0 hA) fun _ ⟨g2, h2'⟩ ↦ ?_
    refine Eventually.bind (end_step r hckE hR hn h2 hX rfl e3 h2') fun _ h ↦ ?_
    obtain ⟨-, h⟩ := h.resolve_left fun h ↦ Nat.lt_irrefl _ h.1
    exact .done _ h
  | succ q ih =>
    intro g st hA
    refine Eventually.bind (key (q + 1) hA) fun _ ⟨g2, h2'⟩ ↦ ?_
    refine Eventually.bind (end_step r hckE hR hn h2 hX rfl e3 h2') fun _ h ↦ ?_
    obtain ⟨-, g', h⟩ := h.resolve_right fun h ↦ Nat.succ_ne_zero _ h.1
    exact ih (AtO.wk h fun _ h ↦ ⟨⟨h.1.1, h.1.2.2 rfl⟩, h.2⟩)

/-- **The rounds of eight levels** from a node, to its first leaf. -/
theorem rounds_dn (r : Rd z k T D bl Q) {U : Nat → Cut2} {σE : List (Nat × Sym)}
    (hck0 : ldCk (U 0) (U 1) 544 = true) (hck : ∀ j, 1 ≤ j → j < 7 → ldCk (U j) (U (j + 1)) 544 = true)
    (hckE : endCk8 (U 7) (U 0) E [(50, ldS), (48, less8)] σE = true) (hR : Dep js R)
    (hj : 50 ∉ js ∧ 60 ∉ js) (hj' : 48 ∉ js ∧ 60 ∉ js) (h2 : noG σE js = true)
    {X : (Nat → BitVec 64) → Prop} (hX : ∀ e, X (gOf σE e)) (e3 : σE.lookup 50 = some ldS) :
    ∀ (q : Nat) {g : Nat → BitVec 64} {st : MachineState},
      AtF z k (U 0) (fun _ ↦ bl) (fun g d ↦ ((R g ∧ (g 48).toNat = 8 * (q + 1)) ∧ Dn D T (g 50) (8 * q + 8) rem) ∧ Q d)
        g st →
      Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k E (fun _ ↦ bl)
        (fun g d ↦ (X g ∧ R g ∧ Dn D T (g 50) 0 rem) ∧ Q d) g' st2) st := by
  have hj8 : 50 ∉ 48 :: js ∧ 60 ∉ 48 :: js := by simp [hj.1, hj.2]
  have hn : noG [(50, ldS), (48, less8)] js = true := List.all_eq_true.mpr fun i hi ↦ by
    have h1 : i ≠ 60 := fun e ↦ hj.2 (e ▸ hi)
    have h2 : i ≠ 50 := fun e ↦ hj.1 (e ▸ hi)
    have h3 : i ≠ 48 := fun e ↦ hj'.1 (e ▸ hi)
    simp [h1, List.lookup_cons, beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3]
  have key : ∀ (q : Nat) {g : Nat → BitVec 64} {st : MachineState},
      AtF z k (U 0) (fun _ ↦ bl) (fun g d ↦ ((R g ∧ (g 48).toNat = 8 * (q + 1)) ∧ Dn D T (g 50) (8 * q + 8) rem) ∧ Q d)
        g st →
      Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k (U 7) (fun _ ↦ bl)
        (fun g d ↦ ((R g ∧ (g 48).toNat = 8 * (q + 1)) ∧ Dn D T (g 50) (8 * q + 1) rem) ∧ Q d) g' st2) st :=
    fun q {g st} hA ↦ by
      have hA := AtO.wk (P' := fun g d ↦ ((R g ∧ (g 48).toNat = 8 * (q + 1)) ∧ Sl D T (off (g 50) 544)
        (8 * q + 7) rem) ∧ Q d) hA fun _ h ↦ ⟨⟨h.1.1, Sl.of_dn r.hT h.1.2⟩, h.2⟩
      refine Eventually.bind (ld_step r hck0 hR.and hj8 hA) fun _ ⟨g1, h1⟩ ↦ ?_
      exact six (q := 8 * q + 1) r hck hR.and hj8 6 1 (Nat.le_refl _) rfl h1
  intro q
  induction q with
  | zero =>
    intro g st hA
    refine Eventually.bind (key 0 hA) fun _ ⟨g2, h2'⟩ ↦ ?_
    refine Eventually.bind (end_step r hckE hR hn h2 hX rfl e3 h2') fun _ h ↦ ?_
    obtain ⟨-, h⟩ := h.resolve_left fun h ↦ Nat.lt_irrefl _ h.1
    exact .done _ h
  | succ q ih =>
    intro g st hA
    refine Eventually.bind (key (q + 1) hA) fun _ ⟨g2, h2'⟩ ↦ ?_
    refine Eventually.bind (end_step r hckE hR hn h2 hX rfl e3 h2') fun _ h ↦ ?_
    obtain ⟨-, g', h⟩ := h.resolve_right fun h ↦ Nat.succ_ne_zero _ h.1
    exact ih (AtO.wk h fun _ h ↦ ⟨⟨h.1.1, h.1.2.1 rfl⟩, h.2⟩)

end

#guard_axioms rounds_sl
#guard_axioms rounds_dn
#guard_axioms ld_step
#guard_axioms end_step

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
