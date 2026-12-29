module

public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Down
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter

/-!
# The next entry, in the search for the first coefficient

`next_lz`: from a form's root the code goes down to its first entry; `next_ed`: from a place in a leaf it goes to the
next entry, up the tree if the leaf is done. At `c147` the entry is known and the place after it is ready (`Nx`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut sb_not c_zero c_lt8 c_and7 add_one sub_toNat and7_toNat
  slot_addr cmp_ult16 zext16 ult_len)
open ProverX64V3Clmul.Bus.LeafCoordFromIter

@[expose] public section

/-- **The entry at a cut**: it is `t`, the entry `g 53` of the node `g 52`. -/
def Ex (D : DataMem) (T : List Blk) (t : Ent) (g : Nat → BitVec 64) : Prop :=
  (g 53).toNat < 11 ∧ InT T (g 52) 544 ∧ EntAt D T (g 52) (g 53).toNat t

/-- **The entry and the place after it.** -/
def Nx (D : DataMem) (T : List Blk) (rem : List Ent) (g : Nat → BitVec 64) : Prop :=
  ∃ t rem', rem = t :: rem' ∧ Ex D T t g ∧ Cl D T (g 50) 0 (g 51).toNat rem'

/-- The ghosts that the search keeps. -/
def J1 : List Nat := [30, 31, 32, 33, 34, 35, 36, 38, 40]

/-- The address of the child after an entry. -/
abbrev slotS : Sym := .bin .add .W64 (.lit 552) (.bin .add .W64 (.var 52) (.bin .mul .W64 (.var 53) (.lit 8)))

abbrev low3 (j : Nat) : Sym := .bin .and .W64 (.var j) (.lit 7)
abbrev inc (j : Nat) : Sym := .bin .add .W64 (.var j) (.lit 1)

/-- The levels after those one by one. -/
abbrev restS (j : Nat) : Sym := .bin .sub .W64 (.var j) (inc 46)

sym_walk w229 := run code (jumpTable code) cuts c229.i c229.S
sym_walk w239 := run code (jumpTable code) cuts (pk c239 (.var 54) 0 8).i (pk c239 (.var 54) 0 8).S

theorem k2_0 : ldCk (u2 0) (u2 1) 0 = true := by decide +kernel
theorem k2 : ∀ j < 7, 1 ≤ j → ldCk (u2 j) (u2 (j + 1)) 544 = true := by decide +kernel
theorem k2_7 : endCk8 (u2 7) (u2 0) c147 [(50, ldN), (48, less8)] [(50, ldS), (51, .lit 0)] = true := by decide +kernel

theorem k239 : (pkCk 272 c239 (.var 54) 0 8 && rdOk 272 c239 c239 (.var 54) 0 8 [(54, ldN), (46, inc 46)] w239.S0 &&
    rdOk 272 c239 c147 (.var 54) 0 8 [(50, ldS), (51, .lit 0)] w239.S1 &&
    rdOk 272 c239 (u2 0) (.var 54) 0 8 [(50, ldN), (48, restS 49)] w239.S2) = true := by decide +kernel

theorem k229 : (toOk 272 4 [1] c229 c147 [(50, .var 52), (51, inc 53)] w229.S0 &&
    toOk 272 4 [1] c229 (u2 0) [(50, slotS), (48, .var 49)] w229.S1 &&
    toOk 272 4 [1] c229 c239 [(54, slotS), (46, .lit 0), (47, low3 49)] w229.S3) = true := by decide +kernel

end

public section

theorem dep_ex {D : DataMem} {T : List Blk} {t : Ent} {js : List Nat} {R : (Nat → BitVec 64) → Prop} (hR : Dep js R) :
    Dep (52 :: 53 :: js) fun g ↦ R g ∧ Ex D T t g := fun g g' h ⟨h1, h2⟩ ↦ by
  refine ⟨hR g g' (fun j hj ↦ h j (by simp [hj])) h1, ?_⟩
  unfold Ex at h2 ⊢
  rw [h 52 (by simp), h 53 (by simp)]
  exact h2

theorem inc_nat [Host] {env : Env} {j m : Nat} (h : (env.vars j).toNat = m) (hm : m < 2 ^ 63) :
    ((inc j).eval env).toNat = m + 1 := by
  subst h
  exact add_one (x := env.vars j) (by omega)

theorem rest_nat [Host] {env : Env} {j m h : Nat} (h46 : (env.vars 46).toNat = m) (hj : (env.vars j).toNat = h)
    (hm : m < 8) (hh : m + 1 ≤ h) : ((restS j).eval env).toNat = h - (m + 1) := by
  have h1 := inc_nat h46 (by omega)
  subst hj
  exact (sub_toNat (x := env.vars j) (by rw [h1]; exact hh)).trans (by rw [h1])

/-- The test of the last level that goes one by one. -/
theorem lvl_test [Host] {env : Env} {b : Bool} {m q : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.var 47) (inc 46))).eval env = b)
    (h46 : (env.vars 46).toNat = m) (h47 : (env.vars 47).toNat = q) (hm : m < 8) : (m + 1 = q) ↔ b = false := by
  rw [sb_not] at h
  have h1 := inc_nat h46 (by omega)
  have h2 : (SBool.cmp .eq .W64 (.var 47) (inc 46)).eval env = decide (q = m + 1) := by
    rw [ProverAsm.Bus.X64.LayoutOf.DropForms.c_eq, h1]
    exact congrArg (fun x ↦ decide (x = m + 1)) h47
  rw [h2] at h
  subst h
  rw [Bool.not_eq_false', decide_eq_true_iff]
  exact eq_comm

variable [Host] {z : Pm} {k : Nat} {T : List Blk} {D : DataMem} {bl : List Blk} {Q : DataMem → Prop}
  {R : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState} {h : Nat} {rem : List Ent} {t : Ent}

/-- **The descent by eight levels** from a child's word, with the entry known. -/
theorem by8 (r : Rd z k T D bl Q) (hR : Dep J1 R) {q : Nat} (hA : AtF z k (u2 0) (fun _ ↦ bl) (fun g d ↦
      (((R g ∧ Ex D T t g) ∧ (g 48).toNat = 8 * (q + 1)) ∧ Sl D T (g 50) (8 * q + 7) rem) ∧ Q d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k c147 (fun _ ↦ bl)
      (fun g d ↦ (R g ∧ Nx D T (t :: rem) g) ∧ Q d) g' st2) st := by
  refine (rounds_sl (js := 52 :: 53 :: J1) (R := fun g ↦ R g ∧ Ex D T t g) (X := fun g ↦ g 51 = 0) (E := c147)
    (σE := [(50, ldS), (51, .lit 0)]) r k2_0 (fun j h1 h2 ↦ k2 j h2 h1) k2_7
    (dep_ex hR) (by decide) (by decide) (by decide) (fun e ↦ gOf_some (j := 51) (v := .lit 0) rfl) rfl q hA).mono
    fun _ ⟨g', h⟩ ↦ ⟨g', AtO.wk h fun d ⟨⟨h1, ⟨h2, h3⟩, h4⟩, h5⟩ ↦ ⟨⟨h2, t, rem, rfl, h3, ?_⟩, h5⟩⟩
  have e0 : (g' 51).toNat = 0 := by rw [h1]; exact BitVec.toNat_ofNat 0 64
  rw [e0]
  exact h4.leaf

/-- **The descent one level at a time**, then by eight, to the next leaf. -/
theorem s239 (r : Rd z k T D bl Q) (hR : Dep J1 R) : ∀ (n m : Nat) {g : Nat → BitVec 64} {st : MachineState},
    m + n + 1 = h % 8 → m + n < h →
    AtF z k c239 (fun _ ↦ bl) (fun g d ↦ ((R g ∧ Ex D T t g) ∧ (g 49).toNat = h ∧ (g 46).toNat = m ∧
      (g 47).toNat = h % 8 ∧ Sl D T (g 54) (h - m - 1) rem) ∧ Q d) g st →
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k c147 (fun _ ↦ bl)
      (fun g d ↦ (R g ∧ Nx D T (t :: rem) g) ∧ Q d) g' st2) st := by
  have ck := k239
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := ck
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro m g st hn hh hA
    obtain ⟨⟨hRx, h49, h46, h47, hi, c, hu, hd⟩, hQ⟩ := AtO.fact hA
    have hm8 : m < 8 := by omega
    obtain ⟨g', hA', h60, hne, hU, -⟩ := r.open hA c1 (a := g 54) (BitVec.add_zero _) (by decide) hi
    have hv := BitVec.eq_of_toNat_eq (hU 0 c.toNat (by decide)
      (by rw [show off (g 54) 0 = _ from BitVec.add_zero _]; exact hu))
    have h46' := (congrArg BitVec.toNat (hne 46 (by decide))).trans h46
    have h47' := (congrArg BitVec.toNat (hne 47 (by decide))).trans h47
    have h49' := (congrArg BitVec.toNat (hne 49 (by decide))).trans h49
    refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) w239 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  -- the last level one by one
  · exact absurd ((lvl_test hcd.1 h46' h47' hm8).mp (by omega)) (by decide)
  · have hlt : h < 8 := of_decide_eq_true ((congrArg (fun x ↦ decide (x < 8)) h49').symm.trans (c_lt8.symm.trans hcd.1))
    refine .done _ ⟨_, r.leaf rfl hQ hA' h60 hm hpc c3 rfl ?_⟩
    obtain ⟨hR', hE'⟩ := (dep_ex hR).go (σ := [(50, ldS), (51, .lit 0)]) hRx hne (by decide)
      (C := pk c239 (.var 54) 0 8) (k := k) (d := st.data)
    refine ⟨hR', t, rem, rfl, hE', ?_⟩
    rw [gOf_some (v := ldS) rfl, gOf_some (j := 51) (v := .lit 0) rfl, hv]
    have hd : Dn D T c 0 rem := by
      rw [show h - m - 1 = 0 by omega] at hd
      exact hd
    exact hd.leaf
  · have hlt : ¬ h < 8 := of_decide_eq_false
      ((congrArg (fun x ↦ decide (x < 8)) h49').symm.trans (c_lt8.symm.trans hcd.1))
    obtain ⟨q, hq⟩ : ∃ q, h - m - 1 = 8 * q + 7 + 1 := ⟨h / 8 - 1, by omega⟩
    have hB := r.leaf (B := u2 0) (G' := fun g ↦ ((R g ∧ Ex D T t g) ∧ (g 48).toNat = 8 * (q + 1)) ∧
      Sl D T (g 50) (8 * q + 7) rem)
      rfl hQ hA' h60 hm hpc c4 rfl ⟨⟨(dep_ex hR).go hRx hne (by decide), ?_⟩, ?_⟩
    · exact by8 (q := q) (t := t) (rem := rem) r hR hB
    · rw [gOf_some (j := 48) (v := restS 49) rfl]
      exact (rest_nat h46' h49' hm8 (by omega)).trans (by omega)
    · rw [gOf_some (j := 50) (v := ldN) rfl]
      refine (show ldN.eval _ = off c 544 from
        (congrArg (BinOp.apply .add .W64 · (BitVec.ofNat 64 544)) hv).trans add_off) ▸ ?_
      rw [hq] at hd
      exact Sl.of_dn r.hT hd
  -- a level before it
  · have hB := r.leaf (B := c239) (G' := fun g ↦ (R g ∧ Ex D T t g) ∧ (g 49).toNat = h ∧ (g 46).toNat = m + 1 ∧
      (g 47).toNat = h % 8 ∧ Sl D T (g 54) (h - (m + 1) - 1) rem) rfl hQ hA' h60 hm hpc c2 rfl
      ⟨(dep_ex hR).go hRx hne (by decide), (congrArg BitVec.toNat (gOf_cut rfl)).trans h49', ?_,
        (congrArg BitVec.toNat (gOf_cut rfl)).trans h47', ?_⟩
    · exact ih (m + 1) (by omega) (by omega) hB
    · rw [gOf_some (j := 46) (v := inc 46) rfl]
      exact inc_nat h46' (by omega)
    · rw [gOf_some (j := 54) (v := ldN) rfl]
      refine (show ldN.eval _ = off c 544 from
        (congrArg (BinOp.apply .add .W64 · (BitVec.ofNat 64 544)) hv).trans add_off) ▸ ?_
      rw [show h - m - 1 = h - (m + 1) - 1 + 1 by omega] at hd
      exact Sl.of_dn r.hT hd
  · exact absurd ((lvl_test hcd.2.1 h46' h47' hm8).mpr rfl) (by omega)
  · exact absurd ((lvl_test hcd.2.1 h46' h47' hm8).mpr rfl) (by omega)

/-- **From the entry to the place after it.** -/
theorem s229 (r : Rd z k T D bl Q) (hR : Dep J1 R)
    (hA : AtF z k c229 (fun _ ↦ bl) (fun g d ↦ (R g ∧ (g 49).toNat = h ∧ Kv D T (g 52) h (g 53).toNat rem) ∧ Q d)
      g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k c147 (fun _ ↦ bl)
      (fun g d ↦ (R g ∧ Nx D T rem g) ∧ Q d) g' st2) st := by
  have ck := k229
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨c1, c2⟩, c3⟩ := ck
  obtain ⟨⟨hRg, h49, t, rem', rfl, hi, hin, he, hpl⟩, hQ⟩ := AtO.fact hA
  have hRx : R g ∧ Ex D T t g := ⟨hRg, hi, hin, he⟩
  have hslot : slotS.eval (c229.envAt k g st.data) = off (g 52) (8 * (g 53).toNat + 552) := by
    have := slot_addr (g 52) (g 53).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    refine Eq.trans this ?_
    rw [show 544 + 8 * ((g 53).toNat + 1) = 8 * (g 53).toNat + 552 by omega]
  have hz : ∀ {b}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 49) (.var 49)) (.lit 0)).eval
      (c229.envAt k g st.data) = b →
      decide (h = 0) = b := fun hb ↦ (congrArg (fun x ↦ decide (x = 0)) h49).symm.trans (c_zero.symm.trans hb)
  have h7 : ∀ {b}, (SBool.cmp .eq .W64 (low3 49) (.lit 0)).eval (c229.envAt k g st.data) = b →
      decide (h % 8 = 0) = b := fun hb ↦ (congrArg (fun x ↦ decide (x % 8 = 0)) h49).symm.trans (c_and7.symm.trans hb)
  have h8 : ∀ {b}, (SBool.not (.cmp .ult .W64 (.var 49) (.lit 8))).eval (c229.envAt k g st.data) = b →
      (!decide (h < 8)) = b := fun hb ↦ by
    rw [sb_not, c_lt8] at hb
    exact (congrArg (fun x ↦ !decide (x < 8)) h49).symm.trans hb
  have hdep : ∀ (σ : List (Nat × Sym)), noG σ (52 :: 53 :: J1) = true → R (gOf σ (c229.envAt k g st.data)) ∧
      Ex D T t (gOf σ (c229.envAt k g st.data)) := fun σ hσ ↦ (dep_ex hR).go hRx (fun _ _ ↦ rfl) hσ
  refine At2.walk r.hp hA (cuts := cuts) (jt := jumpTable code) w229 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- a leaf
    obtain rfl := of_decide_eq_true (hz hcd.1)
    obtain ⟨-, hc⟩ := hpl.resolve_right fun ⟨h', c, h, _⟩ ↦ nomatch h
    obtain ⟨h1, h2⟩ := hdep [(50, .var 52), (51, inc 53)] (by decide)
    refine .done _ ⟨_, r.edge rfl hA hm hpc c1 rfl ⟨h1, t, rem', rfl, h2, ?_⟩⟩
    rw [gOf_some (j := 50) (v := .var 52) rfl, gOf_some (j := 51) (v := inc 53) rfl]
    rw [show ((inc 53).eval (c229.envAt k g st.data)).toNat = (g 53).toNat + 1 from
      inc_nat (m := (g 53).toNat) rfl (Nat.lt_trans hi (by decide))]
    exact hc
  all_goals
    have h0 : h ≠ 0 := of_decide_eq_false (hz (by first | exact hcd.2.2.1 | exact hcd.2.1))
    obtain ⟨h', c, rfl, hin', hu, hd⟩ := hpl.resolve_left fun h ↦ h0 h.1
    have hsl : Sl D T (off (g 52) (8 * (g 53).toNat + 552)) h' rem' := ⟨hin', c, hu, hd⟩
  · have h1 := of_decide_eq_true (h7 hcd.2.1)
    have h2 : ¬ h' + 1 < 8 := by simpa using h8 hcd.1
    obtain ⟨q, rfl⟩ : ∃ q, h' = 8 * q + 7 := ⟨h' / 8, by omega⟩
    have hB := r.edge (B := u2 0) (G' := fun g ↦ ((R g ∧ Ex D T t g) ∧ (g 48).toNat = 8 * (q + 1)) ∧
      Sl D T (g 50) (8 * q + 7) rem')
      rfl hA hm hpc c2 rfl ⟨⟨hdep _ (by decide), ?_⟩, ?_⟩
    · exact by8 (q := q) (t := t) (rem := rem') r hR hB
    · rw [gOf_some (j := 48) (v := .var 49) rfl]
      exact h49
    · rw [gOf_some (j := 50) (v := slotS) rfl, hslot]
      exact hsl
  · have h1 := of_decide_eq_true (h7 hcd.2.1)
    have h2 : h' + 1 < 8 := by simpa using h8 hcd.1
    omega
  · have h1 := of_decide_eq_false (h7 hcd.1)
    have hB := r.edge (B := c239) (G' := fun g ↦ (R g ∧ Ex D T t g) ∧ (g 49).toNat = h' + 1 ∧ (g 46).toNat = 0 ∧
      (g 47).toNat = (h' + 1) % 8 ∧ Sl D T (g 54) (h' + 1 - 0 - 1) rem') rfl hA hm hpc c3 rfl
      ⟨hdep _ (by decide), (congrArg BitVec.toNat (gOf_cut rfl)).trans h49, ?_, ?_, ?_⟩
    · exact s239 r hR ((h' + 1) % 8 - 1) 0 (by omega) (by omega) hB
    · rw [gOf_some (j := 46) (v := .lit 0) rfl]
      exact BitVec.toNat_ofNat 0 64
    · rw [gOf_some (j := 47) (v := low3 49) rfl]
      exact (and7_toNat _).trans (congrArg (· % 8) h49)
    · rw [gOf_some (j := 54) (v := slotS) rfl, hslot]
      exact hsl

end

#guard_axioms s229

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
