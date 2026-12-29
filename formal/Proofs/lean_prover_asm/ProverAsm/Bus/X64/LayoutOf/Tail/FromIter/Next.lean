module

public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Climb
import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Words
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter

/-!
# The next entry, after the first coordinate

`s349` is the search of `s_ed` in the loop over the coefficients after the first one that is not zero. The buffer of
the sum and its length are in the ghosts that it keeps (`J2`). With no entry left the form is the sum (`c117`), or its
one coordinate (`c502`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut sb_not c_zero c_one add_one sub_toNat slot_addr ult_len
  zext16)
open ProverX64V3Clmul.Bus.LeafCoordFromIter

@[expose] public section

/-- The ghosts that the search keeps. -/
def J2 : List Nat := [30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43]

/-- The words of the sum. -/
def Smw (g : Nat → BitVec 64) : Prop := g 65 = 6 ∧ g 66 = g 43 ∧ g 67 = g 39 ∧ g 68 = g 42

def σm : List (Nat × Sym) := [(65, .lit 6), (66, .var 43), (67, .var 39), (68, .var 42)]

/-- The 32-bit counter, and the next. -/
abbrev t32 : Sym := .un .trunc .W32 (.var 69)
abbrev i32 : Sym := .un .trunc .W32 (.bin .add .W64 t32 (.lit 1))
abbrev b7 : Sym := .bin .and .W32 (.un (.zext .W8) .W32 (.var 71)) (.lit 7)
abbrev one8 : Sym := .bin .merge .W8 (.reg .r8) (.lit 1)

sym_walk w349 := run code (jumpTable code) cuts (pk c349 (.var 50) 0 544).i (pk c349 (.var 50) 0 544).S
sym_walk w359 := run code (jumpTable code) cuts (pk c359 (.var 50) 0 544).i (pk c359 (.var 50) 0 544).S
sym_walk w369 := run code (jumpTable code) cuts (pk c369 (.var 52) 0 544).i (pk c369 (.var 52) 0 544).S
sym_walk w381 := run code (jumpTable code) cuts (pk c381 (.var 54) 0 8).i (pk c381 (.var 54) 0 8).S

theorem k3_0 : ldCk (u3 0) (u3 1) 0 = true := by decide +kernel
theorem k3 : ∀ j < 7, 1 ≤ j → ldCk (u3 j) (u3 (j + 1)) 544 = true := by decide +kernel
theorem k3_7 : endCk8 (u3 7) (u3 0) c338 [(50, ldN), (48, less8)] [(50, ldS), (51, .lit 0)] = true := by decide +kernel

theorem k349 : (pkCk 272 c349 (.var 50) 0 544 && rdOk 272 c349 c117 (.var 50) 0 544 σm w349.S0 &&
    rdOk 272 c349 c502 (.var 50) 0 544 [] w349.S1 &&
    rdOk 272 c349 c338 (.var 50) 0 544 [(52, .var 50), (53, .var 51), (51, inc 51)] w349.S3 &&
    rdOk 272 c349 c359 (.var 50) 0 544 [(49, .lit 0), (69, one8)] w349.S4) = true := by decide +kernel
theorem k359 : (pkCk 272 c359 (.var 50) 0 544 && rdOk 272 c359 c369 (.var 50) 0 544
    [(52, ldS), (53, zx 536), (49, inc 49), (70, .var 49), (71, t32), (69, i32)] w359.S1) = true := by decide +kernel
theorem k369 : (pkCk 272 c369 (.var 52) 0 544 && rdOk 272 c369 c359 (.var 52) 0 544 [(50, .var 52)] w369.S0 &&
    rdOk 272 c369 (u3 0) (.var 52) 0 544 [(50, slotS), (48, .var 49)] w369.S2 &&
    rdOk 272 c369 c381 (.var 52) 0 544 [(54, slotS), (46, .lit 0), (47, b7)] w369.S4) = true := by decide +kernel
theorem k381 : (pkCk 272 c381 (.var 54) 0 8 && rdOk 272 c381 c381 (.var 54) 0 8 [(54, ldN), (46, inc 46)] w381.S0 &&
    rdOk 272 c381 c338 (.var 54) 0 8 [(50, ldS), (51, .lit 0)] w381.S1 &&
    rdOk 272 c381 (u3 0) (.var 54) 0 8 [(50, ldN), (48, restS 49)] w381.S2) = true := by decide +kernel

end

public section

variable [Host] {z : Pm} {k : Nat} {T : List Blk} {D : DataMem} {bl : List Blk} {Q : DataMem → Prop}
  {R : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState} {h : Nat} {rem : List Ent} {t : Ent}

/-- **The descent by eight levels** from a child's word, with the entry known. -/
theorem by8' (r : Rd z k T D bl Q) (hR : Dep J2 R) {q : Nat} (hA : AtF z k (u3 0) (fun _ ↦ bl) (fun g d ↦
      (((R g ∧ Ex D T t g) ∧ (g 48).toNat = 8 * (q + 1)) ∧ Sl D T (g 50) (8 * q + 7) rem) ∧ Q d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k c338 (fun _ ↦ bl)
      (fun g d ↦ (R g ∧ Nx D T (t :: rem) g) ∧ Q d) g' st2) st := by
  refine (rounds_sl (js := 52 :: 53 :: J2) (R := fun g ↦ R g ∧ Ex D T t g) (X := fun g ↦ g 51 = 0) (E := c338)
    (σE := [(50, ldS), (51, .lit 0)]) r k3_0 (fun j h1 h2 ↦ k3 j h2 h1) k3_7
    (dep_ex hR) (by decide) (by decide) (by decide) (fun e ↦ gOf_some (j := 51) (v := .lit 0) rfl) rfl q hA).mono
    fun _ ⟨g', h⟩ ↦ ⟨g', AtO.wk h fun d ⟨⟨h1, ⟨h2, h3⟩, h4⟩, h5⟩ ↦ ⟨⟨h2, t, rem, rfl, h3, ?_⟩, h5⟩⟩
  have e0 : (g' 51).toNat = 0 := by rw [h1]; exact BitVec.toNat_ofNat 0 64
  rw [e0]
  exact h4.leaf

/-- **The descent one level at a time**, then by eight, to the next leaf (`g 70` is the height less one). -/
theorem s381 (r : Rd z k T D bl Q) (hR : Dep J2 R) : ∀ (n m : Nat) {g : Nat → BitVec 64} {st : MachineState},
    m + n + 1 = h % 8 → m + n < h →
    AtF z k c381 (fun _ ↦ bl) (fun g d ↦ ((R g ∧ Ex D T t g) ∧ ((g 49).toNat = h ∧ (g 70).toNat + 1 = h) ∧
      (g 46).toNat = m ∧
      (g 47).toNat = h % 8 ∧ Sl D T (g 54) (h - m - 1) rem) ∧ Q d) g st →
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k c338 (fun _ ↦ bl)
      (fun g d ↦ (R g ∧ Nx D T (t :: rem) g) ∧ Q d) g' st2) st := by
  have ck := k381
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := ck
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro m g st hn hh hA
    obtain ⟨⟨hRx, ⟨h49, h70⟩, h46, h47, hi, c, hu, hd⟩, hQ⟩ := AtO.fact hA
    have hm8 : m < 8 := by omega
    obtain ⟨g', hA', h60, hne, hU, -⟩ := r.open hA c1 (a := g 54) (BitVec.add_zero _) (by decide) hi
    have hv := BitVec.eq_of_toNat_eq (hU 0 c.toNat (by decide)
      (by rw [show off (g 54) 0 = _ from BitVec.add_zero _]; exact hu))
    have h46' := (congrArg BitVec.toNat (hne 46 (by decide))).trans h46
    have h47' := (congrArg BitVec.toNat (hne 47 (by decide))).trans h47
    have h49' := (congrArg BitVec.toNat (hne 49 (by decide))).trans h49
    have h70' : (g' 70).toNat + 1 = h := (congrArg (·.toNat + 1) (hne 70 (by decide))).trans h70
    refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) w381 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  -- the last level one by one
  · exact absurd ((lvl_test hcd.1 h46' h47' hm8).mp (by omega)) (by decide)
  · have hlt : h < 8 := by
      have : (g' 70).toNat < 7 := of_decide_eq_true (c_lt7.symm.trans hcd.1)
      omega
    refine .done _ ⟨_, r.leaf rfl hQ hA' h60 hm hpc c3 rfl ?_⟩
    obtain ⟨hR', hE'⟩ := (dep_ex hR).go (σ := [(50, ldS), (51, .lit 0)]) hRx hne (by decide)
      (C := pk c381 (.var 54) 0 8) (k := k) (d := st.data)
    refine ⟨hR', t, rem, rfl, hE', ?_⟩
    rw [gOf_some (v := ldS) rfl, gOf_some (j := 51) (v := .lit 0) rfl, hv]
    have hd : Dn D T c 0 rem := by
      rw [show h - m - 1 = 0 by omega] at hd
      exact hd
    exact hd.leaf
  · have hlt : ¬ h < 8 := by
      have : ¬ (g' 70).toNat < 7 := of_decide_eq_false (c_lt7.symm.trans hcd.1)
      omega
    obtain ⟨q, hq⟩ : ∃ q, h - m - 1 = 8 * q + 7 + 1 := ⟨h / 8 - 1, by omega⟩
    have hB := r.leaf (B := u3 0) (G' := fun g ↦ ((R g ∧ Ex D T t g) ∧ (g 48).toNat = 8 * (q + 1)) ∧
      Sl D T (g 50) (8 * q + 7) rem)
      rfl hQ hA' h60 hm hpc c4 rfl ⟨⟨(dep_ex hR).go hRx hne (by decide), ?_⟩, ?_⟩
    · exact by8' (q := q) (t := t) (rem := rem) r hR hB
    · rw [gOf_some (j := 48) (v := restS 49) rfl]
      exact (rest_nat h46' h49' hm8 (by omega)).trans (by omega)
    · rw [gOf_some (j := 50) (v := ldN) rfl]
      refine (show ldN.eval _ = off c 544 from
        (congrArg (BinOp.apply .add .W64 · (BitVec.ofNat 64 544)) hv).trans add_off) ▸ ?_
      rw [hq] at hd
      exact Sl.of_dn r.hT hd
  -- a level before it
  · have hB := r.leaf (B := c381) (G' := fun g ↦ (R g ∧ Ex D T t g) ∧ ((g 49).toNat = h ∧ (g 70).toNat + 1 = h) ∧
      (g 46).toNat = m + 1 ∧
      (g 47).toNat = h % 8 ∧ Sl D T (g 54) (h - (m + 1) - 1) rem) rfl hQ hA' h60 hm hpc c2 rfl
      ⟨(dep_ex hR).go hRx hne (by decide), ⟨(congrArg BitVec.toNat (gOf_cut rfl)).trans h49',
        (congrArg (·.toNat + 1) (gOf_cut rfl)).trans h70'⟩, ?_,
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

/-- **At a parent**, whose child before the entry is done: the way up goes on (the left side), or the entry is there. -/
theorem s369 (r : Rd z k T D bl Q) (hR : Dep J2 R) (hr : rem ≠ []) {n j : Nat} (hj : j ≤ 11)
    (hA : AtF z k c369 (fun _ ↦ bl) (fun g d ↦ (R g ∧ ((g 49).toNat = h + 1 ∧ (g 70).toNat = h) ∧
      ((g 71).toNat % 8 = (h + 1) % 8 ∧ (g 69).toNat % 8 = (h + 2) % 8) ∧ g 53 = BitVec.ofNat 64 j ∧
      ClN D T n (g 52) (h + 1) j rem) ∧ Q d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (∃ g', AtF z k c359 (fun _ ↦ bl) (fun g d ↦ (R g ∧ (g 49).toNat = h + 1 ∧ (g 69).toNat % 8 = (h + 2) % 8 ∧
        Up D T n (g 50) (h + 1) rem) ∧ Q d) g' st2) ∨
      ∃ g', AtF z k c338 (fun _ ↦ bl) (fun g d ↦ (R g ∧ Nx D T rem g) ∧ Q d) g' st2) st := by
  have ck := k369
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := ck
  obtain ⟨⟨hRg, ⟨h49, h70⟩, ⟨h71, h69⟩, h53, hc⟩, hQ⟩ := AtO.fact hA
  obtain ⟨l, hl, hwl, hin, hcase⟩ := hc.up r.hT hr
  obtain ⟨g2, hB, h60, hne, -, hW⟩ := r.open hA c1 (a := g 52) (BitVec.add_zero _) (by decide) hin
  have hv := hW 538 l (by decide) (by omega) hwl
  have h49' := (congrArg BitVec.toNat (hne 49 (by decide))).trans h49
  have h70' := (congrArg BitVec.toNat (hne 70 (by decide))).trans h70
  have hj0 : (g 53).toNat = j := by rw [h53, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hslot : slotS.eval ((pk c369 (.var 52) 0 544).envAt k g2 st.data) = off (g 52) (8 * j + 552) := by
    have := slot_addr (g2 52) j
    rw [show 544 + 8 * (j + 1) = 8 * j + 552 by omega, ← h53, ← hne 53 (by decide)] at this
    exact this.trans (by rw [hne 52 (by decide)])
  refine At2.walk r.hp hB (cuts := cuts) (jt := jumpTable code) w369
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st2 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st2 ⟨_, hcd, _⟩ ↦ ?_, fun st2 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st2 ⟨_, hcd, _⟩ ↦ ?_,
      fun st2 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have ht := len_test16 (j := j) (l := l) hcd.1 ((hne 53 (by decide)).trans h53) hj hv hl
    have hup := (hcase.resolve_right fun h ↦ Nat.not_lt.mpr (ht.mpr rfl) h.1).2
    refine .done _ (.inl ⟨_, r.leaf (B := c359) (G' := fun g ↦ R g ∧ (g 49).toNat = h + 1 ∧
      (g 69).toNat % 8 = (h + 2) % 8 ∧ Up D T n (g 50) (h + 1) rem) rfl hQ hB h60 hm hpc c2 rfl
        ⟨hR.go hRg hne (by decide), (congrArg BitVec.toNat (gOf_cut rfl)).trans h49',
          (congrArg (·.toNat % 8) ((gOf_cut rfl).trans (hne 69 (by decide)))).trans h69, ?_⟩⟩)
    rw [gOf_some (j := 50) (v := .var 52) rfl]
    exact (show Up D T n (g2 52) (h + 1) rem from (hne 52 (by decide)).symm ▸ hup)
  · have := (null_nat (x := .var 49) hcd.1 h49').mpr rfl
    omega
  · have ht := len_test16 (j := j) (l := l) hcd.2.2.2.1 ((hne 53 (by decide)).trans h53) hj hv hl
    have hkv := (hcase.resolve_left fun h ↦ Bool.false_ne_true (ht.mp h.1)).2
    obtain ⟨t, rem', rfl, hi, -, he, hpl⟩ := hkv
    obtain ⟨h', c, e, hin', hu, hd⟩ := hpl.resolve_left fun h ↦ Nat.succ_ne_zero _ h.1
    obtain rfl : h = h' := Nat.succ.inj e
    have hRx : R g ∧ Ex D T t g := ⟨hRg, by rw [hj0]; exact hi, hin, by rw [hj0]; exact he⟩
    have h1 : (g2 49).toNat % 8 = 0 := of_decide_eq_true (c_and7b.symm.trans hcd.2.1)
    have h2 := hcd.1
    dsimp only at h2
    rw [sb_not, c_lt7] at h2
    have h2 : (!decide ((g2 70).toNat < 7)) = true := h2
    have h2 : ¬ (g2 70).toNat < 7 := by simpa using h2
    obtain ⟨q, rfl⟩ : ∃ q, h = 8 * q + 7 := ⟨h / 8, by omega⟩
    have hC := r.leaf (B := u3 0) (G' := fun g ↦ ((R g ∧ Ex D T t g) ∧ (g 48).toNat = 8 * (q + 1)) ∧
      Sl D T (g 50) (8 * q + 7) rem') rfl hQ hB h60 hm hpc c3 rfl ⟨⟨(dep_ex hR).go hRx hne (by decide), ?_⟩, ?_⟩
    · exact (by8' (q := q) (t := t) (rem := rem') r hR hC).mono fun _ h ↦ .inr h
    · rw [gOf_some (j := 48) (v := .var 49) rfl]
      exact h49'
    · rw [gOf_some (j := 50) (v := slotS) rfl, hslot]
      exact ⟨hin', c, hu, hd⟩
  · have h1 : (g2 49).toNat % 8 = 0 := of_decide_eq_true (c_and7b.symm.trans hcd.2.1)
    have h2 := hcd.1
    dsimp only at h2
    rw [sb_not, c_lt7] at h2
    have h2 : (!decide ((g2 70).toNat < 7)) = false := h2
    have h2 : (g2 70).toNat < 7 := by simpa using h2
    omega
  · have ht := len_test16 (j := j) (l := l) hcd.2.2.1 ((hne 53 (by decide)).trans h53) hj hv hl
    have hkv := (hcase.resolve_left fun h ↦ Bool.false_ne_true (ht.mp h.1)).2
    obtain ⟨t, rem', rfl, hi, -, he, hpl⟩ := hkv
    obtain ⟨h', c, e, hin', hu, hd⟩ := hpl.resolve_left fun h ↦ Nat.succ_ne_zero _ h.1
    obtain rfl : h = h' := Nat.succ.inj e
    have hRx : R g ∧ Ex D T t g := ⟨hRg, by rw [hj0]; exact hi, hin, by rw [hj0]; exact he⟩
    have h1 : ¬ (g2 49).toNat % 8 = 0 := of_decide_eq_false (c_and7b.symm.trans hcd.1)
    rw [h49'] at h1
    have hC := r.leaf (B := c381) (G' := fun g ↦ (R g ∧ Ex D T t g) ∧ ((g 49).toNat = h + 1 ∧
      (g 70).toNat + 1 = h + 1) ∧ (g 46).toNat = 0 ∧ (g 47).toNat = (h + 1) % 8 ∧ Sl D T (g 54) (h + 1 - 0 - 1) rem')
      rfl hQ hB h60 hm hpc c4 rfl
      ⟨(dep_ex hR).go hRx hne (by decide), ⟨(congrArg BitVec.toNat (gOf_cut rfl)).trans h49',
        congrArg (· + 1) ((congrArg BitVec.toNat (gOf_cut rfl)).trans h70')⟩, ?_, ?_, ?_⟩
    · exact (s381 r hR ((h + 1) % 8 - 1) 0 (by omega) (by omega) hC).mono fun _ h ↦ .inr h
    · rw [gOf_some (j := 46) (v := .lit 0) rfl]
      exact BitVec.toNat_ofNat 0 64
    · rw [gOf_some (j := 47) (v := b7) rfl]
      exact (byte7 (g2 71)).trans ((congrArg (·.toNat % 8) (hne 71 (by decide))).trans h71)
    · rw [gOf_some (j := 54) (v := slotS) rfl, hslot]
      exact ⟨hin', c, hu, hd⟩

/-- **The way up.** -/
theorem s359 (r : Rd z k T D bl Q) (hR : Dep J2 R) (hr : rem ≠ []) : ∀ (n h : Nat) {g : Nat → BitVec 64}
    {st : MachineState},
    AtF z k c359 (fun _ ↦ bl) (fun g d ↦ (R g ∧ (g 49).toNat = h ∧ (g 69).toNat % 8 = (h + 1) % 8 ∧
      Up D T n (g 50) h rem) ∧ Q d) g st →
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k c338 (fun _ ↦ bl) (fun g d ↦ (R g ∧ Nx D T rem g) ∧ Q d) g'
      st2) st := by
  have ck := k359
  simp only [Bool.and_eq_true] at ck
  obtain ⟨c1, c2⟩ := ck
  intro n
  induction n with
  | zero =>
    intro h g st hA
    obtain ⟨⟨-, -, -, hup⟩, -⟩ := AtO.fact hA
    unfold Up at hup
    obtain ⟨p, j, -, -, -, -, -, -, n', e, -⟩ := hup
    cases e
  | succ n ih =>
    intro h g st hA
    obtain ⟨⟨hRg, h49, h69, hup⟩, hQ⟩ := AtO.fact hA
    unfold Up at hup
    obtain ⟨p, j, hp0, hj, hu, hw, hin, hh, n', e, hc⟩ := hup
    obtain rfl : n = n' := Nat.succ.inj e
    obtain ⟨g', hA', h60, hne, hU, hW⟩ := r.open hA c1 (a := g 50) (BitVec.add_zero _) (by decide) hin
    have hv := BitVec.eq_of_toNat_eq (hU 0 p.toNat (by decide)
      (by rw [show off (g 50) 0 = _ from BitVec.add_zero _]; exact hu))
    have hv2 := hW 536 j (by decide) (by omega) hw
    have h49' := (congrArg BitVec.toNat (hne 49 (by decide))).trans h49
    have h69' := (congrArg (·.toNat % 8) (hne 69 (by decide))).trans h69
    refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) w359 ⟨rfl, trivial, trivial⟩
      ⟨fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    · exact absurd (hv.symm.trans ((ProverAsm.Bus.X64.LayoutOf.Body.null_test ldS hcd.1).mpr rfl)) hp0
    have hB := r.leaf (B := c369) (G' := fun g ↦ R g ∧ ((g 49).toNat = h + 1 ∧ (g 70).toNat = h) ∧
      ((g 71).toNat % 8 = (h + 1) % 8 ∧ (g 69).toNat % 8 = (h + 2) % 8) ∧ g 53 = BitVec.ofNat 64 j ∧
      ClN D T n (g 52) (h + 1) j rem) rfl hQ hA' h60 hm hpc c2 rfl
      ⟨hR.go hRg hne (by decide), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    rotate_left
    · rw [gOf_some (j := 49) (v := inc 49) rfl]
      exact inc_big h49' (by omega)
    · rw [gOf_some (j := 70) (v := .var 49) rfl]
      exact h49'
    · rw [gOf_some (j := 71) (v := t32) rfl]
      exact (trunc32 (g' 69)).trans h69'
    · rw [gOf_some (j := 69) (v := i32) rfl]
      refine (inc32 (g' 69)).trans ?_
      omega
    · rw [gOf_some (j := 53) (v := zx 536) rfl]
      show UnOp.apply (.zext .W16) .W32 (Env.load _ 4 536 2) = _
      rw [hv2]
      exact zext16 (by omega)
    · rw [gOf_some (j := 52) (v := ldS) rfl, hv]
      exact hc
    exact Eventually.bind (s369 r hR hr hj hB) fun _ h' ↦ h'.elim (fun ⟨_, h'⟩ ↦ ih (h + 1) h') fun h' ↦ .done _ h'

/-- **From a place in a leaf**, in the loop after the first coordinate. -/
theorem s349 (r : Rd z k T D bl Q) (hR : Dep J2 R) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF z k c349 (fun _ ↦ bl) (fun g d ↦ (R g ∧ (g 40).toNat = rem.length ∧ Flg g ∧
      Cl D T (g 50) 0 (g 51).toNat rem) ∧ Q d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (rem = [] ∧ (g 42).toNat ≠ 1 ∧ ∃ g', AtF z k c117 (fun _ ↦ bl) (fun g d ↦ (R g ∧ Smw g) ∧ Q d) g' st2) ∨
      (rem = [] ∧ (g 42).toNat = 1 ∧ ∃ g', AtF z k c502 (fun _ ↦ bl) (fun g d ↦ R g ∧ Q d) g' st2) ∨
      (rem ≠ [] ∧ ∃ g', AtF z k c338 (fun _ ↦ bl) (fun g d ↦ (R g ∧ Nx D T rem g) ∧ Q d) g' st2)) st := by
  have ck := k349
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨⟨⟨c1, c2⟩, c2'⟩, c3⟩, c4⟩ := ck
  obtain ⟨⟨hRg, h40, hfl, n, hc⟩, hQ⟩ := AtO.fact hA
  obtain ⟨hne0, hin, hi11⟩ := hc.base r.hT
  obtain ⟨g', hA', h60, hne, -, hW⟩ := r.open hA c1 (a := g 50) (BitVec.add_zero _) (by decide) hin
  have h40' := (congrArg BitVec.toNat (hne 40 (by decide))).trans h40
  have hfl' : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 41) (.lit 1)) (.lit 0)).eval
      ((pk c349 (.var 50) 0 544).envAt k g' st.data) = false := by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g' 41) _) _ = false
    rw [hne 41 (by decide)]
    exact hfl
  have t40 : ∀ {b}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 40) (.var 40)) (.lit 0)).eval
      ((pk c349 (.var 50) 0 544).envAt k g' st.data) = b → (rem.length = 0 ↔ b = true) := fun hb ↦ null_nat hb h40'
  have e0 : (BitVec.ofNat 64 0).toNat = 0 := BitVec.toNat_ofNat 0 64
  have h42 : (g' 42).toNat = (g 42).toNat := congrArg BitVec.toNat (hne 42 (by decide))
  refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) w349
    ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have ht := hcd.1
    dsimp only at ht
    rw [sb_not, c_one] at ht
    have ht : (!decide ((g' 42).toNat = 1)) = true := ht
    have ht : (g' 42).toNat ≠ 1 := by simpa using ht
    refine .done _ (.inl ⟨List.length_eq_zero_iff.mp ((t40 hcd.2.1).mpr rfl), h42 ▸ ht, _,
      r.leaf (B := c117) (G' := fun g ↦ R g ∧ Smw g) rfl hQ hA' h60 hm hpc c2 rfl ⟨hR.go hRg hne (by decide),
        gOf_some (v := .lit 6) rfl, ?_, ?_, ?_⟩⟩)
    · exact (gOf_some (v := .var 43) rfl).trans (gOf_cut (j := 43) rfl).symm
    · exact (gOf_some (v := .var 39) rfl).trans (gOf_cut (j := 39) rfl).symm
    · exact (gOf_some (v := .var 42) rfl).trans (gOf_cut (j := 42) rfl).symm
  · have ht := hcd.1
    dsimp only at ht
    rw [sb_not, c_one] at ht
    have ht : (!decide ((g' 42).toNat = 1)) = false := ht
    have ht : (g' 42).toNat = 1 := by simpa using ht
    exact .done _ (.inr (.inl ⟨List.length_eq_zero_iff.mp ((t40 hcd.2.1).mpr rfl), h42 ▸ ht, _,
      r.leaf (B := c502) (G' := R) rfl hQ hA' h60 hm hpc c2' rfl (hR.go hRg hne (by decide))⟩))
  · exact Bool.noConfusion (hcd.1.symm.trans hfl')
  all_goals
    have hr : rem ≠ [] := fun h ↦ Bool.false_ne_true ((t40 hcd.2.2.1).mp (by rw [h]; rfl))
    obtain ⟨l, hl, hwl, -, hcase⟩ := hc.up r.hT hr
    have hv := hW 538 l (by decide) (by omega) hwl
    have h51 : ((Sym.var 51).eval ((pk c349 (.var 50) 0 544).envAt k g' st.data)).toNat = (g 51).toNat :=
      congrArg BitVec.toNat (hne 51 (by decide))
    have ht := hcd.1
    dsimp only at ht
    rw [ult_len (x := .var 51) hl hv, h51] at ht
  · have hkv := (hcase.resolve_left fun h ↦ Nat.not_lt.mpr h.1 (of_decide_eq_true ht)).2
    obtain ⟨t, rem', rfl, hi, -, he, hpl⟩ := hkv
    obtain ⟨-, hc'⟩ := hpl.resolve_right fun ⟨h', c, h, _⟩ ↦ nomatch h
    refine .done _ (.inr (.inr ⟨hr, _, r.leaf (B := c338) (G' := fun g ↦ R g ∧ Nx D T (t :: rem') g) rfl hQ hA' h60
      hm hpc c3 rfl ⟨hR.go hRg hne (by decide), t, rem', rfl, ?_, ?_⟩⟩))
    · unfold Ex
      rw [gOf_some (j := 52) (v := .var 50) rfl, gOf_some (j := 53) (v := .var 51) rfl]
      show (g' 51).toNat < 11 ∧ InT T (g' 50) 544 ∧ EntAt D T (g' 50) (g' 51).toNat t
      rw [hne 50 (by decide), hne 51 (by decide)]
      exact ⟨hi, hin, he⟩
    · rw [gOf_cut (j := 50) rfl, hne 50 (by decide), gOf_some (j := 51) (v := inc 51) rfl,
        inc_nat (m := (g 51).toNat) h51 (Nat.lt_trans hi (by decide))]
      exact hc'
  · have hup := (hcase.resolve_right fun h ↦ (of_decide_eq_false ht) h.1).2
    refine (s359 r hR hr n 0 (r.leaf (B := c359) (G' := fun g ↦ R g ∧ (g 49).toNat = 0 ∧
      (g 69).toNat % 8 = (0 + 1) % 8 ∧ Up D T n (g 50) 0 rem) rfl hQ hA' h60 hm hpc c4 rfl
        ⟨hR.go hRg hne (by decide), ?_, ?_, ?_⟩)).mono fun _ h ↦ .inr (.inr ⟨hr, h⟩)
    · rw [gOf_some (j := 49) (v := .lit 0) rfl]
      exact e0
    · rw [gOf_some (j := 69) (v := one8) rfl]
      exact merge_mod _
    · rw [gOf_cut (j := 50) rfl, hne 50 (by decide)]
      exact hup

end

#guard_axioms s349

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
