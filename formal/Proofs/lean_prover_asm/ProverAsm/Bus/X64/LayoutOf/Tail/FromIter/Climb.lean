module

public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Search
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter

/-!
# The search for the first coefficient, from its two starts

`s_ed`: from a place in a leaf, and `s_lz`: from a form's root. With no entry left the form is the empty sum (`c117`,
`Zro`). Else the code goes up while the node is done (`s220`), then on by `s229`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut sb_not c_zero c_lt8 c_and7 add_one sub_toNat and7_toNat
  cmp_ult16 zext16 ult_len)
open ProverX64V3Clmul.Bus.LeafCoordFromIter

@[expose] public section

/-- The words of the empty sum. -/
def Zro (g : Nat → BitVec 64) : Prop := g 65 = 6 ∧ g 66 = 0 ∧ g 67 = 8 ∧ g 68 = 0

/-- The flag is on. -/
def Flg (g : Nat → BitVec 64) : Prop :=
  CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 41) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false

def σz : List (Nat × Sym) := [(65, .lit 6), (66, .lit 0), (67, .lit 8), (68, .lit 0)]

/-- A two-byte word, extended. -/
abbrev zx (o : Nat) : Sym := .un (.zext .W16) .W32 (.load 4 o 2)

sym_walk w213 := run code (jumpTable code) cuts (pk c213 (.var 50) 0 544).i (pk c213 (.var 50) 0 544).S
sym_walk w220 := run code (jumpTable code) cuts (pk c220 (.var 50) 0 544).i (pk c220 (.var 50) 0 544).S
sym_walk w227 := run code (jumpTable code) cuts (pk c227 (.var 52) 0 544).i (pk c227 (.var 52) 0 544).S
sym_walk wEd := run code (jumpTable code) cuts (pk ed (.var 50) 0 544).i (pk ed (.var 50) 0 544).S
sym_walk wLz := run code (jumpTable code) cuts lz.i lz.S
sym_walk w184 := run code (jumpTable code) cuts (pk c184 (.var 50) 544 8).i (pk c184 (.var 50) 544 8).S

theorem k213 : (pkCk 272 c213 (.var 50) 0 544 &&
    rdOk 272 c213 c229 (.var 50) 0 544 [(52, .var 50), (53, .lit 0), (49, .lit 0)] w213.S0 &&
    rdOk 272 c213 c220 (.var 50) 0 544 [(49, .lit 0)] w213.S1) = true := by decide +kernel
theorem k220 : (pkCk 272 c220 (.var 50) 0 544 &&
    rdOk 272 c220 c227 (.var 50) 0 544 [(52, ldS), (53, zx 536), (49, inc 49)] w220.S1) = true := by decide +kernel
theorem k227 : (pkCk 272 c227 (.var 52) 0 544 && rdOk 272 c227 c220 (.var 52) 0 544 [(50, .var 52)] w227.S0 &&
    rdOk 272 c227 c229 (.var 52) 0 544 [] w227.S0) = true := by decide +kernel
theorem kEd : (pkCk 272 ed (.var 50) 0 544 && rdOk 272 ed c117 (.var 50) 0 544 σz wEd.S0 &&
    rdOk 272 ed c220 (.var 50) 0 544 [(49, .lit 0)] wEd.S5 &&
    rdOk 272 ed c229 (.var 50) 0 544 [(52, .var 50), (53, .var 51), (49, .lit 0)] wEd.S6) = true := by decide +kernel
theorem kLz : (toOk 272 4 [1] lz c117 σz wLz.S0 && toOk 272 4 [1] lz c213 [(50, .var 44)] wLz.S2 &&
    toOk 272 4 [1] lz (u1 0) [(50, .var 44), (48, .var 45)] wLz.S3 &&
    toOk 272 4 [1] lz c184 [(50, .var 44), (46, .lit 0), (47, low3 45)] wLz.S4) = true := by decide +kernel
theorem k184 : (pkCk 272 c184 (.var 50) 544 8 && rdOk 272 c184 c184 (.var 50) 544 8 [(50, ldS), (46, inc 46)] w184.S0 &&
    rdOk 272 c184 (u1 0) (.var 50) 544 8 [(50, ldS), (48, restS 45)] w184.S1 &&
    rdOk 272 c184 c213 (.var 50) 544 8 [(50, ldS)] w184.S1) = true := by decide +kernel
theorem k1 : ∀ j < 7, ldCk (u1 j) (u1 (j + 1)) 544 = true := by decide +kernel
theorem k1_7 : endCk8 (u1 7) (u1 0) c213 [(50, ldS), (48, less8)] [(50, ldS)] = true := by decide +kernel

end

public section

theorem inc_big [Host] {env : Env} {j m : Nat} (h : (env.vars j).toNat = m) (hm : m + 1 < 2 ^ 64) :
    ((inc j).eval env).toNat = m + 1 := by
  subst h
  exact add_one (x := env.vars j) hm

/-- The test of an index against a node's length, with 16 bits. -/
theorem len_test16 [Host] {env : Env} {b : Bool} {j l : Nat} {x : Sym}
    (h : (SBool.not (.cmp .ult .W16 x (.load 4 538 2))).eval env = b) (hj : x.eval env = BitVec.ofNat 64 j)
    (hj' : j ≤ 11) (hl : env.load 4 538 2 = BitVec.ofNat 64 l) (hl' : l ≤ 11) : l ≤ j ↔ b = true := by
  rw [sb_not] at h
  have : (SBool.cmp .ult .W16 x (.load 4 538 2)).eval env = decide (j < l) := by
    simp only [SBool.eval, Sym.eval, hj, hl]
    exact cmp_ult16 (by omega) (by omega)
  rw [this] at h
  subst h
  simp

variable [Host] {z : Pm} {k : Nat} {T : List Blk} {D : DataMem} {bl : List Blk} {Q : DataMem → Prop}
  {R : (Nat → BitVec 64) → Prop} {h : Nat} {rem : List Ent}

/-- **The way up.** -/
theorem s220 (r : Rd z k T D bl Q) (hR : Dep J1 R) (hr : rem ≠ []) : ∀ (n h : Nat) {g : Nat → BitVec 64}
    {st : MachineState},
    AtF z k c220 (fun _ ↦ bl) (fun g d ↦ (R g ∧ (g 49).toNat = h ∧ Up D T n (g 50) h rem) ∧ Q d) g st →
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k c147 (fun _ ↦ bl) (fun g d ↦ (R g ∧ Nx D T rem g) ∧ Q d) g'
      st2) st := by
  have ck := k220
  have ck' := k227
  simp only [Bool.and_eq_true] at ck ck'
  obtain ⟨c1, c2⟩ := ck
  obtain ⟨⟨c3, c4⟩, c5⟩ := ck'
  intro n
  induction n with
  | zero =>
    intro h g st hA
    obtain ⟨⟨-, -, hup⟩, -⟩ := AtO.fact hA
    unfold Up at hup
    obtain ⟨p, j, -, -, -, -, -, -, n', e, -⟩ := hup
    cases e
  | succ n ih =>
    intro h g st hA
    obtain ⟨⟨hRg, h49, hup⟩, hQ⟩ := AtO.fact hA
    unfold Up at hup
    obtain ⟨p, j, hp0, hj, hu, hw, hin, hh, n', e, hc⟩ := hup
    obtain rfl : n = n' := Nat.succ.inj e
    obtain ⟨g', hA', h60, hne, hU, hW⟩ := r.open hA c1 (a := g 50) (BitVec.add_zero _) (by decide) hin
    have hv := BitVec.eq_of_toNat_eq (hU 0 p.toNat (by decide)
      (by rw [show off (g 50) 0 = _ from BitVec.add_zero _]; exact hu))
    have hv2 := hW 536 j (by decide) (by omega) hw
    refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) w220 ⟨rfl, trivial, trivial⟩
      ⟨fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    · exact absurd (hv.symm.trans ((ProverAsm.Bus.X64.LayoutOf.Body.null_test ldS hcd.1).mpr rfl)) hp0
    have hB := r.leaf (B := c227) (G' := fun g ↦ R g ∧ (g 49).toNat = h + 1 ∧ g 53 = BitVec.ofNat 64 j ∧
      ClN D T n (g 52) (h + 1) j rem) rfl hQ hA' h60 hm hpc c2 rfl ⟨hR.go hRg hne (by decide), ?_, ?_, ?_⟩
    rotate_left
    · rw [gOf_some (j := 49) (v := inc 49) rfl]
      have h1 : (g' 49).toNat = h := by rw [hne 49 (by decide), h49]
      exact inc_big h1 (by omega)
    · rw [gOf_some (j := 53) (v := zx 536) rfl]
      show UnOp.apply (.zext .W16) .W32 (Env.load _ 4 536 2) = _
      rw [hv2]
      exact zext16 (by omega)
    · rw [gOf_some (j := 52) (v := ldS) rfl, hv]
      exact hc
    -- the parent
    clear hA' hU hW hv hv2 h60 hne
    obtain ⟨⟨hRg, h49, h53, hc⟩, hQ⟩ := AtO.fact hB
    obtain ⟨l, hl, hwl, hin, hcase⟩ := hc.up r.hT hr
    obtain ⟨g2, hB', h60, hne, -, hW⟩ := r.open hB c3 (a := _) (BitVec.add_zero _) (by decide) hin
    have hv := hW 538 l (by decide) (by omega) hwl
    refine At2.walk r.hp hB' (cuts := cuts) (jt := jumpTable code) w227 ⟨trivial, trivial, trivial⟩
      ⟨fun st2 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st2 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
    all_goals have ht := len_test16 (j := j) (l := l) hcd.1 ((hne 53 (by decide)).trans h53) hj hv hl
    · have hup := (hcase.resolve_right fun h ↦ Nat.not_lt.mpr (ht.mpr rfl) h.1).2
      exact ih (h + 1) (r.leaf (G' := fun g ↦ R g ∧ (g 49).toNat = h + 1 ∧ Up D T n (g 50) (h + 1) rem) rfl hQ hB' h60
        hm hpc c4 rfl ⟨hR.go hRg hne (by decide),
          (congrArg BitVec.toNat ((gOf_cut rfl).trans (hne 49 (by decide)))).trans h49, by
            rw [gOf_some (j := 50) (v := .var 52) rfl]
            exact (show Up D T n (g2 52) (h + 1) rem from (hne 52 (by decide)).symm ▸ hup)⟩)
    · have hkv := (hcase.resolve_left fun h ↦ Bool.false_ne_true (ht.mp h.1)).2
      refine s229 (h := h + 1) r hR (r.leaf (G' := fun g ↦ R g ∧ (g 49).toNat = h + 1 ∧
        Kv D T (g 52) (h + 1) (g 53).toNat rem) rfl hQ hB' h60 hm hpc c5 rfl ⟨hR.go hRg hne (by decide),
          (congrArg BitVec.toNat ((gOf_cut rfl).trans (hne 49 (by decide)))).trans h49, ?_⟩)
      rw [gOf_nil]
      show Kv D T (g2 52) (h + 1) (g2 53).toNat rem
      rw [hne 52 (by decide), hne 53 (by decide), h53, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hkv

/-- **At a node of a leaf**, before its first entry. -/
theorem s213 (r : Rd z k T D bl Q) (hR : Dep J1 R) (hr : rem ≠ []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF z k c213 (fun _ ↦ bl) (fun g d ↦ (R g ∧ Dn D T (g 50) 0 rem) ∧ Q d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k c147 (fun _ ↦ bl) (fun g d ↦ (R g ∧ Nx D T rem g) ∧ Q d) g'
      st2) st := by
  have ck := k213
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨c1, c2⟩, c3⟩ := ck
  obtain ⟨⟨hRg, hd⟩, hQ⟩ := AtO.fact hA
  obtain ⟨n, hc⟩ := hd.leaf
  obtain ⟨l, hl, hwl, hin, hcase⟩ := hc.up r.hT hr
  obtain ⟨g', hA', h60, hne, -, hW⟩ := r.open hA c1 (a := g 50) (BitVec.add_zero _) (by decide) hin
  have hv := hW 538 l (by decide) (by omega) hwl
  have e0 : (BitVec.ofNat 64 0).toNat = 0 := BitVec.toNat_ofNat 0 64
  refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) w213 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  all_goals have ht := (ult_len (x := .lit 0) hl hv).symm.trans hcd.1
  · have hlt : 0 < l := e0 ▸ of_decide_eq_true ht
    have hkv := (hcase.resolve_left fun h ↦ Nat.not_lt.mpr h.1 hlt).2
    refine s229 (h := 0) r hR (r.leaf (G' := fun g ↦ R g ∧ (g 49).toNat = 0 ∧ Kv D T (g 52) 0 (g 53).toNat rem) rfl hQ
      hA' h60 hm hpc c2 rfl ⟨hR.go hRg hne (by decide), ?_, ?_⟩)
    · rw [gOf_some (j := 49) (v := .lit 0) rfl]
      exact e0
    · rw [gOf_some (j := 52) (v := .var 50) rfl, gOf_some (j := 53) (v := .lit 0) rfl]
      show Kv D T (g' 50) 0 (BitVec.ofNat 64 0).toNat rem
      rw [hne 50 (by decide), e0]
      exact hkv
  · have hlt : ¬ 0 < l := e0 ▸ of_decide_eq_false ht
    have hup := (hcase.resolve_right fun h ↦ hlt h.1).2
    refine s220 r hR hr n 0 (r.leaf (G' := fun g ↦ R g ∧ (g 49).toNat = 0 ∧ Up D T n (g 50) 0 rem) rfl hQ hA' h60 hm
      hpc c3 rfl ⟨hR.go hRg hne (by decide), ?_, ?_⟩)
    · rw [gOf_some (j := 49) (v := .lit 0) rfl]
      exact e0
    · rw [gOf_cut (j := 50) rfl, hne 50 (by decide)]
      exact hup

/-- **From a place in a leaf.** -/
theorem s_ed (r : Rd z k T D bl Q) (hR : Dep J1 R) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF z k ed (fun _ ↦ bl) (fun g d ↦ (R g ∧ (g 40).toNat = rem.length ∧ Flg g ∧
      Cl D T (g 50) 0 (g 51).toNat rem) ∧ Q d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (rem = [] ∧ ∃ g', AtF z k c117 (fun _ ↦ bl) (fun g d ↦ (R g ∧ Zro g) ∧ Q d) g' st2) ∨
      (rem ≠ [] ∧ ∃ g', AtF z k c147 (fun _ ↦ bl) (fun g d ↦ (R g ∧ Nx D T rem g) ∧ Q d) g' st2)) st := by
  have ck := kEd
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := ck
  obtain ⟨⟨hRg, h40, hfl, n, hc⟩, hQ⟩ := AtO.fact hA
  obtain ⟨hne0, hin, hi11⟩ := hc.base r.hT
  obtain ⟨g', hA', h60, hne, -, hW⟩ := r.open hA c1 (a := g 50) (BitVec.add_zero _) (by decide) hin
  have h40' := (congrArg BitVec.toNat (hne 40 (by decide))).trans h40
  have hfl' : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 41) (.lit 1)) (.lit 0)).eval
      ((pk ed (.var 50) 0 544).envAt k g' st.data) = false := by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g' 41) _) _ = false
    rw [hne 41 (by decide)]
    exact hfl
  have t40 : ∀ {b}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 40) (.var 40)) (.lit 0)).eval
      ((pk ed (.var 50) 0 544).envAt k g' st.data) = b → (rem.length = 0 ↔ b = true) := fun hb ↦ null_nat hb h40'
  have t50 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 50) (.var 50)) (.lit 0)).eval
      ((pk ed (.var 50) 0 544).envAt k g' st.data) = true → False := fun hb ↦
    hne0 ((hne 50 (by decide)).symm.trans ((ProverAsm.Bus.X64.LayoutOf.Body.null_test (.var 50) hb).mpr rfl))
  have e0 : (BitVec.ofNat 64 0).toNat = 0 := BitVec.toNat_ofNat 0 64
  refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) wEd
    ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨_, hcd, _⟩ ↦ ?_,
      fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨List.length_eq_zero_iff.mp ((t40 hcd.1).mpr rfl), _, r.leaf rfl hQ hA' h60 hm hpc c2 rfl
      ⟨hR.go hRg hne (by decide), gOf_some (v := .lit 6) rfl, gOf_some (v := .lit 0) rfl, gOf_some (v := .lit 8) rfl,
        gOf_some (v := .lit 0) rfl⟩⟩)
  · exact Bool.noConfusion (hcd.1.symm.trans hfl')
  · exact (t50 hcd.2.1).elim
  · exact (t50 hcd.2.2.2.1).elim
  · exact (t50 hcd.2.2.2.1).elim
  · exact (t50 hcd.2.2.1).elim
  all_goals
    have hr : rem ≠ [] := fun h ↦ Bool.false_ne_true ((t40 hcd.2.2.2.1).mp (by rw [h]; rfl))
    obtain ⟨l, hl, hwl, -, hcase⟩ := hc.up r.hT hr
    have hv := hW 538 l (by decide) (by omega) hwl
    have h51 : ((Sym.var 51).eval ((pk ed (.var 50) 0 544).envAt k g' st.data)).toNat = (g 51).toNat :=
      congrArg BitVec.toNat (hne 51 (by decide))
    have ht := hcd.1
    dsimp only at ht
    rw [sb_not, ult_len (x := .var 51) hl hv, h51] at ht
  · have hlt : l ≤ (g 51).toNat := by simpa using ht
    have hup := (hcase.resolve_right fun h ↦ Nat.not_lt.mpr hlt h.1).2
    refine (s220 r hR hr n 0 (r.leaf (G' := fun g ↦ R g ∧ (g 49).toNat = 0 ∧ Up D T n (g 50) 0 rem) rfl hQ hA' h60 hm
      hpc c3 rfl ⟨hR.go hRg hne (by decide), ?_, ?_⟩)).mono fun _ h ↦ .inr ⟨hr, h⟩
    · rw [gOf_some (j := 49) (v := .lit 0) rfl]
      exact e0
    · rw [gOf_cut (j := 50) rfl, hne 50 (by decide)]
      exact hup
  · have hlt : (g 51).toNat < l := by simpa using ht
    have hkv := (hcase.resolve_left fun h ↦ Nat.not_lt.mpr h.1 hlt).2
    refine (s229 (h := 0) r hR (r.leaf (G' := fun g ↦ R g ∧ (g 49).toNat = 0 ∧ Kv D T (g 52) 0 (g 53).toNat rem) rfl hQ
      hA' h60 hm hpc c4 rfl ⟨hR.go hRg hne (by decide), ?_, ?_⟩)).mono fun _ h ↦ .inr ⟨hr, h⟩
    · rw [gOf_some (j := 49) (v := .lit 0) rfl]
      exact e0
    · rw [gOf_some (j := 52) (v := .var 50) rfl, gOf_some (j := 53) (v := .var 51) rfl]
      show Kv D T (g' 50) 0 (g' 51).toNat rem
      rw [hne 50 (by decide), hne 51 (by decide)]
      exact hkv

/-- **The descent from the root**, one level at a time and then by eight. -/
theorem s184 (r : Rd z k T D bl Q) (hR : Dep J1 R) (hr : rem ≠ []) : ∀ (n m : Nat) {g : Nat → BitVec 64}
    {st : MachineState}, m + n + 1 = h % 8 →
    AtF z k c184 (fun _ ↦ bl) (fun g d ↦ (R g ∧ (g 45).toNat = h ∧ (g 46).toNat = m ∧ (g 47).toNat = h % 8 ∧
      Dn D T (g 50) (h - m) rem) ∧ Q d) g st →
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k c147 (fun _ ↦ bl) (fun g d ↦ (R g ∧ Nx D T rem g) ∧ Q d) g'
      st2) st := by
  have ck := k184
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := ck
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro m g st hn hA
    obtain ⟨⟨hRg, h45, h46, h47, hd⟩, hQ⟩ := AtO.fact hA
    have hm8 : m < 8 := by omega
    have hle : m < h := by have := Nat.mod_le h 8; omega
    rw [show h - m = h - m - 1 + 1 by omega] at hd
    obtain ⟨hi, c, hu, hd⟩ := Sl.of_dn r.hT hd
    obtain ⟨g', hA', h60, hne, hU, -⟩ := r.open hA c1 (a := off (g 50) 544) rfl (by decide) hi
    have hv := BitVec.eq_of_toNat_eq (hU 0 c.toNat (by decide)
      (by rw [show off (off (g 50) 544) 0 = _ from BitVec.add_zero _]; exact hu))
    have h45' := (congrArg BitVec.toNat (hne 45 (by decide))).trans h45
    have h46' := (congrArg BitVec.toNat (hne 46 (by decide))).trans h46
    have h47' := (congrArg BitVec.toNat (hne 47 (by decide))).trans h47
    refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) w184 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd ((lvl_test hcd.1 h46' h47' hm8).mp (by omega)) (by decide)
  · have ht := hcd.1
    dsimp only at ht
    rw [sb_not, c_lt8, show ((Sym.var 45).eval ((pk c184 (.var 50) 544 8).envAt k g' st.data)).toNat = h from h45']
      at ht
    have hlt : ¬ h < 8 := by simpa using ht
    obtain ⟨q, hq⟩ : ∃ q, h - m - 1 = 8 * q + 8 := ⟨h / 8 - 1, by omega⟩
    have hB := r.leaf (B := u1 0) (G' := fun g ↦ (R g ∧ (g 48).toNat = 8 * (q + 1)) ∧ Dn D T (g 50) (8 * q + 8) rem)
      rfl hQ hA' h60 hm hpc c3 rfl ⟨⟨hR.go hRg hne (by decide), ?_⟩, ?_⟩
    · refine Eventually.bind (rounds_dn (js := J1) (X := fun _ ↦ True) r (k1 0 (by decide)) (fun j _ h2 ↦ k1 j h2) k1_7
        hR (by decide) (by decide) (by decide) (fun _ ↦ trivial) rfl q hB) fun _ ⟨g', h⟩ ↦
          s213 r hR hr (AtO.wk h fun _ h ↦ ⟨h.1.2, h.2⟩)
    · rw [gOf_some (j := 48) (v := restS 45) rfl]
      exact (rest_nat h46' h45' hm8 (by omega)).trans (by omega)
    · rw [gOf_some (j := 50) (v := ldS) rfl, hv, ← hq]
      exact hd
  · have ht := hcd.1
    dsimp only at ht
    rw [sb_not, c_lt8, show ((Sym.var 45).eval ((pk c184 (.var 50) 544 8).envAt k g' st.data)).toNat = h from h45']
      at ht
    have hlt : h < 8 := by simpa using ht
    refine s213 r hR hr (r.leaf (G' := fun g ↦ R g ∧ Dn D T (g 50) 0 rem) rfl hQ hA' h60 hm hpc c4 rfl
      ⟨hR.go hRg hne (by decide), ?_⟩)
    rw [gOf_some (j := 50) (v := ldS) rfl, hv]
    rw [show h - m - 1 = 0 by omega] at hd
    exact hd
  · have hB := r.leaf (B := c184) (G' := fun g ↦ R g ∧ (g 45).toNat = h ∧ (g 46).toNat = m + 1 ∧ (g 47).toNat = h % 8 ∧
      Dn D T (g 50) (h - (m + 1)) rem) rfl hQ hA' h60 hm hpc c2 rfl ⟨hR.go hRg hne (by decide),
        (congrArg BitVec.toNat (gOf_cut rfl)).trans h45', ?_, (congrArg BitVec.toNat (gOf_cut rfl)).trans h47', ?_⟩
    · exact ih (m + 1) (by omega) hB
    · rw [gOf_some (j := 46) (v := inc 46) rfl]
      exact inc_nat h46' (by omega)
    · rw [gOf_some (j := 50) (v := ldS) rfl, hv]
      rw [show h - m - 1 = h - (m + 1) by omega] at hd
      exact hd
  · exact absurd ((lvl_test hcd.2.1 h46' h47' hm8).mpr rfl) (by omega)
  · exact absurd ((lvl_test hcd.2.1 h46' h47' hm8).mpr rfl) (by omega)

/-- **From a form's root**, or from an empty form. -/
theorem s_lz (r : Rd z k T D bl Q) (hR : Dep J1 R) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF z k lz (fun _ ↦ bl) (fun g d ↦ (R g ∧ (g 40).toNat = rem.length ∧ (rem ≠ [] → Flg g ∧
      Dn D T (g 44) (g 45).toNat rem)) ∧ Q d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (rem = [] ∧ ∃ g', AtF z k c117 (fun _ ↦ bl) (fun g d ↦ (R g ∧ Zro g) ∧ Q d) g' st2) ∨
      (rem ≠ [] ∧ ∃ g', AtF z k c147 (fun _ ↦ bl) (fun g d ↦ (R g ∧ Nx D T rem g) ∧ Q d) g' st2)) st := by
  have ck := kLz
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨⟨c2, c3⟩, c4⟩, c5⟩ := ck
  obtain ⟨⟨hRg, h40, hx⟩, hQ⟩ := AtO.fact hA
  have t40 : ∀ {b}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 40) (.var 40)) (.lit 0)).eval (lz.envAt k g st.data) = b →
      (rem.length = 0 ↔ b = true) := fun hb ↦ null_nat hb h40
  have hrf : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 40) (.var 40)) (.lit 0)).eval (lz.envAt k g st.data) = false →
      rem ≠ [] := fun hb h ↦ Bool.false_ne_true ((t40 hb).mp (by rw [h]; rfl))
  have hgo : ∀ σ, noG σ J1 = true → R (gOf σ (lz.envAt k g st.data)) := fun σ hσ ↦ hR.go hRg (fun _ _ ↦ rfl) hσ
  refine At2.walk r.hp hA (cuts := cuts) (jt := jumpTable code) wLz
    ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨_, hcd, _⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨List.length_eq_zero_iff.mp ((t40 hcd.1).mpr rfl), _, r.edge rfl hA hm hpc c2 rfl
      ⟨hgo _ (by decide), gOf_some (v := .lit 6) rfl, gOf_some (v := .lit 0) rfl, gOf_some (v := .lit 8) rfl,
        gOf_some (v := .lit 0) rfl⟩⟩)
  · exact Bool.noConfusion (hcd.1.symm.trans (hx (hrf hcd.2.1)).1)
  · have hr := hrf hcd.2.2.1
    have h0 : (g 45).toNat = 0 := (null_nat (x := .var 45) hcd.1 rfl).mpr rfl
    refine (s213 r hR hr (r.edge (G' := fun g ↦ R g ∧ Dn D T (g 50) 0 rem) rfl hA hm hpc c3 rfl
      ⟨hgo _ (by decide), ?_⟩)).mono fun _ h ↦ .inr ⟨hr, h⟩
    rw [gOf_some (j := 50) (v := .var 44) rfl, ← h0]
    exact (hx hr).2
  · have h1 : ¬ (g 45).toNat = 0 := fun h ↦ Bool.false_ne_true ((null_nat (x := .var 45) hcd.2.2.1 rfl).mp h)
    have h2 := of_decide_eq_true (c_and7.symm.trans hcd.2.1)
    have h3 := of_decide_eq_true (c_lt8.symm.trans hcd.1)
    have h2 : (g 45).toNat % 8 = 0 := h2
    have h3 : (g 45).toNat < 8 := h3
    omega
  · have hr := hrf hcd.2.2.2.2.1
    have h2 : (g 45).toNat % 8 = 0 := of_decide_eq_true (c_and7.symm.trans hcd.2.1)
    have h3 : ¬ (g 45).toNat < 8 := of_decide_eq_false (c_lt8.symm.trans hcd.1)
    obtain ⟨q, hq⟩ : ∃ q, (g 45).toNat = 8 * q + 8 := ⟨(g 45).toNat / 8 - 1, by omega⟩
    have hB := r.edge (B := u1 0) (G' := fun g ↦ (R g ∧ (g 48).toNat = 8 * (q + 1)) ∧ Dn D T (g 50) (8 * q + 8) rem)
      rfl hA hm hpc c4 rfl ⟨⟨hgo _ (by decide), by rw [gOf_some (j := 48) (v := .var 45) rfl]; exact hq⟩, ?_⟩
    · refine (Eventually.bind (rounds_dn (js := J1) (X := fun _ ↦ True) r (k1 0 (by decide)) (fun j _ h2 ↦ k1 j h2) k1_7
        hR (by decide) (by decide) (by decide) (fun _ ↦ trivial) rfl q hB) fun _ ⟨g', h⟩ ↦
          s213 r hR hr (AtO.wk h fun _ h ↦ ⟨h.1.2, h.2⟩)).mono fun _ h ↦ .inr ⟨hr, h⟩
    · rw [gOf_some (j := 50) (v := .var 44) rfl, ← hq]
      exact (hx hr).2
  · have hr := hrf hcd.2.2.2.1
    have h2 : ¬ (g 45).toNat % 8 = 0 := of_decide_eq_false (c_and7.symm.trans hcd.1)
    refine (s184 (h := (g 45).toNat) r hR hr ((g 45).toNat % 8 - 1) 0 (by omega) (r.edge (G' := fun g' ↦ R g' ∧
      (g' 45).toNat = (g 45).toNat ∧ (g' 46).toNat = 0 ∧ (g' 47).toNat = (g 45).toNat % 8 ∧
        Dn D T (g' 50) ((g 45).toNat - 0) rem) rfl hA hm hpc c5 rfl ⟨hgo _ (by decide), ?_, ?_, ?_, ?_⟩)).mono
          fun _ h ↦ .inr ⟨hr, h⟩
    · exact congrArg BitVec.toNat (gOf_cut rfl)
    · rw [gOf_some (j := 46) (v := .lit 0) rfl]
      exact BitVec.toNat_ofNat 0 64
    · rw [gOf_some (j := 47) (v := low3 45) rfl]
      exact and7_toNat _
    · rw [gOf_some (j := 50) (v := .var 44) rfl]
      exact (hx hr).2

end

#guard_axioms s_ed
#guard_axioms s_lz

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
