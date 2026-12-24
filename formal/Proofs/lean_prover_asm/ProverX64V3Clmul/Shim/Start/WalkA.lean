module

public import ProverX64V3Clmul.Shim.Start.PhaseA
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.EntryCuts

/-!
# `start`'s phase A: the walks from the entry to `a39` and their proofs

The eight `sym_walk`s of phase A (`Shim/Start/EntryCuts.lean`'s cuts) and, in the same module (their
leaves' kernel checks reduce their states), each walk's step: from a cut of the phase with the
ghosts `GA`, to the next. A leaf at `.LBB19_2` (`41`) or `.LBB19_135` (`201`) is a failed check,
dead under the input `InputWith` spells (`dead_leaf`); a leaf at the next cut is an edge (`edgeA`),
its ghosts read off the leaf's state (`σOf`).
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wEntry := run code jt cutsA entry.i entry.S
sym_walk wA10 := run code jt cutsA a10.i a10.S
sym_walk wA13 := run code jt cutsA a13.i a13.S
sym_walk wA17 := run code jt cutsA a17.i a17.S
sym_walk wA20 := run code jt cutsA a20.i a20.S
sym_walk wA25 := run code jt cutsA a25.i a25.S
sym_walk wA30 := run code jt cutsA a30.i a30.S
sym_walk wA34 := run code jt cutsA a34.i a34.S

/-! ## An edge's ghosts -/

/-- A register of a leaf. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The word a leaf wrote at offset `o` of the frame, if it wrote one there. -/
def fw (S : SState) (o : Nat) : Option Sym :=
  match findWrite 0 o S.mem with
  | some (v, 0) => some v
  | _ => none

/-- **An edge's ghosts** into `B` from the leaf `S`: a ghost a register of `B` holds, that
register's value; a ghost a frame word of `B` holds, the word the leaf wrote there, if it wrote
one. -/
def σOf (B : Cut2) (S : SState) : List (Nat × Sym) :=
  (B.regs.filterMap fun p => match p.2 with
    | .var j => if 18 ≤ j then some (j, rg S p.1) else none
    | _ => none) ++
  (B.words.filterMap fun w => match w.v with
    | .var j => if w.r = 0 ∧ 18 ≤ j then (fw S w.off).map (j, ·) else none
    | _ => none)

/-- A stop at a cut. -/
def isAt : Stop → Bool
  | .at _ => true
  | _ => false

theorem retOk_of_at [Host] {env : Env} {k : Nat} :
    ∀ {lv : List Leaf}, lv.all (fun lf ↦ isAt lf.stop) = true → AllOf (fun lf ↦ lf.stop.RetOk env k) lv
  | [], _ => trivial
  | lf :: lv, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine ⟨?_, retOk_of_at h.2⟩
    have h1 := h.1
    revert h1
    rcases lf with ⟨conds, S, stop⟩
    cases stop <;> simp [isAt, Stop.RetOk]

theorem allOf_get {α : Type} {P : α → Prop} :
    ∀ {l : List α}, (∀ i (hi : i < l.length), P l[i]) → AllOf P l
  | [], _ => trivial
  | a :: l, h => ⟨h 0 (by simp), allOf_get fun i hi ↦ h (i + 1) (by simp; omega)⟩

end

/-! ## The input's words at a cut -/

section
variable [Host] {c : SC}

/-- The input's word `i`. -/
abbrev SC.w (c : SC) (i : Nat) : Nat := (hdrW c)[i]?.getD 0

theorem w_lt (h : SHyp c) {i : Nat} (hi : i < 24) : c.w i < 2 ^ 64 := by
  rw [SC.w, ← List.getD_eq_getElem?_getD]
  exact hdr_lt h hi

/-- **The input's word at offset `off`** of region `2` at a cut. -/
theorem ldw (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {todo : List HeapBlock} (hb : SBase c todo d)
    {off : Nat} (h8 : off % 8 = 0) (hlt : off < 192) :
    (A.envAt c.k g d).load 2 off 8 = BitVec.ofNat 64 (c.w (off / 8)) := by
  rw [SC.w, ← List.getD_eq_getElem?_getD]
  exact inp_word h hrs hfx hb _ (i := off / 8) (by omega) (by omega)

theorem toNat_w (h : SHyp c) {i : Nat} (hi : i < 24) : (BitVec.ofNat 64 (c.w i)).toNat = c.w i :=
  toNat_ofNat_lt (w_lt h hi)

theorem w_eq0 (h : SHyp c) {i : Nat} (hi : i < 24) : (BitVec.ofNat 64 (c.w i) = 0#64) ↔ c.w i = 0 :=
  ofNat_eq0_iff (w_lt h hi)

/-- **Area `j`'s checks pass**, on the input's words `2 j` (pointer) and `2 j + 1` (count). -/
theorem area_w (h : SHyp c) {j : Nat} (hj : j < 8) :
    c.w (2 * j + 1) < 2 ^ 32 ∧
      (c.w (2 * j + 1) = 0 ∨ (c.w (2 * j) ≠ 0 ∧ (j = 3 ∨ c.w (2 * j) % 8 = 0))) := by
  simp only [SC.w, ← List.getD_eq_getElem?_getD]
  obtain ⟨h1, h2⟩ := area_ok h hj
  refine ⟨h1, ?_⟩
  by_cases h0 : c.cnt j = 0
  · exact .inl h0
  · obtain ⟨hp, ha⟩ := h2 h0
    exact .inr ⟨hp, by by_cases j3 : j = 3; exacts [.inl j3, .inr (ha j3)]⟩

/-- The input and the output: nonzero, 8-byte aligned. -/
theorem io_ok (h : SHyp c) :
    ¬ c.inp = 0#64 ∧ c.inp.toNat % 8 = 0 ∧ ¬ c.outp = 0#64 ∧ c.outp.toNat % 8 = 0 :=
  ⟨h.pre.2.2.1.1, h.pre.2.2.1.2.1, h.pre.2.2.2.1.1, h.pre.2.2.2.1.2.1⟩

/-- A cut with the input at region `2`, the output at `3`. -/
theorem ptr23 {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) (d : MachineData) :
    (A.envAt c.k g d).base 2 + BitVec.ofInt 64 0 = c.inp ∧
      (A.envAt c.k g d).base 3 + BitVec.ofInt 64 0 = c.outp := by
  refine ⟨?_, ?_⟩
  · rw [show (A.envAt c.k g d).base 2 = c.inp from base2 hrs hfx d _]
    simp
  · rw [show (A.envAt c.k g d).base 3 = c.outp from base3A hrs hfx d _]
    simp

omit [Host] in
omit [Host] in
theorem ev_var [Kraken.Labels] (env : Env) (j : Nat) : (Sym.var j).eval env = env.vars j := rfl

omit [Host] in
theorem ap_and_self [Kraken.Labels] (x : BitVec 64) : BinOp.and.apply .W64 x x = x := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

omit [Host] in
theorem ap_shr32 [Kraken.Labels] (x : BitVec 64) : (BinOp.shr.apply .W64 x 32#64 = 0#64) ↔ x.toNat < 2 ^ 32 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  exact shr32_eq0 x

omit [Host] in
theorem lo7 [Kraken.Labels] (x y : BitVec 64) (hy : y.toNat = 7) :
    (low .W8 x &&& low .W8 y = 0#8) ↔ x.toNat % 8 = 0 := by
  have h7 : low .W8 y = 7#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low, hy]
    rfl
  rw [h7, ← beq_iff_eq, and7_eq0, decide_eq_true_iff, toNat_low]
  show x.toNat % 2 ^ 8 % 8 = 0 ↔ _
  rw [Nat.mod_mod_of_dvd _ (by decide)]

/-- `PA` from `SBase`, no ghost yet. -/
theorem AtS.pa0 {A : Cut2} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A (fun _ d ↦ SBase c [] d) g s) : AtS c A (PA c 0 0) g s :=
  { hA with p := ⟨hA.p, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩ }

end

/-- **A leaf's conditions, as facts on the input's words**: rewrites `hc` (a leaf's `CondsOk` at a
cut `A` with `hA`, the input's facts `h`, `hrs`) to propositions on `c.w i`. -/
macro "leaf_facts " h:ident hA:ident hrs:ident hc:ident : tactic =>
  `(tactic| (
    try simp only [CondsOk, AllOf, ↓ev_and7, ↓ev_shr32, ↓ev_eq0, ev_eqlit0, ev_eq0W8, ev_not,
      lo_merge, lo_ite, lo_or, lo_and, bit_or, bit_and, bit_eq0] at $hc:ident
    try simp only [Sym.eval, (ptr23 $hrs ($hA).fixed _).1, (ptr23 $hrs ($hA).fixed _).2] at $hc:ident
    try simp (disch := decide) only [ldw $h $hrs ($hA).fixed ($hA).p.1] at $hc:ident
    try simp only [ap_and_self] at $hc:ident
    try simp (disch := decide) only [ap_shr32, lo7] at $hc:ident
    try simp (disch := decide) only [Nat.reduceDiv, toNat_w $h, w_eq0 $h] at $hc:ident
    try simp only [(io_ok $h).1, (io_ok $h).2.1, (io_ok $h).2.2.1, (io_ok $h).2.2.2] at $hc:ident
    try simp at $hc:ident
    try simp (disch := decide) only [lo7, ap_shr32, ap_and_self, SC.w, List.getD_eq_getElem?_getD]
      at $hc:ident
    try simp only [(io_ok $h).1, (io_ok $h).2.1, (io_ok $h).2.2.1, (io_ok $h).2.2.2] at $hc:ident
    try simp at $hc:ident))

/-- A ghost's value `gc : g x = BitVec.ofNat 64 (c.w i)` in a leaf's facts. -/
macro "ghost_facts " h:ident hc:ident gc:ident : tactic =>
  `(tactic| (
    simp only [env_vars, $gc:ident] at $hc:ident
    try simp (disch := decide) only [toNat_w $h, w_eq0 $h, SC.w, List.getD_eq_getElem?_getD]
      at $hc:ident))

/-- `False` from a leaf's facts `hc` and the input's facts on area `j`. -/
macro "area_contra " h:ident j:num : tactic =>
  `(tactic| (
    have _hj := area_w $h (j := $j) (by decide)
    have _hio := io_ok $h
    simp only [SC.w, Nat.reduceMul, Nat.reduceAdd] at _hj
    omega))

/-- A dead leaf: its conditions contradict the input's facts on area `j`. -/
macro "dead_leaf " h:ident hA:ident hrs:ident hc:ident j:num : tactic =>
  `(tactic| (
    exfalso
    leaf_facts $h $hA $hrs $hc
    all_goals area_contra $h $j))

section
variable [Host] {c : SC}

/-! ## The entry -/

/-! ### The entry -/

/-- `Entry`'s leaves. -/
def lvEntry : List Leaf := (run code jt cutsA entry.i entry.S).getD []

theorem lvEntry_walk : run code jt cutsA entry.i entry.S = some lvEntry := by
  unfold lvEntry
  rw [wEntry]
  rfl

theorem lvEntry_len : lvEntry.length = 8 := by
  unfold lvEntry
  rw [wEntry]
  rfl

theorem lvEntry_at : lvEntry.all (fun lf ↦ isAt lf.stop) = true := by
  unfold lvEntry
  rw [wEntry]
  rfl

theorem leafEntry_0 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c entry (PA c 0 0) g s)
    (_k : ∀ g s, AtS c a10 (PA c 2 1) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvEntry[0]'(by rw [lvEntry_len]; decide)).Holds (entry.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : entry.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvEntry_walk.symm.trans wEntry)
  simp only [he, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 0

theorem leafEntry_1 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c entry (PA c 0 0) g s)
    (_k : ∀ g s, AtS c a10 (PA c 2 1) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvEntry[1]'(by rw [lvEntry_len]; decide)).Holds (entry.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : entry.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvEntry_walk.symm.trans wEntry)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 0

theorem leafEntry_2 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c entry (PA c 0 0) g s)
    (_k : ∀ g s, AtS c a10 (PA c 2 1) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvEntry[2]'(by rw [lvEntry_len]; decide)).Holds (entry.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : entry.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvEntry_walk.symm.trans wEntry)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 0

theorem leafEntry_3 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c entry (PA c 0 0) g s)
    (_k : ∀ g s, AtS c a10 (PA c 2 1) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvEntry[3]'(by rw [lvEntry_len]; decide)).Holds (entry.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : entry.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvEntry_walk.symm.trans wEntry)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 1

theorem leafEntry_4 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c entry (PA c 0 0) g s)
    (k : ∀ g s, AtS c a10 (PA c 2 1) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvEntry[4]'(by rw [lvEntry_len]; decide)).Holds (entry.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : entry.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvEntry_walk.symm.trans wEntry)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : (hdrW c)[1]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a10 wEntry.S3) entry a10 6 wEntry.S3 dirty0 = true := by decide +kernel
  have hlim : limOk entry dirty0 = true := by decide +kernel
  have hcv : (entry.dirty ++ dirty0).all (covered (σOf a10 wEntry.S3) [] entry a10) = true := by
    decide +kernel
  have hg : GA c 2 1 (gOf (σOf a10 wEntry.S3) (entry.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (fun j hj ↦ absurd hj (Nat.not_lt_zero _))
      (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a10 wEntry.S3) (100 + 2 * 0) = .load 2 8 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 0) (by decide) rfl
      · rw [show sv (σOf a10 wEntry.S3) (100 + 2 * 1) = .load 2 24 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 1) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a10 wEntry.S3) (101 + 2 * 0) = .lit 8 by decide +kernel]
        show BitVec.ofNat 64 8 = BitVec.ofNat 64 (c.aptr 0)
        simp [SC.aptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a10.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

theorem leafEntry_5 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c entry (PA c 0 0) g s)
    (_k : ∀ g s, AtS c a10 (PA c 2 1) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvEntry[5]'(by rw [lvEntry_len]; decide)).Holds (entry.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : entry.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvEntry_walk.symm.trans wEntry)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 0

theorem leafEntry_6 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c entry (PA c 0 0) g s)
    (k : ∀ g s, AtS c a10 (PA c 2 1) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvEntry[6]'(by rw [lvEntry_len]; decide)).Holds (entry.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : entry.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvEntry_walk.symm.trans wEntry)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : ¬ (hdrW c)[1]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a10 wEntry.S5) entry a10 6 wEntry.S5 dirty0 = true := by decide +kernel
  have hlim : limOk entry dirty0 = true := by decide +kernel
  have hcv : (entry.dirty ++ dirty0).all (covered (σOf a10 wEntry.S5) [] entry a10) = true := by
    decide +kernel
  have hg : GA c 2 1 (gOf (σOf a10 wEntry.S5) (entry.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (fun j hj ↦ absurd hj (Nat.not_lt_zero _))
      (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a10 wEntry.S5) (100 + 2 * 0) = .load 2 8 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 0) (by decide) rfl
      · rw [show sv (σOf a10 wEntry.S5) (100 + 2 * 1) = .load 2 24 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 1) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a10 wEntry.S5) (101 + 2 * 0) = .load 2 0 8 by decide +kernel]
        refine (ptr_word h hrs hA.fixed hA.p.1 _ (j := 0) (by decide) rfl).trans ?_
        congr 1
        simp [SC.aptr, SC.ptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a10.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

theorem leafEntry_7 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c entry (PA c 0 0) g s)
    (_k : ∀ g s, AtS c a10 (PA c 2 1) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvEntry[7]'(by rw [lvEntry_len]; decide)).Holds (entry.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : entry.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvEntry_walk.symm.trans wEntry)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 1

/-- **The entry's walk**: the input's and the output's checks, the instructions' check; to `a10`. -/
theorem stepEntry (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c entry (PA c 0 0) g s)
    (k : ∀ g s, AtS c a10 (PA c 2 1) g s → Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) Q s :=
  At2.walk hp hA lvEntry_walk (retOk_of_at lvEntry_at) (allOf_get fun i hi ↦ by
    rw [lvEntry_len] at hi
    interval_cases i
    exacts [leafEntry_0 h hA k, leafEntry_1 h hA k, leafEntry_2 h hA k, leafEntry_3 h hA k, leafEntry_4 h hA k, leafEntry_5 h hA k, leafEntry_6 h hA k, leafEntry_7 h hA k])

/-! ### `.LBB19_10` -/

/-- `A10`'s leaves. -/
def lvA10 : List Leaf := (run code jt cutsA a10.i a10.S).getD []

theorem lvA10_walk : run code jt cutsA a10.i a10.S = some lvA10 := by
  unfold lvA10
  rw [wA10]
  rfl

theorem lvA10_len : lvA10.length = 3 := by
  unfold lvA10
  rw [wA10]
  rfl

theorem lvA10_at : lvA10.all (fun lf ↦ isAt lf.stop) = true := by
  unfold lvA10
  rw [wA10]
  rfl

theorem leafA10_0 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a10 (PA c 2 1) g s)
    (k : ∀ g s, AtS c a13 (PA c 2 2) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA10[0]'(by rw [lvA10_len]; decide)).Holds (a10.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a10.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA10_walk.symm.trans wA10)
  simp only [he, List.getElem_cons_zero] at hl
  have gc1 : g 102 = BitVec.ofNat 64 (c.w 3) := hA.p.2.1 1 (by decide)
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  ghost_facts h hc gc1
  have h0 : (hdrW c)[3]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a13 wA10.S0) a10 a13 6 wA10.S0 dirty0 = true := by decide +kernel
  have hlim : limOk a10 dirty0 = true := by decide +kernel
  have hcv : (a10.dirty ++ dirty0).all (covered (σOf a13 wA10.S0) [] a10 a13) = true := by
    decide +kernel
  have hg : GA c 2 2 (gOf (σOf a13 wA10.S0) (a10.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · omega
    · interval_cases j
      · rw [show sv (σOf a13 wA10.S0) (101 + 2 * 1) = .lit 8 by decide +kernel]
        show BitVec.ofNat 64 8 = BitVec.ofNat 64 (c.aptr 1)
        simp [SC.aptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a13.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

theorem leafA10_1 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a10 (PA c 2 1) g s)
    (k : ∀ g s, AtS c a13 (PA c 2 2) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA10[1]'(by rw [lvA10_len]; decide)).Holds (a10.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a10.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA10_walk.symm.trans wA10)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have gc1 : g 102 = BitVec.ofNat 64 (c.w 3) := hA.p.2.1 1 (by decide)
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  ghost_facts h hc gc1
  have h0 : ¬ (hdrW c)[3]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a13 wA10.S1) a10 a13 6 wA10.S1 dirty0 = true := by decide +kernel
  have hlim : limOk a10 dirty0 = true := by decide +kernel
  have hcv : (a10.dirty ++ dirty0).all (covered (σOf a13 wA10.S1) [] a10 a13) = true := by
    decide +kernel
  have hg : GA c 2 2 (gOf (σOf a13 wA10.S1) (a10.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · omega
    · interval_cases j
      · rw [show sv (σOf a13 wA10.S1) (101 + 2 * 1) = .load 2 16 8 by decide +kernel]
        refine (ptr_word h hrs hA.fixed hA.p.1 _ (j := 1) (by decide) rfl).trans ?_
        congr 1
        simp [SC.aptr, SC.ptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a13.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

theorem leafA10_2 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a10 (PA c 2 1) g s)
    (_k : ∀ g s, AtS c a13 (PA c 2 2) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA10[2]'(by rw [lvA10_len]; decide)).Holds (a10.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a10.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA10_walk.symm.trans wA10)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have gc1 : g 102 = BitVec.ofNat 64 (c.w 3) := hA.p.2.1 1 (by decide)
  have hc := hl.2.1
  exfalso
  leaf_facts h hA hrs hc
  ghost_facts h hc gc1
  area_contra h 1

/-- **`.LBB19_10`**: the hint records' check; to `a13`. -/
theorem stepA10 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c a10 (PA c 2 1) g s)
    (k : ∀ g s, AtS c a13 (PA c 2 2) g s → Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) Q s :=
  At2.walk hp hA lvA10_walk (retOk_of_at lvA10_at) (allOf_get fun i hi ↦ by
    rw [lvA10_len] at hi
    interval_cases i
    exacts [leafA10_0 h hA k, leafA10_1 h hA k, leafA10_2 h hA k])

/-! ### `.LBB19_13` -/

/-- `A13`'s leaves. -/
def lvA13 : List Leaf := (run code jt cutsA a13.i a13.S).getD []

theorem lvA13_walk : run code jt cutsA a13.i a13.S = some lvA13 := by
  unfold lvA13
  rw [wA13]
  rfl

theorem lvA13_len : lvA13.length = 4 := by
  unfold lvA13
  rw [wA13]
  rfl

theorem lvA13_at : lvA13.all (fun lf ↦ isAt lf.stop) = true := by
  unfold lvA13
  rw [wA13]
  rfl

theorem leafA13_0 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a13 (PA c 2 2) g s)
    (_k : ∀ g s, AtS c a17 (PA c 3 3) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA13[0]'(by rw [lvA13_len]; decide)).Holds (a13.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a13.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA13_walk.symm.trans wA13)
  simp only [he, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 2

theorem leafA13_1 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a13 (PA c 2 2) g s)
    (k : ∀ g s, AtS c a17 (PA c 3 3) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA13[1]'(by rw [lvA13_len]; decide)).Holds (a13.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a13.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA13_walk.symm.trans wA13)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : (hdrW c)[5]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a17 wA13.S1) a13 a17 6 wA13.S1 dirty0 = true := by decide +kernel
  have hlim : limOk a13 dirty0 = true := by decide +kernel
  have hcv : (a13.dirty ++ dirty0).all (covered (σOf a17 wA13.S1) [] a13 a17) = true := by
    decide +kernel
  have hg : GA c 3 3 (gOf (σOf a17 wA13.S1) (a13.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a17 wA13.S1) (100 + 2 * 2) = .load 2 40 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 2) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a17 wA13.S1) (101 + 2 * 2) = .lit 8 by decide +kernel]
        show BitVec.ofNat 64 8 = BitVec.ofNat 64 (c.aptr 2)
        simp [SC.aptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a17.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

theorem leafA13_2 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a13 (PA c 2 2) g s)
    (k : ∀ g s, AtS c a17 (PA c 3 3) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA13[2]'(by rw [lvA13_len]; decide)).Holds (a13.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a13.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA13_walk.symm.trans wA13)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : ¬ (hdrW c)[5]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a17 wA13.S2) a13 a17 6 wA13.S2 dirty0 = true := by decide +kernel
  have hlim : limOk a13 dirty0 = true := by decide +kernel
  have hcv : (a13.dirty ++ dirty0).all (covered (σOf a17 wA13.S2) [] a13 a17) = true := by
    decide +kernel
  have hg : GA c 3 3 (gOf (σOf a17 wA13.S2) (a13.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a17 wA13.S2) (100 + 2 * 2) = .load 2 40 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 2) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a17 wA13.S2) (101 + 2 * 2) = .load 2 32 8 by decide +kernel]
        refine (ptr_word h hrs hA.fixed hA.p.1 _ (j := 2) (by decide) rfl).trans ?_
        congr 1
        simp [SC.aptr, SC.ptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a17.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

theorem leafA13_3 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a13 (PA c 2 2) g s)
    (_k : ∀ g s, AtS c a17 (PA c 3 3) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA13[3]'(by rw [lvA13_len]; decide)).Holds (a13.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a13.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA13_walk.symm.trans wA13)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 2

/-- **`.LBB19_13`**: the arm sizes' check; to `a17`. -/
theorem stepA13 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c a13 (PA c 2 2) g s)
    (k : ∀ g s, AtS c a17 (PA c 3 3) g s → Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) Q s :=
  At2.walk hp hA lvA13_walk (retOk_of_at lvA13_at) (allOf_get fun i hi ↦ by
    rw [lvA13_len] at hi
    interval_cases i
    exacts [leafA13_0 h hA k, leafA13_1 h hA k, leafA13_2 h hA k, leafA13_3 h hA k])

/-! ### `.LBB19_17` -/

/-- `A17`'s leaves. -/
def lvA17 : List Leaf := (run code jt cutsA a17.i a17.S).getD []

theorem lvA17_walk : run code jt cutsA a17.i a17.S = some lvA17 := by
  unfold lvA17
  rw [wA17]
  rfl

theorem lvA17_len : lvA17.length = 4 := by
  unfold lvA17
  rw [wA17]
  rfl

theorem lvA17_at : lvA17.all (fun lf ↦ isAt lf.stop) = true := by
  unfold lvA17
  rw [wA17]
  rfl

theorem leafA17_0 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a17 (PA c 3 3) g s)
    (_k : ∀ g s, AtS c a20 (PA c 4 4) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA17[0]'(by rw [lvA17_len]; decide)).Holds (a17.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a17.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA17_walk.symm.trans wA17)
  simp only [he, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 3

theorem leafA17_1 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a17 (PA c 3 3) g s)
    (k : ∀ g s, AtS c a20 (PA c 4 4) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA17[1]'(by rw [lvA17_len]; decide)).Holds (a17.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a17.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA17_walk.symm.trans wA17)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : (hdrW c)[7]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a20 wA17.S1) a17 a20 6 wA17.S1 dirty0 = true := by decide +kernel
  have hlim : limOk a17 dirty0 = true := by decide +kernel
  have hcv : (a17.dirty ++ dirty0).all (covered (σOf a20 wA17.S1) [] a17 a20) = true := by
    decide +kernel
  have hg : GA c 4 4 (gOf (σOf a20 wA17.S1) (a17.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a20 wA17.S1) (100 + 2 * 3) = .load 2 56 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 3) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a20 wA17.S1) (101 + 2 * 3) = .lit 1 by decide +kernel]
        show BitVec.ofNat 64 1 = BitVec.ofNat 64 (c.aptr 3)
        simp [SC.aptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a20.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

theorem leafA17_2 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a17 (PA c 3 3) g s)
    (_k : ∀ g s, AtS c a20 (PA c 4 4) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA17[2]'(by rw [lvA17_len]; decide)).Holds (a17.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a17.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA17_walk.symm.trans wA17)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 3

theorem leafA17_3 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a17 (PA c 3 3) g s)
    (k : ∀ g s, AtS c a20 (PA c 4 4) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA17[3]'(by rw [lvA17_len]; decide)).Holds (a17.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a17.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA17_walk.symm.trans wA17)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : ¬ (hdrW c)[7]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a20 wA17.S2) a17 a20 6 wA17.S2 dirty0 = true := by decide +kernel
  have hlim : limOk a17 dirty0 = true := by decide +kernel
  have hcv : (a17.dirty ++ dirty0).all (covered (σOf a20 wA17.S2) [] a17 a20) = true := by
    decide +kernel
  have hg : GA c 4 4 (gOf (σOf a20 wA17.S2) (a17.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a20 wA17.S2) (100 + 2 * 3) = .load 2 56 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 3) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a20 wA17.S2) (101 + 2 * 3) = .load 2 48 8 by decide +kernel]
        refine (ptr_word h hrs hA.fixed hA.p.1 _ (j := 3) (by decide) rfl).trans ?_
        congr 1
        simp [SC.aptr, SC.ptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a20.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

/-- **`.LBB19_17`**: the names' bytes' check; to `a20`. -/
theorem stepA17 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c a17 (PA c 3 3) g s)
    (k : ∀ g s, AtS c a20 (PA c 4 4) g s → Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) Q s :=
  At2.walk hp hA lvA17_walk (retOk_of_at lvA17_at) (allOf_get fun i hi ↦ by
    rw [lvA17_len] at hi
    interval_cases i
    exacts [leafA17_0 h hA k, leafA17_1 h hA k, leafA17_2 h hA k, leafA17_3 h hA k])

/-! ### `.LBB19_20` -/

/-- `A20`'s leaves. -/
def lvA20 : List Leaf := (run code jt cutsA a20.i a20.S).getD []

theorem lvA20_walk : run code jt cutsA a20.i a20.S = some lvA20 := by
  unfold lvA20
  rw [wA20]
  rfl

theorem lvA20_len : lvA20.length = 4 := by
  unfold lvA20
  rw [wA20]
  rfl

theorem lvA20_at : lvA20.all (fun lf ↦ isAt lf.stop) = true := by
  unfold lvA20
  rw [wA20]
  rfl

theorem leafA20_0 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a20 (PA c 4 4) g s)
    (_k : ∀ g s, AtS c a25 (PA c 5 5) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA20[0]'(by rw [lvA20_len]; decide)).Holds (a20.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a20.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA20_walk.symm.trans wA20)
  simp only [he, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 4

theorem leafA20_1 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a20 (PA c 4 4) g s)
    (k : ∀ g s, AtS c a25 (PA c 5 5) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA20[1]'(by rw [lvA20_len]; decide)).Holds (a20.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a20.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA20_walk.symm.trans wA20)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : (hdrW c)[9]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a25 wA20.S1) a20 a25 6 wA20.S1 dirty0 = true := by decide +kernel
  have hlim : limOk a20 dirty0 = true := by decide +kernel
  have hcv : (a20.dirty ++ dirty0).all (covered (σOf a25 wA20.S1) [] a20 a25) = true := by
    decide +kernel
  have hg : GA c 5 5 (gOf (σOf a25 wA20.S1) (a20.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a25 wA20.S1) (100 + 2 * 4) = .load 2 72 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 4) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a25 wA20.S1) (101 + 2 * 4) = .lit 8 by decide +kernel]
        show BitVec.ofNat 64 8 = BitVec.ofNat 64 (c.aptr 4)
        simp [SC.aptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a25.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

theorem leafA20_2 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a20 (PA c 4 4) g s)
    (_k : ∀ g s, AtS c a25 (PA c 5 5) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA20[2]'(by rw [lvA20_len]; decide)).Holds (a20.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a20.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA20_walk.symm.trans wA20)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 4

theorem leafA20_3 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a20 (PA c 4 4) g s)
    (k : ∀ g s, AtS c a25 (PA c 5 5) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA20[3]'(by rw [lvA20_len]; decide)).Holds (a20.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a20.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA20_walk.symm.trans wA20)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : ¬ (hdrW c)[9]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a25 wA20.S3) a20 a25 6 wA20.S3 dirty0 = true := by decide +kernel
  have hlim : limOk a20 dirty0 = true := by decide +kernel
  have hcv : (a20.dirty ++ dirty0).all (covered (σOf a25 wA20.S3) [] a20 a25) = true := by
    decide +kernel
  have hg : GA c 5 5 (gOf (σOf a25 wA20.S3) (a20.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a25 wA20.S3) (100 + 2 * 4) = .load 2 72 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 4) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a25 wA20.S3) (101 + 2 * 4) = .load 2 64 8 by decide +kernel]
        refine (ptr_word h hrs hA.fixed hA.p.1 _ (j := 4) (by decide) rfl).trans ?_
        congr 1
        simp [SC.aptr, SC.ptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a25.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

/-- **`.LBB19_20`**: the names' byte counts' check; to `a25`. -/
theorem stepA20 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c a20 (PA c 4 4) g s)
    (k : ∀ g s, AtS c a25 (PA c 5 5) g s → Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) Q s :=
  At2.walk hp hA lvA20_walk (retOk_of_at lvA20_at) (allOf_get fun i hi ↦ by
    rw [lvA20_len] at hi
    interval_cases i
    exacts [leafA20_0 h hA k, leafA20_1 h hA k, leafA20_2 h hA k, leafA20_3 h hA k])

/-! ### `.LBB19_25` -/

/-- `A25`'s leaves. -/
def lvA25 : List Leaf := (run code jt cutsA a25.i a25.S).getD []

theorem lvA25_walk : run code jt cutsA a25.i a25.S = some lvA25 := by
  unfold lvA25
  rw [wA25]
  rfl

theorem lvA25_len : lvA25.length = 4 := by
  unfold lvA25
  rw [wA25]
  rfl

theorem lvA25_at : lvA25.all (fun lf ↦ isAt lf.stop) = true := by
  unfold lvA25
  rw [wA25]
  rfl

theorem leafA25_0 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a25 (PA c 5 5) g s)
    (_k : ∀ g s, AtS c a30 (PA c 6 6) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA25[0]'(by rw [lvA25_len]; decide)).Holds (a25.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a25.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA25_walk.symm.trans wA25)
  simp only [he, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 5

theorem leafA25_1 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a25 (PA c 5 5) g s)
    (k : ∀ g s, AtS c a30 (PA c 6 6) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA25[1]'(by rw [lvA25_len]; decide)).Holds (a25.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a25.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA25_walk.symm.trans wA25)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : (hdrW c)[11]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a30 wA25.S1) a25 a30 6 wA25.S1 dirty0 = true := by decide +kernel
  have hlim : limOk a25 dirty0 = true := by decide +kernel
  have hcv : (a25.dirty ++ dirty0).all (covered (σOf a30 wA25.S1) [] a25 a30) = true := by
    decide +kernel
  have hg : GA c 6 6 (gOf (σOf a30 wA25.S1) (a25.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a30 wA25.S1) (100 + 2 * 5) = .load 2 88 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 5) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a30 wA25.S1) (101 + 2 * 5) = .lit 8 by decide +kernel]
        show BitVec.ofNat 64 8 = BitVec.ofNat 64 (c.aptr 5)
        simp [SC.aptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a30.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

theorem leafA25_2 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a25 (PA c 5 5) g s)
    (_k : ∀ g s, AtS c a30 (PA c 6 6) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA25[2]'(by rw [lvA25_len]; decide)).Holds (a25.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a25.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA25_walk.symm.trans wA25)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 5

theorem leafA25_3 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a25 (PA c 5 5) g s)
    (k : ∀ g s, AtS c a30 (PA c 6 6) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA25[3]'(by rw [lvA25_len]; decide)).Holds (a25.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a25.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA25_walk.symm.trans wA25)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : ¬ (hdrW c)[11]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a30 wA25.S3) a25 a30 6 wA25.S3 dirty0 = true := by decide +kernel
  have hlim : limOk a25 dirty0 = true := by decide +kernel
  have hcv : (a25.dirty ++ dirty0).all (covered (σOf a30 wA25.S3) [] a25 a30) = true := by
    decide +kernel
  have hg : GA c 6 6 (gOf (σOf a30 wA25.S3) (a25.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a30 wA25.S3) (100 + 2 * 5) = .load 2 88 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 5) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a30 wA25.S3) (101 + 2 * 5) = .load 2 80 8 by decide +kernel]
        refine (ptr_word h hrs hA.fixed hA.p.1 _ (j := 5) (by decide) rfl).trans ?_
        congr 1
        simp [SC.aptr, SC.ptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a30.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

/-- **`.LBB19_25`**: the stream records' check; to `a30`. -/
theorem stepA25 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c a25 (PA c 5 5) g s)
    (k : ∀ g s, AtS c a30 (PA c 6 6) g s → Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) Q s :=
  At2.walk hp hA lvA25_walk (retOk_of_at lvA25_at) (allOf_get fun i hi ↦ by
    rw [lvA25_len] at hi
    interval_cases i
    exacts [leafA25_0 h hA k, leafA25_1 h hA k, leafA25_2 h hA k, leafA25_3 h hA k])

/-! ### `.LBB19_30` -/

/-- `A30`'s leaves. -/
def lvA30 : List Leaf := (run code jt cutsA a30.i a30.S).getD []

theorem lvA30_walk : run code jt cutsA a30.i a30.S = some lvA30 := by
  unfold lvA30
  rw [wA30]
  rfl

theorem lvA30_len : lvA30.length = 4 := by
  unfold lvA30
  rw [wA30]
  rfl

theorem lvA30_at : lvA30.all (fun lf ↦ isAt lf.stop) = true := by
  unfold lvA30
  rw [wA30]
  rfl

theorem leafA30_0 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a30 (PA c 6 6) g s)
    (_k : ∀ g s, AtS c a34 (PA c 7 7) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA30[0]'(by rw [lvA30_len]; decide)).Holds (a30.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a30.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA30_walk.symm.trans wA30)
  simp only [he, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 6

theorem leafA30_1 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a30 (PA c 6 6) g s)
    (k : ∀ g s, AtS c a34 (PA c 7 7) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA30[1]'(by rw [lvA30_len]; decide)).Holds (a30.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a30.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA30_walk.symm.trans wA30)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : (hdrW c)[13]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a34 wA30.S1) a30 a34 6 wA30.S1 dirty0 = true := by decide +kernel
  have hlim : limOk a30 dirty0 = true := by decide +kernel
  have hcv : (a30.dirty ++ dirty0).all (covered (σOf a34 wA30.S1) [] a30 a34) = true := by
    decide +kernel
  have hg : GA c 7 7 (gOf (σOf a34 wA30.S1) (a30.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a34 wA30.S1) (100 + 2 * 6) = .load 2 104 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 6) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a34 wA30.S1) (101 + 2 * 6) = .lit 8 by decide +kernel]
        show BitVec.ofNat 64 8 = BitVec.ofNat 64 (c.aptr 6)
        simp [SC.aptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a34.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

theorem leafA30_2 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a30 (PA c 6 6) g s)
    (k : ∀ g s, AtS c a34 (PA c 7 7) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA30[2]'(by rw [lvA30_len]; decide)).Holds (a30.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a30.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA30_walk.symm.trans wA30)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : ¬ (hdrW c)[13]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a34 wA30.S2) a30 a34 6 wA30.S2 dirty0 = true := by decide +kernel
  have hlim : limOk a30 dirty0 = true := by decide +kernel
  have hcv : (a30.dirty ++ dirty0).all (covered (σOf a34 wA30.S2) [] a30 a34) = true := by
    decide +kernel
  have hg : GA c 7 7 (gOf (σOf a34 wA30.S2) (a30.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a34 wA30.S2) (100 + 2 * 6) = .load 2 104 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 6) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a34 wA30.S2) (101 + 2 * 6) = .load 2 96 8 by decide +kernel]
        refine (ptr_word h hrs hA.fixed hA.p.1 _ (j := 6) (by decide) rfl).trans ?_
        congr 1
        simp [SC.aptr, SC.ptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a34.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

theorem leafA30_3 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a30 (PA c 6 6) g s)
    (_k : ∀ g s, AtS c a34 (PA c 7 7) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA30[3]'(by rw [lvA30_len]; decide)).Holds (a30.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a30.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA30_walk.symm.trans wA30)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 6

/-- **`.LBB19_30`**: the value counts' check; to `a34`. -/
theorem stepA30 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c a30 (PA c 6 6) g s)
    (k : ∀ g s, AtS c a34 (PA c 7 7) g s → Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) Q s :=
  At2.walk hp hA lvA30_walk (retOk_of_at lvA30_at) (allOf_get fun i hi ↦ by
    rw [lvA30_len] at hi
    interval_cases i
    exacts [leafA30_0 h hA k, leafA30_1 h hA k, leafA30_2 h hA k, leafA30_3 h hA k])

/-! ### `.LBB19_34` -/

/-- `A34`'s leaves. -/
def lvA34 : List Leaf := (run code jt cutsA a34.i a34.S).getD []

theorem lvA34_walk : run code jt cutsA a34.i a34.S = some lvA34 := by
  unfold lvA34
  rw [wA34]
  rfl

theorem lvA34_len : lvA34.length = 4 := by
  unfold lvA34
  rw [wA34]
  rfl

theorem lvA34_at : lvA34.all (fun lf ↦ isAt lf.stop) = true := by
  unfold lvA34
  rw [wA34]
  rfl

theorem leafA34_0 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a34 (PA c 7 7) g s)
    (_k : ∀ g s, AtS c a39 (PA c 8 8) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA34[0]'(by rw [lvA34_len]; decide)).Holds (a34.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a34.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA34_walk.symm.trans wA34)
  simp only [he, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 7

theorem leafA34_1 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a34 (PA c 7 7) g s)
    (k : ∀ g s, AtS c a39 (PA c 8 8) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA34[1]'(by rw [lvA34_len]; decide)).Holds (a34.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a34.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA34_walk.symm.trans wA34)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : (hdrW c)[15]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a39 wA34.S1) a34 a39 6 wA34.S1 dirty0 = true := by decide +kernel
  have hlim : limOk a34 dirty0 = true := by decide +kernel
  have hcv : (a34.dirty ++ dirty0).all (covered (σOf a39 wA34.S1) [] a34 a39) = true := by
    decide +kernel
  have hg : GA c 8 8 (gOf (σOf a39 wA34.S1) (a34.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a39 wA34.S1) (100 + 2 * 7) = .load 2 120 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 7) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a39 wA34.S1) (101 + 2 * 7) = .lit 8 by decide +kernel]
        show BitVec.ofNat 64 8 = BitVec.ofNat 64 (c.aptr 7)
        simp [SC.aptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a39.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

theorem leafA34_2 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a34 (PA c 7 7) g s)
    (_k : ∀ g s, AtS c a39 (PA c 8 8) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA34[2]'(by rw [lvA34_len]; decide)).Holds (a34.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a34.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA34_walk.symm.trans wA34)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  dead_leaf h hA hrs hc 7

theorem leafA34_3 (h : SHyp c) {Q : MachineState → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c a34 (PA c 7 7) g s)
    (k : ∀ g s, AtS c a39 (PA c 8 8) g s → Eventually (step1 Host.exe) Q s) (s1 : MachineState)
    (hl : (lvA34[3]'(by rw [lvA34_len]; decide)).Holds (a34.envAt c.k g s.data) c.k s1) :
    Eventually (step1 Host.exe) Q s1 := by
  have hrs : a34.rs.take 6 = baseRs := by decide
  have he := Option.some.inj (lvA34_walk.symm.trans wA34)
  simp only [he, List.getElem_cons_succ, List.getElem_cons_zero] at hl
  have hc := hl.2.1
  leaf_facts h hA hrs hc
  have h0 : ¬ (hdrW c)[15]?.getD 0 = 0 := by omega
  have hok : edgeOk2 (σOf a39 wA34.S3) a34 a39 6 wA34.S3 dirty0 = true := by decide +kernel
  have hlim : limOk a34 dirty0 = true := by decide +kernel
  have hcv : (a34.dirty ++ dirty0).all (covered (σOf a39 wA34.S3) [] a34 a39) = true := by
    decide +kernel
  have hg : GA c 8 8 (gOf (σOf a39 wA34.S3) (a34.envAt c.k g s.data)) := by
    refine ga_next env_vars hA.p.2 (by decide +kernel)
      (by decide +kernel) (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_)
    · interval_cases j
      · rw [show sv (σOf a39 wA34.S3) (100 + 2 * 7) = .load 2 120 8 by decide +kernel]
        exact cnt_word h hrs hA.fixed hA.p.1 _ (j := 7) (by decide) rfl
    · interval_cases j
      · rw [show sv (σOf a39 wA34.S3) (101 + 2 * 7) = .load 2 112 8 by decide +kernel]
        refine (ptr_word h hrs hA.fixed hA.p.1 _ (j := 7) (by decide) rfl).trans ?_
        congr 1
        simp [SC.aptr, SC.ptr, SC.cnt, areaPtr, h0]
  have hpc : s1.pc = Host.addrOf (c.k + a39.i) := hl.2.2
  exact k _ _ (edgeA h hrs hA hl.1 hpc hok hlim (by decide) hcv rfl rfl hg)

/-- **`.LBB19_34`**: the values' check, the arguments saved; to `a39`. -/
theorem stepA34 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c a34 (PA c 7 7) g s)
    (k : ∀ g s, AtS c a39 (PA c 8 8) g s → Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) Q s :=
  At2.walk hp hA lvA34_walk (retOk_of_at lvA34_at) (allOf_get fun i hi ↦ by
    rw [lvA34_len] at hi
    interval_cases i
    exacts [leafA34_0 h hA k, leafA34_1 h hA k, leafA34_2 h hA k, leafA34_3 h hA k])

end

end ProverX64V3Clmul.Shim.Start
