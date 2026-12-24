module

public import ProverX64V3Clmul.Shim.Start.Eval
public import ProverX64V3Clmul.Shim.Start.Entry

/-!
# `start`'s phase A: the eight `area` checks

From the entry (`entry_at`) through the cuts of `Shim/Start/EntryCuts.lean` to `a39` (`.LBB19_39`,
directive `180`), each check's two sides joined at a cut. The input `InputWith` spells passes every
check: each count is below `2^32`, each nonzero count's pointer nonzero and aligned, the input and
the output nonzero and 8-byte aligned; so every leaf at `.LBB19_2` (`41`) or `.LBB19_135` (`201`),
a failed check, is dead (its conditions contradict those facts).

At a cut of the phase the ghosts `100 + 2 j` and `101 + 2 j` hold area `j`'s count and pointer
(`GA`, the pointer `areaPtr`'s: the dangling `8`, or `1` for the names' bytes, when the count is
`0`), for the areas checked so far.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End

@[expose] public section

/-! ## The input's words -/

/-- The input struct's 24 words, `InputWith`'s. -/
def hdrW (c : SC) : List Nat :=
  [c.pI, c.A.instructions.length, c.pH, c.A.hints.length, c.pA, c.A.armSizes.length,
    c.pNB, (nameBytes c.A.names).length, c.pNL, c.A.names.length, c.pS, c.A.streams.length,
    c.pE, c.A.entries.length, c.pV, c.A.values.length, c.x.adv.mainFrame] ++
    publicInputWords c.x.input ++ [c.x.rho]

/-- Area `j`'s count (word `2 j + 1`). -/
def SC.cnt (c : SC) (j : Nat) : Nat := (hdrW c).getD (2 * j + 1) 0

/-- Area `j`'s pointer (word `2 j`). -/
def SC.ptr (c : SC) (j : Nat) : Nat := (hdrW c).getD (2 * j) 0

/-- Area `j`'s pointer as `start` keeps it: the dangling `1` for the names' bytes (area `3`), `8`
for the others, when the count is `0`. -/
def SC.aptr (c : SC) (j : Nat) : Nat := areaPtr (c.ptr j) (c.cnt j) (if j = 3 then 1 else 8)

/-- **The ghosts of phase A's cuts**: areas `j < kc`' counts, areas `j < kp`' pointers. -/
def GA (c : SC) (kc kp : Nat) (g : Nat → BitVec 64) : Prop :=
  (∀ j < kc, g (100 + 2 * j) = BitVec.ofNat 64 (c.cnt j)) ∧
    ∀ j < kp, g (101 + 2 * j) = BitVec.ofNat 64 (c.aptr j)

/-- **At a cut of phase A**: `SBase` with no block owned, the ghosts `GA`. -/
def PA [Kraken.Labels] (c : SC) (kc kp : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  SBase c [] d ∧ GA c kc kp g

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat_eq0_iff {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n = 0#64) ↔ n = 0 := by
  rw [← BitVec.toNat_inj, toNat_ofNat_lt h]
  simp

theorem lt64_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 :=
  Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) (by decide))

section
variable [Host] {c : SC}

/-- **The input's word `i`** at the entry. -/
theorem hdr_word (h : SHyp c) {i : Nat} (hi : i < 24) :
    wordOf c.m0.dmem (c.inp + BitVec.ofNat 64 (8 * i)) 8 = (hdrW c).getD i 0 := by
  have hl : i < (hdrW c).length := by simp [hdrW, publicInputWords, limbWords]; omega
  have hw := natAt_wordOf (h.input.2.1.2 i hl)
  rw [at'] at hw
  rw [hw, List.getD_eq_getElem _ _ hl]
  rfl

theorem hdr_lt (h : SHyp c) {i : Nat} (hi : i < 24) : (hdrW c).getD i 0 < 2 ^ 64 := by
  rw [← hdr_word h hi]
  exact LibcWitness.wordOf_lt _ _

/-- A region of a cut past the entry: the input at `2`, the output at `3`. -/
theorem base2 {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) (d : MachineData) (ret : BitVec 64) :
    (A.env g d ret).base 2 = c.inp := by
  refine Env.base_eq (n := 192) ?_
  show (A.regions g)[2]? = _
  rw [base_region hrs (by decide)]
  simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  rw [hfx.regs .rsi]
  rfl

theorem base3A {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) (d : MachineData) (ret : BitVec 64) :
    (A.env g d ret).base 3 = c.outp := by
  refine Env.base_eq (n := 32) ?_
  show (A.regions g)[3]? = _
  rw [base_region hrs (by decide)]
  simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  rw [hfx.regs .rdx]
  rfl

/-- **The input's word `i` at a cut**: its bytes are the input's area's, as at the entry. -/
theorem inp_word (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {todo : List HeapBlock} (hb : SBase c todo d)
    (ret : BitVec 64) {i off : Nat} (hi : i < 24) (hoff : off = 8 * i) :
    (A.env g d ret).load 2 off 8 = BitVec.ofNat 64 ((hdrW c).getD i 0) := by
  subst hoff
  rw [load8, base2 hrs hfx, ← hdr_word h hi]
  show BitVec.ofNat 64 (wordOf d.dmem _ 8) = _
  congr 1
  exact wordOf_congr fun t ht ↦ by
    rw [addr_add]
    obtain ⟨hR, hm⟩ := inp_R h (i := 8 * i + t) (by omega)
    exact hb.2.2 _ hR hm

/-- **Area `j`'s checks pass**: its count below `2^32`; a nonzero count's pointer nonzero and, but
for the names' bytes (area `3`), 8-byte aligned. -/
theorem area_ok (h : SHyp c) {j : Nat} (hj : j < 8) :
    c.cnt j < 2 ^ 32 ∧ (c.cnt j ≠ 0 → c.ptr j ≠ 0 ∧ (j ≠ 3 → c.ptr j % 8 = 0)) := by
  obtain ⟨-, -, hI, hH, hA, hNB, hNL, hS, hE, hV⟩ := h.input
  have wa : ∀ {p n : Nat} {ws : List Nat}, WordArea c.R c.m0.dmem p n ws →
      n < 2 ^ 32 ∧ (n ≠ 0 → p ≠ 0 ∧ (j ≠ 3 → p % 8 = 0)) := fun hw ↦
    ⟨hw.1, fun hn ↦ ⟨(hw.2 hn).1, fun _ ↦ (hw.2 hn).2.1⟩⟩
  interval_cases j
  · exact wa hI
  · exact wa hH
  · exact wa hA
  · refine ⟨hNB.1, fun hn ↦ ⟨(hNB.2 fun he ↦ hn ?_).1, fun h3 ↦ absurd rfl h3⟩⟩
    show (nameBytes c.A.names).length = 0
    rw [he]
    rfl
  · exact wa hNL
  · exact wa hS
  · exact wa hE
  · exact wa hV

theorem cnt_lt (h : SHyp c) {j : Nat} (hj : j < 8) : c.cnt j < 2 ^ 64 :=
  lt64_of_lt32 (area_ok h hj).1

theorem ptr_lt (h : SHyp c) {j : Nat} (hj : j < 8) : c.ptr j < 2 ^ 64 := hdr_lt h (by omega)

/-- The facts a dead leaf of area `j`'s check contradicts, as rewrites. -/
theorem area_facts (h : SHyp c) {j : Nat} (hj : j < 8) :
    (BitVec.ofNat 64 (c.cnt j)).toNat = c.cnt j ∧
      ((BitVec.ofNat 64 (c.cnt j) = 0#64) ↔ c.cnt j = 0) ∧
      (BitVec.ofNat 64 (c.ptr j)).toNat = c.ptr j ∧
      ((BitVec.ofNat 64 (c.ptr j) = 0#64) ↔ c.ptr j = 0) ∧ c.cnt j < 2 ^ 32 ∧
      (c.cnt j = 0 ∨ (c.ptr j ≠ 0 ∧ (j ≠ 3 → c.ptr j % 8 = 0))) := by
  obtain ⟨h1, h2⟩ := area_ok h hj
  refine ⟨toNat_ofNat_lt (cnt_lt h hj), ofNat_eq0_iff (cnt_lt h hj), toNat_ofNat_lt (ptr_lt h hj),
    ofNat_eq0_iff (ptr_lt h hj), h1, ?_⟩
  by_cases h0 : c.cnt j = 0
  · exact .inl h0
  · exact .inr (h2 h0)

/-- The words of area `j` at a cut. -/
theorem cnt_word (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {todo : List HeapBlock} (hb : SBase c todo d)
    (ret : BitVec 64) {j off : Nat} (hj : j < 8) (hoff : off = 16 * j + 8) :
    (A.env g d ret).load 2 off 8 = BitVec.ofNat 64 (c.cnt j) :=
  inp_word h hrs hfx hb ret (i := 2 * j + 1) (by omega) (by omega)

theorem ptr_word (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {todo : List HeapBlock} (hb : SBase c todo d)
    (ret : BitVec 64) {j off : Nat} (hj : j < 8) (hoff : off = 16 * j) :
    (A.env g d ret).load 2 off 8 = BitVec.ofNat 64 (c.ptr j) :=
  inp_word h hrs hfx hb ret (i := 2 * j) (by omega) (by omega)

/-! ## Edges -/

theorem env_vars {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData} :
    (A.envAt k g d).vars = g := rfl

/-- **The ghosts at the next cut**: those `σ` leaves are the cut's; the new ones the areas'. -/
theorem ga_next {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64} (henv : env.vars = g)
    {kc kp kc' kp' : Nat} (hga : GA c kc kp g)
    (hcl : ∀ j < kc, sv σ (100 + 2 * j) = .var (100 + 2 * j))
    (hpl : ∀ j < kp, sv σ (101 + 2 * j) = .var (101 + 2 * j))
    (hc : ∀ j, kc ≤ j → j < kc' → (sv σ (100 + 2 * j)).eval env = BitVec.ofNat 64 (c.cnt j))
    (hp : ∀ j, kp ≤ j → j < kp' → (sv σ (101 + 2 * j)).eval env = BitVec.ofNat 64 (c.aptr j)) :
    GA c kc' kp' (gOf σ env) := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hlt : j < kc
    · show (sv σ _).eval env = _
      rw [hcl j hlt]
      show env.vars _ = _
      rw [henv]
      exact hga.1 j hlt
    · exact hc j (by omega) hj
  · by_cases hlt : j < kp
    · show (sv σ _).eval env = _
      rw [hpl j hlt]
      show env.vars _ = _
      rw [henv]
      exact hga.2 j hlt
    · exact hp j (by omega) hj

/-- **An edge of phase A**: a leaf of `A` at `B`, both with the base regions only, writing the
frame or the output's words. -/
theorem edgeA (h : SHyp c) {A B : Cut2} (hrs : A.rs.take 6 = baseRs) {kc kp kc' kp' : Nat}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c A (PA c kc kp) g s) {S : SState}
    {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + B.i)) {σs : List (Nat × Sym)}
    (hok : edgeOk2 σs A B 6 S dirty0 = true) (hlim : limOk A dirty0 = true) (hB6 : B.rs.length ≤ 6)
    (hcv : (A.dirty ++ dirty0).all (covered σs [] A B) = true) (hBal : B.aliases = [])
    (hBbd : B.bounds = []) (hg : GA c kc' kp' (gOf σs (A.envAt c.k g s.data))) :
    AtS c B (PA c kc' kp') (gOf σs (A.envAt c.k g s.data)) s1 :=
  edge_step h hrs hA hA.p.1 hm hpc hok hlim hcv (fresh2_none hB6)
    (fun q hq ↦ by rw [hBal] at hq; cases hq) (fun q hq ↦ by rw [hBbd] at hq; cases hq)
    fun hb _ ↦ ⟨hb, hg⟩

end

end

end ProverX64V3Clmul.Shim.Start
