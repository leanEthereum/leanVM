module

public import X86.Pilot.StackOpenBasis415Defs
public import X86.Pilot.StackOpenBasis281Defs

/-!
# `stack_open::open`'s basis: the claims' rows, directives 479 to 547 (interface)

The asm (claim `c` in RDX at 479; frame 128 the claims' powers, 48 the index's start `2^64 - n_terms + c`, 64
`&a[c] + 8`, 24 `A`'s length, 16 `16 n_terms`, 80 `n_terms`, 96 `n`):

- 479 to 495: `lambda_c` (frame 8 its low word, R15 its high word), frame 56 `c`,
  `eq_part(&frame 688, point, offset, lane_vars..log_n)` (`At496`).
- 496 to 507: frame 72 and 40 `gamma`'s capacity and pointer, RBX its end, RBP its start, R12 frame 48, R13 frame 64;
  its length 64 is nonzero (`At508 c 0`).
- 508 to 524, lane `l`: R12 `c + l n_terms` (the bound check against frame 24 refuted), `a[c + l n_terms] =
  field::mul(lambda_c, gamma[l])` at R13 - 8, R13 `+ 16 n_terms`, RBP `+ 16`; to `At508 c (l + 1)` or `At525 c`.
- 525 to 536: `free(gamma)` (capacity nonzero), frame 64 `+ 16`, frame 48 `+ 1`; the next claim (`At479 (c + 1)`), or
  537 to 546: no ring (730 to 732, `At733`) or the rings' loop (`At547 0`).

The writes go to `A`'s block and the stack, so the cuts carry a base `BaseA` (a state before `A`'s allocation: `FixB`
and the terms there, `Since` it, `A`'s block none there). `aRows m lam c l`: the table with the first `c` claims' rows
and claim `c`'s first `l` lanes (`aRows_zero`, `aRows_full`, `aRows_succ`).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead

@[expose] public section

/-! ## The model -/

/-- Claim `c`'s `lambda`. -/
def lamC [XHost] (m : MachineData) (lam : V) (c : Nat) : V := (lamsOf m lam).getD (nPts m + c) 0

/-- Claim `c`'s lanes: `eq_part(point, offset, lane_vars..log_n)`. -/
def gamC [XHost] (m : MachineData) (c : Nat) : List V :=
  eqPart ((claimsOf m).getD c ⟨0, []⟩).point ((claimsOf m).getD c ⟨0, []⟩).offset (lvOf m) (logN m)

/-- **The table** with the first `c` claims' rows and claim `c`'s first `l` lanes. -/
def aRows [XHost] (m : MachineData) (lam : V) (c l : Nat) : List V :=
  (List.range (ntOf m * 2 ^ 6)).map fun j =>
    if j % ntOf m < c ∨ (j % ntOf m = c ∧ j / ntOf m < l) then
      aClaim (logN m) (lvOf m) (claimsOf m) (lamsOf m lam) (nPts m) (j % ntOf m) (j / ntOf m)
    else 0

theorem ntOf_eq [XHost] (m : MachineData) :
    ntOf m = (claimsOf m).length + 128 * (ringOf m).points.length := by
  rw [claimsOf_len, ringOf_len]; rfl

/-- No lane of claim `c` yet: the rows of the first `c` claims. -/
theorem aRows_zero [XHost] {m : MachineData} (h6 : logN m - lvOf m = 6) (lam : V) (phi : List V) {c : Nat}
    (hc : c ≤ clN m + 1) : aRows m lam c 0 = aOf m lam phi c 0 := by
  unfold aRows aOf aAt
  rw [h6, ← ntOf_eq]
  refine List.map_congr_left fun j _ => ?_
  have hcl := claimsOf_len m
  by_cases h1 : j % ntOf m < c
  · have h2 : j % ntOf m < (claimsOf m).length := by omega
    have hA : j % ntOf m < c ∨ (j % ntOf m = c ∧ j / ntOf m < 0) := .inl h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true h2),
      ite_eq_left_of_eq_true _ _ (eq_true h1), ringOf_len]
  · have h3 : ¬(j % ntOf m < c ∨ (j % ntOf m = c ∧ j / ntOf m < 0)) := fun h =>
      h.elim h1 fun h' => Nat.not_lt_zero _ h'.2
    rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
    by_cases h2 : j % ntOf m < (claimsOf m).length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt_zero _))]

/-- All 64 lanes of claim `c`: the rows of the first `c + 1` claims. -/
theorem aRows_full [XHost] {m : MachineData} (h6 : logN m - lvOf m = 6) (lam : V) (phi : List V) {c : Nat}
    (hc : c < clN m + 1) : aRows m lam c 64 = aOf m lam phi (c + 1) 0 := by
  unfold aRows aOf aAt
  rw [h6, ← ntOf_eq]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  have hcl := claimsOf_len m
  have hnt : 0 < ntOf m := by unfold ntOf; omega
  have hd : j / ntOf m < 64 := (Nat.div_lt_iff_lt_mul hnt).mpr (by rw [Nat.mul_comm]; exact hj')
  by_cases h1 : j % ntOf m < c + 1
  · have h2 : j % ntOf m < (claimsOf m).length := by omega
    have h3 : j % ntOf m < c ∨ (j % ntOf m = c ∧ j / ntOf m < 64) := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_left_of_eq_true _ _ (eq_true h2),
      ite_eq_left_of_eq_true _ _ (eq_true h1), ringOf_len]
  · have h3 : ¬(j % ntOf m < c ∨ (j % ntOf m = c ∧ j / ntOf m < 64)) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
    by_cases h2 : j % ntOf m < (claimsOf m).length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt_zero _))]

/-- **Lane `l` of claim `c`**: entry `c + l n_terms` set. -/
theorem aRows_succ [XHost] {m : MachineData} (lam : V) {c l : Nat} (hc : c < clN m + 1) :
    aRows m lam c (l + 1) = (aRows m lam c l).set (c + l * ntOf m)
      (aClaim (logN m) (lvOf m) (claimsOf m) (lamsOf m lam) (nPts m) c l) := by
  have hnt : c < ntOf m := by unfold ntOf; omega
  apply List.ext_getElem
  · simp [aRows]
  intro j h1 h2
  simp only [aRows, List.length_map, List.length_range] at h1
  rw [List.getElem_set]
  simp only [aRows, List.getElem_map, List.getElem_range]
  have hmod : (c + l * ntOf m) % ntOf m = c := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnt]
  have hdiv : (c + l * ntOf m) / ntOf m = l := by
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hnt, Nat.zero_add]
  by_cases hj : c + l * ntOf m = j
  · subst hj
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    rw [hmod, hdiv]
    simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hj)]
    have hne : ¬(j % ntOf m = c ∧ j / ntOf m = l) := fun ⟨e1, e2⟩ => hj (by
      have := Nat.mod_add_div j (ntOf m); rw [e1, e2] at this; rw [Nat.mul_comm] at this; omega)
    by_cases h3 : j % ntOf m < c ∨ (j % ntOf m = c ∧ j / ntOf m < l)
    · have h4 : j % ntOf m < c ∨ (j % ntOf m = c ∧ j / ntOf m < l + 1) := by omega
      simp only [h3, h4, ite_true]
    · have h4 : ¬(j % ntOf m < c ∨ (j % ntOf m = c ∧ j / ntOf m < l + 1)) := by omega
      simp only [h3, h4, ite_false]

section
variable [XHost] [AllocModel]

/-! ## The base and the cuts -/

/-- **A base of the rows' loop**: a state before `A`'s allocation with `FixB`, the terms (patterns done, no ring) and
their blocks owned; `Since` it; `A`'s block none there. -/
structure BaseA (C : Callees) (K : Nat) (m : MachineData) (lam : V) (phi : List V) (sb st : MachineState) :
    Prop where
  fx : FixB C K m lam phi sb
  terms : TermsAt sb.data.dmem (at' (B m) 304) (tAt m (clN m + 1) 0)
  own : TermsOwn m sb.data.dmem (at' (B m) 304)
  since : Since K m sb st
  aF : ∀ q, InBlk st.data.dmem (at' (B m) 560) 16 q → sb.data.dmem.get? q = none

/-- What the rows' cuts keep of the table: the terms (patterns done, no ring), `A` at frame 560 owned holding
`aRows c l`, `n_terms` at frame 80. -/
structure TabR (m : MachineData) (lam : V) (c l : Nat) (d : DataMem) : Prop where
  terms : TermsAt d (at' (B m) 304) (tAt m (clN m + 1) 0)
  own : TermsOwn m d (at' (B m) 304)
  aV : vecE d (at' (B m) 560) = aRows m lam c l
  aO : OwnV m d (at' (B m) 560) 16
  w80 : word d (at' (B m) 80) = BitVec.ofNat 64 (ntOf m)

/-- The frame words of claim `c`'s rows: 128 the claims' powers, 48 `2^64 - n_terms + c`, 64 `&a[c] + 8`, 24 `A`'s
length, 16 `16 n_terms`, 96 `n`, 56 `c`, 8 `lambda_c`'s low word. -/
structure RowW (m : MachineData) (c : Nat) (d : DataMem) : Prop where
  w128 : word d (at' (B m) 128) = at' (ptrAt d (at' (B m) 1128)) (16 * nPts m)
  w48 : word d (at' (B m) 48) = BitVec.ofNat 64 (2 ^ 64 - ntOf m + c)
  w64 : word d (at' (B m) 64) = at' (ptrAt d (at' (B m) 560)) (16 * c + 8)
  w24 : word d (at' (B m) 24) = BitVec.ofNat 64 (lenAt d (at' (B m) 560))
  w16 : word d (at' (B m) 16) = BitVec.ofNat 64 (16 * ntOf m)
  w96 : word d (at' (B m) 96) = BitVec.ofNat 64 (clN m)
  w56 : word d (at' (B m) 56) = BitVec.ofNat 64 c
  w8 : word d (at' (B m) 8) = word d (at' (ptrAt d (at' (B m) 1128)) (16 * (nPts m + c)))

/-- **Cut 496**, back from `eq_part`: R15 `lambda_c`'s high word, `gamma` (64 lanes) at frame 688 owned. -/
structure At496 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 496)
  fx : FixB C K m lam phi st
  tb : TabR m lam c 0 st.data.dmem
  lt : c < clN m + 1
  rw : RowW m c st.data.dmem
  r15 : reg st.data .r15 = word st.data.dmem (at' (ptrAt st.data.dmem (at' (B m) 1128)) (16 * (nPts m + c) + 8))
  gLen : lenAt st.data.dmem (at' (B m) 688) = 64
  gam : vecE st.data.dmem (at' (B m) 688) = gamC m c
  gO : OwnV m st.data.dmem (at' (B m) 688) 16
  base : ∃ sb, BaseA C K m lam phi sb st ∧
    ∀ q, InBlk st.data.dmem (at' (B m) 688) 16 q → sb.data.dmem.get? q = none

/-- **Cut 508**, lane `l < 64` of claim `c` next: RBP `gamma`'s lane `l`, RBX its end, R12 `2^64 - n_terms + c + l
n_terms` (mod `2^64`), R13 `&a[c + l n_terms] + 8`; frame 72 and 40 `gamma`'s capacity and pointer. -/
structure At508 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c l : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 508)
  fx : FixB C K m lam phi st
  tb : TabR m lam c l st.data.dmem
  lt : c < clN m + 1
  ll : l < 64
  rw : RowW m c st.data.dmem
  r15 : reg st.data .r15 = word st.data.dmem (at' (ptrAt st.data.dmem (at' (B m) 1128)) (16 * (nPts m + c) + 8))
  gLen : lenAt st.data.dmem (at' (B m) 688) = 64
  gam : vecE st.data.dmem (at' (B m) 688) = gamC m c
  gO : OwnV m st.data.dmem (at' (B m) 688) 16
  w72 : word st.data.dmem (at' (B m) 72) = word st.data.dmem (at' (B m) 688)
  w40 : word st.data.dmem (at' (B m) 40) = ptrAt st.data.dmem (at' (B m) 688)
  rbp : reg st.data .rbp = at' (ptrAt st.data.dmem (at' (B m) 688)) (16 * l)
  rbx : reg st.data .rbx = at' (ptrAt st.data.dmem (at' (B m) 688)) 1024
  r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ 64 - ntOf m + c + l * ntOf m)
  r13 : reg st.data .r13 = at' (ptrAt st.data.dmem (at' (B m) 560)) (16 * (c + l * ntOf m) + 8)
  base : ∃ sb, BaseA C K m lam phi sb st ∧
    ∀ q, InBlk st.data.dmem (at' (B m) 688) 16 q → sb.data.dmem.get? q = none

/-- **Cut 525**, claim `c`'s lanes done: `gamma` to free (frame 72 and 40). -/
structure At525 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 525)
  fx : FixB C K m lam phi st
  tb : TabR m lam c 64 st.data.dmem
  lt : c < clN m + 1
  rw : RowW m c st.data.dmem
  gO : OwnV m st.data.dmem (at' (B m) 688) 16
  w72 : word st.data.dmem (at' (B m) 72) = word st.data.dmem (at' (B m) 688)
  w40 : word st.data.dmem (at' (B m) 40) = ptrAt st.data.dmem (at' (B m) 688)
  base : ∃ sb, BaseA C K m lam phi sb st ∧
    ∀ q, InBlk st.data.dmem (at' (B m) 688) 16 q → sb.data.dmem.get? q = none

/-- Cut 479 with a base. -/
def At479B (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop :=
  At479 C K k m lam phi c st ∧ ∃ sb, BaseA C K m lam phi sb st

/-! ## The steps -/

/-- **`eq_part(point, offset, lane_vars..log_n)`** and `lambda_c`. -/
def H479 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At479B C K k m lam phi c st → Eventually stepX (At496 C K k m lam phi c) st

/-- **Into the lanes' loop** (`gamma`'s length 64). -/
def H496 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At496 C K k m lam phi c st → Eventually stepX (At508 C K k m lam phi c 0) st

/-- **A lane**: `a[c + l n_terms] = lambda_c gamma[l]`. -/
def H508 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c l st, At508 C K k m lam phi c l st →
    Eventually stepX (fun st' => At508 C K k m lam phi c (l + 1) st' ∨ At525 C K k m lam phi c st') st

/-- **`free(gamma)`**, the next claim or the rings or cut 733. -/
def H525 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At525 C K k m lam phi c st →
    Eventually stepX (fun st' => At479B C K k m lam phi (c + 1) st' ∨ At547 C K k m lam phi 0 st' ∨
      At733 C K k m lam phi st') st

/-! ## The composition -/

/-- **A claim's rows from the steps.** -/
theorem b479B {C : Callees} {K k : Nat} (h479 : H479 C K k) (h496 : H496 C K k) (h508 : H508 C K k)
    (h525 : H525 C K k) {m : MachineData} (hpre : Pre C K m) {lam : V} {phi : List V} {c : Nat} {st : MachineState}
    (a : At479B C K k m lam phi c st) :
    Eventually stepX (fun st' => At479B C K k m lam phi (c + 1) st' ∨ At547 C K k m lam phi 0 st' ∨
      At733 C K k m lam phi st') st := by
  refine Eventually.bind (h479 m hpre lam phi c st a) fun st1 a1 => ?_
  refine Eventually.bind (h496 m hpre lam phi c st1 a1) fun st2 a2 => ?_
  have lanes : Eventually stepX (At525 C K k m lam phi c) st2 := by
    refine Sym.loop (I := fun n s => ∃ l, At508 C K k m lam phi c l s ∧ n = 64 - l) (fun n s hs => ?_)
      ⟨0, a2, rfl⟩
    obtain ⟨l, a3, rfl⟩ := hs
    have hl := a3.ll
    refine (h508 m hpre lam phi c l s a3).mono fun s' h => ?_
    rcases h with h | h
    · exact .inr ⟨64 - (l + 1), by omega, l + 1, h, rfl⟩
    · exact .inl h
  exact Eventually.bind lanes fun st3 a3 => h525 m hpre lam phi c st3 a3

end

end

end X86.Pilot.StackOpenBasis
