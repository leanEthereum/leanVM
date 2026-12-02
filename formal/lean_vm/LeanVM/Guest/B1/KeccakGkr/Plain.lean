/-
  LeanVM.Guest.B1.KeccakGkr.Plain

  B1 of `keccak_plain_rounds`: its two specializations compute plain sumcheck rounds of degree
  two, each after its grind, on the carried sponge.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.Interface
public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.B1.KeccakGkr.Lib
public import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.B1.Tables.Basic

/-!
# `keccak_plain_rounds`

`keccak_plain_rounds(fs0..fs4, p0, p1, cursor, value, point, tabs, n, k0)`: its
specializations `__L6_L0` (`fn% «keccak_plain_rounds__L6_L0»`) and `__L4_L1` (`fn%
«keccak_plain_rounds__L4_L1»`) copy the capacity (and with `k0 = 1` the waiting word's two cells),
run `n` rounds and return the last capacity, the cursor `·g^(3n)` and the claim. Round `i`
(`plainRound k0 i`, the template `plainRoundT`): `c₀`, `c₂` read and packed by `fs_next`, the
nonce read and packed with `DS_POW_NONCE` (`fs_absorb_nonce`), one `KECCAK` atom on the waiting
scalars' rate cells (two zero cells unless four scalars wait) and the capacity, `grind_check` of
`grindBits2 = 1` bit inlined on its output `1` (`gcInlineT`), the challenge stored at
`point[i]`, the claim `c₀ + c·((claim + c₂) + c·c₂)`. Round `i`'s permutation writes from
`plainO i = 27 + 93i`. The bodies are `plainBody k0 n` by kernel evaluation (`stmtsEqb_sound`),
and compute `plainRun` with its grinds passing (`plain_sound`) wherever `grind_check` of one bit
is sound (`GcSoundOn`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Atoms -/

theorem fsNextT_atoms (cu : V) (off b : ℕ) : AllAtoms (fsNextT cu off b) := by
  intro s hs
  simp only [fsNextT, fsPackT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem fsNonceT_atoms (cu : V) (off b : ℕ) : AllAtoms (fsNonceT cu off b) := by
  intro s hs
  simp only [fsNonceT, fsPackT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem allAtoms_renameList' (r : V → V) : ∀ {ss : List Stmt}, AllAtoms ss →
    AllAtoms (Stmt.renameList r ss)
  | [], _ => by simp [Stmt.renameList, AllAtoms]
  | s :: ss, h => by
    obtain ⟨a, rfl⟩ := h s (by simp)
    exact allAtoms_cons (allAtoms_renameList' r (ss := ss) fun t ht ↦ h t (by simp [ht]))

/-- `grind_check` inlined is atoms, at the grinds of the Keccak reduction. -/
theorem gcInlineT_atoms' {b : ℕ} (hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6) (o : ℕ) (w tabs : V) :
    AllAtoms (gcInlineT b o w tabs) := by
  refine allAtoms_renameList' _ (allAtoms_of_all ?_)
  rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel

/-! ## A round -/

/-- One plain round at index `i`: `c₀` read into `a`, `c₂` into `a + 3` (`fs_next`), the nonce
into `a + 6` (`fs_absorb_nonce`'s pack), the statements `mid` (constants), the `KECCAK` atom on
`ins` writing `o .. o + 12`, `grind_check` of one bit on its output `o + 1` (its own values
`o + 13 .. o + 76`), then the claim from `vIn`: `o + 77 = vIn + c₂`, the challenge `o` stored at
`pt[i]`, `o + 81 = c₀ + c·(o + 77 + c·c₂)`. -/
def plainRoundT (cur pt vIn tabs : V) (ins : List V) (mid : List Stmt) (i a o : ℕ) : List Stmt :=
  fsNextT cur (3 * i) a ++ fsNextT cur (3 * i + 1) (a + 3) ++ fsNonceT cur (3 * i + 2) (a + 6) ++
    mid ++ [keccakA ins ((List.range 13).map fun k ↦ .n (o + k))] ++
    gcInlineT 1 (o + 13) (.n (o + 1)) tabs ++
    [.atom (.add (.n (o + 77)) vIn (.n (a + 3))), .atom (.load (.n o) pt i),
      .atom (.mul (.n (o + 78)) (.n o) (.n (a + 3))),
      .atom (.add (.n (o + 79)) (.n (o + 77)) (.n (o + 78))),
      .atom (.mul (.n (o + 80)) (.n o) (.n (o + 79))),
      .atom (.add (.n (o + 81)) (.n a) (.n (o + 80)))]

/-- What a round's statements ask of a valuation, where `grind_check` is sound. -/
structure PlainRoundOk (rd : Reader) (σ : Val) (cur pt vIn : V) (ins : List V) (i a o : ℕ) :
    Prop where
  ld0 : LoadHolds rd (σ cur) (3 * i) (σ (.n a))
  pk0 : FsPackOk σ (.n a) (a + 1) dsObserve
  ld2 : LoadHolds rd (σ cur) (3 * i + 1) (σ (.n (a + 3)))
  pk2 : FsPackOk σ (.n (a + 3)) (a + 3 + 1) dsObserve
  ldn : LoadHolds rd (σ cur) (3 * i + 2) (σ (.n (a + 6)))
  pkn : FsPackOk σ (.n (a + 6)) (a + 6 + 1) dsPowNonce
  kc : (Atom.keccak ins ((List.range 13).map fun k ↦ .n (o + k)) false false).Holds rd σ
  pow : ((σ (.n (o + 1))).limb 0).lane.toNat % 2 ^ 1 = 0
  st : LoadHolds rd (σ pt) i (σ (.n o))
  v : σ (.n (o + 81)) =
    σ (.n a) + σ (.n o) * ((σ vIn + σ (.n (a + 3))) + σ (.n o) * σ (.n (a + 3)))

theorem holds_plainRoundT {cur pt vIn tabs : V} {ins : List V} {mid : List Stmt} {i a o : ℕ}
    (hG : GcSoundOn rd 1) (ht : WinTabs rd (σ tabs))
    {kret : List E → Prop} (hmid : Stmt.noRetList mid = true) {next : Prop}
    (h : Stmt.HoldsList C rd σ (plainRoundT cur pt vIn tabs ins mid i a o) next kret) :
    (PlainRoundOk rd σ cur pt vIn ins i a o ∧ Stmt.HoldsList C rd σ mid True kret) ∧ next := by
  simp only [plainRoundT, holdsList_append, holds_fsNextT, holds_fsNonceT] at h
  obtain ⟨⟨l0, p0⟩, ⟨l2, p2⟩, ⟨ln, pn⟩, h⟩ := h
  obtain ⟨hm, h⟩ := (holdsList_noRet mid hmid _ _).mp h
  simp only [keccakA, Stmt.HoldsList, Stmt.Holds] at h
  obtain ⟨kc, h⟩ := h
  obtain ⟨pow, h⟩ := hG ht h
  simp only [Atom.Holds] at h
  obtain ⟨e77, st, e78, e79, e80, e81, hn⟩ := h
  refine ⟨⟨⟨l0, p0, l2, p2, ln, pn, kc, pow, st, ?_⟩, hm⟩, hn⟩
  rw [e81, e80, e79, e78, e77]

/-! ## A round on the carried sponge -/

theorem range13_map (f : ℕ → V) :
    (List.range 13).map f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12] :=
  rfl

/-- The nonce's two cells are its rate cells with the tag `DS_POW_NONCE`. -/
theorem fsNonce_scalar {b : ℕ} (h : FsPackOk σ (.n b) (b + 1) dsPowNonce) :
    (σ (.n (b + 1)), σ (.n (b + 2))) = Keccak.scalarCells (σ (.n b)) dsPowNonce :=
  fsPackT_cells h

/-- **A round with nothing waiting**: the atom reads `c₀`'s, `c₂`'s and the nonce's rate cells,
two zero cells and the capacity; the grind passes and its challenge and sponge are the output
`o` and the outputs `o + 8 ..`. -/
theorem plain_round_sq0 {cur pt vIn : V} {capV : List V} {i a o : ℕ}
    (h : PlainRoundOk rd σ cur pt vIn ([.n (a + 1), .n (a + 2), .n (a + 4), .n (a + 5), .n (a + 7),
      .n (a + 8), .n (a + 9), .n (a + 10)] ++ capV) i a o)
    (hz9 : σ (.n (a + 9)) = 0) (hz10 : σ (.n (a + 10)) = 0) :
    ((⟨capV.map σ, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3))] dsObserve).GrindOk grindBits2
        (σ (.n (a + 6))) ∧
      ((⟨capV.map σ, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3))] dsObserve).grindSqueeze
        grindBits2 (σ (.n (a + 6))) = (σ (.n o),
          ⟨[σ (.n (o + 8)), σ (.n (o + 9)), σ (.n (o + 10)), σ (.n (o + 11)), σ (.n (o + 12))], []⟩) := by
  have s0 := fsNext_scalar h.pk0
  have s2 := fsNext_scalar h.pk2
  have sn := fsNonce_scalar h.pkn
  have habs : (⟨capV.map σ, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3))] dsObserve =
      ⟨capV.map σ, [(σ (.n a), dsObserve), (σ (.n (a + 3)), dsObserve)]⟩ := rfl
  rw [habs]
  refine grind_atom (by rw [grindBits2_eq]; decide) (by simp [rateScalars]) h.kc ?_
    (by rw [grindBits2_eq]; exact h.pow)
  dsimp only [List.cons_append, List.nil_append]
  rw [rateOf_three, ← s0, ← s2, ← sn]
  simp only [List.map_cons, hz9, hz10]
  rfl

/-- **A round with one scalar `w` waiting**, its rate cells `p0`, `p1`: the atom reads them,
`c₀`'s, `c₂`'s and the nonce's rate cells and the capacity. -/
theorem plain_round_sq1 {cur pt vIn p0 p1 : V} {capV : List V} {i a o : ℕ} {w : E}
    (h : PlainRoundOk rd σ cur pt vIn ([p0, p1, .n (a + 1), .n (a + 2), .n (a + 4), .n (a + 5),
      .n (a + 7), .n (a + 8)] ++ capV) i a o)
    (hp : (σ p0, σ p1) = Keccak.scalarCells w dsObserve) :
    ((⟨capV.map σ, [(w, dsObserve)]⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3))]
        dsObserve).GrindOk grindBits2 (σ (.n (a + 6))) ∧
      ((⟨capV.map σ, [(w, dsObserve)]⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3))]
        dsObserve).grindSqueeze grindBits2 (σ (.n (a + 6))) = (σ (.n o),
          ⟨[σ (.n (o + 8)), σ (.n (o + 9)), σ (.n (o + 10)), σ (.n (o + 11)), σ (.n (o + 12))], []⟩) := by
  have s0 := fsNext_scalar h.pk0
  have s2 := fsNext_scalar h.pk2
  have sn := fsNonce_scalar h.pkn
  have habs : (⟨capV.map σ, [(w, dsObserve)]⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3))]
      dsObserve = ⟨capV.map σ, [(w, dsObserve), (σ (.n a), dsObserve), (σ (.n (a + 3)), dsObserve)]⟩ :=
    rfl
  rw [habs]
  refine grind_atom (by rw [grindBits2_eq]; decide) (by simp [rateScalars]) h.kc ?_
    (by rw [grindBits2_eq]; exact h.pow)
  dsimp only [List.cons_append, List.nil_append]
  rw [rateOf_four, ← hp, ← s0, ← s2, ← sn]
  rfl

/-- `plainRun`'s first round, from the facts of its grind. -/
theorem plainRun_step {c0 c2 n v v' ch : E} {s : Fs} {cap' : List E} {rest : List (E × E × E)}
    (hsq : (s.absorbAll [c0, c2] dsObserve).grindSqueeze grindBits2 n = (ch, ⟨cap', []⟩))
    (hv : c0 + ch * ((v + c2) + ch * c2) = v') :
    plainRun ((c0, c2, n) :: rest) v s =
      (ch :: (plainRun rest v' ⟨cap', []⟩).1, (plainRun rest v' ⟨cap', []⟩).2) := by
  simp only [plainRun]
  rw [hsq]
  simp only [hv]

/-! ## The body -/

/-- The capacity cells from `b`. -/
def capV (b : ℕ) : List V := [.n b, .n (b + 1), .n (b + 2), .n (b + 3), .n (b + 4)]

/-- Round `i`'s permutation outputs (the challenge first). -/
def plainO (i : ℕ) : ℕ := 27 + 93 * i

/-- Round `i`'s first value, `c₀`: the first round after a waiting word's two copied cells starts
two values on. -/
def plainA (k i : ℕ) : ℕ := if k = 1 ∧ i = 0 then 18 else 16 + 93 * i

/-- The capacity round `i` reads. -/
def plainCap (i : ℕ) : List V := if i = 0 then capV 11 else capV (plainO (i - 1) + 8)

/-- The claim round `i` reads. -/
def plainVIn (i : ℕ) : V := if i = 0 then .n 8 else .n (plainO (i - 1) + 81)

/-- The cells round `i`'s permutation reads: the waiting word's (copied to `16`, `17`), or two
zero cells after the nonce's. -/
def plainIns (k i : ℕ) : List V :=
  if k = 1 ∧ i = 0 then [.n 16, .n 17, .n 19, .n 20, .n 22, .n 23, .n 25, .n 26] ++ capV 11
  else [.n (plainA k i + 1), .n (plainA k i + 2), .n (plainA k i + 4), .n (plainA k i + 5),
    .n (plainA k i + 7), .n (plainA k i + 8), .n (plainA k i + 9), .n (plainA k i + 10)] ++
      plainCap i

/-- The zero cells round `i` sets, unless four scalars wait. -/
def plainMid (k i : ℕ) : List Stmt :=
  if k = 1 ∧ i = 0 then []
  else [.atom (.const (.n (plainA k i + 9)) (word 0 0)),
    .atom (.const (.n (plainA k i + 10)) (word 0 0))]

/-- Round `i`. -/
def plainRound (k i : ℕ) : List Stmt :=
  plainRoundT (.n 7) (.n 9) (plainVIn i) (.n 10) (plainIns k i) (plainMid k i) i (plainA k i)
    (plainO i)

/-- The head: the capacity copied (`fs_cap`), and the waiting word's cells. -/
def plainHead (k : ℕ) : List Stmt :=
  ((List.range 5).map fun j ↦ .atom (.copy (.n (11 + j)) (.n j))) ++
    (if k = 1 then [.atom (.copy (.n 16) (.n 5)), .atom (.copy (.n 17) (.n 6))] else [])

/-- The first value after the rounds. -/
def plainTl (n : ℕ) : ℕ := 16 + 93 * n

/-- The tail: the last capacity, the cursor `·g^(3n)` and the claim copied for the return. -/
def plainTail (n : ℕ) : List Stmt :=
  ((List.range 5).map fun j ↦ .atom (.copy (.n (plainTl n + j)) (.n (plainO (n - 1) + 8 + j)))) ++
    [.atom (.const (.n (plainTl n + 5)) (word (2 ^ (3 * n)) 0)),
      .atom (.mul (.n (plainTl n + 6)) (.n 7) (.n (plainTl n + 5))),
      .atom (.copy (.n (plainTl n + 7)) (.n (plainTl n + 6))),
      .atom (.copy (.n (plainTl n + 8)) (.n (plainO (n - 1) + 81)))]

/-- The values returned. -/
def plainRets (n : ℕ) : List V :=
  ((List.range 5).map fun j ↦ .n (plainTl n + j)) ++ [.n (plainTl n + 7), .n (plainTl n + 8)]

/-- The statements before the `ret`. -/
def plainPre (k n : ℕ) : List Stmt :=
  plainHead k ++ ((List.range n).map (plainRound k)).flatten ++ plainTail n

/-- `keccak_plain_rounds__L{n}_L{k}`'s body. -/
def plainBody (k n : ℕ) : List Stmt := plainPre k n ++ [.ret (plainRets n)]

/-- Its parameters. -/
def plainParams : List V := (List.range 11).map V.n

theorem plainMid_atoms (k i : ℕ) : AllAtoms (plainMid k i) := by
  unfold plainMid
  split
  · exact allAtoms_nil
  · exact allAtoms_cons (allAtoms_cons allAtoms_nil)

theorem plainRound_atoms (k i : ℕ) : AllAtoms (plainRound k i) := by
  unfold plainRound plainRoundT
  refine allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append
    (allAtoms_append (fsNextT_atoms _ _ _) (fsNextT_atoms _ _ _)) (fsNonceT_atoms _ _ _))
    (plainMid_atoms k i)) ?_) (gcInlineT_atoms' (by omega) _ _ _)) ?_ <;>
  · intro s hs
    simp only [keccakA, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem plainPre_atoms (k n : ℕ) : AllAtoms (plainPre k n) := by
  unfold plainPre plainHead plainTail
  refine allAtoms_append (allAtoms_append (allAtoms_append ?_ ?_)
    (allAtoms_map_flatten fun i _ ↦ plainRound_atoms k i)) (allAtoms_append ?_ ?_)
  · intro s hs
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
    exact ⟨_, rfl⟩
  · split
    · exact allAtoms_cons (allAtoms_cons allAtoms_nil)
    · exact allAtoms_nil
  · intro s hs
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
    exact ⟨_, rfl⟩
  · exact allAtoms_cons (allAtoms_cons (allAtoms_cons (allAtoms_cons allAtoms_nil)))

/-! ## The rounds chained -/

/-- Round `q`'s words: `c₀`, `c₂`, the nonce. -/
def plainMsg (σ : Val) (k q : ℕ) : E × E × E :=
  (σ (.n (plainA k q)), σ (.n (plainA k q + 3)), σ (.n (plainA k q + 6)))

theorem grindsOk_cons {bits : ℕ} {m : List E} {n : E} {rest : List (List E × E)} {s : Fs} :
    GrindsOk bits ((m, n) :: rest) s ↔ (s.absorbAll m dsObserve).GrindOk bits n ∧
      GrindsOk bits rest ((s.absorbAll m dsObserve).grindSqueeze bits n).2 := Iff.rfl

theorem plainCap_succ (q : ℕ) : plainCap (q + 1) = capV (plainO q + 8) := by simp [plainCap]

theorem plainVIn_succ (q : ℕ) : plainVIn (q + 1) = .n (plainO q + 81) := by simp [plainVIn]

/-- **The uniform rounds chained**: rounds `k ..< k + m`, none of them the round after a
waiting word, run `plainRun` with their grinds passing from round `k`'s claim and capacity to
round `k + m`'s, their challenges the permutations' outputs `plainO q`. -/
theorem plain_chain {k0 N : ℕ}
    (R : ∀ q < N, PlainRoundOk rd σ (.n 7) (.n 9) (plainVIn q) (plainIns k0 q) q (plainA k0 q)
      (plainO q))
    (Z : ∀ q < N, ¬(k0 = 1 ∧ q = 0) → σ (.n (plainA k0 q + 9)) = 0 ∧
      σ (.n (plainA k0 q + 10)) = 0) :
    ∀ m k, k + m ≤ N → ¬(k0 = 1 ∧ k = 0) →
      GrindsOk grindBits2 (grinds2 ((List.range' k m).map (plainMsg σ k0)))
          ⟨(plainCap k).map σ, []⟩ ∧
        plainRun ((List.range' k m).map (plainMsg σ k0)) (σ (plainVIn k)) ⟨(plainCap k).map σ, []⟩ =
          ((List.range' k m).map fun q ↦ σ (.n (plainO q)), σ (plainVIn (k + m)),
            ⟨(plainCap (k + m)).map σ, []⟩)
  | 0, k, _, _ => ⟨trivial, rfl⟩
  | m + 1, k, hle, hk => by
    have r := R k (by omega)
    have hz := Z k (by omega) hk
    have hins : plainIns k0 k = [.n (plainA k0 k + 1), .n (plainA k0 k + 2), .n (plainA k0 k + 4),
        .n (plainA k0 k + 5), .n (plainA k0 k + 7), .n (plainA k0 k + 8), .n (plainA k0 k + 9),
        .n (plainA k0 k + 10)] ++ plainCap k := by simp [plainIns, hk]
    rw [hins] at r
    obtain ⟨hok, hsq⟩ := plain_round_sq0 r hz.1 hz.2
    have ih := plain_chain R Z m (k + 1) (by omega) (by omega)
    rw [plainCap_succ] at ih
    have hcap : (capV (plainO k + 8)).map σ = [σ (.n (plainO k + 8)), σ (.n (plainO k + 9)),
        σ (.n (plainO k + 10)), σ (.n (plainO k + 11)), σ (.n (plainO k + 12))] := by
      simp [capV, Nat.add_assoc]
    rw [hcap] at ih
    have hv := r.v
    rw [show σ (.n (plainO k + 81)) = σ (plainVIn (k + 1)) by rw [plainVIn_succ]] at hv
    simp only [List.range'_succ, List.map_cons, plainMsg, grinds2]
    refine ⟨⟨hok, ?_⟩, ?_⟩
    · rw [hsq]
      exact ih.1
    · rw [plainRun_step hsq hv.symm, ih.2, show k + 1 + m = k + (m + 1) by omega]

/-! ## Soundness -/

theorem readsAt_triples {p : E} {f : ℕ → E × E × E} : ∀ n : ℕ,
    (∀ q < n, LoadHolds rd p (3 * q) (f q).1 ∧ LoadHolds rd p (3 * q + 1) (f q).2.1 ∧
      LoadHolds rd p (3 * q + 2) (f q).2.2) →
    ReadsAt rd p (((List.range n).map f).flatMap fun m ↦ [m.1, m.2.1, m.2.2])
  | 0, _ => readsAt_nil _ _
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.flatMap_append, readsAt_append]
    refine ⟨readsAt_triples n fun q hq ↦ h q (by omega), ?_⟩
    have hl : (((List.range n).map f).flatMap fun m ↦ [m.1, m.2.1, m.2.2]).length = 3 * n := by
      clear h
      induction n with
      | zero => rfl
      | succ n ih => simp [List.range_succ, List.flatMap_append, ih]; ring
    rw [hl, readsAt_gen_pow_mul]
    intro k hk
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_cons, List.length_nil] at hk ⊢
    interval_cases k
    · exact (h n (by omega)).1
    · exact (h n (by omega)).2.1
    · exact (h n (by omega)).2.2

theorem readsAt_map_range' {p : E} {n : ℕ} {f : ℕ → E}
    (h : ∀ q < n, LoadHolds rd p q (f q)) : ReadsAt rd p ((List.range n).map f) := by
  intro k hk
  simp only [List.length_map, List.length_range] at hk
  simpa using h k hk

/-- **`keccak_plain_rounds` is sound**, for a body that is the template, wherever `grind_check`
of one bit is sound. -/
theorem plain_sound {P : Program} {name : String} {fn : Fn} (hf : P.find? name = some fn)
    (hp : fn.params = plainParams) {k n : ℕ} (hk : k < 2) (hn : 1 ≤ n) (hn6 : n ≤ 6)
    (hb : fn.body = plainBody k n) {rd : Reader} (hG : GcSoundOn rd 1) {args rets : List E}
    (h : P.Rel rd name args rets) : MeaningPlainRounds n k rd args rets := by
  rw [rel_iff_sem hf, hb, hp, plainBody] at h
  obtain ⟨σ, rfl, h⟩ := h
  rw [holdsList_append, holdsList_atoms (plainPre_atoms k n)] at h
  obtain ⟨H, hret⟩ := h
  simp only [Stmt.HoldsList, Stmt.Holds] at hret
  simp only [plainParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, MeaningPlainRounds]
  intro ht
  have Hm : ∀ l : List Stmt, (∀ s ∈ l, s ∈ plainPre k n) → ∀ a, Stmt.atom a ∈ l → a.Holds rd σ :=
    fun l hl a ha ↦ H a (hl _ ha)
  have Hhead : ∀ a, Stmt.atom a ∈ plainHead k → a.Holds rd σ :=
    Hm _ (fun s hs ↦ by simp only [plainPre, List.mem_append]; exact Or.inl (Or.inl hs))
  have Htail : ∀ a, Stmt.atom a ∈ plainTail n → a.Holds rd σ :=
    Hm _ (fun s hs ↦ by simp only [plainPre, List.mem_append]; exact Or.inr hs)
  have R : ∀ q < n, PlainRoundOk rd σ (.n 7) (.n 9) (plainVIn q) (plainIns k q) q (plainA k q)
      (plainO q) ∧ Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (plainMid k q) True (fun _ ↦ False) := by
    intro q hq
    have Hq : ∀ a, Stmt.atom a ∈ plainRound k q → a.Holds rd σ := Hm _ (fun s hs ↦ by
      simp only [plainPre, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨_, ⟨q, hq, rfl⟩, hs⟩))
    have hq' := (holdsList_atoms (C := fun _ _ _ ↦ True) (plainRound_atoms k q) True
      (fun _ ↦ False)).2 ⟨Hq, trivial⟩
    exact (holds_plainRoundT hG ht (by unfold plainMid; split <;> rfl) hq').1
  have Z : ∀ q < n, ¬(k = 1 ∧ q = 0) → σ (.n (plainA k q + 9)) = 0 ∧
      σ (.n (plainA k q + 10)) = 0 := by
    intro q hq hkq
    have hm := (R q hq).2
    simp only [plainMid, hkq, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at hm
    exact ⟨by rw [hm.1, word_zero], by rw [hm.2.1, word_zero]⟩
  have hcopy : ∀ j < 5, σ (.n (11 + j)) = σ (.n j) := fun j hj ↦
    Hhead (.copy (.n (11 + j)) (.n j)) (by
      simp only [plainHead, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨j, hj, rfl⟩)
  have hcap0 : (plainCap 0).map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)] := by
    simp only [plainCap, ↓reduceIte, capV, List.map_cons, List.map_nil]
    rw [hcopy 0 (by omega), hcopy 1 (by omega), hcopy 2 (by omega), hcopy 3 (by omega),
      hcopy 4 (by omega)]
  -- The rounds.
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hrun : ∀ w : E, (k = 1 → (σ (.n 5), σ (.n 6)) = Keccak.scalarCells w dsObserve) →
      GrindsOk grindBits2 (grinds2 ((List.range (n' + 1)).map (plainMsg σ k)))
          (plainStart k [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)] w) ∧
        plainRun ((List.range (n' + 1)).map (plainMsg σ k)) (σ (.n 8))
          (plainStart k [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)] w) =
          ((List.range (n' + 1)).map fun q ↦ σ (.n (plainO q)), σ (plainVIn (n' + 1)),
            ⟨(plainCap (n' + 1)).map σ, []⟩) := by
    intro w hw
    rw [List.range_eq_range']
    interval_cases k
    · have c := plain_chain (fun q hq ↦ (R q hq).1) Z (n' + 1) 0 (by omega) (by omega)
      simp only [plainStart, show ¬ (0 : ℕ) = 1 by decide, ↓reduceIte, ← hcap0]
      simpa [plainVIn] using c
    · -- Round `0` reads the waiting word, the others are uniform.
      have r := (R 0 (by omega)).1
      have h16 : σ (.n 16) = σ (.n 5) := Hhead (.copy (.n 16) (.n 5)) (by simp [plainHead])
      have h17 : σ (.n 17) = σ (.n 6) := Hhead (.copy (.n 17) (.n 6)) (by simp [plainHead])
      have hp : (σ (.n 16), σ (.n 17)) = Keccak.scalarCells w dsObserve := by
        rw [h16, h17]; exact hw rfl
      simp only [plainIns, plainA, plainVIn, and_self, ↓reduceIte] at r
      obtain ⟨hok, hsq⟩ := plain_round_sq1 (a := 18) (o := 27) r hp
      have c := plain_chain (fun q hq ↦ (R q hq).1) Z n' 1 (by omega) (by omega)
      rw [plainCap_succ] at c
      have hcap : (capV (plainO 0 + 8)).map σ = [σ (.n (27 + 8)), σ (.n (27 + 9)),
          σ (.n (27 + 10)), σ (.n (27 + 11)), σ (.n (27 + 12))] := by
        simp [capV, plainO]
      rw [hcap] at c
      have hv := r.v
      rw [show σ (.n (plainO 0 + 81)) = σ (plainVIn 1) by simp [plainVIn]] at hv
      have hcap11 : (capV 11).map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)] := by
        rw [← hcap0]; rfl
      rw [hcap11] at hok hsq
      simp only [List.range'_succ, List.map_cons, plainStart, ↓reduceIte, grinds2]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa [plainMsg, plainA] using hok
      · simp only [plainMsg, plainA, and_self, ↓reduceIte]
        rw [hsq]
        simpa [grinds2] using c.1
      · simp only [plainMsg, plainA, and_self, ↓reduceIte]
        rw [plainRun_step hsq hv.symm, c.2, show 1 + n' = n' + 1 by omega]
        rfl
  refine ⟨(List.range (n' + 1)).map (plainMsg σ k), by simp, ?_, fun w hw ↦ ?_⟩
  · exact readsAt_triples (n' + 1) fun q hq ↦
      ⟨(R q hq).1.ld0, (R q hq).1.ld2, (R q hq).1.ldn⟩
  · obtain ⟨hg, hr⟩ := hrun w hw
    refine ⟨hg, ?_⟩
    simp only [hr]
    refine ⟨readsAt_map_range' fun q hq ↦ (R q hq).1.st, ?_⟩
    rw [← hret]
    simp only [plainTail, Nat.add_sub_cancel, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at Htail
    have t : ∀ j < 5, σ (.n (plainTl (n' + 1) + j)) = σ (.n (plainO n' + 8 + j)) := fun j hj ↦
      Htail (.copy (.n (plainTl (n' + 1) + j)) (.n (plainO n' + 8 + j))) (Or.inl ⟨j, hj, rfl⟩)
    have c5 : σ (.n (plainTl (n' + 1) + 5)) = word (2 ^ (3 * (n' + 1))) 0 :=
      Htail (.const (.n (plainTl (n' + 1) + 5)) (word (2 ^ (3 * (n' + 1))) 0))
        (Or.inr (Or.inl rfl))
    have m6 : σ (.n (plainTl (n' + 1) + 6)) = σ (.n 7) * σ (.n (plainTl (n' + 1) + 5)) :=
      Htail (.mul (.n (plainTl (n' + 1) + 6)) (.n 7) (.n (plainTl (n' + 1) + 5)))
        (Or.inr (Or.inr (Or.inl rfl)))
    have c7 : σ (.n (plainTl (n' + 1) + 7)) = σ (.n (plainTl (n' + 1) + 6)) :=
      Htail (.copy (.n (plainTl (n' + 1) + 7)) (.n (plainTl (n' + 1) + 6)))
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have c8 : σ (.n (plainTl (n' + 1) + 8)) = σ (.n (plainO n' + 81)) :=
      Htail (.copy (.n (plainTl (n' + 1) + 8)) (.n (plainO n' + 81)))
        (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    simp only [plainRets, plainCap_succ, plainVIn_succ, capV, List.map_cons, List.map_nil,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append]
    rw [c8, c7, m6, c5, word_two_pow (by omega), t 0 (by omega), t 1 (by omega), t 2 (by omega),
      t 3 (by omega), t 4 (by omega)]

/-- **A `keccak_plain_rounds` call's returned cursor**, on any reader, for a body that is the
template: its cursor argument `·g^(3n)` (the tail's statements). -/
theorem plain_retCur {P : Program} {name : String} {fn : Fn} (hf : P.find? name = some fn)
    (hp : fn.params = plainParams) {k n : ℕ} (hn : 1 ≤ n) (hn6 : n ≤ 6)
    (hb : fn.body = plainBody k n) {rd : Reader} {args rets : List E}
    (h : P.Rel rd name args rets) : rets.getD 5 0 = args.getD 7 0 * gen ^ (3 * n) := by
  rw [rel_iff_sem hf, hb, hp, plainBody] at h
  obtain ⟨σ, rfl, h⟩ := h
  rw [holdsList_append, holdsList_atoms (plainPre_atoms k n)] at h
  obtain ⟨H, hret⟩ := h
  simp only [Stmt.HoldsList, Stmt.Holds] at hret
  have Htail : ∀ a, Stmt.atom a ∈ plainTail n → a.Holds rd σ := fun a ha ↦
    H a (by simp only [plainPre, List.mem_append]; exact Or.inr ha)
  simp only [plainTail, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at Htail
  have c5 : σ (.n (plainTl n + 5)) = word (2 ^ (3 * n)) 0 :=
    Htail (.const (.n (plainTl n + 5)) (word (2 ^ (3 * n)) 0)) (Or.inr (Or.inl rfl))
  have m6 : σ (.n (plainTl n + 6)) = σ (.n 7) * σ (.n (plainTl n + 5)) :=
    Htail (.mul (.n (plainTl n + 6)) (.n 7) (.n (plainTl n + 5))) (Or.inr (Or.inr (Or.inl rfl)))
  have c7 : σ (.n (plainTl n + 7)) = σ (.n (plainTl n + 6)) :=
    Htail (.copy (.n (plainTl n + 7)) (.n (plainTl n + 6))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  rw [← hret, show (plainParams.map σ).getD 7 0 = σ (.n 7) from rfl]
  have e : (plainRets n).map σ = [σ (.n (plainTl n)), σ (.n (plainTl n + 1)),
      σ (.n (plainTl n + 2)), σ (.n (plainTl n + 3)), σ (.n (plainTl n + 4)),
      σ (.n (plainTl n + 7)), σ (.n (plainTl n + 8))] := by
    simp [plainRets, List.range_succ]
  rw [e]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  rw [c7, m6, c5, word_two_pow (by omega)]

/-! ## The two specializations -/

theorem find_plain60 : coreProgram.find? "keccak_plain_rounds__L6_L0" = some
    fn% «keccak_plain_rounds__L6_L0» :=
  coreProgram_find?_at (j := idx% «keccak_plain_rounds__L6_L0») rfl

theorem find_plain41 : coreProgram.find? "keccak_plain_rounds__L4_L1" = some
    fn% «keccak_plain_rounds__L4_L1» :=
  coreProgram_find?_at (j := idx% «keccak_plain_rounds__L4_L1») rfl

set_option maxRecDepth 100000 in
theorem body60 : (fn% «keccak_plain_rounds__L6_L0»).body = plainBody 0 6 :=
  stmtsEqb_sound (by decide +kernel)

set_option maxRecDepth 100000 in
theorem body41 : (fn% «keccak_plain_rounds__L4_L1»).body = plainBody 1 4 :=
  stmtsEqb_sound (by decide +kernel)

theorem plain60_sound (rd : Reader) (hG : GcSoundOn rd 1) (args rets : List E)
    (h : coreProgram.Rel rd "keccak_plain_rounds__L6_L0" args rets) :
    MeaningPlainRounds 6 0 rd args rets :=
  plain_sound find_plain60 rfl (by decide) (by decide) (by decide) body60 hG h

theorem plain41_sound (rd : Reader) (hG : GcSoundOn rd 1) (args rets : List E)
    (h : coreProgram.Rel rd "keccak_plain_rounds__L4_L1" args rets) :
    MeaningPlainRounds 4 1 rd args rets :=
  plain_sound find_plain41 rfl (by decide) (by decide) (by decide) body41 hG h

/-- `keccak_plain_rounds__L6_L0`'s returned cursor: its cursor argument `·g^18`. -/
theorem plain60_cur {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd "keccak_plain_rounds__L6_L0" args rets) :
    rets.getD 5 0 = args.getD 7 0 * gen ^ (3 * 6) :=
  plain_retCur find_plain60 rfl (by decide) (by decide) body60 h

/-- `keccak_plain_rounds__L4_L1`'s returned cursor: its cursor argument `·g^12`. -/
theorem plain41_cur {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd "keccak_plain_rounds__L4_L1" args rets) :
    rets.getD 5 0 = args.getD 7 0 * gen ^ (3 * 4) :=
  plain_retCur find_plain41 rfl (by decide) (by decide) body41 h

/-- **`keccak_plain_rounds`' two specializations compute their meanings** wherever `grind_check`
of one bit is sound. -/
theorem keccak_plain_rounds_holds_of (rd : Reader) (hG : GcSoundOn rd 1) :
    keccak_plain_rounds_Spec rd := by
  intro k0 hk args rets h
  interval_cases k0
  · exact plain60_sound rd hG args rets h
  · exact plain41_sound rd hG args rets h

/-- **`keccak_plain_rounds`' two specializations compute their meanings** on a memory image. -/
theorem keccak_plain_rounds_holds {κ : ℕ} (hκ : κ ≤ 32) (hκ' : winTabBits ≤ κ)
    (L : MemoryImage κ) : keccak_plain_rounds_Spec L.read :=
  keccak_plain_rounds_holds_of L.read
    (gcSoundOn_of_shape hκ (le_trans (by decide) hκ') L (by decide))

end
end LeanVM.Guest.B1.VerifySub
