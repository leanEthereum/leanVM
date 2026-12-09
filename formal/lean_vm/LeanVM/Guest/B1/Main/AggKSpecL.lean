/-
  LeanVM.Guest.B1.Main.AggKSpecL

  `aggregate_claims`' absorbing loop decorated by the batching's sponge states (`Tree.KSpec`), and its token
  accesses: each iteration reads its row's token and stores the next row's.
-/

module

public import LeanVM.Guest.B1.Main.AggLoopK
public import LeanVM.Guest.B1.Common.StAccs
public import LeanVM.Guest.CoreMode.Fam.RefKSpecFree
public import LeanVM.Guest.B1.Digest.ClaimLastTok
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The absorbing loop's sponge states

`aggregate_claims` keeps its batching's sponge in rows of nine words at `g^b`: row `c`'s token at `g^(b + 9c)`
(`rowA b c`). Iteration `c` of `aggregate_claims_loop0` loads row `c`'s token, permutes it through thirteen blocks,
the last twelve child `c`'s words (`l0_blocks`), and stores the last permutation's token in row `c + 1`, whose
sponge is the batching's after child `c` (`l0_chain`).

* `AggKinds tk`: the token values of `aggregate_claims`, its loops and its sumcheck (`tk f v` is membership in
  their lists).
* `l0_kspec`: the re-chosen loop's tree from iteration `c` on is decorated (`Tree.KSpec`) on every heap holding,
  at each row from `c` on, the batching's sponge state there (`aggSc`); its accesses are each iteration's read of
  its row's token and store of the next (`l0Accs`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-! ## Token values -/

/-- `aggregate_claims`' token values: the seed's, the last row's, its permutation's, the nonce's, the sumcheck's
returned one. -/
def acToks : List V := [.n 17, .n 41, .n 54, .n 60, .n 141]

/-- `aggregate_claims_loop0`'s token values: the row's, each permutation's. -/
def l0Toks : List V := .n 13 :: l0Outs.map fun o => .n o.2.2

/-- `batch_sumcheck__L23`'s token values: its parameter, each permutation's, the returned copy. -/
def bsToks : List V := (List.range 24).map (fun i => .n (16 * i)) ++ [.n 376]

/-- Membership in a list of token values, by index (the guest's token kinds read a value's index alone). -/
def tkIn (toks : List V) (v : V) : Bool := decide (v.idx ∈ toks.map V.idx)

/-- **The token values of `aggregate_claims`' family**: `aggregate_claims`', its absorbing loop's and its
sumcheck's those of the lists, its two other loops none. -/
structure AggKinds (tk : FnId → V → Bool) : Prop where
  agg : ∀ v, tk fn_idx% «aggregate_claims» v = tkIn acToks v
  l0 : ∀ v, tk fn_idx% «aggregate_claims_loop0» v = tkIn l0Toks v
  l1 : ∀ v, tk fn_idx% «aggregate_claims_loop1» v = false
  l2 : ∀ v, tk fn_idx% «aggregate_claims_loop2» v = false
  bs : ∀ v, tk fn_idx% «batch_sumcheck__L23» v = tkIn bsToks v

/-! ## Straight bodies, statically -/

/-- An atom event of a block's walk is an atom of the block. -/
theorem mem_atoms_of_slEvs {σ : Val} {a : Atom} : ∀ {pre : List Stmt}, Ev.atom a ∈ pre.flatMap (slEvs σ) →
    Stmt.atom a ∈ pre := by
  intro pre h
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp h
  cases s with
  | atom b =>
    simp only [slEvs, List.mem_singleton, Ev.atom.injEq] at he
    exact he ▸ hs
  | callIf c g args =>
    simp only [slEvs] at he
    split at he <;> simp at he
  | _ => simp [slEvs] at he

/-- **A block's token loads and copies are among `lds`, `cps`.** -/
def tokAtomsOk (tkf : V → Bool) (lds : List (V × V × ℕ)) (cps : List (V × V)) (pre : List Stmt) : Bool :=
  pre.all fun s => match s with
    | .atom (.load x p off) => !tkf x || decide ((x, p, off) ∈ lds)
    | .atom (.copy x y) => !tkf x || decide ((x, y) ∈ cps)
    | _ => true

theorem tokLoad_of {tkf : V → Bool} {lds : List (V × V × ℕ)} {cps : List (V × V)} {pre : List Stmt}
    (h : tokAtomsOk tkf lds cps pre = true) {σ : Val} {x p : V} {off : ℕ}
    (he : Ev.atom (.load x p off) ∈ pre.flatMap (slEvs σ)) (hx : tkf x = true) : (x, p, off) ∈ lds := by
  have := List.all_eq_true.mp h _ (mem_atoms_of_slEvs he)
  simpa [hx] using this

theorem tokCopy_of {tkf : V → Bool} {lds : List (V × V × ℕ)} {cps : List (V × V)} {pre : List Stmt}
    (h : tokAtomsOk tkf lds cps pre = true) {σ : Val} {x y : V}
    (he : Ev.atom (.copy x y) ∈ pre.flatMap (slEvs σ)) (hx : tkf x = true) : (x, y) ∈ cps := by
  have := List.all_eq_true.mp h _ (mem_atoms_of_slEvs he)
  simpa [hx] using this

/-- **Each token value is named by an atom of the block.** -/
def tokUsed (toks : List V) (pre : List Stmt) : Bool :=
  toks.all fun v => pre.any fun s => match s with
    | .atom a => decide (v ∈ atomUses a)
    | _ => false

theorem used_of_tokUsed {toks : List V} {pre : List Stmt} (h : tokUsed toks pre = true) {v : V} (hv : v ∈ toks)
    (σ : Val) : ∃ e ∈ pre.flatMap (slEvs σ), v ∈ e.uses := by
  obtain ⟨s, hs, hu⟩ := List.any_eq_true.mp (List.all_eq_true.mp h v hv)
  cases s with
  | atom a => exact ⟨.atom a, atom_mem_slEvs hs, by simpa [Ev.uses] using hu⟩
  | _ => simp at hu

/-- A straight body's walk is its block's events. -/
theorem walk_straight_eq {σ : Val} {pre : List Stmt} {vs0 : List V} (hs : pre.all Stmt.straight = true)
    {es : List Memory.Ev} {vs : List V} (hw : walk σ (pre ++ [.ret vs0]) = .ret es vs) :
    es = pre.flatMap (slEvs σ) ∧ vs = vs0 := by
  rw [walk_straight σ vs0 pre hs] at hw
  obtain ⟨h1, h2⟩ := Out.ret.inj hw
  exact ⟨h1.symm, h2.symm⟩

/-! ## The rows -/

/-- Row `c`'s token cell of the absorbing table at `g^b`. -/
def rowA (b c : ℕ) : K := addressOfIndex (b + 9 * c)

/-- The loop's token accesses from iteration `c`, `n` iterations: each reads its row's token and stores the
next row's. -/
def l0Accs (b c n : ℕ) : List TokAcc := (List.range' c n).flatMap fun c => [(false, rowA b c), (true, rowA b (c + 1))]

theorem row_addr (b c k : ℕ) :
    (gen ^ b * (gen ^ c) ^ 9).limb 0 * addressOfIndex k = addressOfIndex (b + 9 * c + k) := by
  rw [← pow_mul, ← pow_add, gen_pow_eq_ofK, Main.addr_ofK]
  ring_nf

theorem rowA_lt {b c d : ℕ} (hd : 0 < d) (hcd : 9 * d < 2 ^ 64 - 1) : rowA b c ≠ rowA b (c + d) := by
  intro h
  have hE : gen ^ (b + 9 * c) * 1 = gen ^ (b + 9 * c) * gen ^ (9 * d) := by
    rw [mul_one, ← pow_add, show b + 9 * c + 9 * d = b + 9 * (c + d) by ring, gen_pow_eq_ofK, gen_pow_eq_ofK]
    exact congrArg ofK h
  have h1 := (mul_left_cancel₀ (pow_ne_zero _ gen_ne_zero) hE).symm
  have := (gen_pow_eq_one_iff hcd).mp h1
  omega

theorem rowA_inj {b c c' : ℕ} (hc : c ≤ 16) (hc' : c' ≤ 16) (h : rowA b c = rowA b c') : c = c' := by
  rcases Nat.lt_trichotomy c c' with hl | rfl | hl
  · exact absurd (by rw [show c' = c + (c' - c) by omega] at h; exact h) (rowA_lt (by omega) (by omega))
  · rfl
  · exact absurd (by rw [show c = c' + (c - c') by omega] at h; exact h.symm) (rowA_lt (by omega) (by omega))

/-! ## The batching's sponge, child by child -/

/-- Before any child, the batching's seed. -/
theorem aggSc_zero (cs : List ChildClaims) : (aggSc cs 0).state = Batch.batchSeed := by
  rw [aggSc, List.take_zero, List.flatMap_nil, List.append_nil, absorb_head]

/-- Child `c`'s cells absorbed after the first `c`. -/
theorem aggSc_succ {cs : List ChildClaims} {c : ℕ} (hc : c < cs.length) :
    aggSc cs (c + 1) = (aggSc cs c).absorbAll (Batch.childCells cs[c]) dsObserve := by
  rw [aggSc, aggSc, List.take_add_one, List.getElem?_eq_getElem hc, Option.toList_some, List.flatMap_append,
    List.flatMap_singleton, ← List.append_assoc, absorbAll_append]

/-- An iteration's twelve blocks' values, word by word: block `w / 4`'s word `w % 4`. -/
def l0Bv (w : ℕ) : ℕ := (l0BlockIdx.getD (w / 4) []).getD (w % 4) 0

/-- The pointer word `w` is loaded through: the public input's, the fresh claim's, the carried claim's. -/
def l0Ptr (w : ℕ) : ℕ := if w = 0 then 45 else if w < 2 then 49 else if w < 26 then 36 else 43

/-- Word `w`'s offset at its pointer. -/
def l0Off (w : ℕ) : ℕ := if w < 2 then w else if w < 26 then w - 2 else w - 26

/-- The products giving the loop's pointers: the row, the fresh and carried claims', the public input's. -/
def l0PtrAtoms : List Atom :=
  [.mul (.n 8) (.n 0) (.n 0), .mul (.n 9) (.n 8) (.n 8), .mul (.n 10) (.n 9) (.n 9), .mul (.n 11) (.n 10) (.n 0),
    .mul (.n 12) (.n 2) (.n 11), .mul (.n 30) (.n 0) (.n 0), .mul (.n 31) (.n 0) (.n 0), .mul (.n 32) (.n 31) (.n 0),
    .mul (.n 33) (.n 32) (.n 32), .mul (.n 34) (.n 33) (.n 33), .mul (.n 35) (.n 34) (.n 34),
    .mul (.n 36) (.n 3) (.n 35), .mul (.n 38) (.n 0) (.n 0), .mul (.n 39) (.n 38) (.n 0),
    .mul (.n 40) (.n 39) (.n 39), .mul (.n 41) (.n 40) (.n 40), .mul (.n 42) (.n 41) (.n 41),
    .mul (.n 43) (.n 5) (.n 42), .mul (.n 45) (.n 7) (.n 30), .mul (.n 49) (.n 7) (.n 30)]

theorem l0_static : l0PtrAtoms.all (fun a => (leadAtoms (fn% «aggregate_claims_loop0»).body).any (atomEqb · a)) ∧
    (List.range 48).all (fun w => loadedAt (leadAtoms (fn% «aggregate_claims_loop0»).body) (.n (l0Bv w))
      (.n (l0Ptr w)) (l0Off w)) ∧
    (List.range 12).all (fun k => l0BlockIdx.getD k [] == (List.range 4).map fun i => l0Bv (4 * k + i)) := by
  decide +kernel

/-- **An iteration's pointers**: the row `σ 2 · σ 0 ^ 9`, the claims' `σ 3 · σ 0 ^ 24`, `σ 5 · σ 0 ^ 24`, the
public input's `σ 7 · σ 0 ^ 2`. -/
theorem l0_ptrs {rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (fn% «aggregate_claims_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    σ (.n 12) = σ (.n 2) * σ (.n 0) ^ 9 ∧ σ (.n 36) = σ (.n 3) * σ (.n 0) ^ 24 ∧
      σ (.n 43) = σ (.n 5) * σ (.n 0) ^ 24 ∧ σ (.n 45) = σ (.n 7) * σ (.n 0) ^ 2 ∧
      σ (.n 49) = σ (.n 7) * σ (.n 0) ^ 2 := by
  have hat := leadAll_holds hw hes (l0_static.1)
  simp only [l0PtrAtoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Atom.Holds] at hat
  obtain ⟨e8, e9, e10, e11, e12, e30, e31, e32, e33, e34, e35, e36, e38, e39, e40, e41, e42, e43, e45, e49⟩ := hat
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e12, e11, e10, e9, e8]; ring
  · rw [e36, e35, e34, e33, e32, e31]; ring
  · rw [e43, e42, e41, e40, e39, e38]; ring
  · rw [e45, e30]; ring
  · rw [e49, e30]; ring

/-- **An iteration's block words are child `c`'s**, as the loop reads them. -/
theorem l0_words {rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (fn% «aggregate_claims_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) {c : ℕ}
    {cpi cf cc : E} (h0 : σ (.n 0) = gen ^ c) (h3 : σ (.n 3) = cf) (h5 : σ (.n 5) = cc) (h7 : σ (.n 7) = cpi) :
    ∀ w < 48, σ (.n (l0Bv w)) = l25Word rd cpi cf cc (gen ^ c) w := by
  intro w hw48
  obtain ⟨-, p36, p43, p45, p49⟩ := l0_ptrs hw hes
  have hl := loadedAt_sound (rdm := rd) (List.all_eq_true.mp l0_static.2.1 w (List.mem_range.mpr hw48))
    (fun a ha => lead_holds hw hes (List.any_eq_true.mpr ⟨a, ha, atomEqb_self a⟩))
  have hm := memAt_of_load hl
  rw [← hm, l25Word_gen]
  have e2 : (gen ^ c) ^ 2 = gen ^ (2 * c) := by rw [← pow_mul, mul_comm]
  have e24 : (gen ^ c) ^ 24 = gen ^ (24 * c) := by rw [← pow_mul, mul_comm]
  unfold l0Ptr l0Off
  by_cases hw0 : w = 0
  · subst hw0; simp only [↓reduceIte, Nat.zero_lt_two, p45, h7, h0, e2]
  by_cases hw1 : w < 2
  · simp only [hw0, ↓reduceIte, hw1, p49, h7, h0, e2]
  by_cases hw2 : w < 26
  · simp only [hw0, hw1, hw2, ↓reduceIte, p36, h3, h0, e24]
  · simp only [hw0, hw1, hw2, ↓reduceIte, show w < 50 by omega, p43, h5, h0, e24]

/-- The sponges the loop permutes absorb the blocks. -/
theorem l0Fs_pend {σ : Val} {S : Fs} (hS : S.pend.length = 4) (hb : ∀ k < 12, ((l0Blocks σ).getD k []).length = 4) :
    ∀ k ≤ 12, (l0Fs σ S k).pend.length = 4
  | 0, _ => hS
  | k + 1, hk => by simp only [l0Fs, List.length_map]; exact hb k (by omega)

theorem absorb_l0Fs {σ : Val} {S : Fs} (hS : S.pend.length = 4) {blk : ℕ → List E}
    (hb : ∀ k < 12, (l0Blocks σ).getD k [] = blk k) (hl : ∀ k, (blk k).length = 4) :
    ∀ k ≤ 12, S.absorbAll ((List.range k).map blk).flatten dsObserve = l0Fs σ S k
  | 0, _ => rfl
  | k + 1, hk => by
    have hp := l0Fs_pend hS (fun j hj => by rw [hb j hj]; exact hl j) k (by omega)
    rw [List.range_succ, List.map_append, List.flatten_append, absorbAll_append, absorb_l0Fs hS hb hl k (by omega)]
    obtain ⟨a, b, c, d, he⟩ := List.length_eq_four.mp (hl k)
    rw [List.map_singleton, List.flatten_singleton, he, absorb_block hp]
    rw [show l0Fs σ S (k + 1) = (⟨(l0Fs σ S k).perm, ((l0Blocks σ).getD k []).map (·, dsObserve)⟩ : Fs)
        from rfl,
      hb k (by omega), he]

/-- **Row `c + 1`'s sponge state is the loop's last permutation**: on an iteration at `g^c` reading child `c`'s
words. -/
theorem l0_chain {rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (fn% «aggregate_claims_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ)
    {cs : List ChildClaims} {c : ℕ} (hc : c < cs.length)
    (hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23)
    {cpi cf cc : E} (hkid : ChildWordsAt rd cpi cf cc c cs[c])
    (h0 : σ (.n 0) = gen ^ c) (h3 : σ (.n 3) = cf) (h5 : σ (.n 5) = cc) (h7 : σ (.n 7) = cpi) :
    (l0Fs σ (aggSc cs c) 12).perm = (aggSc cs (c + 1)).state := by
  have hS := (aggSc_rate hlen (c := c) (by omega)).1
  have hwd := l0_words hw hes h0 h3 h5 h7
  have hb : ∀ k < 12, (l0Blocks σ).getD k [] = l25Blk rd cpi cf cc (gen ^ c) k := by
    intro k hk
    have hk' := beq_iff_eq.mp (List.all_eq_true.mp l0_static.2.2 k (List.mem_range.mpr hk))
    have e : ∀ (L : List (List ℕ)) (f : List ℕ → List E), f [] = [] →
        (L.map f).getD k [] = f (L.getD k []) := by
      intro L f hf; rw [← hf, List.getD_map]
    rw [l0Blocks_eq, e _ _ rfl, hk', List.map_map, l25Blk]
    refine List.map_congr_left fun i hi => ?_
    have hi4 := List.mem_range.mp hi
    exact hwd (4 * k + i) (by omega)
  have hab := absorb_l0Fs hS hb (fun k => by simp [l25Blk]) 12 le_rfl
  rw [aggSc_succ hc, ← (kid_words hkid).2.2.2.2, l25Words_eq, ← List.range_eq_range', absorbAll_append, hab,
    absorb_block (l0Fs_pend hS (fun k hk => by rw [hb k hk]; simp [l25Blk]) 12 le_rfl)]

/-! ## An iteration's node -/

/-- **`KNode` of a node lemma reading the kept values `L`** at their values at `σ`. -/
theorem knode_keep {tk : FnId → V → Bool} {f : FnId} {σ : Val} {sp : V → KeccakState} (hf : f ∉ freeFns)
    (L : List V) (hL : ∀ v ∈ L, tk f v = false ∧ v ∉ coreProgram.temps f)
    (hn : ∀ σ' (rdm rd : Reader) (fn : Fn) (es : List Memory.Ev) (vs : List V), coreProgram.find? f = some fn →
      walk σ' fn.body = .ret es vs → (∀ e ∈ es, e.Holds rdm σ') → (∀ v ∈ L, σ' v = σ v) →
      (∀ p, tk f p = true → (p ∈ fn.params ∨ ∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ' p) (sp p)) →
      KeccakExactAt coreProgram rd f σ') :
    KNode coreProgram tk f σ sp [] :=
  KNode.of_exactAt hf (fun σ' => ∀ v ∈ L, σ' v = σ v) (fun _ _ => rfl)
    (fun _ h _ v hv => h v (hL v hv).1 (hL v hv).2) hn

/-- The values an iteration's `KECCAK`s read besides its tokens: the row's rate cells, the blocks' words, the
permutations' challenge and second cells. -/
def l0Keep : List V := (List.range 8).map (fun i => .n (14 + i)) ++ l0BlockIdx.flatten.map V.n ++ l0Cells

/-- **An iteration's spec states**: the row's token the sponge `S`'s, permutation `k`'s token its output. -/
def l0Sp (S : Fs) (σ : Val) (v : V) : KeccakState :=
  if v = .n 13 then S.state else (l0Fs σ S (l0Outs.findIdx fun o => o.2.2 == v.idx)).perm

theorem l0Sp_13 (S : Fs) (σ : Val) : l0Sp S σ (.n 13) = S.state := ite_eq_left rfl

theorem l0Outs_idx : ∀ k < 13, V.n (l0Outs.getD k (0, 0, 0)).2.2 ≠ .n 13 ∧
    l0Outs.findIdx (fun o => o.2.2 == (V.n (l0Outs.getD k (0, 0, 0)).2.2).idx) = k := by
  decide

theorem l0Sp_out (S : Fs) (σ : Val) :
    ∀ k < 13, l0Sp S σ (.n (l0Outs.getD k (0, 0, 0)).2.2) = (l0Fs σ S k).perm := by
  intro k hk
  rw [l0Sp, ite_eq_right (l0Outs_idx k hk).1, (l0Outs_idx k hk).2]

theorem l0_not_free : fn_idx% «aggregate_claims_loop0» ∉ freeFns := by decide

theorem l0_kstatic :
    l0Keep.all (fun v => !tkIn l0Toks v && !(coreProgram.temps fn_idx% «aggregate_claims_loop0»).contains v) ∧
    tokUsed l0Toks l0P ∧ tokAtomsOk (tkIn l0Toks) [(.n 13, .n 12, 0), (.n 226, .n 12, 9)] [] l0P ∧
    (fn% «aggregate_claims_loop0»).params.all (fun p => !tkIn l0Toks p) ∧
    stAccs (fun v => tkIn l0Toks v) ((fn% «aggregate_claims_loop0»).params.filter fun v => tkIn l0Toks v)
      l0P = [some (false, .n 12, 0), some (true, .n 12, 9), none] := by
  decide +kernel

/-- **An iteration is `KNode`**, re-chosen, on its decoration `l0Sp`: at the counter `g^c`, the row `c` of the
absorbing table at `g^b`. -/
theorem l0_knode {tk : FnId → V → Bool} (hK : AggKinds tk) {cs : List ChildClaims} {m : ℕ} (hcl : cs.length = m)
    (hm : m < 2 ^ 64 - 1)
    (hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23)
    {rd : Reader} {b c : ℕ} {tw : ℕ → E} (hc : c < m)
    (hrow : ReadsAt rd (gen ^ b * gen ^ (9 * c)) (absRow m (cwOf cs) tw c)) {σ : Val} {es : List Memory.Ev}
    {vs : List V}
    (hw : walk (reoutVal l0U (l0Nu cs) fn_idx% «aggregate_claims_loop0» σ) (fn% «aggregate_claims_loop0»).body =
      .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd (reoutVal l0U (l0Nu cs) fn_idx% «aggregate_claims_loop0» σ))
    (h0 : σ (.n 0) = gen ^ c) (h2 : σ (.n 2) = gen ^ b) :
    KNode coreProgram tk fn_idx% «aggregate_claims_loop0»
      (reoutVal l0U (l0Nu cs) fn_idx% «aggregate_claims_loop0» σ)
      (l0Sp (aggSc cs c) (reoutVal l0U (l0Nu cs) fn_idx% «aggregate_claims_loop0» σ)) [] := by
  set σ' := reoutVal l0U (l0Nu cs) fn_idx% «aggregate_claims_loop0» σ with hσ'
  obtain ⟨hks, hused, -, -, -⟩ := l0_kstatic
  have htk : ∀ v, tk fn_idx% «aggregate_claims_loop0» v = tkIn l0Toks v := hK.l0
  have hkeep : ∀ i, V.n i ∉ l0Cells → σ' (.n i) = σ (.n i) := fun i hi =>
    reoutVal_eq (by rw [l0U, ite_eq_left rfl]; exact hi)
  have k0 : σ' (.n 0) = gen ^ c := by rw [hkeep 0 (by decide), h0]
  have k2 : σ' (.n 2) = gen ^ b := by rw [hkeep 2 (by decide), h2]
  have hS0 : l0S cs σ = aggSc cs c := by rw [l0S, h0, logG_gen_pow (by omega)]
  have hfs : ∀ k, l0Fs σ' (aggSc cs c) k = l0Fs σ (aggSc cs c) k :=
    l0Fs_congr (fun b hb i hi => hkeep i (l0Blocks_keep b hb i hi)) _
  obtain ⟨hl4, hrate⟩ := aggSc_rate hlen (c := c) (by omega)
  obtain ⟨hld, -, -⟩ := l0_facts hw hes
  have hx : ∀ k < 8, σ' (.n (14 + k)) = (absRate m (cwOf cs) c).getD k 0 := fun k hk => by
    have h1 := hld k hk
    rw [k0, k2, ← pow_mul, mul_comm c 9] at h1
    have h2 := readsAt_load hrow (k := k + 1) (by rw [absRow_length]; omega)
    exact loadHolds_eq h1 h2
  have hcd : ∀ k < 13, σ' (.n (l0Outs.getD k (0, 0, 0)).1) = challengeOf (l0Fs σ' (aggSc cs c) k).perm ∧
      σ' (.n (l0Outs.getD k (0, 0, 0)).2.1) = powCell (l0Fs σ' (aggSc cs c) k).perm := by
    intro k hk
    obtain ⟨l1, l2⟩ := l0Words_lookup σ (l0S cs σ) k hk
    have m1 : V.n (l0Outs.getD k (0, 0, 0)).1 ∈ l0U fn_idx% «aggregate_claims_loop0» := by
      rw [l0U, ite_eq_left rfl]; interval_cases k <;> decide
    have m2 : V.n (l0Outs.getD k (0, 0, 0)).2.1 ∈ l0U fn_idx% «aggregate_claims_loop0» := by
      rw [l0U, ite_eq_left rfl]; interval_cases k <;> decide
    rw [hfs]
    refine ⟨?_, ?_⟩
    · rw [hσ', reoutVal, ite_eq_left m1, l0Nu, l1, hS0, Option.getD_some]
    · rw [hσ', reoutVal, ite_eq_left m2, l0Nu, l2, hS0, Option.getD_some]
  refine knode_keep l0_not_free l0Keep (fun v hv => ?_) fun σ'' rdm rd' fn es'' vs'' hf hw'' hes'' hd hnamed => ?_
  · have h := List.all_eq_true.mp hks v hv
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨by rw [htk]; simpa using h.1, by simpa using h.2⟩
  rw [find_aggregate_claims_loop0, Option.some.injEq] at hf
  subst hf
  have hes0 := (walk_straight_eq l0P_straight (l0_body_eq ▸ hw'')).1
  have hkb : ∀ b ∈ l0BlockIdx, ∀ i ∈ b, σ'' (.n i) = σ' (.n i) := fun b hb i hi =>
    hd _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_flatten.mpr ⟨b, hb, hi⟩,
      rfl⟩)))
  have hfs'' : ∀ k, l0Fs σ'' (aggSc cs c) k = l0Fs σ' (aggSc cs c) k := l0Fs_congr hkb _
  have hnm : ∀ v ∈ l0Toks, rd'.TokenOf (σ'' v) (l0Sp (aggSc cs c) σ' v) := fun v hv =>
    hnamed v (by rw [htk, tkIn, decide_eq_true_eq]; exact List.mem_map_of_mem hv)
      (Or.inr (hes0 ▸ used_of_tokUsed hused hv σ''))
  have hcells : ∀ k < 13, V.n (l0Outs.getD k (0, 0, 0)).1 ∈ l0Keep ∧
      V.n (l0Outs.getD k (0, 0, 0)).2.1 ∈ l0Keep := by
    intro k hk; interval_cases k <;> decide
  refine aggregate_claims_loop0_keccakExact hw'' hes'' (S := aggSc cs c) hl4 ?_ ?_ ?_ ?_
  · rw [hrate, hcl]
    refine rate8_eq (x := fun k => σ'' (.n (14 + k))) (by cases c <;> rfl) fun k hk => ?_
    rw [hd _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))]
    exact hx k hk
  · have := hnm (.n 13) (by decide)
    rwa [l0Sp_13] at this
  · intro k hk
    have := hnm _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l0Outs.getD k (0, 0, 0), by
      interval_cases k <;> decide, rfl⟩))
    rwa [l0Sp_out _ _ k hk, ← hfs''] at this
  · intro k hk
    rw [hfs'', hd _ (hcells k hk).1, hd _ (hcells k hk).2]
    exact hcd k hk

/-! ## The loop decorated -/

/-- **An iteration decorated**, re-chosen: its accesses read row `c`'s token and store row `c + 1`'s; on a heap
holding the batching's sponge states at both rows, and its callee decorated, it is decorated by `l0Sp`. -/
theorem l0_node_k {tk : FnId → V → Bool} (hK : AggKinds tk) {cs : List ChildClaims} {m : ℕ} (hcl : cs.length = m)
    (hm16 : m ≤ 16)
    (hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23)
    {rd : Reader} (hfree : rd.free = true) {b c : ℕ} {tw : ℕ → E} {cf lf cc lc cpi : E} (hc : c < m)
    (hrow : ReadsAt rd (gen ^ b * gen ^ (9 * c)) (absRow m (cwOf cs) tw c))
    (hkid : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cf cc c cs[c])
    {σ : Val} {bufs : List ℕ} {k : Tree} {rets : List E}
    (hv : (Memory.Tree.node fn_idx% «aggregate_claims_loop0» σ bufs [k]).Valid coreProgram rd
      [gen ^ c, gen ^ m, gen ^ b, cf, lf, cc, lc, cpi] rets) :
    ((Memory.Tree.node fn_idx% «aggregate_claims_loop0» σ bufs [k]).reout l0U (l0Nu cs)).accs coreProgram tk =
      (false, rowA b c) :: (true, rowA b (c + 1)) :: (k.reout l0U (l0Nu cs)).accs coreProgram tk ∧
    ∀ H : K → KeccakState, H (rowA b c) = (aggSc cs c).state → H (rowA b (c + 1)) = (aggSc cs (c + 1)).state →
      ∀ dk, (∀ ins outs, (k.reout l0U (l0Nu cs)).KSpec coreProgram tk H dk ins outs) →
      ∃ dd, ∀ ins outs,
        ((Memory.Tree.node fn_idx% «aggregate_claims_loop0» σ bufs [k]).reout l0U (l0Nu cs)).KSpec
          coreProgram tk H dd ins outs := by
  have hv' := valid_reout (ν := l0Nu cs) l0U_outOnly hfree _ hv
  rw [reout_node'] at hv'
  obtain ⟨fn', hf', -, es', vs', hw', -, hes', -⟩ := hv'
  rw [find_aggregate_claims_loop0, Option.some.injEq] at hf'
  subst hf'
  obtain ⟨fn, hf, hp, -, -, -, -, -, -⟩ := hv
  rw [find_aggregate_claims_loop0, Option.some.injEq] at hf
  subst hf
  rw [l0_params] at hp
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hp
  obtain ⟨p0, -, p2, p3, -, p5, -, p7⟩ := hp
  set σ' := reoutVal l0U (l0Nu cs) fn_idx% «aggregate_claims_loop0» σ with hσ'
  have hkeep : ∀ i, V.n i ∉ l0Cells → σ' (.n i) = σ (.n i) := fun i hi =>
    reoutVal_eq (by rw [l0U, ite_eq_left rfl]; exact hi)
  have k0 : σ' (.n 0) = gen ^ c := by rw [hkeep 0 (by decide), p0]
  have k2 : σ' (.n 2) = gen ^ b := by rw [hkeep 2 (by decide), p2]
  have k3 : σ' (.n 3) = cf := by rw [hkeep 3 (by decide), p3]
  have k5 : σ' (.n 5) = cc := by rw [hkeep 5 (by decide), p5]
  have k7 : σ' (.n 7) = cpi := by rw [hkeep 7 (by decide), p7]
  obtain ⟨-, -, hat, hpar, hst⟩ := l0_kstatic
  have htk : tk fn_idx% «aggregate_claims_loop0» = fun v => tkIn l0Toks v := funext hK.l0
  obtain ⟨hes0, hvs0⟩ := walk_straight_eq l0P_straight (l0_body_eq ▸ hw')
  have h12 := (l0_ptrs hw' hes').1
  have ha0 : (σ' (.n 12)).limb 0 * addressOfIndex 0 = rowA b c := by
    rw [h12, k2, k0, row_addr]; rfl
  have ha9 : (σ' (.n 12)).limb 0 * addressOfIndex 9 = rowA b (c + 1) := by
    rw [h12, k2, k0, row_addr, rowA]; ring_nf
  refine ⟨?_, fun H h0 h1 dk hdk => ⟨.node (l0Sp (aggSc cs c) σ') [] [dk], fun ins outs => ?_⟩⟩
  · rw [reout_node', accs_straight find_aggregate_claims_loop0 l0_body_eq l0P_straight, htk, hst]
    simp only [Tree.reoutKids, accsKids_cons, Tree.accsKids, expandAccs, ldAddr, List.append_nil]
    rw [← hσ', ha0, ha9]
  rw [reout_node', Tree.KSpec]
  refine ⟨l0_knode hK hcl (by omega) hlen hc hrow hw' hes' p0 p2, fn% «aggregate_claims_loop0», es', vs',
    find_aggregate_claims_loop0, hw', fun i p hi ht => ?_, fun i p hi _ => ?_, fun x y he ht => ?_,
    fun x p off he ht => ?_, ?_⟩
  · have := List.all_eq_true.mp hpar p (List.mem_of_getElem? hi)
    rw [htk] at ht
    simp_all
  · rw [hvs0] at hi; simp at hi
  · rw [hes0] at he; rw [htk] at ht
    exact absurd (tokCopy_of hat he ht) List.not_mem_nil
  · rw [hes0] at he; rw [htk] at ht
    have hm := tokLoad_of hat he ht
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [ha0, h0, l0Sp_13]
    · have e : l0Sp (aggSc cs c) σ' (.n 226) = (l0Fs σ' (aggSc cs c) 12).perm := l0Sp_out _ _ 12 (by norm_num)
      rw [ha9, h1, e]
      exact l0_chain hw' hes' (by omega) hlen (hkid c (by omega)) k0 k3 k5 k7
  · rw [hes0, (straight_parts σ' _ l0P_straight).2.2.2, l0P_calls]
    simp only [List.map_cons, List.map_nil, mkCall, Tree.reoutKids]
    rw [Tree.KSpecKids, Tree.KSpecKids]
    exact ⟨fun _ => hdk _ _, trivial⟩

/-- **The re-chosen loop decorated**: from iteration `c`, `d + 1` iterations left, at the counter `g^c` on the
absorbing table at `g^b`, its accesses are `l0Accs`, and on every heap holding the batching's sponge state at each
row from `c` on it is decorated. -/
theorem l0_kspec {tk : FnId → V → Bool} (hK : AggKinds tk) {cs : List ChildClaims} {m : ℕ} (hcl : cs.length = m)
    (hm16 : m ≤ 16)
    (hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23)
    {rd : Reader} (hfree : rd.free = true) {b : ℕ} {tw : ℕ → E} {cf lf cc lc cpi : E}
    (hrows : ∀ c ≤ m, ReadsAt rd (gen ^ b * gen ^ (9 * c)) (absRow m (cwOf cs) tw c))
    (hkid : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cf cc c cs[c]) :
    ∀ (d c : ℕ) (t : Tree) {rets : List E}, c + d + 1 = m → t.name = fn_idx% «aggregate_claims_loop0» →
      t.Valid coreProgram rd [gen ^ c, gen ^ m, gen ^ b, cf, lf, cc, lc, cpi] rets →
      (t.reout l0U (l0Nu cs)).accs coreProgram tk = l0Accs b c (d + 1) ∧
      ∀ H : K → KeccakState, (∀ c', c ≤ c' → c' ≤ m → H (rowA b c') = (aggSc cs c').state) →
        ∃ dd, ∀ ins outs, (t.reout l0U (l0Nu cs)).KSpec coreProgram tk H dd ins outs := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro c t rets hcd hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    simp only [Tree.name] at hn
    subst hn
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hk⟩ := id hv
    rw [find_aggregate_claims_loop0, Option.some.injEq] at hf
    subst hf
    rw [l0_params] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := hp
    obtain ⟨-, e239, e241⟩ := l0_facts hw hes
    have hw0 := hw
    rw [l0_body_eq, walk_straight σ [] _ l0P_straight, Out.ret.injEq] at hw0
    obtain ⟨rfl, -⟩ := hw0
    rw [(straight_parts σ _ l0P_straight).2.2.2, l0P_calls] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    swap
    · exact hk.2.2.elim
    obtain ⟨hkn, hkv, -⟩ := hk
    obtain ⟨hacc, hspec⟩ := l0_node_k hK hcl hm16 hlen hfree (c := c) (by omega) (hrows c (by omega)) hkid hv
    have hlast : σ (.n 239) = 0 → c + 1 = m := fun h => by
      rw [e239, p0, p1, e_add_eq_zero_iff, ← pow_succ] at h
      exact gen_pow_inj (by omega) (by omega) h
    by_cases h239 : σ (.n 239) = 0
    · simp only [h239, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
      obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
      have hd0 := hlast h239
      first
        | (refine ⟨?_, fun H hH => ?_⟩
           · rw [hacc, reout_phantom, accs_phantom]; simp [l0Accs]
           · exact hspec H (hH c le_rfl (by omega)) (hH (c + 1) (by omega) (by omega)) KDec.none
               fun _ _ => by rw [reout_phantom, Tree.KSpec]; trivial)
        | exact absurd hd0 (by omega)
    · simp only [h239, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
      rw [e241, p0, ← pow_succ, p1, p2, p3, p4, p5, p6, p7] at hkv
      first
        | (obtain ⟨ha, hs⟩ := ih (c + 1) k (by omega) hkn hkv
           refine ⟨?_, fun H hH => ?_⟩
           · rw [hacc, ha]; simp [l0Accs, List.range'_succ]
           · obtain ⟨dk, hdk⟩ := hs H fun c' h1 h2 => hH c' (by omega) h2
             exact hspec H (hH c le_rfl (by omega)) (hH (c + 1) (by omega) (by omega)) dk hdk)
        | exact absurd (by rw [e239, p0, p1, show c = m - 1 by omega]; exact gen_last_add m (by omega)) h239

end
end LeanVM.Guest.B1.Main
