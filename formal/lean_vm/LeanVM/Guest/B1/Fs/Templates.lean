/-
  LeanVM.Guest.B1.Fs.Templates

  The expansions of the guest's inline Fiat-Shamir helpers as statement templates, what they ask
  of a valuation, and what their cells are.
-/

module

public import LeanVM.Guest.B1.Common.Run

/-!
# The inline Fiat-Shamir helpers

The helpers of the guest's sponge (`guests/lean_ethereum.py`, G below, its
Fiat-Shamir section) are `@inline`: their atoms sit in their callers' core IR, numbered by the
caller. Their expansions are uniform (`Expand.lean`, the compiler's `builtins.rs`), so each is a
template over its operands and its first value `b`; a caller's body is checked equal to its
composition of templates by kernel evaluation (`stmtsEqb_sound`).

* `fsPackT x b t` (`fs_pack`): the rate cells `b = x` (a copy) and `b + 1 = y·t` (a constant,
  `word 0 t`); `fsPackT_cells`: they are `Keccak.scalarCells x t`.
* `fsNextT cur off b` (`fs_next`): the word at `cur·g^off` into `b`, then `fsPackT (.n b) (b + 1)
  dsObserve`: its cells `b + 1`, `b + 2`. `fsNonceT cur off b` (`fs_absorb_nonce`'s `fs_pack`):
  the same with the tag `dsPowNonce`.
* `padRunT b`: the constant run `[0x01, 0, 0]` a function's first `KECCAK` sets
  (`keccak_pad_run`), whose zeros every permutation's missing message cells read;
  `permIns k rate z` (`fs_perm(sp, rate, k)`): the nine message values its `KECCAK` reads.
* `challengeT s0 b` (`challenge_from_state`, a returned `nxt[0]`): the copy into `b` of a
  permutation's challenge cell.
* `permA msgs tok outs`: `fs_perm`'s `KECCAK` (flags `fsFlags`), continuing the state its token
  `tok` names and writing its challenge cell, its second cell (`powCell`) and the next token.

A permutation's relation on words is `PermR rd t m c d t'` (`holds_permA`): at some row of the
table, or of any words under a free reader. `PermR.sound` (`PermR.squeeze`): on a token naming the
carried state `s.state` (`Reader.TokenOf`) and the waiting scalars' message words (`permMsgs`),
the cells written are `s.perm`'s and the next token names `s.perm`. `grindSqueeze_cells` turns a
nonce's permutation and a passing `grind_check` into `Fs.grindSqueeze`. The `…Vals` functions are
the honest values of each template.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## `fs_pack` -/

/-- `fs_pack(rate, k, x, tag)`'s atoms from the value `b`: `rate[2k] = x` (a copy into `b`) and
`rate[2k + 1] = Y_TOWER * tag` (the constant `word 0 t` at `b + 1`). -/
def fsPackT (x : V) (b t : ℕ) : List Stmt :=
  [.atom (.copy (.n b) x), .atom (.const (.n (b + 1)) (word 0 t))]

/-- What `fsPackT` asks of a valuation. -/
def FsPackOk (σ : Val) (x : V) (b t : ℕ) : Prop :=
  σ (.n b) = σ x ∧ σ (.n (b + 1)) = word 0 t

theorem holds_fsPackT (x : V) (b t : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (fsPackT x b t) next kret ↔ FsPackOk σ x b t ∧ next := by
  simp only [fsPackT, FsPackOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_assoc]

/-- **`fs_pack`'s cells** are the scalar's rate cells `Keccak.scalarCells x t`. -/
theorem fsPackT_cells {x : V} {b t : ℕ} (h : FsPackOk σ x b t) :
    (σ (.n b), σ (.n (b + 1))) = Keccak.scalarCells (σ x) t := by
  rw [h.1, h.2]
  rfl

/-- The honest values of `fsPackT` on the word `x`. -/
def fsPackVals (x : E) (t : ℕ) : ℕ → E
  | 0 => x
  | _ => word 0 t

theorem fsPackOk_of_vals {x : V} {b t : ℕ} (h : ∀ i < 2, σ (.n (b + i)) = fsPackVals (σ x) t i) :
    FsPackOk σ x b t :=
  ⟨h 0 (by omega), h 1 (by omega)⟩

/-! ## `fs_next` and the nonce -/

/-- `fs_next(rate, k, cursor)`'s atoms from the value `b`: the word at `cur·g^off` into `b`, then
`fs_pack` of it with the tag `DS_OBSERVE = 1`, its cells `b + 1`, `b + 2`. -/
def fsNextT (cur : V) (off b : ℕ) : List Stmt :=
  .atom (.load (.n b) cur off) :: fsPackT (.n b) (b + 1) dsObserve

theorem holds_fsNextT (cur : V) (off b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (fsNextT cur off b) next kret ↔
      (LoadHolds rd (σ cur) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsObserve) ∧ next := by
  rw [fsNextT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, holds_fsPackT, and_assoc]

/-- `fs_absorb_nonce`'s `fs_pack` of the nonce `cursor[GEN ** 0]`, from the value `b`: the
nonce loaded into `b`, its cells `b + 1`, `b + 2` with the tag `DS_POW_NONCE = 4`. -/
def fsNonceT (cur : V) (off b : ℕ) : List Stmt :=
  .atom (.load (.n b) cur off) :: fsPackT (.n b) (b + 1) dsPowNonce

theorem holds_fsNonceT (cur : V) (off b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (fsNonceT cur off b) next kret ↔
      (LoadHolds rd (σ cur) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsPowNonce) ∧ next := by
  rw [fsNonceT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, holds_fsPackT, and_assoc]

/-! ## The padding run of a permutation -/

/-- The constant run a function's first `KECCAK` sets (`keccak_pad_run`): `word 1 0` at `b`, then
the zeros `b + 1`, `b + 2` that its and every later permutation's missing message cells read. -/
def padRunT (b : ℕ) : List Stmt :=
  [.atom (.const (.n b) (word 1 0)), .atom (.const (.n (b + 1)) (word 0 0)),
    .atom (.const (.n (b + 2)) (word 0 0))]

/-- What `padRunT` asks of a valuation. -/
def PadRunOk (σ : Val) (b : ℕ) : Prop :=
  σ (.n b) = word 1 0 ∧ σ (.n (b + 1)) = 0 ∧ σ (.n (b + 2)) = 0

theorem holds_padRunT (b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (padRunT b) next kret ↔ PadRunOk σ b ∧ next := by
  simp only [padRunT, PadRunOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, word_zero, and_assoc]

/-- The nine message values `fs_perm(sp, rate, k)`'s `KECCAK` reads: the first `2k` rate values,
then the zero `z` of the padding run (`z + 1` for the run's second cell, `rate[7]`'s place, when
fewer than four scalars wait); at three, `rate[6]`, `rate[7]` are that run. -/
def permIns (k : ℕ) (rate : List V) (z : ℕ) : List V :=
  match k with
  | 0 => [.n z, .n z, .n z, .n z, .n z, .n z, .n z, .n (z + 1), .n z]
  | 1 => rate.take 2 ++ [.n z, .n z, .n z, .n z, .n z, .n (z + 1), .n z]
  | 2 => rate.take 4 ++ [.n z, .n z, .n z, .n (z + 1), .n z]
  | 3 => rate.take 6 ++ [.n z, .n (z + 1), .n z]
  | _ => rate.take 8 ++ [.n z]

/-! ## `challenge_from_state` -/

/-- `challenge_from_state(state)` (or a returned `nxt[0]`): the copy of the state's cell `0`
into `b`. -/
def challengeT (s0 : V) (b : ℕ) : List Stmt := [.atom (.copy (.n b) s0)]

/-- What `challengeT` asks of a valuation. -/
def ChallengeOk (σ : Val) (s0 : V) (b : ℕ) : Prop := σ (.n b) = σ s0

theorem holds_challengeT (s0 : V) (b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (challengeT s0 b) next kret ↔ ChallengeOk σ s0 b ∧ next := by
  simp only [challengeT, ChallengeOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds]

/-- **`challenge_from_state`**: a copy of a permutation's challenge cell is its challenge. -/
theorem challengeT_value {s0 : V} {b : ℕ} {S : KeccakState} (h : ChallengeOk σ s0 b)
    (h0 : σ s0 = challengeOf S) : σ (.n b) = challengeOf S := by
  rw [h, h0]

/-! ## One permutation -/

/-- The flags of the guest's Fiat-Shamir permutation (`fs_perm`, `keccak(..., state=sp)`): it
continues, in the even layout, the state its token names, and writes its challenge cell, its
full second cell and the next token. -/
abbrev fsFlags : KeccakFlags := .ofBits { w0 := true, w1 := true, more := true, cont := true }

theorem fsFlags_plain : Keccak.plainFlags fsFlags = true := by decide

/-- `fs_perm`'s `KECCAK` atom: the nine message values `msgs`, the token `tok` of the state it
continues, and the three values it writes, the challenge cell, the second cell and the next
token. -/
def permA (msgs : List V) (tok : V) (outs : List V) : Stmt := .atom (.keccak msgs tok outs 0 fsFlags)

/-- The second cell a permutation writes: its lanes `2` and `3`, whose low limb carries a grind's
proof of work (`grind_check`). -/
def powCell (S : KeccakState) : E := E.ofLimbs (K.ofLane (Keccak.lane S 2)) (K.ofLane (Keccak.lane S 3))

/-- **One permutation as the guest performs it**, on words: the `KECCAK` continuing the token `t`
over the message words `m` writes the challenge cell `c`, the second cell `d` and the next token
`t'` at some row of the table; any words under a free reader. -/
def PermR (rd : Reader) (t : E) (m : List E) (c d t' : E) : Prop :=
  rd.free = true ∨ ∃ p, p < rd.rows ∧ KeccakAt rd p m t [c, d, t'] 0 fsFlags

/-- The message words of a permutation taking the waiting scalars `pend`: their rate cells, then
the zero cell `8`. -/
def permMsgs (pend : List (E × ℕ)) : List E := rateOf pend ++ [0]

theorem permMsgs_eq (pend : List (E × ℕ)) (h : pend.length ≤ 4) :
    permMsgs pend = pendCells pend ++ List.replicate (9 - 2 * pend.length) 0 := by
  rw [permMsgs, rateOf_eq_cells pend h, List.append_assoc,
    show 9 - 2 * pend.length = 8 - 2 * pend.length + 1 by omega, List.replicate_succ']

/-- **`fs_perm`'s atom holds** exactly when its words are one permutation's. -/
theorem holds_permA {msgs : List V} {tok c d t' : V} (h9 : msgs.length = 9) (next : Prop)
    (kret : List E → Prop) :
    Stmt.HoldsList C rd σ [permA msgs tok [c, d, t']] next kret ↔
      PermR rd (σ tok) (msgs.map σ) (σ c) (σ d) (σ t') ∧ next := by
  simp only [permA, PermR, Stmt.HoldsList, Stmt.Holds, Atom.Holds, h9, List.length_cons,
    List.length_nil, List.map_cons, List.map_nil, true_and]
  exact and_congr_left' (and_iff_right (by decide))

/-- `PermR` as `vc` computes `fs_perm`'s atom on the message words `ms`: a long body's condition is
compared with a definition written with it by the kernel (`kernel_rfl`), then rewritten to `PermR`
(`permV_iff`). -/
def PermV (rd : Reader) (ms : List E) (t c d t' : E) : Prop :=
  rd.free = true ∨ ∃ p < rd.rows, KeccakAt rd p ms t [c, d, t'] 0 fsFlags

theorem permV_iff {rd : Reader} {ms : List E} (_h9 : ms.length = 9) (t c d t' : E) :
    PermV rd ms t c d t' ↔ PermR rd t ms c d t' := Iff.rfl

/-- A permutation holds of any words under a free reader. -/
theorem PermR.free (hf : rd.free = true) (t : E) (m : List E) (c d t' : E) : PermR rd t m c d t' :=
  Or.inl hf

/-- **A permutation of the carried sponge**: on the token naming the carried state and the waiting
scalars' message words, the cells written are `s.perm`'s challenge and second cell, and the next
token names `s.perm`. -/
theorem PermR.sound (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {s : Fs}
    (hlen : s.pend.length ≤ 4) {t c d t' : E} (h : PermR rd t (permMsgs s.pend) c d t')
    (ht : rd.TokenOf t s.state) :
    c = challengeOf s.perm ∧ d = powCell s.perm ∧ rd.TokenOf t' s.perm := by
  obtain ⟨p, hp, hK⟩ := h.resolve_left (by rw [hf]; decide)
  have hout := hK.out_perm hrows hp fsFlags_plain (by decide) (by decide) ht hlen (fun c ↦ by
    rw [Keccak.withImmediate_zero, cells9, permMsgs, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge c.val 8 with hc | hc
    · rw [List.getElem?_append_left (by simp [rateOf]; omega)]
    · have : c.val = 8 := by omega
      rw [this, List.getElem?_append_right (by simp [rateOf])]
      simp [rateOf])
  have h3 := hK.2.2.1
  rw [show fsFlags.sw = none by decide] at h3
  refine ⟨?_, ?_, p, hp, hK.2.2.2 (by decide), hout⟩
  · have := h3.1 (by decide)
    rw [← hout, Keccak.challengeOf_eq]
    exact this
  · have := h3.2 (by decide)
    rw [← hout]
    exact this

/-- **A squeeze of the carried sponge** (`squeeze`, `fs_perm` then its cell `0`). -/
theorem PermR.squeeze (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {s : Fs}
    (hlen : s.pend.length ≤ 4) {t c d t' : E} (h : PermR rd t (permMsgs s.pend) c d t')
    (ht : rd.TokenOf t s.state) :
    c = s.squeeze.1 ∧ rd.TokenOf t' s.squeeze.2.state ∧ s.squeeze.2.pend = [] := by
  obtain ⟨h1, -, h3⟩ := h.sound hf hrows hlen ht
  exact ⟨h1, h3, rfl⟩

/-- The message words of a permutation taking the scalars `xs`, all with the tag `t`, nothing
waiting before them: each scalar's two rate cells (`fs_pack`), then zeros to nine. -/
def obsMsgs (xs : List E) (t : ℕ) : List E :=
  xs.flatMap (fun x ↦ [x, word 0 t]) ++ List.replicate (9 - 2 * xs.length) 0

theorem obsMsgs_eq (xs : List E) (t : ℕ) (hx : xs.length ≤ 4) :
    obsMsgs xs t = permMsgs (xs.map (·, t)) := by
  rw [permMsgs_eq _ (by simpa using hx), obsMsgs, pendCells, List.flatMap_map, List.length_map]
  rfl

/-- **Scalars absorbed, then a squeeze** (`fs_next`s then `fs_perm`): on a token naming `S` and
the message words of up to four scalars with the tag `tag`, the cells written are the squeeze's
after absorbing them on `S`, and the next token names its state. -/
theorem PermR.absorbSqueeze (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {xs : List E}
    {tag : ℕ} (hx : xs.length ≤ 4) {S : KeccakState} {t c d t' : E}
    (h : PermR rd t (obsMsgs xs tag) c d t') (ht : rd.TokenOf t S) :
    c = ((⟨S, []⟩ : Fs).absorbAll xs tag).squeeze.1 ∧
      rd.TokenOf t' ((⟨S, []⟩ : Fs).absorbAll xs tag).squeeze.2.state ∧
      ((⟨S, []⟩ : Fs).absorbAll xs tag).squeeze.2.pend = [] := by
  have hs : (⟨S, []⟩ : Fs).absorbAll xs tag = ⟨S, xs.map (·, tag)⟩ := by
    rw [absorbAll_short ⟨S, []⟩ xs tag (by simpa using hx), List.nil_append]
  rw [hs]
  rw [obsMsgs_eq xs tag hx] at h
  exact PermR.squeeze (s := ⟨S, xs.map (·, tag)⟩) hf hrows (by simpa using hx) h ht

/-! ## Runs of permutations -/

/-- `n` squeezes as the guest performs them from the token `t`, nothing waiting (`squeeze(sp,
no_rate, 0)`): each a permutation over zeros, its challenge among `rs`, the last token `t'`. -/
def SqueezesR (rd : Reader) : ℕ → E → List E → E → Prop
  | 0, t, rs, t' => rs = [] ∧ t' = t
  | k + 1, t, rs, t' => ∃ r d t1 rs', PermR rd t (obsMsgs [] 0) r d t1 ∧ rs = r :: rs' ∧
      SqueezesR rd k t1 rs' t'

/-- **`SqueezesR` is `Fs.squeezeN`** on a table's reader, from a token naming `S`. -/
theorem SqueezesR.sound (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) :
    ∀ {k : ℕ} {t : E} {rs : List E} {t' : E} {S : KeccakState}, SqueezesR rd k t rs t' →
      rd.TokenOf t S →
      rs = ((⟨S, []⟩ : Fs).squeezeN k).1 ∧ rd.TokenOf t' ((⟨S, []⟩ : Fs).squeezeN k).2.state ∧
        ((⟨S, []⟩ : Fs).squeezeN k).2.pend = []
  | 0, _, _, _, _, ⟨h1, h2⟩, ht => by subst h1 h2; exact ⟨rfl, ht, rfl⟩
  | k + 1, t, rs, t', S, ⟨r, d, t1, rs', hp, hrs, hrest⟩, ht => by
    obtain ⟨h1, h2, -⟩ := hp.absorbSqueeze (xs := []) hf hrows (by simp) ht
    obtain ⟨i1, i2, i3⟩ := SqueezesR.sound hf hrows hrest h2
    subst hrs h1 i1
    exact ⟨rfl, i2, i3⟩

/-- The message words of a permutation taking the scalars `ps`, each with its tag: their rate
cells, then zeros to nine. -/
def tagMsgs (ps : List (E × ℕ)) : List E :=
  ps.flatMap (fun p ↦ [p.1, word 0 p.2]) ++ List.replicate (9 - 2 * ps.length) 0

theorem tagMsgs_eq (ps : List (E × ℕ)) (h : ps.length ≤ 4) : tagMsgs ps = permMsgs ps := by
  rw [permMsgs_eq _ h, tagMsgs, pendCells]
  rfl

/-- Absorb scalars, each with its own tag. -/
def Fs.absorbPairs (s : Fs) (ps : List (E × ℕ)) : Fs := ps.foldl (fun s p ↦ s.absorb p.1 p.2) s

/-- Absorbing below a full queue appends. -/
theorem Fs.absorbPairs_short (s : Fs) (ps : List (E × ℕ)) (h : s.pend.length + ps.length ≤ 4) :
    s.absorbPairs ps = ⟨s.state, s.pend ++ ps⟩ := by
  induction ps generalizing s with
  | nil => simp [Fs.absorbPairs]
  | cons p ps ih =>
    simp only [List.length_cons] at h
    have hl : s.pend.length ≠ rateScalars := by unfold rateScalars; omega
    simp only [Fs.absorbPairs, List.foldl_cons] at ih ⊢
    rw [show s.absorb p.1 p.2 = ⟨s.state, s.pend ++ [(p.1, p.2)]⟩ by simp [Fs.absorb, hl],
      ih _ (by simp; omega)]
    simp

/-- A message as the guest absorbs it from the token `t` (`fs_next`s, a full queue's
`fs_perm(sp, rate, 4)` before the fifth): every full block of four scalars, with more after it,
permuted; the last block's permutation writes `c`, `d` and the next token `t'`. -/
def MsgR (rd : Reader) : List (E × ℕ) → E → E → E → E → Prop
  | a :: b :: e :: f :: g :: rest, t, c, d, t' =>
      ∃ c1 d1 t1, PermR rd t (tagMsgs [a, b, e, f]) c1 d1 t1 ∧ MsgR rd (g :: rest) t1 c d t'
  | ps, t, c, d, t' => PermR rd t (tagMsgs ps) c d t'

private theorem msgR_base (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {ps : List (E × ℕ)}
    (hl : ps.length ≤ 4) {t c d t' : E} {S : KeccakState} (h : PermR rd t (tagMsgs ps) c d t')
    (ht : rd.TokenOf t S) :
    c = challengeOf ((⟨S, []⟩ : Fs).absorbPairs ps).perm ∧
      d = powCell ((⟨S, []⟩ : Fs).absorbPairs ps).perm ∧
      rd.TokenOf t' ((⟨S, []⟩ : Fs).absorbPairs ps).perm := by
  have hs : (⟨S, []⟩ : Fs).absorbPairs ps = ⟨S, ps⟩ := by
    rw [Fs.absorbPairs_short _ _ (by simpa using hl), List.nil_append]
  rw [hs]
  rw [tagMsgs_eq ps hl] at h
  exact h.sound (s := ⟨S, ps⟩) hf hrows hl ht

/-- **`MsgR` is the permutation after absorbing the message**, on a table's reader, from a token
naming `S`. -/
theorem MsgR.sound (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) :
    ∀ {ps : List (E × ℕ)} {t c d t' : E} {S : KeccakState}, MsgR rd ps t c d t' →
      rd.TokenOf t S →
      c = challengeOf ((⟨S, []⟩ : Fs).absorbPairs ps).perm ∧
        d = powCell ((⟨S, []⟩ : Fs).absorbPairs ps).perm ∧
        rd.TokenOf t' ((⟨S, []⟩ : Fs).absorbPairs ps).perm
  | a :: b :: e :: f :: g :: rest, t, c, d, t', S, ⟨c1, d1, t1, hp, hrest⟩, ht => by
    obtain ⟨-, -, h3⟩ := msgR_base hf hrows (by simp) hp ht
    have h4 : (⟨S, []⟩ : Fs).absorbPairs [a, b, e, f] = ⟨S, [a, b, e, f]⟩ := by
      rw [Fs.absorbPairs_short _ _ (by simp), List.nil_append]
    rw [h4] at h3
    have ih := MsgR.sound hf hrows hrest h3
    have hs : (⟨S, []⟩ : Fs).absorbPairs (a :: b :: e :: f :: g :: rest) =
        (⟨(⟨S, [a, b, e, f]⟩ : Fs).perm, []⟩ : Fs).absorbPairs (g :: rest) := by
      rw [show a :: b :: e :: f :: g :: rest = [a, b, e, f] ++ g :: rest from rfl, Fs.absorbPairs,
        List.foldl_append]
      change ((⟨S, []⟩ : Fs).absorbPairs [a, b, e, f]).absorbPairs (g :: rest) = _
      rw [h4]
      have h5 : (⟨S, [a, b, e, f]⟩ : Fs).absorb g.1 g.2 =
          (⟨(⟨S, [a, b, e, f]⟩ : Fs).perm, []⟩ : Fs).absorb g.1 g.2 := by
        unfold Fs.absorb
        have e1 : (⟨S, [a, b, e, f]⟩ : Fs).pend.length = rateScalars := rfl
        have e2 : ¬ (⟨(⟨S, [a, b, e, f]⟩ : Fs).perm, []⟩ : Fs).pend.length = rateScalars := by
          simp [rateScalars]
        simp only [e1, e2, ↓reduceIte]
        rfl
      simp only [Fs.absorbPairs, List.foldl_cons, h5]
    rw [hs]
    exact ih
  | [], _, _, _, _, _, h, ht => msgR_base hf hrows (by simp) h ht
  | [_], _, _, _, _, _, h, ht => msgR_base hf hrows (by simp) h ht
  | [_, _], _, _, _, _, _, h, ht => msgR_base hf hrows (by simp) h ht
  | [_, _, _], _, _, _, _, _, h, ht => msgR_base hf hrows (by simp) h ht
  | [_, _, _, _], _, _, _, _, _, h, ht => msgR_base hf hrows (by simp) h ht

/-! ## A grind then a challenge (`fs_grind_squeeze`) -/

/-- **`fs_grind_squeeze`'s meaning**, from its permutation's cells: at `bits ≠ 0`, the challenge
cell and the second cell of the nonce's permutation, the `grind_check` on the second passing (the
low `bits` bits of its low limb zero), give `Fs.GrindOk` and `Fs.grindSqueeze`'s challenge and
sponge. -/
theorem grindSqueeze_cells {s : Fs} {bits : ℕ} (hb : bits ≠ 0) (n : E) (c0 c1 : E)
    (h0 : c0 = challengeOf (s.nonceState n)) (h1 : c1 = powCell (s.nonceState n))
    (hpow : (c1.limb 0).lane.toNat % 2 ^ bits = 0) :
    s.GrindOk bits n ∧ (s.grindSqueeze bits n).1 = c0 ∧
      (s.grindSqueeze bits n).2 = ⟨s.nonceState n, []⟩ := by
  rw [Fs.grindSqueeze_pos s hb n, h0]
  refine ⟨Or.inr ?_, rfl, rfl⟩
  rw [Keccak.powLane_eq, ← powCell, ← h1]
  exact decide_eq_true hpow

/-- The proof of work passes exactly when `grind_check`'s condition holds of the nonce's
permutation's second cell. -/
theorem grindOk_iff {s : Fs} {bits : ℕ} (hb : bits ≠ 0) (n : E) :
    s.GrindOk bits n ↔ ((powCell (s.nonceState n)).limb 0).lane.toNat % 2 ^ bits = 0 := by
  rw [Fs.GrindOk, Keccak.powLane_eq, ← powCell, powOk, decide_eq_true_iff]
  exact ⟨fun h => h.resolve_left hb, Or.inr⟩

end
end LeanVM.Guest.B1
