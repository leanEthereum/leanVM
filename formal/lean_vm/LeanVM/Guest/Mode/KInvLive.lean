module

public import LeanVM.Guest.Mode.Frame
public import LeanVM.Guest.Mode.SoundHint
public import LeanVM.Prover.ExecuteRows
public import LeanVM.Prover.ExecuteCompleteKeccak
public import LeanVM.Prover.ExecuteComplete

/-!
# The run's tokens below a reference token map

`τ : ℕ → Option ℕ` names, for each cell of the reference, the `KECCAK` step (by its index among the run's
`KECCAK` steps) whose token it holds, and `S` each step's output. `OpTyped`: an instruction is typed by `τ`
(every cell it reads or writes as a word holds no token, a copy's two cells the same, a `KECCAK` creating
the token of its own index and continuing one); `KRef`: a `KECCAK`'s output is `S` of its index, its
previous state `S` of the step it continues, its words in the reference. `KInvLive`: the executor's
tokens and link classes stay below `τ` (a cell holding a token holds `τ`'s, a written cell none, a class one
`τ`), its `KECCAK` outputs are `S`, each live state that of a step written and not continued.

From these, an instruction's token obligations (`TokOk`, `tokOk_of`) and a hint's (`HintTok`, `hintTok_of`)
hold at a state whose reads are written (`Reads`).
-/

namespace LeanVM.Guest.Mode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover.Exec

@[expose] public section

/-- **An instruction typed by the token map `τ`** in frame `fp`, `j` the index of a `KECCAK` among the run's,
on the reference `M`: what it reads or writes as a word holds no token; a `MUL` by a `1` is a copy, its
result holding its other operand's token; a `DEREF`'s two sides hold one token or none, and its pointer
none; a `KECCAK`'s message cells read and output cells none, the cell it creates a token in the token `j`,
and the cell it continues some token. -/
def OpTyped (τ : ℕ → Option ℕ) (M : ℕ → E) (fp j : ℕ) : Op → Prop
  | .xor a b c => τ (fp + a) = none ∧ τ (fp + b) = none ∧ τ (fp + c) = none
  | .mul a b c => (τ (fp + a) = none ∧ τ (fp + b) = none ∧ τ (fp + c) = none) ∨
    (τ (fp + b) = none ∧ M (fp + b) = 1 ∧ τ (fp + c) = τ (fp + a)) ∨
    (τ (fp + a) = none ∧ M (fp + a) = 1 ∧ τ (fp + c) = τ (fp + b))
  | .set o _ => τ (fp + o) = none
  | .deref a o o3 mode => τ (fp + a) = none ∧ ∀ b, (M (fp + a)).limb 0 * g ^ o = g ^ b →
    match mode with
    | .cell => τ b = τ (fp + o3)
    | _ => τ b = none
  | .jump c d f => τ (fp + c) = none ∧ τ (fp + d) = none ∧ τ (fp + f) = none
  | .keccak ins tok out _ flags => (∀ c, flags.skips c = false → τ (kCell fp ins c) = none) ∧
    ((flags.sw.isSome || flags.w0) = true → τ (fp + out) = none) ∧
    ((flags.sw.isSome || flags.w1) = true → τ (fp + (out + 1)) = none) ∧
    (flags.more = true → τ (fp + (out + 2)) = some j) ∧
    (flags.linked = true → ∃ w, τ (fp + tok) = some w)

/-- The state a `KECCAK` in frame `fp` continues, as `τ` names it: the output of the step whose token its token
cell holds, none for a fresh one. -/
def refPrev (τ : ℕ → Option ℕ) (S : ℕ → KeccakState) (fp tok : ℕ) (linked : Bool) : KeccakState :=
  if linked then (τ (fp + tok)).elim zeroState S else zeroState

/-- The words a `KECCAK` in frame `fp` leaves at its output cells on `M`, its output `O`: a stream write's
window `O`'s value with the cells' other bytes kept, else the output cells its flags write. -/
def KWrRef (M : ℕ → E) (fp out : ℕ) (flags : KeccakFlags) (O : KeccakState) : Prop :=
  match flags.sw with
  | some c =>
    streamCells c (M (fp + out)) (M (fp + (out + 1))) (outputValue O) = (M (fp + out), M (fp + (out + 1)))
  | none => (flags.w0 = true → M (fp + out) = firstOutputCell O) ∧
    (flags.w1 = true → M (fp + (out + 1)) = secondOutputCell flags.trunc O)

/-- **A `KECCAK` agreeing with the reference**, `v` its hinted value: its cells below `maxCells` (its token cell
when linked), its output `S j` of its message words, `v` and the state it continues, a stream write's cell `0`
without a low limb, and its output words the reference's. -/
def KRef (τ : ℕ → Option ℕ) (M : ℕ → E) (S : ℕ → KeccakState) (fp j : ℕ) (ins : Array ℕ) (tok out : ℕ)
    (imm : K) (flags : KeccakFlags) (v : Vector UInt8 18) : Prop :=
  (∀ c, kCell fp ins c < maxCells) ∧ (flags.linked = true → fp + tok < maxCells) ∧ fp + (out + 2) < maxCells ∧
    kOutput (kCells M fp ins flags) imm flags (refPrev τ S fp tok flags.linked) v = some (S j) ∧
    (flags.sw.isSome = true → (kCells M fp ins flags 0).limb 0 = 0) ∧ KWrRef M fp out flags (S j)

/-- A `KECCAK`'s output cells `τ` gives no token hold none. -/
theorem kWrites_tau {τ : ℕ → Option ℕ} {m : Mem} {fp out : ℕ} {flags : KeccakFlags} {O : KeccakState}
    (h0 : (flags.sw.isSome || flags.w0) = true → τ (fp + out) = none)
    (h1 : (flags.sw.isSome || flags.w1) = true → τ (fp + (out + 1)) = none) :
    ∀ x ∈ kWrites m fp out flags O, τ x.1 = none := by
  intro x hx
  unfold kWrites at hx
  cases hs : flags.sw with
  | some c =>
    rw [hs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h0 (by simp [hs])
    · exact h1 (by simp [hs])
  | none =>
    rw [hs] at hx
    rcases List.mem_append.mp hx with hx | hx <;> split_ifs at hx with hw <;>
      simp only [List.mem_singleton, List.not_mem_nil] at hx
    · rw [hx]; exact h0 (by simp [hs, hw])
    · rw [hx]; exact h1 (by simp [hs, hw])

/-- On a memory holding `M`'s words at a stream write's cells, a `KECCAK`'s writes are `M`'s words. -/
theorem kWrites_ref {M : ℕ → E} {m : Mem} {fp out : ℕ} {flags : KeccakFlags} {O : KeccakState}
    (hr : KWrRef M fp out flags O)
    (hp : flags.sw.isSome = true → m.peek (fp + out) = M (fp + out) ∧
      m.peek (fp + (out + 1)) = M (fp + (out + 1))) :
    ∀ x ∈ kWrites m fp out flags O, M x.1 = x.2 := by
  intro x hx
  unfold kWrites at hx
  unfold KWrRef at hr
  cases hs : flags.sw with
  | some c =>
    simp only [hs] at hx hr
    obtain ⟨ha, hb⟩ := hp (by simp [hs])
    rw [ha, hb, hr] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  | none =>
    rw [hs] at hx hr
    rcases List.mem_append.mp hx with hx | hx <;> split_ifs at hx with hw <;>
      simp only [List.mem_singleton, List.not_mem_nil] at hx
    · rw [hx]; exact hr.1 hw
    · rw [hx]; exact hr.2 hw

/-- **The executor's tokens below `τ`**: its `KECCAK` steps hold with outputs `S` (`KInv`), each step that wrote
a token nothing continues yet is live; a cell holding a token holds `τ`'s, of a step that wrote one; a written
cell holds none in `τ`; the cells of a class one in `τ`. -/
structure KInvLive (C : Ctx) (τ : ℕ → Option ℕ) (S : ℕ → KeccakState) (s : St) : Prop where
  kinv : KInv C s S
  alive : ∀ w < s.keccak.size, (s.keccak.getD w default).wrote = true → (∀ i, kPred s.keccak i ≠ some w) →
    s.live[w]? = some (S w)
  tok : ∀ c w, s.mem.tokenOf c = some w → w < s.keccak.size ∧ (s.keccak.getD w default).wrote = true ∧
    τ c = some w
  data : ∀ c, s.mem.written c = true → τ c = none
  cls : ∀ x y, SameCls s.mem x y → τ x = τ y

namespace KInvLive

variable {C : Ctx} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState} {s : St}

theorem noTok (h : KInvLive C τ S s) {c : ℕ} (hc : τ c = none) : s.mem.tokenOf c = none := by
  rcases ht : s.mem.tokenOf c with _ | w
  · rfl
  · rw [(h.tok c w ht).2.2] at hc; cases hc

theorem not_written (h : KInvLive C τ S s) {c w : ℕ} (hc : τ c = some w) : s.mem.written c = false := by
  cases hw : s.mem.written c
  · rfl
  · rw [h.data c hw] at hc; cases hc

/-- A cell `τ` gives the token `w` is in no class of another token. -/
theorem linkOk (h : KInvLive C τ S s) {a c w : ℕ} (ha : s.mem.tokenOf a = some w) (hc : τ c = some w) :
    s.mem.linkOk a c = true := by
  unfold Mem.linkOk
  rw [ha]
  rcases hc' : s.mem.tokenOf c with _ | w'
  · rfl
  · have := (h.tok c w' hc').2.2
    rw [hc] at this
    cases this
    simp

theorem tok_of_isSome (h : KInvLive C τ S s) {c : ℕ} (ht : (s.mem.tokenOf c).isSome = true) :
    ∃ w, s.mem.tokenOf c = some w ∧ τ c = some w := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
  exact ⟨w, hw, (h.tok c w hw).2.2⟩

end KInvLive

/-- **An instruction's token obligations from the tokens below `τ`**: at a state whose reads are written
(`Reads`) and whose written cells hold `M`'s words, an instruction typed by `τ`, a `KECCAK` agreeing with the
reference, taking its hinted value and continuing a step nothing continued yet meets `TokOk`. -/
theorem tokOk_of {C : Ctx} {M : ℕ → E} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState} {s : St} {op : Op}
    (h : KInvLive C τ S s) (hag : ∀ c v, s.mem.get c = some v → M c = v)
    (hty : OpTyped τ M s.fp s.keccak.size op) (hrd : Reads s op)
    (hk : ∀ ins tok out imm flags, op = .keccak ins tok out imm flags →
      ∃ v, KRef τ M S s.fp s.keccak.size ins tok out imm flags v ∧
        (flags.free = true → (kHint flags s.free).isSome = true) ∧ kFree flags s.free = v ∧
        ∀ w, flags.linked = true → τ (s.fp + tok) = some w → ∀ i, kPred s.keccak i ≠ some w) :
    TokOk M s op := by
  have nw : ∀ x, s.mem.written x = true → τ x = none := h.data
  cases op with
  | xor a b c => exact h.noTok hty.2.2
  | set o k => exact h.noTok hty
  | jump => trivial
  | mul a b c =>
    -- a copy of a token
    have copy : ∀ x, (s.mem.tokenOf (s.fp + x)).isSome = true → τ (s.fp + c) = τ (s.fp + x) →
        s.mem.written (s.fp + c) = false ∧ s.mem.linkOk (s.fp + x) (s.fp + c) = true := fun x hx hcx ↦ by
      obtain ⟨w, hw, hτ⟩ := h.tok_of_isSome hx
      rw [hτ] at hcx
      exact ⟨h.not_written hcx, h.linkOk hw hcx⟩
    rcases hrd with ⟨wa, wb⟩ | ⟨wc, wa, -⟩ | ⟨wc, wb, -⟩ | ⟨ta, -⟩ | ⟨-, tb⟩
    · have hc : τ (s.fp + c) = none := by
        rcases hty with h1 | h1 | h1
        · exact h1.2.2
        · rw [h1.2.2, nw _ wa]
        · rw [h1.2.2, nw _ wb]
      exact Or.inl ⟨h.noTok (nw _ wa), h.noTok (nw _ wb), h.noTok hc⟩
    · have hb : τ (s.fp + b) = none := by
        rcases hty with h1 | h1 | h1
        · exact h1.2.1
        · exact h1.1
        · rw [← h1.2.2, nw _ wc]
      exact Or.inl ⟨h.noTok (nw _ wa), h.noTok hb, h.noTok (nw _ wc)⟩
    · have ha : τ (s.fp + a) = none := by
        rcases hty with h1 | h1 | h1
        · exact h1.1
        · rw [← h1.2.2, nw _ wc]
        · exact h1.1
      exact Or.inl ⟨h.noTok ha, h.noTok (nw _ wb), h.noTok (nw _ wc)⟩
    · obtain ⟨w, -, hτ⟩ := h.tok_of_isSome ta
      have hca : τ (s.fp + c) = τ (s.fp + a) := by
        rcases hty with h1 | h1 | h1
        · rw [h1.1] at hτ; cases hτ
        · exact h1.2.2
        · rw [h1.1] at hτ; cases hτ
      exact Or.inr (Or.inl ⟨ta, copy a ta hca⟩)
    · obtain ⟨w, -, hτ⟩ := h.tok_of_isSome tb
      have hcb : τ (s.fp + c) = τ (s.fp + b) := by
        rcases hty with h1 | h1 | h1
        · rw [h1.2.1] at hτ; cases hτ
        · rw [h1.1] at hτ; cases hτ
        · exact h1.2.2
      exact Or.inr (Or.inr ⟨tb, copy b tb hcb⟩)
  | deref a o o3 mode =>
    intro b hb
    cases mode with
    | cell =>
      have hτ : τ b = τ (s.fp + o3) := hty.2 b hb
      refine ⟨fun hw ↦ h.noTok (by rw [← hτ, nw _ hw]), fun ht ↦ ?_⟩
      obtain ⟨w, hw, hτb⟩ := h.tok_of_isSome ht
      rw [hτb] at hτ
      exact ⟨h.not_written hτ.symm, h.linkOk hw hτ.symm⟩
    | pc => exact h.noTok (hty.2 b hb)
    | fp => exact h.noTok (hty.2 b hb)
  | keccak ins tok out imm flags =>
    obtain ⟨v, ⟨hlt, hbt, hbo, hS, hsw0, hwr⟩, hfr, hv, hlin⟩ := hk ins tok out imm flags rfl
    obtain ⟨-, hw0, hw1, hmore, -⟩ := hty
    obtain ⟨hmsg, hswW, hpres⟩ := hrd
    have hlt' : ∀ x ∈ kWrites s.mem s.fp out flags (S s.keccak.size), x.1 < maxCells := fun x hx ↦ by
      rcases kWrites_fst hx with e | e <;> omega
    -- the previous state, as the executor finds it
    have hprev : KPrev s tok flags.linked (refPrev τ S s.fp tok flags.linked)
        (if flags.linked then (τ (s.fp + tok)) else none)
        (if flags.linked then [s.fp + tok] else []) := by
      cases hl : flags.linked
      · exact Or.inr ⟨rfl, by simp [refPrev], by simp, by simp⟩
      · obtain ⟨w, hw, hτ⟩ := h.tok_of_isSome (hpres hl)
        obtain ⟨hwl, hwr', -⟩ := h.tok _ _ hw
        have hlive := h.alive w hwl hwr' (hlin w hl hτ)
        refine Or.inl ⟨rfl, hbt hl, w, hw, ?_, by simp [hτ], by simp⟩
        simp only [refPrev, ↓reduceIte, hτ, Option.elim_some]
        exact hlive
    -- a stream write's cells, written, hold `M`'s words
    have hpeek : flags.sw.isSome = true → s.mem.peek (s.fp + out) = M (s.fp + out) ∧
        s.mem.peek (s.fp + (out + 1)) = M (s.fp + (out + 1)) := fun hs ↦ by
      obtain ⟨wa, wb⟩ := hswW hs
      obtain ⟨va, hva⟩ := Mem.get_of_written wa
      obtain ⟨vb, hvb⟩ := Mem.get_of_written wb
      simp only [Mem.peek, hva, hvb, Option.getD_some]
      exact ⟨(hag _ _ hva).symm, (hag _ _ hvb).symm⟩
    have hnt := kWrites_tau (m := s.mem) (O := S s.keccak.size) hw0 hw1
    show KeccakModed M s ins tok out imm flags
    refine ⟨hmsg, hfr, by omega, _, _, _, S s.keccak.size, hprev, by rw [hv]; exact hS, hsw0,
      fun x hx ↦ ⟨hlt' x hx, kWrites_ref hwr hpeek x hx, h.noTok (hnt x hx)⟩, fun d hd ↦ ?_⟩
    have hm : flags.more = true := by
      unfold kMore at hd; split at hd
      · assumption
      · simp at hd
    have hd' : d = s.fp + (out + 2) := by simpa [kMore, hm] using hd
    subst hd'
    have hτd := hmore hm
    refine ⟨hbo, Mem.get_of_not_written (by rw [h.not_written hτd]; decide), ?_, fun x hx hs ↦ ?_⟩
    · rcases ht : s.mem.tokenOf (s.fp + (out + 2)) with _ | w
      · rfl
      · obtain ⟨hwl, -, hτw⟩ := h.tok _ _ ht
        rw [hτd] at hτw
        cases hτw
        omega
    · have := h.cls _ _ hs
      rw [hnt x hx, hτd] at this
      cases this

/-- **The cells a hint writes**: `c` is one of them at state `s`. -/
def HintDests (s : St) : Hint → ℕ → Prop
  | .alloc ptr _, c | .allocDyn ptr _, c | .allocArm ptr _ _, c | .allocFrames ptr _ _ _ _, c
  | .cellAddress ptr _, c | .log2Ceil _ ptr _ _, c | .inverse _ ptr, c => c = s.fp + ptr
  | .witnessStack _ base len, c => DestCell s (.stack base) 0 len c
  | .witnessHeap _ ptr lo len, c => DestCell s (.heap ptr) lo len c
  | .bitDecompose _ bits nbits, c | .bitDecomposeExp _ bits nbits, c => DestCell s bits 0 nbits c
  | .windowsExp _ dest pos _ _ count, c => DestCell s dest pos count c
  | .digitDecomposeExp _ dst _ ndigits _ _ _, c => DestCell s dst 0 ndigits c
  | .fieldLimbs _ base len, c => DestCell s (.stack base) 0 len c
  | _, _ => False
where
  /-- Cell `c` among the `n` from offset `off` of a run's start. -/
  DestCell (s : St) (d : BitsDest) (off n c : ℕ) : Prop := ∃ b, DestOk s (· = b) d ∧ ∃ k < n, c = b + off + k

/-- **A hint's token obligations from the tokens below `τ`**: the cells it writes hold no token in `τ`. -/
theorem hintTok_of {C : Ctx} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState} {s : St} {h : Hint}
    (hL : KInvLive C τ S s) (hd : ∀ c, HintDests s h c → τ c = none) : HintTok s h := by
  have dt : ∀ d off n, (∀ c, HintDests.DestCell s d off n c → τ c = none) → DestTok s d off n :=
    fun d off n hc b hb k hk ↦ hL.noTok (hc _ ⟨b, hb, k, hk, rfl⟩)
  cases h <;> first
    | exact hL.noTok (hd _ rfl)
    | exact dt _ _ _ hd
    | trivial

/-! ## The reference's tokens -/

section

variable {κ : ℕ} (prog : LeanIsaProgram) (C : Ctx) (img : MemoryImage κ) (τ : ℕ → Option ℕ)

/-- The number of `KECCAK` steps the reference run takes before step `k`: the index of its `KECCAK` at `k`. -/
noncomputable def kIdx (k : ℕ) : ℕ := (keccakStepsInRun prog img k Registers.initial).length

/-- The reference run's step `k` is a `KECCAK` continuing the token `w`, as `τ` names it at its frame below
`maxCells`. -/
def ContAt (k w : ℕ) : Prop :=
  ∃ pc fp ins tok out imm flags, fp < maxCells ∧ run prog img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ ∧
    C.ops[pc]? = some (.keccak ins tok out imm flags) ∧ flags.linked = true ∧ τ (fp + tok) = some w

/-- **The reference's token map**: on the reference run's first `n` steps, at their frames below `maxCells` (an
exponent past it names the same registers), each instruction is typed by `τ`
(`OpTyped`), each `KECCAK` agrees with the reference (`KRef`, its hinted value `V` of its index), continues a
token of an earlier `KECCAK` that no other step continues; the cells a hint writes, at a state agreeing with the
reference, and the public input's cells hold no token in `τ`. -/
structure RefTok (n : ℕ) (S : ℕ → KeccakState) (V : ℕ → Vector UInt8 18) : Prop where
  typed : ∀ k < n, ∀ pc fp op, fp < maxCells → run prog img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
    C.ops[pc]? = some op → OpTyped τ (refMem img) fp (kIdx prog img k) op
  exact : ∀ k < n, ∀ pc fp ins tok out imm flags, fp < maxCells →
    run prog img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
    C.ops[pc]? = some (.keccak ins tok out imm flags) →
    KRef τ (refMem img) S fp (kIdx prog img k) ins tok out imm flags (V (kIdx prog img k))
  linear : ∀ k k' w, ContAt prog C img τ k w → ContAt prog C img τ k' w → k = k'
  before : ∀ k w, ContAt prog C img τ k w → w < kIdx prog img k
  hints : ∀ s, (∀ c v, s.mem.get c = some v → refMem img c = v) →
    (∃ k < n, run prog img k Registers.initial = some ⟨g ^ s.pc, g ^ s.fp⟩) →
    ∀ h ∈ (C.hints[s.pc]?).getD [], ∀ c, HintDests s h c → τ c = none
  input : τ 0 = none ∧ τ 1 = none

/-- **The executor's `KECCAK` steps aligned with the reference's**: as many as the reference took so far, and
each continuation one the reference makes at an earlier step. -/
structure KAlign (s : St) : Prop where
  size : s.keccak.size = kIdx prog img s.steps
  cont : ∀ i w, kPred s.keccak i = some w → ∃ k < s.steps, ContAt prog C img τ k w

end

/-- **A `KECCAK` at the state's `pc` takes the hinted value `V` of its index**: it has one if it takes one. -/
def FreeAt (C : Ctx) (V : ℕ → Vector UInt8 18) (s : St) : Prop :=
  ∀ ins tok out imm flags, C.ops[s.pc]? = some (.keccak ins tok out imm flags) →
    (flags.free = true → (kHint flags s.free).isSome = true) ∧ kFree flags s.free = V s.keccak.size

/-- The states the executor's run of `C` reaches from `s0`, step by step. -/
def Reach (C : Ctx) (s0 : St) : St → Prop :=
  Relation.ReflTransGen (fun a b ↦ LeanVM.Prover.Exec.step C a = .ok b) s0

/-- **The run from `s0` takes the hinted values `V`**: after the hints at the `pc` of a state it reaches, a
`KECCAK` there takes `V` of its index (`FreeAt`). -/
def RunFree (C : Ctx) (s0 : St) (V : ℕ → Vector UInt8 18) : Prop :=
  ∀ s, Reach C s0 s → ∀ s1, ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1 → FreeAt C V s1

/-- A step: the hints at the `pc`, then its instruction. -/
theorem step_of {C : Ctx} {s s1 s' : St} {op : Op} (hop : C.ops[s.pc]? = some op)
    (e1 : ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1) (e : runOp C s1 op = .ok s') :
    LeanVM.Prover.Exec.step C s = .ok { s' with steps := s'.steps + 1 } := by
  simp only [LeanVM.Prover.Exec.step, e1, hop, Except.mapError]
  rw [show (Except.ok s1 : Except (ℕ × Fault) St) = pure s1 from rfl, pure_bind, e]
  rfl

/-- **An instruction's token obligations on the reference run**: at a state on the run (`OnRef`) whose reads are
written and whose words are the reference's, from the reference's token map and the executor's tokens below it,
aligned, a `KECCAK` taking the reference's hinted value. -/
theorem tokOk_ref {κ n : ℕ} {prog : LeanIsaProgram} {C : Ctx} {img : MemoryImage κ} {τ : ℕ → Option ℕ}
    {S : ℕ → KeccakState} {V : ℕ → Vector UInt8 18} {s : St} {op : Op} (hR : RefTok prog C img τ n S V)
    (h : KInvLive C τ S s) (ha : KAlign prog C img τ s) (hon : OnRef prog img n s)
    (hag : ∀ c v, s.mem.get c = some v → refMem img c = v) (hfree : FreeAt C V s) (hfp : s.fp < maxCells)
    (hop : C.ops[s.pc]? = some op) (hrd : Reads s op) : TokOk (refMem img) s op := by
  have hty := hR.typed s.steps hon.lt s.pc s.fp op hfp hon.fromInitial hop
  rw [← ha.size] at hty
  refine tokOk_of h hag hty hrd fun ins tok out imm flags e ↦ ?_
  subst e
  have hx := hR.exact s.steps hon.lt s.pc s.fp ins tok out imm flags hfp hon.fromInitial hop
  rw [← ha.size] at hx
  obtain ⟨hf1, hf2⟩ := hfree ins tok out imm flags hop
  refine ⟨_, hx, hf1, hf2, fun w hl hw i hi ↦ ?_⟩
  obtain ⟨k, hk, hc⟩ := ha.cont i w hi
  have := hR.linear k s.steps w hc ⟨s.pc, s.fp, ins, tok, out, imm, flags, hfp, hon.fromInitial, hop, hl, hw⟩
  omega

/-- **A hint's token obligations on the reference run**: the cells it writes hold no token. -/
theorem hintTok_ref {κ n : ℕ} {prog : LeanIsaProgram} {C : Ctx} {img : MemoryImage κ} {τ : ℕ → Option ℕ}
    {S : ℕ → KeccakState} {V : ℕ → Vector UInt8 18} {s : St} {h : Hint} (hR : RefTok prog C img τ n S V)
    (hL : KInvLive C τ S s)
    (hs : Fine (refMem img) s) (hon : OnRef prog img n s) (hh : h ∈ (C.hints[s.pc]?).getD []) : HintTok s h :=
  hintTok_of hL (hR.hints s hs.agree.get ⟨s.steps, hon.lt, hon.fromInitial⟩ h hh)

end

end LeanVM.Guest.Mode
