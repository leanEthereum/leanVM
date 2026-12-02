/-
  LeanVM.Protocol.Verifier.DeferredShape

  The claim a deferring verifier accepts is of the verifier's shape: the bytecode's point has the
  bytecode's log-length.
-/

module

public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Protocol.Verifier.Deferred
import LeanVM.Protocol.WithHash
import LeanVM.Protocol.WithHashBridge

/-!
# The shapes of the accepted claims

The claimed evaluator (`claimedBytecodeValue c`) answers only at the point of `c`, so a run of
the deferring verifier that returns passes through its call at `c`'s point, which is the
verifier's own: the bus's `bytecodeLow` and the bytecode share's sumcheck point. Its length is fixed by the program
(`verifyDeferred_shaped`).

The run is read through `VerifierProgram.Returns` (`returns_of_runProof`: an accepted proof's
program may return `true`), and every phase on the way is walked with
`VerifierProgram.returns_bind`:

* `readSizes_logBytecode`: the layout's bytecode log-size is `Nat.log2 bytecode.length` less
  `busBits`;
* `busLayout_depth_ge`: the push side's GKR depth is at least the bytecode's log-size, so the
  bus point's `take` keeps all of it.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

@[expose] public section

namespace VerifierProgram

variable {α : Type}

/-- A program's successful run returns what the program may return. -/
theorem returns_of_run (H : Bytes → Id Digest256) (F : KeccakState → Id KeccakState) {p :
    VerifierProgram α} :
    ∀ {s : VerifierProgramState} {a : α} {s' : VerifierProgramState}, runWithHash H F p s = some (a, s') → Returns p a := by
  induction p with
  | ret b =>
    intro s a s' h
    simp only [runWithHash] at h
    cases h
    exact .ret b
  | fail => intro s a s' h; simp [runWithHash] at h
  | read k ih =>
    intro s a s' h
    simp only [runWithHash] at h
    rcases hs : s.stream with _ | ⟨x, xs⟩ <;> rcases hg : s.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · simp [pure] at h
    · simp [pure] at h
    · exact .read x (ih x h)
    · simp [pure] at h
  | sample k ih => intro s a s' h; simp only [runWithHash] at h; exact .sample _ (ih _ h)
  | grind bits k ih =>
    intro s a s' h
    simp only [runWithHash] at h
    rcases hs : s.stream with _ | ⟨n, xs⟩ <;> rcases hg : s.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · simp [pure] at h
    · simp [pure] at h
    · revert h
      generalize absorbNonce F s.sponge n = pr
      obtain ⟨pow, sp⟩ := pr
      intro h
      change (if _ then _ else _) = _ at h
      split at h
      · exact .grind bits (ih h)
      · simp [pure] at h
    · simp [pure] at h
  | commit height width k ih =>
    intro s a s' h
    simp only [runWithHash] at h
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩ <;>
      rcases hg : s.sponge.ground with _ | g <;> simp only [hs, hg] at h
    all_goals first | exact .commit height width (ih h) | simp [pure] at h
  | query i ps k ih =>
    intro s a s' h
    obtain ⟨_, _, _, _, _, rows, _, _, _, hk⟩ := (runWithHash_query_eq_some_iff H F i ps k s _).mp h
    exact .query i ps rows (ih rows hk)

/-- An accepted proof's program may return `true`. -/
theorem returns_of_runProof (H : Bytes → Id Digest256) (F : KeccakState → Id KeccakState) {P : VerifierProgram Bool}
    {seed : KeccakState} {π : Proof} (h : runProofWithHash H F P seed π = true) : Returns P true := by
  unfold runProofWithHash at h
  revert h
  match hr : runWithHash H F P ⟨⟨seed, [], none⟩, π.stream, π.openings, []⟩ with
  | some (true, s) => exact fun _ ↦ returns_of_run H F hr
  | some (false, _) => intro h; simp at h
  | none => intro h; simp at h

/-- `sampleN n` returns `n` challenges. -/
theorem returns_sampleN : ∀ {n : ℕ} {xs : List E}, Returns (sampleChallenges n) xs → xs.length = n
  | 0, xs, h => by rw [returns_ret h]; rfl
  | n + 1, xs, h => by
    unfold sampleChallenges at h
    obtain ⟨_, -, h⟩ := returns_bind h
    obtain ⟨ys, hys, h⟩ := returns_bind h
    rw [returns_ret h, List.length_cons, returns_sampleN hys]

/-- A requirement that may return holds. -/
theorem returns_require {c : Prop} [Decidable c] {u : Unit} (h : Returns (require c) u) : c := by
  unfold require at h
  split at h
  · assumption
  · cases h

end VerifierProgram

end
end LeanVM.Protocol.Compile

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A sumcheck's point has one challenge per round. -/
theorem returns_sumcheck {count : ℕ} :
    ∀ {eqs : List (Option E)} {claim : E} {x : List E × E},
      VerifierProgram.Returns (sumcheck claim count eqs) x → x.1.length = eqs.length
  | [], claim, x, h => by unfold sumcheck at h; rw [VerifierProgram.returns_ret h]; rfl
  | e :: es, claim, x, h => by
    unfold sumcheck at h
    obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
    obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
    obtain ⟨⟨pt, fin⟩, hp, h⟩ := VerifierProgram.returns_bind h
    rw [VerifierProgram.returns_ret h, List.length_cons, List.length_cons, ← returns_sumcheck hp]

/-- A GKR step of `step` levels adds `step` coordinates to the point. -/
theorem returns_gkrStep {step : ℕ} {last : Bool} {s t : GkrState}
    (h : VerifierProgram.Returns (gkrStep step last s) t) :
    t.point.length = step + s.point.length := by
  unfold gkrStep at h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨⟨x, cl⟩, hx, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨y, hy, h⟩ := VerifierProgram.returns_bind h
  rw [VerifierProgram.returns_ret h, List.length_append, VerifierProgram.returns_sampleN hy,
      returns_sumcheck hx,
    List.length_map]

/-- The GKR walk over `n` levels adds `n` coordinates to the point. -/
theorem returns_gkrLayers :
    ∀ (n : ℕ) {s t : GkrState}, VerifierProgram.Returns (gkrLayers n s) t →
      t.point.length = n + s.point.length
  | 0, s, t, h => by unfold gkrLayers at h; rw [VerifierProgram.returns_ret h, zero_add]
  | 1, s, t, h => by
    unfold gkrLayers at h
    obtain ⟨s1, h1, h⟩ := VerifierProgram.returns_bind h
    rw [returns_gkrLayers 0 h, returns_gkrStep h1]
    omega
  | n + 2, s, t, h => by
    unfold gkrLayers at h
    split at h
    · obtain ⟨s1, h1, h⟩ := VerifierProgram.returns_bind h
      rw [returns_gkrLayers (n + 1) h, returns_gkrStep h1]
      omega
    · obtain ⟨s1, h1, h⟩ := VerifierProgram.returns_bind h
      rw [returns_gkrLayers n h, returns_gkrStep h1]
      omega

/-- The GKR point has the depth's length. -/
theorem returns_verifyGkrGrandProducts {depth : ℕ} {x : E × List E × List E}
    (h : VerifierProgram.Returns (verifyGkrGrandProducts depth) x) : x.2.1.length = depth := by
  unfold verifyGkrGrandProducts at h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨t, ht, h⟩ := VerifierProgram.returns_bind h
  rw [VerifierProgram.returns_ret h]
  exact (returns_gkrLayers depth ht).trans (add_zero _)

/-- The claimed bytecode value is checked only at the claimed point. -/
theorem returns_claimed_bytecode {c : BytecodeClaim} {words : List K} {point : List E} {v : E}
    {u : Unit} (h : VerifierProgram.Returns (claimedBytecodeValue c words point v) u) :
    point = c.bytecodePoint :=
  (VerifierProgram.returns_require h).1

/-- The bytecode share's point is the bytecode's low coordinates, then one per tuple slot bit. -/
theorem returns_bytecodeShare {weights low : List E} {x : E × List E × E}
    (h : VerifierProgram.Returns (bytecodeShare weights low) x) :
    x.2.1.length = low.length + busBits := by
  unfold bytecodeShare at h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨⟨pt, cl⟩, hp, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  rw [VerifierProgram.returns_ret h, List.length_append, returns_sumcheck hp, List.length_replicate]

/-- `log2Strict` gives `Nat.log2`. -/
theorem log2Strict_eq {n k : ℕ} (h : log2Strict n = some k) : k = Nat.log2 n := by
  unfold log2Strict at h
  split at h
  · next hn =>
    simp only [Option.some.injEq] at h
    rw [← h]
    unfold bitLength
    split <;> omega
  · cases h

/-- `log2Ceil N` is at least `k` once `2 ^ k ≤ N`. -/
theorem le_log2Ceil_of_two_pow_le {k N : ℕ} (h : 2 ^ k ≤ N) : k ≤ log2Ceil N := by
  rcases k with _ | k
  · exact Nat.zero_le _
  · have hk : 2 ^ k ≤ N - 1 := by rw [pow_succ] at h; have := Nat.one_le_two_pow (n := k); omega
    have hN : N - 1 ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
    unfold log2Ceil bitLength
    simp only [hN, ↓reduceIte]
    exact Nat.succ_le_succ ((Nat.le_log2 hN).mpr hk)

/-- The second component of `stack_offsets`' placing fold sums the block sizes. -/
theorem foldl_place_snd (w : ℕ → ℕ) :
    ∀ (l : List ℕ) (acc : List ℕ × ℕ),
      (l.foldl (fun (acc : List ℕ × ℕ) i ↦ (acc.1.set i acc.2, acc.2 + w i)) acc).2 =
        acc.2 + (l.map w).sum
  | [], acc => by simp
  | i :: l, acc => by
    rw [List.foldl_cons, foldl_place_snd w l, List.map_cons, List.sum_cons]
    simp only
    omega

/-- The push side's GKR depth is at least the bytecode's log-size. -/
theorem busLayout_depth_ge (logMemory logBytecode : ℕ) (blocks : List BusBlock) :
    logBytecode ≤ (busLayout [0, logMemory, logBytecode] blocks).depth := by
  show logBytecode ≤ (stackOffsets ([0, logMemory, logBytecode] ++ blocks.map (·.logRows))).2
  unfold stackOffsets
  simp only
  rw [foldl_place_snd, zero_add]
  apply le_log2Ceil_of_two_pow_le
  refine List.le_sum_of_mem (List.mem_map.mpr ⟨2, ?_, rfl⟩)
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_range]
  simp

/-- The layout `readAnnouncedSizes` returns has the bytecode's log-size, in tuples of `2 ^ busBits`. -/
theorem readSizes_logBytecode {bytecode : List K} {x : Layout × ℕ}
    (h : VerifierProgram.Returns (readAnnouncedSizes bytecode) x) :
    x.1.logBytecode + busBits = Nat.log2 bytecode.length := by
  rw [readAnnouncedSizes_eq] at h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  have ho := (sizesOf_spec (returns_liftOption h)).layout
  unfold buildLayout minLogMem maxLogMem at ho
  split at ho
  · simp at ho
  · next logLength hlog =>
    split at ho
    · next hc =>
      simp only [Option.some.injEq] at ho
      rw [← ho, ← log2Strict_eq hlog]
      show logLength - busBits + busBits = logLength
      omega
    · simp at ho

/-- A positive `n` with no bit in common with `n - 1` is `2 ^ log₂ n`: otherwise bit `log₂ n` is set
in both. -/
theorem two_pow_log2_of_and_pred {n : ℕ} (hn : 0 < n) (h : n &&& (n - 1) = 0) :
    2 ^ Nat.log2 n = n := by
  have hle := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hn)
  have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at hlt
  generalize Nat.log2 n = k at hle hlt ⊢
  by_contra hne
  have bit : ∀ m, 2 ^ k ≤ m → m < 2 ^ k * 2 → m.testBit k = true := fun m h1 h2 ↦ by
    rw [show m = 2 ^ k + (m - 2 ^ k) by omega, Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow (show m - 2 ^ k < 2 ^ k by omega)]
    rfl
  have t : (n &&& (n - 1)).testBit k = false := by rw [h, Nat.zero_testBit]
  rw [Nat.testBit_and, bit n hle hlt, bit (n - 1) (by omega) (by omega)] at t
  cases t

/-- `readAnnouncedSizes` returns only on a bytecode of a power-of-two length. -/
theorem readSizes_pow {bytecode : List K} {x : Layout × ℕ}
    (h : VerifierProgram.Returns (readAnnouncedSizes bytecode) x) :
    2 ^ Nat.log2 bytecode.length = bytecode.length := by
  rw [readAnnouncedSizes_eq] at h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  have ho := (sizesOf_spec (returns_liftOption h)).layout
  unfold buildLayout minLogMem maxLogMem at ho
  split at ho
  · simp at ho
  · next logLength hlog =>
    unfold log2Strict at hlog
    split at hlog
    · next hn => exact two_pow_log2_of_and_pred hn.1 hn.2
    · cases hlog

/-- The bus asks for the bytecode at a point of length `logBytecode + busBits`. -/
theorem verifyBusBalance_bytecodePoint {c : BytecodeClaim} {layout : Layout} {b : BusResult}
    (h : VerifierProgram.Returns (verifyBusBalance (claimedBytecodeValue c) layout) b) :
    c.bytecodePoint.length = layout.logBytecode + busBits := by
  unfold verifyBusBalance at h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨⟨cr, point, tv⟩, hg, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨⟨share, bp, value⟩, hs, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, hv, -⟩ := VerifierProgram.returns_bind h
  have hd := busLayout_depth_ge layout.logMemory layout.logBytecode layout.push
  have hp : point.length = _ := returns_verifyGkrGrandProducts hg
  have hb := returns_bytecodeShare hs
  simp only at hb
  rw [← returns_claimed_bytecode hv, hb, List.length_take, hp]
  omega

/-- **The verifier's claims, of the verifier's shapes**: a run of the verifier on the claimed
evaluator that may return makes claims of the lengths the program fixes. -/
theorem verifyExecution_shaped {c : BytecodeClaim} {bytecode : List K} {publicInput : Digest256}
    {u : Unit} (h : VerifierProgram.Returns (verifyExecutionClaims (claimedBytecodeValue c) bytecode
        publicInput) u) :
    c.bytecodePoint.length = Nat.log2 bytecode.length := by
  unfold verifyExecutionClaims at h
  obtain ⟨⟨layout, r⟩, hl, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, hb, -⟩ := VerifierProgram.returns_bind h
  rw [verifyBusBalance_bytecodePoint hb]
  exact readSizes_logBytecode hl

/-- **The verifier's claim has the bytecode's length**: a run of the verifier on the claimed
evaluator that may return claims the bytecode at a point of `n` coordinates, the bytecode of `2^n`
words. -/
theorem verifyExecution_pow {c : BytecodeClaim} {bytecode : List K} {publicInput : Digest256}
    {u : Unit} (h : VerifierProgram.Returns (verifyExecutionClaims (claimedBytecodeValue c) bytecode
        publicInput) u) :
    2 ^ c.bytecodePoint.length = bytecode.length := by
  rw [verifyExecution_shaped h]
  unfold verifyExecutionClaims at h
  obtain ⟨_, hl, -⟩ := VerifierProgram.returns_bind h
  exact readSizes_pow hl

/-- **An accepted proof's claims are of the verifier's shapes**: a proof the deferring verifier
accepts claims the bytecode at a point of the bytecode's log-length. -/
theorem verifyDeferred_shaped {bytecode : List K} {iv publicInput : Digest256} {c : BytecodeClaim}
    {π : Proof} (h : verifyDeferred bytecode iv publicInput c π = true) :
    c.bytecodePoint.length = Nat.log2 bytecode.length := by
  rw [verifyDeferred_eq_withHash] at h
  have hP := VerifierProgram.returns_of_runProof keccak256 keccakF1600 h
  rw [deferredProgram_eq] at hP
  obtain ⟨_, hu, -⟩ := VerifierProgram.returns_bind hP
  exact verifyExecution_shaped hu

end
end LeanVM.Protocol.Verifier
