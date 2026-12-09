/-
  LeanVM.Guest.CoreMode.Fam.RefKeccakShapes

  The step lemmas of `KeccakExact`, one per input shape of `keccakInput` beyond the plain block: a fresh block with
  the key pair word, `start`, `chain`, an encoding, `nodeL`, `nodeR`, and any fresh or linked step from its input.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKeccak
public import LeanVM.Guest.B1.Sig.KRow

/-!
# `KeccakExact`, step by step

`KeccakExact rd σ a` (`RefOpen.lean`) asks a `KECCAK` atom for a previous state (`rd.TokenOf` of its token word
when it is linked, zero else), a hinted value and an input (`keccakInput`) whose permutation `O` its outputs carry:
the output clauses (`KOutOk`: a stream write's window and its cell `0`'s zero low limb, else the cells its flags
write, and under `more` its token word naming `O`).

* `keccakExact_of`: from the previous state, the hinted value, the input and `KOutOk`, any flags.
* `kOutOk_cells`, `kOutOk_stream`: the output clauses of a step writing cells, and of a stream write (no `more`).
* By input shape, `O` the permutation of the input `keccakInput` forms (`B1/Sig/KRow.lean`): `keccakExact_kp` (a
  fresh block with the key pair word and no value source), `keccakExact_start`, `keccakExact_chain`,
  `keccakExact_enc`, `keccakExact_nodeL`, `keccakExact_nodeR` (an addressed hash: its 40-byte prefix `pre` and its
  value payload), `keccakExact_fresh` and `keccakExact_linked` (any input, as `KDigest.keccakInput_digest` gives the
  digest's). A plain block is `keccakExact_plain` (`RefKeccakSteps.lean`), a sponge chain's `keccakExact_block`
  (`RefKeccak.lean`).
* `keccakShape_cover`: every flags combination is one of these shapes.

The guest's `KECCAK` flags (the core IR's, by count of atoms): plain `{w0, w1}`, `{more}`, `{more, cont}`,
`{odd, more, cont}`, `{w0, w1, more, cont}`, `{odd, w0, w1, cont}`, `{w0, w1, cont}`, `{w0}`; `{odd, more, kp}`;
`start` with `kp`, with `more` or a stream write, with or without `shift`; `chain` with `kp`, with `more` or a stream
write, once with `enc` and `trunc`; `nodeL`, `nodeR` with or without `kp`, every `shift`, with `more` or a stream
write; `dig` once, `{w0, w1, trunc}`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak LeanVM.Guest.B1.Sig

@[expose] public section

/-- **A `KECCAK`'s output clauses** with output `O`, its message cell `0` the word `c0`, its output words `os`: a
stream write's `c0` with a zero low limb and its window `O`'s value, else its first word the first output cell
under `w0` and its second the second under `w1`; under `more` its token word names `O`. -/
def KOutOk (rd : Reader) (flags : KeccakFlags) (c0 : E) (os : List E) (O : KeccakState) : Prop :=
  (match flags.sw with
    | some c => c0.limb 0 = 0 ∧ streamWindow c (os.getD 0 0) (os.getD 1 0) = outputValue O
    | none => (flags.w0 = true → os.getD 0 0 = firstOutputCell O) ∧
      (flags.w1 = true → os.getD 1 0 = secondOutputCell flags.trunc O)) ∧
  (flags.more = true → rd.TokenOf (os.getD 2 0) O)

variable {rd : Reader} {σ : Val} {msgs : List V} {tok : V} {outs : List V} {imm : ℕ} {flags : KeccakFlags}

/-- **The output clauses of a step writing cells.** -/
theorem kOutOk_cells {c0 : E} {os : List E} {O : KeccakState} (hsw : flags.sw = none)
    (h0 : flags.w0 = true → os.getD 0 0 = firstOutputCell O)
    (h1 : flags.w1 = true → os.getD 1 0 = secondOutputCell flags.trunc O)
    (hmore : flags.more = true → rd.TokenOf (os.getD 2 0) O) : KOutOk rd flags c0 os O := by
  unfold KOutOk
  rw [hsw]
  exact ⟨⟨h0, h1⟩, hmore⟩

/-- A stream write writes no token. -/
theorem more_of_sw {c : Fin 8} (hsw : flags.sw = some c) : flags.more = false := by
  have hv := flags.valid
  simp only [KeccakFlagBits.valid, hsw, Option.isNone_some, Bool.false_or, Bool.and_eq_true] at hv
  cases hm : flags.more
  · rfl
  · simp [hm] at hv

/-- **The output clauses of a stream write**: its cell `0` without a low limb, its two words holding `O`'s value
at the window. -/
theorem kOutOk_stream {c0 : E} {os : List E} {O : KeccakState} {c : Fin 8} (hsw : flags.sw = some c)
    (h0 : c0.limb 0 = 0) (hwin : streamWindow c (os.getD 0 0) (os.getD 1 0) = outputValue O) :
    KOutOk rd flags c0 os O := by
  unfold KOutOk
  rw [hsw]
  exact ⟨⟨h0, hwin⟩, fun h => by rw [more_of_sw hsw] at h; cases h⟩

/-- **A `KECCAK` is exact from its input**: the state it continues (its token word's when linked, zero else), a
hinted value `v`, the input `keccakInput` forms of them, and its output clauses on that input's permutation. -/
theorem keccakExact_of (prev : KeccakState) (v : Vector UInt8 18) {input : KeccakState}
    (hprev : flags.linked = true → rd.TokenOf (σ tok) prev) (hzero : flags.linked = false → prev = zeroState)
    (hin : keccakInput flags (cellsOf flags (msgs.map σ)) (K.ofBits imm) prev v.toList = some input)
    (hout : KOutOk rd flags (cellsOf flags (msgs.map σ) 0) (outs.map σ) (keccakF1600 input)) :
    KeccakExact rd σ (.keccak msgs tok outs imm flags) := by
  obtain ⟨ho, hm⟩ := hout
  unfold KeccakExact
  refine ⟨prev, v, input, ?_, hin, ?_⟩
  · cases hl : flags.linked
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hzero hl
    · simp only [↓reduceIte]; exact hprev hl
  · dsimp only
    exact ⟨ho, hm⟩

/-- **A fresh step from its input**: not linked, on the zero state. -/
theorem keccakExact_fresh (v : Vector UInt8 18) {input : KeccakState} (hl : flags.linked = false)
    (hin : keccakInput flags (cellsOf flags (msgs.map σ)) (K.ofBits imm) zeroState v.toList = some input)
    (hout : KOutOk rd flags (cellsOf flags (msgs.map σ) 0) (outs.map σ) (keccakF1600 input)) :
    KeccakExact rd σ (.keccak msgs tok outs imm flags) :=
  keccakExact_of zeroState v (fun h => by rw [hl] at h; cases h) (fun _ => rfl) hin hout

/-- **A linked step from its input**: continuing the state its token word names. -/
theorem keccakExact_linked (prev : KeccakState) (v : Vector UInt8 18) {input : KeccakState}
    (hl : flags.linked = true) (hprev : rd.TokenOf (σ tok) prev)
    (hin : keccakInput flags (cellsOf flags (msgs.map σ)) (K.ofBits imm) prev v.toList = some input)
    (hout : KOutOk rd flags (cellsOf flags (msgs.map σ) 0) (outs.map σ) (keccakF1600 input)) :
    KeccakExact rd σ (.keccak msgs tok outs imm flags) :=
  keccakExact_of prev v (fun _ => hprev) (fun h => by rw [hl] at h; cases h) hin hout

/-! ## By input shape -/

/-- A key pair word with no value source: a fresh odd block, no shift. -/
theorem flags_of_kp (hkp : flags.kp = true) (hs : flags.start = false) (hn : flags.nodeL = false)
    (hr : flags.nodeR = false) : flags.odd = true ∧ flags.cont = false ∧ flags.shift = none := by
  have hv := flags.valid
  simp only [KeccakFlagBits.valid, hkp, hs, hn, hr, List.count_cons, List.count_nil] at hv
  cases ho : flags.odd <;> cases hc : flags.cont <;> cases hsh : flags.shift <;> cases hch : flags.chain <;>
    simp_all

/-- **The input of a fresh block with the key pair word and no value source**: its prefix state. -/
theorem keccakInput_kp (hkp : flags.kp = true) (hs : flags.start = false) (hch : flags.chain = false)
    (hn : flags.nodeL = false) (hr : flags.nodeR = false) (hd : flags.dig = false) (cells : Fin 9 → E) (imm : K)
    (prev : KeccakState) (v : List UInt8) :
    keccakInput flags cells imm prev v = some (prefixState flags cells imm) := by
  obtain ⟨-, hc, -⟩ := flags_of_kp hkp hs hn hr
  rw [keccakInput_stages]
  unfold valueStage
  simp [hc, hs, hch, hn, hr, hd]

/-- **A fresh block with the key pair word**, no value source: the permutation of its prefix state. -/
theorem keccakExact_kp (hkp : flags.kp = true) (hs : flags.start = false) (hch : flags.chain = false)
    (hn : flags.nodeL = false) (hr : flags.nodeR = false) (hd : flags.dig = false)
    (hout : KOutOk rd flags (cellsOf flags (msgs.map σ) 0) (outs.map σ)
      (keccakF1600 (prefixState flags (cellsOf flags (msgs.map σ)) (K.ofBits imm)))) :
    KeccakExact rd σ (.keccak msgs tok outs imm flags) := by
  obtain ⟨-, hc, -⟩ := flags_of_kp hkp hs hn hr
  exact keccakExact_fresh default (by simp [KeccakFlagBits.linked, hc, hch, hn, hr])
    (keccakInput_kp hkp hs hch hn hr hd _ _ _ _) hout

/-- **A `start` row**: the addressed hash of its prefix `pre` and its hinted value `v`. -/
theorem keccakExact_start (hs : flags.start = true) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags (msgs.map σ)) (K.ofBits imm) pre)
    (ht : OddTail (cellsOf flags (msgs.map σ)) (2 ^ 16) 0) (v : Vector UInt8 18)
    (hout : KOutOk rd flags (cellsOf flags (msgs.map σ) 0) (outs.map σ)
      (keccakF1600 (xorRate zeroState (padBlock (pre ++ v.toList))))) :
    KeccakExact rd σ (.keccak msgs tok outs imm flags) := by
  obtain ⟨-, hc, hch, hl, hr, -⟩ := flags_of_start hs
  exact keccakExact_fresh v (by simp [KeccakFlagBits.linked, hc, hch, hl, hr])
    (keccakInput_start hs hp ht _ (by simp)) hout

/-- **A `chain` row**: the addressed hash of its prefix and the value of the state its token word names. -/
theorem keccakExact_chain (hs : flags.chain = true) (he : flags.enc = false) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags (msgs.map σ)) (K.ofBits imm) pre)
    (ht : OddTail (cellsOf flags (msgs.map σ)) (2 ^ 16) 0) (prev : KeccakState) (hprev : rd.TokenOf (σ tok) prev)
    (hout : KOutOk rd flags (cellsOf flags (msgs.map σ) 0) (outs.map σ)
      (keccakF1600 (xorRate zeroState (padBlock (pre ++ outputValue prev))))) :
    KeccakExact rd σ (.keccak msgs tok outs imm flags) :=
  keccakExact_linked prev default (by simp [KeccakFlagBits.linked, hs]) hprev
    (keccakInput_chain hs he hp ht _ _) hout

/-- **An encoding's `chain` row**: the hash of its prefix, the previous value and the counter, the hinted value's
first four bytes. -/
theorem keccakExact_enc (hs : flags.chain = true) (he : flags.enc = true) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags (msgs.map σ)) (K.ofBits imm) pre)
    (ht : OddTail (cellsOf flags (msgs.map σ)) (2 ^ 48) 0) (prev : KeccakState) (hprev : rd.TokenOf (σ tok) prev)
    (v : Vector UInt8 18)
    (hout : KOutOk rd flags (cellsOf flags (msgs.map σ) 0) (outs.map σ)
      (keccakF1600 (xorRate zeroState (padBlock (pre ++ (outputValue prev ++ v.toList.take 4)))))) :
    KeccakExact rd σ (.keccak msgs tok outs imm flags) :=
  keccakExact_linked prev v (by simp [KeccakFlagBits.linked, hs]) hprev
    (keccakInput_enc hs he hp ht _ (by simp)) hout

/-- **A left Merkle node**: the hash of its prefix, the previous value (the left child) and the hinted sibling. -/
theorem keccakExact_nodeL (hs : flags.nodeL = true) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags (msgs.map σ)) (K.ofBits imm) pre)
    (ht : OddTail (cellsOf flags (msgs.map σ)) 0 (2 ^ 32)) (prev : KeccakState) (hprev : rd.TokenOf (σ tok) prev)
    (v : Vector UInt8 18)
    (hout : KOutOk rd flags (cellsOf flags (msgs.map σ) 0) (outs.map σ)
      (keccakF1600 (xorRate zeroState (padBlock (pre ++ (outputValue prev ++ v.toList)))))) :
    KeccakExact rd σ (.keccak msgs tok outs imm flags) :=
  keccakExact_linked prev v (by simp [KeccakFlagBits.linked, hs]) hprev
    (keccakInput_nodeL hs hp ht _ (by simp)) hout

/-- **A right Merkle node**: the hash of its prefix, the hinted sibling and the previous value (the right child). -/
theorem keccakExact_nodeR (hs : flags.nodeR = true) {pre : List UInt8}
    (hp : RowPrefix flags (cellsOf flags (msgs.map σ)) (K.ofBits imm) pre)
    (ht : OddTail (cellsOf flags (msgs.map σ)) 0 (2 ^ 32)) (prev : KeccakState) (hprev : rd.TokenOf (σ tok) prev)
    (v : Vector UInt8 18)
    (hout : KOutOk rd flags (cellsOf flags (msgs.map σ) 0) (outs.map σ)
      (keccakF1600 (xorRate zeroState (padBlock (pre ++ (v.toList ++ outputValue prev)))))) :
    KeccakExact rd σ (.keccak msgs tok outs imm flags) :=
  keccakExact_linked prev v (by simp [KeccakFlagBits.linked, hs]) hprev
    (keccakInput_nodeR hs hp ht _ (by simp)) hout

/-! ## The shapes cover every flags -/

/-- **Every `KECCAK` is of one shape**: a plain block, a fresh block with the key pair word and no value source,
or one of `start`, `chain`, `nodeL`, `nodeR`, `dig` (the digest's input, `KDigest.keccakInput_digest`, through
`keccakExact_fresh`). -/
theorem keccakShape_cover (f : KeccakFlags) :
    plainFlags f = true ∨ (f.kp = true ∧ f.start = false ∧ f.chain = false ∧ f.nodeL = false ∧ f.nodeR = false ∧
      f.dig = false) ∨ f.start = true ∨ f.chain = true ∨ f.nodeL = true ∨ f.nodeR = true ∨ f.dig = true := by
  have hv := f.valid
  cases hs : f.start; swap; · exact Or.inr (Or.inr (Or.inl rfl))
  cases hc : f.chain; swap; · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  cases hl : f.nodeL; swap; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  cases hr : f.nodeR; swap; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  cases hd : f.dig; swap; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  cases hk : f.kp; swap; · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  refine Or.inl ?_
  simp only [KeccakFlagBits.valid, hs, hc, hl, hr, List.count_cons, List.count_nil] at hv
  cases hsh : f.shift <;> cases he : f.enc <;> simp_all [plainFlags]

end

end LeanVM.Guest.EndExec
