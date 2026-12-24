module

public import ProverAsm.Bus.X64.Balance.Decompose.Head
public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Model.Bus.Balance.ScriptLaws

/-!
# `prove_balance`'s decomposition: what it needs at the sides loop's head

The facts the part from the sides loop's head (`cD 0`, directive 4805) to the return reads of the parts before it,
on the ghosts `g` of `cD 0`, a runtime state `σ` and memory `d`:

- **the model** (`DecModel`): the transcript ran `proveBalance`'s prefix (`prefixScript`: the weights `w`, `β`, the
  GKR) to `(w, β, ζ)` from the entry's sponge, leaving `sp` and appending `bytes`; `proveBalance` is that prefix
  then `busDecompose` (`proveBalance_split`);
- **the data** (`DecStatic`): `ζ`'s `Vec` at `1392(%rsp)` (ghosts 54 to 56), `μ` its length; `w` at ghost 37 and
  its copy in side 0's and 1's entries; side `l`'s entry at `1680 + 64 l` (its blocks, the layout's offsets at
  `1296 + 32 l`, its weights, `β`'s three words); `public`'s slices into the stacked bytecode at ghost 38. The
  frame's slots enter only through the cut's ghosts, and every buffer is in a live block handed out since the entry
  (`Held`), so the facts hold across a step that keeps those blocks' bytes (`DecStatic.keep`);
- **the transcript** (`DecTranscript`): the `ProverState` at the eighth stack argument holding `sp` and the proof
  so far with `bytes`, the proof's block the entry's or handed out since; the `ProverState` and its blocks none of
  the runtime's and off the entry's stack;
- **the blocks the drops free** (`DecLive`): the leaves' column pointers (ghost 33), `w` (37), `public` (38), the
  three layouts' offsets (43, 47, 51), each live in `σ` and handed out since the entry.

The side `l`'s weights are `w` for push and pull and `countWeights` for count, its `β` `β` and `0`
(`sideW`, `sideBeta`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Statement
open ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverAsm.Bus.X64

@[expose] public section

/-! ## The model -/

/-- The sides' blocks of the instance. -/
def push (a : BalanceArgs) : List Block := (sidesOf a.L).1
def pull (a : BalanceArgs) : List Block := (sidesOf a.L).2.1
def count (a : BalanceArgs) : List Block := (sidesOf a.L).2.2

/-- The sides' layouts, the count side at the push side's depth. -/
def lays (a : BalanceArgs) : List LeafLayout :=
  [layout (push a), layout (pull a), { layout (count a) with mu := (layout (push a)).mu }]

/-- **`proveBalance`'s prefix**: the weights, `β`, the GKR on the specification's leaves; its value `(w, β, ζ)`. -/
def prefixScript (a : BalanceArgs) : Script (List E × E × List E) :=
  let D := (layout (push a)).mu
  (Script.sampleN (2 ^ busBits)).bind fun w ↦ Script.sampleE.bind fun beta ↦
  let leaves := specLeaves a.L a.colsA w beta
  (gkrA D (treeLayers D leaves.1) (treeLayers D leaves.2.1) (treeLayers D leaves.2.2)).bind fun g ↦
  .ret (w, beta, g.2.1)

/-- The rest of `proveBalance` from the prefix's value. -/
def restScript (a : BalanceArgs) (r : List E × E × List E) : Script BusProof :=
  busDecompose (push a) (pull a) (count a) (layout (push a)) (layout (pull a))
    { layout (count a) with mu := (layout (push a)).mu } a.colsA a.L.bytecode.toArray (ownersOfLayout a.L)
    tableSpans r.2.2 r.1 r.2.1

/-- **`proveBalance` is the prefix, then the rest.** -/
theorem proveBalance_split (a : BalanceArgs) :
    proveBalance (push a) (pull a) (count a) a.colsA a.L.bytecode.toArray (ownersOfLayout a.L) tableSpans
      (specLeaves a.L a.colsA) = (prefixScript a).bind (restScript a) := by
  unfold proveBalance prefixScript restScript
  simp only [script_bind_assoc, script_ret_bind]

/-- The model's state at the sides loop's head: the prefix ran from the entry's sponge to `(w, β, ζ)`, `sp`,
`bytes`. -/
def DecModel (a : BalanceArgs) (w : List E) (beta : E) (zeta : List E) (sp : Sponge) (bytes : List UInt8) : Prop :=
  transcriptRun (prefixScript a) a.ps.sponge = some ((w, beta, zeta), sp, bytes)

/-! ## The memory -/

/-- Side `l`'s weights and `β`. -/
def sideW (w : List E) (l : Nat) : List E := if l = 2 then countWeights else w
def sideBeta (beta : E) (l : Nat) : E := if l = 2 then 0 else beta

/-- The side `l`'s blocks' address and count, from the entry's arguments. -/
def sideBlocks (m0 : MachineData) : Nat → BitVec 64 × Nat
  | 0 => (reg m0 .rsi, (reg m0 .rdx).toNat)
  | 1 => (reg m0 .rcx, (reg m0 .r8).toNat)
  | _ => (reg m0 .r9, stackArg m0 1)

/-- The bytes of the words `ws`, little-endian, one after the other. -/
def wordsBytes (ws : List (BitVec 64)) : List UInt8 :=
  ws.flatMap fun w => LeanVM.Protocol.KeccakHash.wordBytes w.toNat.toUInt64

/-- The `usize`s `xs` from `p`, 8 bytes each. -/
def WordsAt (d : DataMem) (p : BitVec 64) (xs : List Nat) : Prop :=
  NoWrap p (8 * xs.length) ∧ ∀ i (h : i < xs.length), UsizeAt d (off p (8 * i)) xs[i]

/-- **The `n` bytes at `b` are a block of the parts before**: none, or the start of a live block handed out since
the entry. -/
def Held (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) (b : BitVec 64) (n : Nat) : Prop :=
  n = 0 ∨ ∃ k, n ≤ k ∧ (b, k) ∈ σ.live ∧ NewBlk σ0 m0 σ d b k

/-- `public`'s column `s`: the stacked bytecode's chunk `s`, of `len >>> busBits` words. -/
def pubLen (a : BalanceArgs) : Nat := a.L.bytecode.length >>> busBits
def pubAddr (a : BalanceArgs) (m0 : MachineData) (s : Nat) : Nat := stackArg m0 4 + 8 * (s * pubLen a)

/-- **The data the decomposition reads**, `w`, `β`, `ζ` the model's, each in a block of the parts before (`Held`).
-/
def DecStatic (a : BalanceArgs) (σ0 : RtState) (m0 : MachineData) (w : List E) (beta : E) (zeta : List E)
    (σ : RtState) (g : Nat → BitVec 64) (md : MachineData) : Prop :=
  let d := md.dmem
  -- `ζ`'s `Vec` (its words the cut's), `μ` its length
  EsAt d (g 55) zeta ∧ Held σ0 m0 σ md (g 55) (24 * zeta.length) ∧ (g 56).toNat = zeta.length ∧
    zeta.length ≤ (g 54).toNat ∧ zeta.length = (layout (push a)).mu ∧
  -- `w`, 16 scalars
  EsAt d (g 37) w ∧ Held σ0 m0 σ md (g 37) (24 * w.length) ∧ w.length = 2 ^ busBits ∧
  -- the sides' entries
  (∀ l < 3, g (57 + 7 * l) = (sideBlocks m0 l).1 ∧ (g (58 + 7 * l)).toNat = (sideBlocks m0 l).2 ∧
    EsAt d (g (59 + 7 * l)) (sideW w l) ∧ Held σ0 m0 σ md (g (59 + 7 * l)) (24 * (sideW w l).length) ∧
    (g (60 + 7 * l)).toNat = (sideW w l).length ∧
    (sideBeta beta l).toBytes = wordsBytes [g (61 + 7 * l), g (62 + 7 * l), g (63 + 7 * l)] ∧
    WordsAt d (g (43 + 4 * l)) ((lays a).getD l ⟨0, []⟩).offsets ∧
    Held σ0 m0 σ md (g (43 + 4 * l)) (8 * ((lays a).getD l ⟨0, []⟩).offsets.length) ∧
    (g (44 + 4 * l)).toNat = ((lays a).getD l ⟨0, []⟩).offsets.length ∧
    (g (45 + 4 * l)).toNat = ((lays a).getD l ⟨0, []⟩).mu) ∧
  -- `public`: the stacked bytecode's sixteen columns as slices into it
  (g 40).toNat = 2 ^ busBits ∧ NoWrap (g 38) (16 * 2 ^ busBits) ∧ Held σ0 m0 σ md (g 38) (16 * 2 ^ busBits) ∧
  ∀ s < 2 ^ busBits, UsizeAt d (off (g 38) (16 * s)) (pubAddr a m0 s) ∧
    UsizeAt d (off (g 38) (16 * s + 8)) (pubLen a)

/-- **The transcript at the sides loop's head**: the `ProverState` at the eighth stack argument holding `sp` and the proof
so far with `bytes`, each byte of the proof's block the runtime's or not data memory at the entry, or the entry's proof
block's (a `send` may move the proof into a block it frees later); the `ProverState`'s bytes and its
blocks' data memory, none of the runtime's, off the entry's `S` bytes of stack and none of `U`'s. -/
def DecTranscript (a : BalanceArgs) (S : Nat) (σ0 : RtState) (m0 : MachineData) (sp : Sponge)
    (bytes : List UInt8) (σ : RtState) (g : Nat → BitVec 64) (md : MachineData) (U : BitVec 64 → Prop) : Prop :=
  ∃ pv, TranscriptTier.ProverStateAt σ md.dmem (g 30) sp (a.ps.proof ++ bytes) a.ps.openings
      { a.ps.heap with proof := pv } ∧ sp.ground = none ∧
    (∀ p, TranscriptTier.InRegions (pv.block 1) p → σ0.own p ∨ (m0.dmem.get? p).isNone ∨
      TranscriptTier.InRegions a.ps.proofBlock p) ∧
    ∀ p, TranscriptTier.InRegions ((g 30, TranscriptTier.psSize) :: { a.ps.heap with proof := pv }.blocks) p →
      ¬σ.own p ∧ ¬scratchRet m0 S p ∧ (md.dmem.get? p).isSome ∧ ¬U p

/-- `DecTranscript` with fewer bytes `U` to avoid. -/
theorem DecTranscript.weaken {a : BalanceArgs} {S : Nat} {σ0 σ : RtState} {m0 md : MachineData} {sp : Sponge}
    {bytes : List UInt8} {g : Nat → BitVec 64} {U U' : BitVec 64 → Prop}
    (h : DecTranscript a S σ0 m0 sp bytes σ g md U) (hU : ∀ p, U' p → U p) :
    DecTranscript a S σ0 m0 sp bytes σ g md U' := by
  obtain ⟨pv, h1, h2, h3, h4⟩ := h
  exact ⟨pv, h1, h2, h3, fun p hp => ⟨(h4 p hp).1, (h4 p hp).2.1, (h4 p hp).2.2.1, fun hu => (h4 p hp).2.2.2 (hU p hu)⟩⟩

/-- **The blocks the drops free**: the leaves' column pointers, `w`, `public`, the layouts' offsets, each live and
handed out since the entry. -/
def DecLive (σ0 : RtState) (m0 : MachineData) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ j ∈ [33, 37, 38, 43, 47, 51], ∃ n, 0 < n ∧ (g j, n) ∈ σ.live ∧ NewBlk σ0 m0 σ d (g j) n

/-- **The runtime at the entry, widened by the entry's proof block**: what the runtime owned then, or a byte of
the proof's block then. A `send` may free that block, and a later allocation may hand its bytes out again, so the
decomposition counts them where the blocks come from. -/
def widen (a : BalanceArgs) (σ0 : RtState) : RtState :=
  { σ0 with own := fun p => σ0.own p ∨ InRegions a.ps.proofBlock p }

theorem own_widen {a : BalanceArgs} {σ0 : RtState} {p : BitVec 64} (h : σ0.own p) : (widen a σ0).own p := .inl h

/-! ## The data across a step

`DecStatic` reads only the regions `staticRegs`, each in a block of the parts before (`DecStatic.held`): it holds
after a step that keeps the live blocks and memory, keeps those regions' bytes and gives none of those blocks to the
runtime (`DecStatic.frame`), in particular after one that keeps those blocks' bytes (`DecStatic.keep`). -/

/-- Side `l`'s regions `DecStatic` reads: its weights and its layout's offsets. -/
def sideRegs (a : BalanceArgs) (w : List E) (g : Nat → BitVec 64) (l : Nat) : List (BitVec 64 × Nat) :=
  [(g (59 + 7 * l), 24 * (sideW w l).length), (g (43 + 4 * l), 8 * ((lays a).getD l ⟨0, []⟩).offsets.length)]

/-- **The regions `DecStatic` reads**: `ζ`, `w`, `public`, the sides' weights and the layouts' offsets. -/
def staticRegs (a : BalanceArgs) (w zeta : List E) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  [(g 55, 24 * zeta.length), (g 37, 24 * w.length), (g 38, 16 * 2 ^ busBits)] ++ sideRegs a w g 0 ++
    sideRegs a w g 1 ++ sideRegs a w g 2

/-- A side's region is one `DecStatic` reads. -/
theorem sideRegs_mem {a : BalanceArgs} {w zeta : List E} {g : Nat → BitVec 64} {l : Nat} (hl : l < 3) :
    ∀ x ∈ sideRegs a w g l, x ∈ staticRegs a w zeta g := fun x hx => by
  unfold staticRegs
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> simp only [List.mem_append] <;> tauto

/-- The ghosts of the blocks the drops free (`DecLive`). -/
def liveGhosts : List Nat := [33, 37, 38, 43, 47, 51]

/-- **The bytes the `ProverState` keeps off**: those `DecStatic` reads and the first byte of each block the drops
free. -/
def DecAvoid (a : BalanceArgs) (w zeta : List E) (g : Nat → BitVec 64) (p : BitVec 64) : Prop :=
  (∃ x ∈ staticRegs a w zeta g, ∃ i < x.2, p = x.1 + BitVec.ofNat 64 i) ∨ ∃ j ∈ liveGhosts, p = g j

/-- **What the decomposition needs at the sides loop's head**, of the parts before it: the model, the data, the
transcript, its `ProverState` and blocks apart from the data's and the drops' blocks (`DecAvoid`), and the blocks the
drops free. -/
def DecNeed [Kraken.Labels] (a : BalanceArgs) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ w beta zeta sp bytes, DecModel a w beta zeta sp bytes ∧ DecStatic a σ0 m0 w beta zeta σ g d ∧
    DecTranscript a S σ0 m0 sp bytes σ g d (DecAvoid a w zeta g) ∧ DecLive σ0 m0 σ g d

section
variable {σ0 σ σ' : RtState} {m0 d d' : MachineData}

/-- A block's bytes kept and none the runtime's. -/
def BlkKept (σ0 : RtState) (m0 : MachineData) (σ σ' : RtState) (d d' : MachineData) (b : BitVec 64) :
    Prop :=
  ∀ k, (b, k) ∈ σ.live → NewBlk σ0 m0 σ d b k → ∀ i < k,
    d'.dmem.get? (b + BitVec.ofNat 64 i) = d.dmem.get? (b + BitVec.ofNat 64 i) ∧ ¬σ'.own (b + BitVec.ofNat 64 i)

/-- The `n` bytes at `b` kept. -/
def RegKept (d d' : MachineData) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.dmem.get? (b + BitVec.ofNat 64 i) = d.dmem.get? (b + BitVec.ofNat 64 i)

theorem Held.keep {b : BitVec 64} {n : Nat} (h : Held σ0 m0 σ d b n)
    (hl : 0 < n → ∀ k, (b, k) ∈ σ.live → NewBlk σ0 m0 σ d b k → (b, k) ∈ σ'.live) (hk : Kept d.dmem d'.dmem)
    (ho : 0 < n → ∀ k, (b, k) ∈ σ.live → NewBlk σ0 m0 σ d b k → ∀ i < k, ¬σ'.own (b + BitVec.ofNat 64 i)) :
    Held σ0 m0 σ' d' b n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exact .inl h0
  rcases h with h | ⟨k, hn, hlv, hm, hnw, hnew⟩
  · exact .inl h
  · exact .inr ⟨k, hn, hl hpos k hlv ⟨hm, hnw, hnew⟩, fun i hi => hk _ (hm i hi), hnw,
      fun i hi => ⟨(hnew i hi).1, ho hpos k hlv ⟨hm, hnw, hnew⟩ i hi⟩⟩

/-- **Bytes in a kept region** at offset `o`, within its first `n` bytes. -/
theorem bytesAt_keep {b : BitVec 64} {n o : Nat} {bs : List UInt8} (hc : RegKept d d' b n)
    (hn : o + bs.length ≤ n) (h : BytesAt d.dmem (off b o) bs) : BytesAt d'.dmem (off b o) bs := by
  intro i hi
  have e : off b o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, hc (o + i) (by omega), ← e]
  exact h i hi

theorem length_flatMap_toBytes (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have : x.toBytes.length = 24 := by simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    omega

/-- **Scalars in a kept region.** -/
theorem esAt_keep {b : BitVec 64} {xs : List E} (hc : RegKept d d' b (24 * xs.length)) (h : EsAt d.dmem b xs) :
    EsAt d'.dmem b xs := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [show b = off b 0 by simp [off]] at h2 ⊢
  exact bytesAt_keep (by simpa [off] using hc) (by rw [length_flatMap_toBytes]; omega) h2

/-- **A word in a kept region.** -/
theorem usizeAt_keep {b : BitVec 64} {n o v : Nat} (hc : RegKept d d' b n) (hn : o + 8 ≤ n)
    (h : UsizeAt d.dmem (off b o) v) : UsizeAt d'.dmem (off b o) v :=
  ⟨h.1, bytesAt_keep hc (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hn) h.2⟩

/-- **Each region `DecStatic` reads is in a block of the parts before.** -/
theorem DecStatic.held {a : BalanceArgs} {w zeta : List E} {beta : E} {g : Nat → BitVec 64}
    (h : DecStatic a σ0 m0 w beta zeta σ g d) : ∀ x ∈ staticRegs a w zeta g, Held σ0 m0 σ d x.1 x.2 := by
  obtain ⟨-, hzH, -, -, -, -, hwH, -, hs, -, -, hpH, -⟩ := h
  have hside : ∀ l < 3, ∀ x ∈ sideRegs a w g l, Held σ0 m0 σ d x.1 x.2 := fun l hl x hx => by
    simp only [sideRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hs l hl).2.2.2.1
    · exact (hs l hl).2.2.2.2.2.2.2.1
  intro x hx
  simp only [staticRegs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (((rfl | rfl | rfl) | hx) | hx) | hx
  · exact hzH
  · exact hwH
  · exact hpH
  · exact hside 0 (by decide) x hx
  · exact hside 1 (by decide) x hx
  · exact hside 2 (by decide) x hx

/-- **`DecStatic` across a step** that keeps its regions' blocks live and memory, gives the runtime none of them
and keeps their bytes. -/
theorem DecStatic.frame {a : BalanceArgs} {w zeta : List E} {beta : E} {g : Nat → BitVec 64}
    (h : DecStatic a σ0 m0 w beta zeta σ g d)
    (hl : ∀ x ∈ staticRegs a w zeta g, 0 < x.2 → ∀ k, (x.1, k) ∈ σ.live → NewBlk σ0 m0 σ d x.1 k →
      (x.1, k) ∈ σ'.live)
    (hk : Kept d.dmem d'.dmem)
    (ho : ∀ x ∈ staticRegs a w zeta g, 0 < x.2 → ∀ k, (x.1, k) ∈ σ.live → NewBlk σ0 m0 σ d x.1 k → ∀ i < k,
      ¬σ'.own (x.1 + BitVec.ofNat 64 i))
    (hc : ∀ x ∈ staticRegs a w zeta g, RegKept d d' x.1 x.2) : DecStatic a σ0 m0 w beta zeta σ' g d' := by
  obtain ⟨hz, hzH, hz1, hz2, hz3, hw, hwH, hw1, hs, hp1, hp2, hpH, hp⟩ := h
  have mz : (g 55, 24 * zeta.length) ∈ staticRegs a w zeta g := by simp [staticRegs]
  have mw : (g 37, 24 * w.length) ∈ staticRegs a w zeta g := by simp [staticRegs]
  have mp : (g 38, 16 * 2 ^ busBits) ∈ staticRegs a w zeta g := by simp [staticRegs]
  have ms : ∀ l < 3, (g (59 + 7 * l), 24 * (sideW w l).length) ∈ staticRegs a w zeta g ∧
      (g (43 + 4 * l), 8 * ((lays a).getD l ⟨0, []⟩).offsets.length) ∈ staticRegs a w zeta g := fun l hl =>
    ⟨sideRegs_mem hl _ (by simp [sideRegs]), sideRegs_mem hl _ (by simp [sideRegs])⟩
  refine ⟨esAt_keep (hc _ mz) hz, hzH.keep (hl _ mz) hk (ho _ mz), hz1, hz2, hz3, esAt_keep (hc _ mw) hw,
    hwH.keep (hl _ mw) hk (ho _ mw), hw1, fun l hl3 => ?_, hp1, hp2, hpH.keep (hl _ mp) hk (ho _ mp),
    fun s hs16 => ?_⟩
  · obtain ⟨h1, h2, h3, h3H, h4, h5, ⟨h6n, h6⟩, h6H, h7, h8⟩ := hs l hl3
    obtain ⟨ma, mb⟩ := ms l hl3
    exact ⟨h1, h2, esAt_keep (hc _ ma) h3, h3H.keep (hl _ ma) hk (ho _ ma), h4, h5,
      ⟨h6n, fun i hi => usizeAt_keep (hc _ mb) (by omega) (h6 i hi)⟩, h6H.keep (hl _ mb) hk (ho _ mb), h7, h8⟩
  · obtain ⟨h1, h2⟩ := hp s hs16
    have : 16 * s + 16 ≤ 16 * 2 ^ busBits := by omega
    exact ⟨usizeAt_keep (hc _ mp) (by omega) h1, usizeAt_keep (hc _ mp) (by omega) h2⟩

/-- **`DecStatic` across a step** that keeps the live blocks and memory and the bytes of its regions' blocks. -/
theorem DecStatic.keep {a : BalanceArgs} {w zeta : List E} {beta : E} {g : Nat → BitVec 64}
    (h : DecStatic a σ0 m0 w beta zeta σ g d) (hl : KeepsLive σ σ') (hk : Kept d.dmem d'.dmem)
    (hb : ∀ x ∈ staticRegs a w zeta g, BlkKept σ0 m0 σ σ' d d' x.1) : DecStatic a σ0 m0 w beta zeta σ' g d' :=
  h.frame (fun _ _ _ _ hlv _ => hl _ hlv) hk (fun x hx _ k hlv hnb i hi => (hb x hx k hlv hnb i hi).2)
    fun x hx i hi => by
    rcases h.held x hx with h0 | ⟨k, hn, hlv, hnb⟩
    · omega
    · exact (hb x hx k hlv hnb i (by omega)).1

/-- **`DecStatic` on other ghosts** that agree from 37 to 77, the ones it reads. -/
theorem DecStatic.ghosts {a : BalanceArgs} {w zeta : List E} {beta : E} {g g' : Nat → BitVec 64}
    (h : DecStatic a σ0 m0 w beta zeta σ g d) (hg : ∀ j, 37 ≤ j → j < 78 → g' j = g j) :
    DecStatic a σ0 m0 w beta zeta σ g' d := by
  obtain ⟨hz, hzH, hz1, hz2, hz3, hw, hwH, hw1, hs, hp1, hp2, hpH, hp⟩ := h
  simp only [DecStatic]
  rw [hg 55 (by omega) (by omega), hg 56 (by omega) (by omega), hg 54 (by omega) (by omega),
    hg 37 (by omega) (by omega), hg 40 (by omega) (by omega), hg 38 (by omega) (by omega)]
  refine ⟨hz, hzH, hz1, hz2, hz3, hw, hwH, hw1, fun l hl => ?_, hp1, hp2, hpH, hp⟩
  rw [hg (57 + 7 * l) (by omega) (by omega), hg (58 + 7 * l) (by omega) (by omega),
    hg (59 + 7 * l) (by omega) (by omega), hg (60 + 7 * l) (by omega) (by omega),
    hg (61 + 7 * l) (by omega) (by omega), hg (62 + 7 * l) (by omega) (by omega),
    hg (63 + 7 * l) (by omega) (by omega), hg (43 + 4 * l) (by omega) (by omega),
    hg (44 + 4 * l) (by omega) (by omega), hg (45 + 4 * l) (by omega) (by omega)]
  exact hs l hl

/-! ## The entry's runtime widened -/

section
variable {σ0' : RtState}

/-- A block handed out since the entry, counted from more of the entry's bytes. -/
theorem NewBlk.widen (hw : ∀ p, σ0.own p → σ0'.own p) {b : BitVec 64} {n : Nat} (h : NewBlk σ0 m0 σ d b n) :
    NewBlk σ0' m0 σ d b n :=
  ⟨h.1, h.2.1, fun i hi => ⟨(h.2.2 i hi).1.imp_left (hw _), (h.2.2 i hi).2⟩⟩

theorem Held.widen (hw : ∀ p, σ0.own p → σ0'.own p) {b : BitVec 64} {n : Nat} (h : Held σ0 m0 σ d b n) :
    Held σ0' m0 σ d b n :=
  h.imp id fun ⟨k, hn, hlv, hnb⟩ => ⟨k, hn, hlv, NewBlk.widen hw hnb⟩

theorem DecStatic.widen (hw : ∀ p, σ0.own p → σ0'.own p) {a : BalanceArgs} {w zeta : List E} {beta : E}
    {g : Nat → BitVec 64} (h : DecStatic a σ0 m0 w beta zeta σ g d) : DecStatic a σ0' m0 w beta zeta σ g d := by
  obtain ⟨hz, hzH, hz1, hz2, hz3, hw', hwH, hw1, hs, hp1, hp2, hpH, hp⟩ := h
  refine ⟨hz, hzH.widen hw, hz1, hz2, hz3, hw', hwH.widen hw, hw1, fun l hl => ?_, hp1, hp2, hpH.widen hw, hp⟩
  obtain ⟨h1, h2, h3, h3H, h4, h5, h6, h6H, h7, h8⟩ := hs l hl
  exact ⟨h1, h2, h3, h3H.widen hw, h4, h5, h6, h6H.widen hw, h7, h8⟩

theorem DecLive.widen (hw : ∀ p, σ0.own p → σ0'.own p) {g : Nat → BitVec 64} (h : DecLive σ0 m0 σ g d) :
    DecLive σ0' m0 σ g d := fun j hj =>
  let ⟨n, hn, hlv, hnb⟩ := h j hj
  ⟨n, hn, hlv, NewBlk.widen hw hnb⟩

end

/-- **`staticRegs` on other ghosts** that agree from 37 to 77. -/
theorem staticRegs_ghosts {a : BalanceArgs} {w zeta : List E} {g g' : Nat → BitVec 64}
    (hg : ∀ j, 37 ≤ j → j < 78 → g' j = g j) : staticRegs a w zeta g' = staticRegs a w zeta g := by
  have hs : ∀ l < 3, sideRegs a w g' l = sideRegs a w g l := fun l hl => by
    rw [sideRegs, sideRegs, hg (59 + 7 * l) (by omega) (by omega), hg (43 + 4 * l) (by omega) (by omega)]
  rw [staticRegs, staticRegs, hg 55 (by omega) (by omega), hg 37 (by omega) (by omega), hg 38 (by omega) (by omega),
    hs 0 (by decide), hs 1 (by decide), hs 2 (by decide)]

/-- **`DecAvoid` on other ghosts** that agree from 33 to 77 but the claims' (34 to 36). -/
theorem decAvoid_ghosts {a : BalanceArgs} {w zeta : List E} {g g' : Nat → BitVec 64}
    (hg : ∀ j, 33 ≤ j → j < 78 → j ≠ 34 → j ≠ 35 → j ≠ 36 → g' j = g j) :
    DecAvoid a w zeta g' = DecAvoid a w zeta g := by
  funext p
  have hl : ∀ j ∈ liveGhosts, g' j = g j := fun j hj => by
    simp only [liveGhosts, List.mem_cons, List.not_mem_nil, or_false] at hj
    exact hg j (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold DecAvoid
  rw [staticRegs_ghosts fun j h1 h2 => hg j (by omega) h2 (by omega) (by omega) (by omega)]
  exact propext (or_congr_right ⟨fun ⟨j, hj, he⟩ => ⟨j, hj, he.trans (hl j hj)⟩,
    fun ⟨j, hj, he⟩ => ⟨j, hj, he.trans (hl j hj).symm⟩⟩)

end

end

end ProverAsm.Bus.X64.Balance.Decompose
