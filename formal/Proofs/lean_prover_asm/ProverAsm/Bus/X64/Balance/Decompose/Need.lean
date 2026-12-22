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

/-- **The transcript at the sides loop's head**: the `ProverState` at the eighth stack argument holding `sp` and the
proof so far with `bytes`, the proof's block the entry's or handed out since; the `ProverState`'s bytes and its
blocks' data memory, none of the runtime's and off the entry's `S` bytes of stack. -/
def DecTranscript (a : BalanceArgs) (S : Nat) (σ0 : RtState) (m0 : MachineData) (sp : Sponge)
    (bytes : List UInt8) (σ : RtState) (g : Nat → BitVec 64) (md : MachineData) : Prop :=
  ∃ pv, TranscriptTier.ProverStateAt σ md.dmem (g 30) sp (a.ps.proof ++ bytes) a.ps.openings
      { a.ps.heap with proof := pv } ∧ sp.ground = none ∧
    (pv.block 1 = a.ps.proofBlock ∨ ∀ b ∈ pv.block 1, b ∈ σ.live ∧ NewBlk σ0 m0 σ md b.1 b.2) ∧
    ∀ p, TranscriptTier.InRegions ((g 30, TranscriptTier.psSize) :: { a.ps.heap with proof := pv }.blocks) p →
      ¬σ.own p ∧ ¬scratchRet m0 S p ∧ (md.dmem.get? p).isSome

/-- **The blocks the drops free**: the leaves' column pointers, `w`, `public`, the layouts' offsets, each live and
handed out since the entry. -/
def DecLive (σ0 : RtState) (m0 : MachineData) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ j ∈ [33, 37, 38, 43, 47, 51], ∃ n, 0 < n ∧ (g j, n) ∈ σ.live ∧ NewBlk σ0 m0 σ d (g j) n

/-- **What the decomposition needs at the sides loop's head**, of the parts before it. -/
def DecNeed [Kraken.Labels] (a : BalanceArgs) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ w beta zeta sp bytes, DecModel a w beta zeta sp bytes ∧ DecStatic a σ0 m0 w beta zeta σ g d ∧
    DecTranscript a S σ0 m0 sp bytes σ g d ∧ DecLive σ0 m0 σ g d

/-! ## The data across a step

`DecStatic` reads only its blocks' bytes (`staticBases`): it holds after a step that keeps the live blocks and
memory, keeps those bytes and gives none of them to the runtime. -/

/-- The addresses of the blocks `DecStatic` reads. -/
def staticBases (g : Nat → BitVec 64) : List (BitVec 64) :=
  [g 55, g 37, g 38, g 59, g 66, g 73, g 43, g 47, g 51]

section
variable {σ0 σ σ' : RtState} {m0 d d' : MachineData}

/-- A block's bytes kept and none the runtime's. -/
def BlkKept (σ0 : RtState) (m0 : MachineData) (σ σ' : RtState) (d d' : MachineData) (b : BitVec 64) :
    Prop :=
  ∀ k, (b, k) ∈ σ.live → NewBlk σ0 m0 σ d b k → ∀ i < k,
    d'.dmem.get? (b + BitVec.ofNat 64 i) = d.dmem.get? (b + BitVec.ofNat 64 i) ∧ ¬σ'.own (b + BitVec.ofNat 64 i)

theorem Held.keep {b : BitVec 64} {n : Nat} (h : Held σ0 m0 σ d b n) (hl : KeepsLive σ σ')
    (hk : Kept d.dmem d'.dmem) (hb : BlkKept σ0 m0 σ σ' d d' b) : Held σ0 m0 σ' d' b n := by
  rcases h with h | ⟨k, hn, hlv, hm, hnw, hnew⟩
  · exact .inl h
  · exact .inr ⟨k, hn, hl _ hlv, fun i hi => hk _ (hm i hi), hnw,
      fun i hi => ⟨(hnew i hi).1, (hb k hlv ⟨hm, hnw, hnew⟩ i hi).2⟩⟩

/-- **Bytes in a kept block** at offset `o`, within its first `n` bytes. -/
theorem bytesAt_keep {b : BitVec 64} {n o : Nat} {bs : List UInt8} (hH : Held σ0 m0 σ d b n)
    (hb : BlkKept σ0 m0 σ σ' d d' b) (hn : o + bs.length ≤ n) (h : BytesAt d.dmem (off b o) bs) :
    BytesAt d'.dmem (off b o) bs := by
  intro i hi
  rcases hH with h0 | ⟨k, hk, hlv, hnb⟩
  · omega
  have e : off b o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, (hb k hlv hnb (o + i) (by omega)).1, ← e]
  exact h i hi

theorem length_flatMap_toBytes (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have : x.toBytes.length = 24 := by simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    omega

/-- **Scalars in a kept block.** -/
theorem esAt_keep {b : BitVec 64} {xs : List E} (hH : Held σ0 m0 σ d b (24 * xs.length))
    (hb : BlkKept σ0 m0 σ σ' d d' b) (h : EsAt d.dmem b xs) : EsAt d'.dmem b xs := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [show b = off b 0 by simp [off]] at h2 ⊢
  exact bytesAt_keep hH hb (by rw [length_flatMap_toBytes]; omega) h2

/-- **A word in a kept block.** -/
theorem usizeAt_keep {b : BitVec 64} {n o v : Nat} (hH : Held σ0 m0 σ d b n) (hb : BlkKept σ0 m0 σ σ' d d' b)
    (hn : o + 8 ≤ n) (h : UsizeAt d.dmem (off b o) v) : UsizeAt d'.dmem (off b o) v :=
  ⟨h.1, bytesAt_keep hH hb (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hn) h.2⟩

/-- **`DecStatic` across a step** that keeps the live blocks and memory and its blocks' bytes. -/
theorem DecStatic.keep {a : BalanceArgs} {w zeta : List E} {beta : E} {g : Nat → BitVec 64}
    (h : DecStatic a σ0 m0 w beta zeta σ g d) (hl : KeepsLive σ σ') (hk : Kept d.dmem d'.dmem)
    (hb : ∀ b ∈ staticBases g, BlkKept σ0 m0 σ σ' d d' b) : DecStatic a σ0 m0 w beta zeta σ' g d' := by
  obtain ⟨hz, hzH, hz1, hz2, hz3, hw, hwH, hw1, hs, hp1, hp2, hpH, hp⟩ := h
  have hbz : BlkKept σ0 m0 σ σ' d d' (g 55) := hb _ (by simp [staticBases])
  have hbw : BlkKept σ0 m0 σ σ' d d' (g 37) := hb _ (by simp [staticBases])
  have hbp : BlkKept σ0 m0 σ σ' d d' (g 38) := hb _ (by simp [staticBases])
  have hbs : ∀ l < 3, BlkKept σ0 m0 σ σ' d d' (g (59 + 7 * l)) ∧ BlkKept σ0 m0 σ σ' d d' (g (43 + 4 * l)) := by
    intro l hl3
    match l, hl3 with
    | 0, _ => exact ⟨hb _ (by simp [staticBases]), hb _ (by simp [staticBases])⟩
    | 1, _ => exact ⟨hb _ (by simp [staticBases]), hb _ (by simp [staticBases])⟩
    | 2, _ => exact ⟨hb _ (by simp [staticBases]), hb _ (by simp [staticBases])⟩
  refine ⟨esAt_keep hzH hbz hz, hzH.keep hl hk hbz, hz1, hz2, hz3, esAt_keep hwH hbw hw, hwH.keep hl hk hbw, hw1,
    fun l hl3 => ?_, hp1, hp2, hpH.keep hl hk hbp, fun s hs16 => ?_⟩
  · obtain ⟨h1, h2, h3, h3H, h4, h5, ⟨h6n, h6⟩, h6H, h7, h8⟩ := hs l hl3
    obtain ⟨hb1, hb2⟩ := hbs l hl3
    exact ⟨h1, h2, esAt_keep h3H hb1 h3, h3H.keep hl hk hb1, h4, h5,
      ⟨h6n, fun i hi => usizeAt_keep h6H hb2 (by omega) (h6 i hi)⟩, h6H.keep hl hk hb2, h7, h8⟩
  · obtain ⟨h1, h2⟩ := hp s hs16
    have : 16 * s + 16 ≤ 16 * 2 ^ busBits := by omega
    exact ⟨usizeAt_keep hpH hbp (by omega) h1, usizeAt_keep hpH hbp (by omega) h2⟩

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

end

end

end ProverAsm.Bus.X64.Balance.Decompose
