module

public import ProverAsm.Commit.X64.Absorb.AC
public import ProverAsm.Commit.X64.Absorb.A28
public import ProverAsm.Commit.X64.Absorb.C28
public import ProverAsm.Commit.X64.Absorb.Loop

/-!
# `MerkleBuilder::absorb`: the cut tree's chunks' loop, its facts and its head

A cut tree's block of `n` leaves goes in chunks of `c = min(n, 256)` leaves (`n` a multiple of `c`). Chunk `k`
(`first + k c` on) is hashed into the scratch's first half and climbed to the cut there, level by level,
between the scratch's two halves; its tops are copied into the tree. The model (`Builder.absorb`) hashes every
leaf first, then climbs each chunk (`scratchStep`): the builder after chunks `0 .. k` is `cutSt`, and a chunk's
climb after `t` levels is `Builder.climb` of height `t` (`climb_succ`). The leaves and the levels below the cut are not in the tree's buffer, so
the builder of `cutSt` is in memory at each chunk's head.

- `PB`: the facts the loop keeps, with the builder in the model's state `stc`;
- `LoopG`: the loop's constants (the cut, the chunk's bytes, the tops' count, the chunk's digests' bytes);
- `ChunkG`: chunk `k`'s index, rows and bytes left;
- `PH`: at the loop's head `cH`, chunk `k` next.

`c28_step` goes from `c28` to the head of chunk `0`.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open ProverAsm.Statement (BufAt stackOf)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Keccak (chunk spongeFrom)

set_option Elab.async false

@[expose] public section

/-! ## The model -/

/-- The builder after the block's leaves and its chunks `0 .. k` of `c` leaves climbed to the cut. -/
abbrev cutSt (st : Builder) (first : Nat) (xs : List K) (c k : Nat) : Builder :=
  (List.range k).foldl (scratchStep keccakF1600 first c) (leavesSt st first xs)

theorem cutSt_with (st : Builder) (first : Nat) (xs : List K) (c k : Nat) :
    cutSt st first xs c k = { leavesSt st first xs with nodes := (cutSt st first xs c k).nodes } :=
  scratch_with first c _ _

@[simp] theorem cutSt_cut (st : Builder) (first : Nat) (xs : List K) (c k : Nat) :
    (cutSt st first xs c k).cut = st.cut := by rw [cutSt_with]; simp

@[simp] theorem cutSt_numLeaves (st : Builder) (first : Nat) (xs : List K) (c k : Nat) :
    (cutSt st first xs c k).numLeaves = st.numLeaves := by rw [cutSt_with]; simp

@[simp] theorem cutSt_leaves (st : Builder) (first : Nat) (xs : List K) (c k : Nat) :
    (cutSt st first xs c k).leaves = st.leaves := by rw [cutSt_with]; simp

@[simp] theorem cutSt_lanes (st : Builder) (first : Nat) (xs : List K) (c k : Nat) :
    (cutSt st first xs c k).lanes = st.lanes := by rw [cutSt_with]; simp

@[simp] theorem cutSt_units (st : Builder) (first : Nat) (xs : List K) (c k : Nat) :
    (cutSt st first xs c k).units = st.units := by rw [cutSt_with]; simp

/-- The test of a whole chunk left (`cmpq; ja`): the chunk's bytes `c` above the bytes left `l`. -/
theorem chunkTest_apply (c l : BitVec 64) :
    ((!CmpOp.apply .ult .W64 c l) && !CmpOp.apply .eq .W64 c l) = decide (l.toNat < c.toNat) := by
  rw [eq_apply]
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h1 : c.toNat < l.toNat <;> by_cases h2 : c.toNat = l.toNat <;> simp [h1, h2] <;> omega

/-- `x << 5`, below `2^64`. -/
theorem shl5_toNat (x : BitVec 64) (hx : 32 * x.toNat < 2 ^ 64) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 5)).toNat = 32 * x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show x.toNat * 2 ^ 5 < 2 ^ 64 by omega)]
  omega

/-- A climb from level `0` writes no leaf: each level writes the one above. -/
theorem climb_nodes0 (s : Builder) (f n i : Nat) : ∀ t, (s.climb keccakF1600 0 f n t).nodes 0 i = s.nodes 0 i
  | 0 => rfl
  | t + 1 => by
    rw [climb_succ, climbLevel_nodes]
    split
    · omega
    · exact climb_nodes0 s f n i t

/-- The chunks' climbs write no leaf. -/
theorem cutSt_nodes0 (st : Builder) (first : Nat) (xs : List K) (c i : Nat) :
    ∀ k, (cutSt st first xs c k).nodes 0 i = (leavesSt st first xs).nodes 0 i
  | 0 => rfl
  | k + 1 => by
    rw [cutSt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, scratchStep, climb_nodes0]
    exact cutSt_nodes0 st first xs c i k

/-! ## The loop's facts -/

/-- The loop's constants: a cut tree, the cut (ghosts 32 and 30), the chunk's bytes (31), the tops' count
`n >> cut` (36), the chunk's digests' bytes (37). -/
def LoopG (st : Builder) (g : Nat → BitVec 64) : Prop :=
  st.cut ≠ 0 ∧ (g 32).toNat = st.cut ∧ (g 30).toNat = st.cut ∧
    (g 31).toNat = st.leaves.rowBytes * (g 23).toNat ∧ (g 36).toNat = (g 20).toNat >>> st.cut ∧
    (g 37).toNat = 32 * (g 23).toNat

/-- Chunk `k`: its index (ghost `ik`), its rows (`ir`, the rows' address plus `k` chunks' bytes), the bytes
left from it (`il`). -/
def ChunkG (m0 : MachineData) (xs : List K) (g : Nat → BitVec 64) (k ik ir il : Nat) : Prop :=
  (g ik).toNat = k ∧ g ir = reg m0 .rdx + BitVec.ofNat 64 (k * (g 31).toNat) ∧
    (g il).toNat = 8 * xs.length - k * (g 31).toNat

/-- The loop's facts with the builder in the model's state `stc`: the block's flag was clear, the entry's
flags (if any) are the blocks' count, the direction flag, the shape, the block, the constants, the flags with
the block's set; the nodes and the counters `Y` as at the entry but the bytes `stc` may have written; the
builder of `stc`. -/
def PB [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat)
    (xs : List K) (stc : Builder) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  done (first >>> (g 25).toNat) = false ∧ (∀ f, fp = some f → f.2 = (g 24).toNat) ∧ d.df = false ∧
    Shape st xs g ∧ Block st first g ∧ LoopG st g ∧
    OnceAt rt S σ0 m0 X fp (fun i => done i || i == first >>> (g 25).toNat) g d ∧
    (∀ a, Y a → (m0.dmem.get? a).isSome → ¬BuilderWrites (reg m0 .rdi) np up ups stc a →
      d.dmem.get? a = m0.dmem.get? a) ∧
    ∀ fp', OnceLockAt d.dmem (off (reg m0 .rdi) 288) (some fp') →
      BuilderAt d.dmem (reg m0 .rdi) lanes stc np up ups (some fp')

/-- At the loop's head `cH`, chunk `k` next: the builder after the chunks before it. -/
def PH [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat)
    (xs : List K) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB rt S lanes σ0 m0 X Y st np up ups fp done first xs (cutSt st first xs (g 23).toNat k) g d ∧
    ChunkG m0 xs g k 33 34 35 ∧ k < (g 20).toNat / (g 23).toNat

/-- Level `j`'s `m` nodes from `f` of the model's `s`, written, their digests at `X` in `d`, 32 bytes each. -/
def LevelAt (d : DataMem) (s : Builder) (j f m : Nat) (X : BitVec 64) : Prop :=
  ∀ i < m, ∃ v, s.nodes j (f + i) = some v ∧ BytesAt d (X + BitVec.ofNat 64 (32 * i)) (digestBytes v)

/-- The frame's byte at offset `o`: the frame is the `fsz + 8` bytes below the entry's RSP plus 8. -/
def frameAt (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o

/-- At `cL`, after chunk `k`'s leaves: the scratch's first half holds them. -/
def PL [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat)
    (xs : List K) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PH rt S lanes σ0 m0 X Y st np up ups fp done first xs k g d ∧
    LevelAt d.dmem (cutSt st first xs (g 23).toNat k) 0 (first + k * (g 23).toNat) (g 23).toNat (frameAt m0 96)

/-- **A level climbed in memory**: `hash_many_from_state_uninit` of level `j`'s `m` nodes from `f` (`m`, `f`
even) at `X`, 64 bytes each from the zero state, into `Y` is the model's `climbLevel` of level `j + 1`. -/
theorem level_hashMany {d d' : DataMem} {s : Builder} {j f m : Nat} {X Y : BitVec 64} (hL : LevelAt d s j f m X)
    (hm : m % 2 = 0) (hf : f % 2 = 0)
    (hout : BytesAt d' Y (ProverAsm.Statement.Keccak.hashMany (NativeRustcX64.bytesOf d X (32 * m)) 64
      (Vector.replicate 25 0) (m / 2))) :
    LevelAt d' (s.climbLevel keccakF1600 j f m) (j + 1) (f / 2) (m / 2) Y := by
  intro i hi
  obtain ⟨l, hl, hbl⟩ := hL (2 * i) (by omega)
  obtain ⟨r, hr, hbr⟩ := hL (2 * i + 1) (by omega)
  refine ⟨hashPair keccakF1600 l r, ?_, ?_⟩
  · rw [climbLevel_nodes, ite_eq_left ⟨rfl, by omega, by omega⟩, parentOf,
      show 2 * (f / 2 + i) = f + 2 * i by omega, show f + 2 * i + 1 = f + (2 * i + 1) by omega, hl, hr]
    rfl
  · have hd := bytesAt_digest_get (fun t => spongeFrom (Vector.replicate 25 0)
      (chunk (NativeRustcX64.bytesOf d X (32 * m)) 64 t)) hi hout
    have hc : chunk (NativeRustcX64.bytesOf d X (32 * m)) 64 i = digestBytes l ++ digestBytes r := by
      rw [chunk_bytesOf _ _ (by omega), show NativeRustcX64.bytesOf d (X + BitVec.ofNat 64 (i * 64)) 64 =
        NativeRustcX64.bytesOf d (X + BitVec.ofNat 64 (i * 64)) (32 + 32) from rfl, bytesOf_split, addr_add,
        show i * (32 + 32) = 32 * (2 * i) by omega, show 32 * (2 * i) + 32 = 32 * (2 * i + 1) by omega]
      have e1 := bytesOf_of_bytesAt hbl
      have e2 := bytesOf_of_bytesAt hbr
      rw [length_digestBytes] at e1 e2
      rw [e1, e2]
    simp only [hc, spongeFrom_pair] at hd
    exact hd

section
variable [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **The builder after a cut tree's leaves**, in memory as at the entry: the leaves are below the cut. -/
theorem builderAt_leaves (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hc0 : st.cut ≠ 0)
    {d : DataMem}
    (hb : ∀ i < 328, (i < 288 ∨ 312 ≤ i) →
      d.get? (reg m0 .rdi + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i))
    (hY : ∀ a, Xn m0 st np up ups a → (m0.dmem.get? a).isSome → d.get? a = m0.dmem.get? a)
    (hk : Kept m0.dmem d) {fp' : BitVec 64 × Nat} (hol : OnceLockAt d (off (reg m0 .rdi) 288) (some fp')) :
    BuilderAt d (reg m0 .rdi) lanes (leavesSt st first xs) np up ups (some fp') := by
  have hB := apre_b h
  obtain ⟨-, ⟨K, hK, hK62⟩, -, -, -, -, -, -, -, -, hnwN, hmapN, hnodes, -⟩ := id hB
  refine builderAt_transport hB (by simp) (by simp) (by simp) (by simp) (by simp) hb
    (fun a ha hm0 => hY a ?_ hm0) hk ?_ hol
  · obtain ⟨r, hr, hin⟩ := ha
    exact ⟨r, List.mem_of_mem_tail hr, hin⟩
  · intro j i v hcj hjl hiw hv
    simp only [Builder.width, hashLeaves_numLeaves, hashLeaves_cut] at hcj hjl hiw ⊢
    rw [hashLeaves_nodes] at hv
    split at hv
    · omega
    have hB' := hnodes j i v hcj hjl hiw hv
    have hjK : j ≤ K := by rw [hK, Nat.log2_two_pow] at hjl; exact hjl
    have hsl := slot_lt (k := K) hcj hjK (by rw [← hK]; exact hiw)
    rw [← hK] at hsl
    have hNmem0 : (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)) ∈
        (builderRegions (reg m0 .rdi) np up ups none st).tail := by simp [builderRegions]
    intro t ht
    rw [length_digestBytes] at ht
    rw [← hB' t (by rw [length_digestBytes]; exact ht)]
    generalize flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i = sl at hsl
    have ha : off np (32 * sl) + BitVec.ofNat 64 t = np + BitVec.ofNat 64 (32 * sl + t) := by
      unfold off; rw [addr_add]
    have hL : 32 * sl + t < 32 * ((2 * st.numLeaves) >>> st.cut - 1) := by omega
    unfold NoWrap at hnwN
    rw [ha]
    exact hY _ ⟨_, hNmem0, Runtime.inRange_add hL⟩ (hmapN _ hL)

/-- The frame's bytes from offset `o`, as numbers. -/
theorem frameAt_toNat (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {o : Nat} (ho : o < fsz + 8) :
    (frameAt m0 o).toNat = (rspOf m0).toNat - fsz + o := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  unfold frameAt
  rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]

/-- The frame's byte `o + x`, as a number. -/
theorem frameAt_add_toNat (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {o x : Nat} (hx : o + x < fsz + 8) :
    (frameAt m0 o + BitVec.ofNat 64 x).toNat = (rspOf m0).toNat - fsz + o + x := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hf := frameAt_toNat hrt hS (o := o) (by omega)
  rw [toNat_add_ofNat _ _ (by rw [hf]; omega), hf]

/-- **A byte of the frame's first `n` bytes**, for a region `0` at the frame: below offset `n`. -/
theorem inLim_frame (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {env : Env}
    (hb0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8)) {n : Nat} {a : BitVec 64}
    (ha : InLim env [(0, 0, n)] a) :
    (rspOf m0).toNat - fsz ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - fsz + n := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb0] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  rw [toNat_sub_ofNat (by omega)] at h1 h2
  exact ⟨by simpa using h1, h2⟩

/-- A byte of the frame, by its address, is on the entry's stack. -/
theorem frame_scratch_of {a : BitVec 64} (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S)
    (h1 : (rspOf m0).toNat - fsz ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- **The frame's bytes are apart from what is off the stack.** -/
theorem frame_apart (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {o len : Nat} (ho : o + len ≤ fsz + 8) (hl : 0 < len)
    {b : BitVec 64} {m : Nat} (hoff : OffStack m0 S b m) : Apart (frameAt m0 o) len b m := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have h := hoff.2
  unfold Apart at h ⊢
  rw [frameAt_toNat hrt hS (by omega)]
  rw [toNat_sub_ofNat hS0] at h
  omega

/-- **The frame's bytes from offset `8` on are a callee's buffer**: data memory, apart from its stack. -/
theorem frame_buf (hrt : RtPre rt S σ0 m0) {Sc : Nat} (hSc : Sc + fsz ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {o len : Nat} (ho8 : 8 ≤ o)
    (ho : o + len ≤ fsz + 8) (hl : 0 < len) : BufAt d Sc (frameAt m0 o) len := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hf := frameAt_toNat hrt (show fsz ≤ S by omega) (o := o) (by omega)
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, ?_⟩
  · have e : frameAt m0 o + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz + o + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (frameAt m0 o) _ (by omega), hf, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega),
        toNat_sub_ofNat hS0]
      omega
    rw [e]
    exact hk _ (hrt.1.2.2 _ (by omega))
  · unfold Apart stackOf
    rw [hf, hrsp, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
    omega

/-- The frame's bytes are on the entry's stack. -/
theorem frame_scratch (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {o len : Nat} (ho : o + len ≤ fsz + 8) (hl : 0 < len)
    {a : BitVec 64}
    (ha : InRange (frameAt m0 o) len a) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hf := frameAt_toNat hrt hS (o := o) (by omega)
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  rw [inRange_iff (by omega), hf] at ha
  omega


end

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

omit [Host] in
/-- `PB` sees the ghosts up to `32`, `36` and `37`, not the chunk's. -/
theorem PB.of_eq [Kraken.Labels] {X Y : BitVec 64 → Prop} {stc : Builder} {g g' : Nat → BitVec 64} {d : MachineData}
    (h : PB rt S lanes σ0 m0 X Y st np up ups fp done first xs stc g d)
    (he : ∀ j, j ≤ 32 ∨ j = 36 ∨ j = 37 → g' j = g j) :
    PB rt S lanes σ0 m0 X Y st np up ups fp done first xs stc g' d := by
  obtain ⟨hd, h24f, hdf, hsh, hbl, ⟨hc0, h32, h30, h31, h36, h37⟩, hon, hkx, hB⟩ := h
  unfold PB
  rw [he 25 (by omega), he 24 (by omega)]
  refine ⟨hd, h24f, hdf, hsh.of_eq fun j _ hj => he j (by omega),
    hbl.of_eq (he 20 (by omega)) (he 24 (by omega)) (he 25 (by omega)),
    ⟨hc0, by rw [he 32 (by omega)]; exact h32, by rw [he 30 (by omega)]; exact h30,
      by rw [he 31 (by omega), he 23 (by omega)]; exact h31, by rw [he 36 (by omega), he 20 (by omega)]; exact h36,
      by rw [he 37 (by omega), he 23 (by omega)]; exact h37⟩,
    by unfold OnceAt at hon ⊢; rw [he 24 (by omega)]; exact hon, hkx, hB⟩

/-- **The loop's facts across a change on the stack only**, the ghosts up to 32, 36 and 37 kept. -/
theorem PB.of_same (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {stc : Builder}
    (hN : stc.numLeaves = st.numLeaves) (hc : stc.cut = st.cut) {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hP : PB rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs stc g d)
    (hs : SameOutside d.dmem d'.dmem (scratchRet m0 S)) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false)
    (he : ∀ j, j ≤ 32 ∨ j = 36 ∨ j = 37 → g' j = g j) :
    PB rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs stc g' d' := by
  refine PB.of_eq ?_ he
  obtain ⟨hd, h24f, -, hsh, hbl, hL, hon, hkx, hB⟩ := hP
  have hrt := apre_rt h
  obtain ⟨σ, fl, -, -, hol, -⟩ := id hon
  refine ⟨hd, h24f, hdf, hsh, hbl, hL, hon.of_same hrt hs hk (once_off h) rfl,
    fun a ha hm0 hno => (hs a (xa_off h (xn_xa ha))).trans (hkx a ha hm0 hno), fun fp' hol' => ?_⟩
  · have hol2 : OnceLockAt d'.dmem (off (reg m0 .rdi) 288) (some fl) :=
      onceLockAt_of_agree hol (fun i hi => hs _ (once_off h i hi)) hk
    rw [← onceLockAt_some_unique hol2 hol']
    exact builderAt_of_same h hN hc (hB fl hol) hol hs hk

/-- **From `c28` to the head of chunk `0`**: the block holds whole chunks, so the loop is entered; under any step relation that takes the steps within `absorb`'s accesses. -/
theorem c28_stepR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c28
      (P28 rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0) :
    Eventually tr (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cH
      (PH rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs 0) g' s)
      s0 := by
  have hrt := apre_rt h
  obtain ⟨hPS, hc0, h32, h30, h31, h41⟩ := hA.p
  obtain ⟨hd, h24f, hdf, hsh, hbl, hon, hkx⟩ := hPS
  obtain ⟨h22, h21, h20, h23, hmul, hcs⟩ := id hsh
  obtain ⟨hpos, hdvd⟩ := hcs hc0
  have hL := apre_lenB h
  have hrb : 0 < st.leaves.rowBytes := (apre_leaf h).1
  have hn0 : 0 < (g 20).toNat := by
    have := hpos; rw [Nat.shiftRight_eq_div_pow] at this
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_div] at this; omega
  have hc0' : 0 < (g 23).toNat := by rw [h23]; omega
  have hc256 : (g 23).toNat ≤ 256 := by rw [h23]; exact Nat.min_le_right _ _
  -- the block's bytes are whole chunks
  obtain ⟨q, hq⟩ : ∃ q, (g 20).toNat = q * (g 23).toNat := ⟨_, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)).symm⟩
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at hq; omega
  have hR : 8 * xs.length = q * (g 31).toNat := by
    rw [← hmul, h31, hq, Nat.mul_assoc, Nat.mul_comm (g 23).toNat]
  have hC0 : 0 < (g 31).toNat := by rw [h31]; exact Nat.mul_pos hrb hc0'
  have h41' : (g 41).toNat = 0 := by rw [h41, hR, Nat.mul_mod_left]
  -- the walk to the loop's head
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb1 : (c28.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have hDB : DirtyB fsz 328 288 312 c28 = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  have v41 : g 41 = 0#64 := eq_ofNat_toNat h41'
  have hleft : (BinOp.apply .sub .W64 (g 21) (g 41)).toNat = 8 * xs.length := by
    rw [v41]; simp only [BinOp.apply, low_W64, ext_W64, BitVec.sub_zero]; exact h21
  have hin := cut_in h hS hA rfl rfl rfl
  refine At2.walkR hlift hp hA hin (cuts := cuts) (jt := jumpTable code) w28 ⟨rfl, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => absurd hc.1 ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no whole chunk: the block holds one at least
    simp only [SBool.eval, Sym.eval]
    change ¬((!CmpOp.apply .ult .W64 (g 31) (BinOp.apply .sub .W64 (g 21) (g 41))) &&
      !CmpOp.apply .eq .W64 (g 31) (BinOp.apply .sub .W64 (g 21) (g 41))) = true
    rw [chunkTest_apply, hleft, hR, decide_eq_true_iff]
    exact Nat.not_lt.mpr (Nat.le_mul_of_pos_left _ hq0)
  -- at the loop's head
  have hso := same_leaf hrt hS hA rfl hm eH0_ww
  have hσ : ∀ j, j < 33 ∨ 37 < j → gOf σH0 (c28.envAt k g s0.data) j = g j := fun j hj => by
    unfold gOf sv
    rw [show σH0.lookup j = none by
      simp only [σH0, List.lookup]
      repeat' (rw [show (j == _) = false by simp; omega])]
    rfl
  refine .done _ ⟨_, hA.nextF (B := cH) hm hpc (k0 := 18) (σ := σH0) (p := 3) (lim := limF) eH0_ok
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eH0_cov h)) .inr) ?_⟩
  have hk1 : Kept s0.data.dmem s.data.dmem := hm.kept_ro hA.wf
  have hg : ∀ j, j < 33 → gOf σH0 (c28.envAt k g s0.data) j = g j := fun j hj => hσ j (.inl hj)
  refine ⟨⟨hd, h24f, (df_leaf hm).trans hdf, hsh.of_eq fun j _ hj => hg j (by omega),
      hbl.of_eq (hg 20 (by omega)) (hg 24 (by omega)) (hg 25 (by omega)), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨hc0, by rw [hg 32 (by omega)]; exact h32, by rw [hg 30 (by omega)]; exact h30,
      by rw [hg 31 (by omega), hg 23 (by omega)]; exact h31, ?_, ?_⟩
    · show (BinOp.apply .shr .W64 (g 20) (g 30)).toNat = (gOf σH0 (c28.envAt k g s0.data) 20).toNat >>> st.cut
      rw [hg 20 (by omega), eq_ofNat_toNat h30, shr_apply_toNat _ (by have := (apre_flags h).1; omega)]
    · show (BinOp.apply .shl .W64 (g 23) (BitVec.ofNat 64 5)).toNat = 32 * (gOf σH0 (c28.envAt k g s0.data) 23).toNat
      rw [hg 23 (by omega), shl5_toNat _ (by omega)]
  · exact hon.of_same hrt hso hk1 (once_off h) rfl
  · exact fun a ha hm0 _ => (hso a (xa_off h (xn_xa ha))).trans (hkx a ha hm0)
  · intro fp' hol
    exact builderAt_leaves h hc0
      (fun i hi hi' => (hso _ (p_mine h hi).2.2.1).trans
        (mineB_kept hrt hS hA hDB (p_mine h hi) (builder_out hnwP hi hi')))
      (fun a ha hm0 => (hso a (xa_off h (xn_xa ha))).trans (hkx a ha hm0)) (hA.kept.trans hk1) hol
  · refine ⟨rfl, ?_, ?_⟩
    · show g 3 = reg m0 .rdx + BitVec.ofNat 64 (0 * _)
      rw [Nat.zero_mul, BitVec.add_zero]; exact hA.fixed.regs .rdx
    · show (BinOp.apply .sub .W64 (g 21) (g 41)).toNat = 8 * xs.length - 0 * _
      rw [hleft, Nat.zero_mul, Nat.sub_zero]
  · rw [hg 20 (by omega), hg 23 (by omega), hq, Nat.mul_div_cancel _ hc0']; exact hq0

/-- **From `c28` to the head of chunk `0`** (`c28_stepR`). -/
theorem c28_step (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c28
      (P28 rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0) :
    Eventually (step1 Host.exe) (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cH
      (PH rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs 0) g' s)
      s0 :=
  c28_stepR lift_step1 hp h hS hA

end

end

end ProverAsm.Commit.X64.Absorb
