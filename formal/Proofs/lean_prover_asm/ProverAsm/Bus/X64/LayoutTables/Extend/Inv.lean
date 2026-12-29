module

public import ProverAsm.Bus.X64.LayoutTables.Extend.Facts

/-!
# `spec_extend`: the heap along the run

After the reserve decision the `Vec` has a buffer `b'` with room for all `n` clones (`Heap`): its header at RDI
with the length still `l`, the old elements' bytes, the buffer and the clones' trees `ts'` live in place of the old
buffer, each handed out of `σX`'s memory or unmapped memory (`NewBlk`), pairwise apart; the runtime owns none of
the `Vec`. The clones themselves are a `FormSliceAt` after the old elements. Writes off the `Vec`, off the old
elements and the clones, to the frame or to the next slot, keep all this (`heap_frame`).

The cuts' facts: `res` after the reserve decision (`ResP`), `head` before form `i` and `cl` after its clone
(`LoopP`, `ClP`), `done` with all `n` (`DoneP`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The frame's byte `o`. -/
abbrev fr (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 96 + BitVec.ofNat 64 o

section
variable [Kraken.Labels]

/-- **The heap** in `d`, the buffer `b'` and the clones' trees `ts'`: the runtime at some `σ` owning only `σX`'s
memory and what was unmapped (`RtOk`); the `Vec` at RDI with buffer `b'`, length `l` and room for the `n` forms,
below `2^63` bytes, holding the old elements' bytes; the live blocks, as a list up to order, the entry's with the
old buffer replaced by `b'` and the trees; those handed out of `σX`'s memory or unmapped memory, pairwise apart;
the `Vec` none of the runtime's. -/
def Heap (rt : Runtime) (σ0 : RtState) (b : Buf) (l : Nat) (fs : List FormRs) (m0 : MachineData) (b' : Buf)
    (ts' : List (Option Node)) (d : MachineData) : Prop :=
  ∃ σ, RtOk rt (σX σ0 b) m0 σ d ∧ VecHdrAt d.dmem (reg m0 .rdi) b' l ∧ l + fs.length ≤ b'.cap ∧
    24 * b'.cap < 2 ^ 63 ∧ BytesAt d.dmem b'.ptr (bytesOf m0.dmem b.ptr (24 * l)) ∧
    (∃ rest, σ0.live.Perm (b.block 24 ++ rest) ∧ σ.live.Perm (b'.block 24 ++ ts'.flatMap formBlocks ++ rest)) ∧
    (∀ x ∈ b'.block 24 ++ ts'.flatMap formBlocks, NewBlk (σX σ0 b) m0 σ d x.1 x.2) ∧
    (b'.block 24 ++ ts'.flatMap formBlocks).Pairwise (fun x y => Apart x.1 x.2 y.1 y.2) ∧
    NotOwned σ [(reg m0 .rdi, 24)]

/-- **The clones' heights**: a clone `j`'s tree, at whatever height a `NodeAt` puts it, has the height word of the
source form `j` at the entry. A nonempty form's clone is `clone_subtree`'s copy, at the source's height. -/
def TreeHts (m0 : MachineData) (ts' : List (Option Node)) : Prop :=
  ∀ j (hj : j < ts'.length) n, ts'[j] = some n → ∀ d hh par, NodeAt d hh par n →
    UsizeAt m0.dmem (off (reg m0 .rsi) (24 * j + 8)) hh

/-- At `res`, after `do_reserve_and_handle`: the count `n` (ghost 34), the heap with no clone. -/
def ResP (rt : Runtime) (σ0 : RtState) (b : Buf) (l : Nat) (fs : List FormRs) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 34 = BitVec.ofNat 64 fs.length ∧ ∃ b', Heap rt σ0 b l fs m0 b' [] d

/-- At `head` before form `i < n`: `24 i` (ghost 31), the length so far `l + i` (ghost 33), the forms left
`n - i` (ghost 34), the slots' start `ptr + 24 l` (ghost 32); the heap and the first `i` clones. -/
def LoopP (rt : Runtime) (σ0 : RtState) (b : Buf) (l : Nat) (fs : List FormRs) (m0 : MachineData) (i : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ i < fs.length ∧ g 31 = BitVec.ofNat 64 (24 * i) ∧
    g 33 = BitVec.ofNat 64 (l + i) ∧ g 34 = BitVec.ofNat 64 (fs.length - i) ∧
    ∃ b' ts', g 32 = off b'.ptr (24 * l) ∧ Heap rt σ0 b l fs m0 b' ts' d ∧
      FormSliceAt d.dmem (off b'.ptr (24 * l)) (fs.take i) ts' ∧ TreeHts m0 ts'

/-- At `cl`, after form `i`'s `clone_subtree`: `head`'s, with the clone's tree `t'` among the heap's and its words
at the frame's offset 24. -/
def ClP (rt : Runtime) (σ0 : RtState) (b : Buf) (l : Nat) (fs : List FormRs) (m0 : MachineData) (i : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ i < fs.length ∧ g 31 = BitVec.ofNat 64 (24 * i) ∧
    g 33 = BitVec.ofNat 64 (l + i) ∧ g 34 = BitVec.ofNat 64 (fs.length - i) ∧
    ∃ b' ts' t', g 32 = off b'.ptr (24 * l) ∧ Heap rt σ0 b l fs m0 b' (ts' ++ [t']) d ∧
      FormSliceAt d.dmem (off b'.ptr (24 * l)) (fs.take i) ts' ∧
      FormSliceAt d.dmem (fr m0 24) ((fs.drop i).take 1) [t'] ∧ TreeHts m0 (ts' ++ [t'])

/-- At `done`: the final length `l + n` (ghost 33), the heap and all `n` clones. -/
def DoneP (rt : Runtime) (σ0 : RtState) (b : Buf) (l : Nat) (fs : List FormRs) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 33 = BitVec.ofNat 64 (l + fs.length) ∧
    ∃ b' ts', Heap rt σ0 b l fs m0 b' ts' d ∧ FormSliceAt d.dmem (off b'.ptr (24 * l)) fs ts' ∧ TreeHts m0 ts'

end

/-! ## Heights -/

/-- **A node's height is its tree's**: two `NodeAt`s of one node agree on the height (a leaf at `0`, an internal
node one above its first child). -/
theorem NodeAt.height_eq : ∀ (n : Node) {d d' : DataMem} {h h' : Nat} {p p' : Option (BitVec 64 × Nat)},
    NodeAt d h p n → NodeAt d' h' p' n → h = h'
  | .mk a keys edges, d, d', h, h', p, p', h1, h2 => by
    unfold NodeAt at h1 h2
    obtain ⟨-, -, -, -, hz1, hp1⟩ := h1
    obtain ⟨-, -, -, -, hz2, hp2⟩ := h2
    rcases Nat.eq_zero_or_pos h with e1 | e1 <;> rcases Nat.eq_zero_or_pos h' with e2 | e2
    · omega
    · have := (hp2 e2).1
      rw [hz1 e1] at this
      simp at this
    · have := (hp1 e1).1
      rw [hz2 e2] at this
      simp at this
    · have hl : 0 < edges.length := by have := (hp1 e1).1; omega
      have := NodeAt.height_eq edges[0] ((hp1 e1).2 0 hl).2 ((hp2 e2).2 0 hl).2
      omega
termination_by n => n
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem hl)
  simp only [Node.mk.sizeOf_spec]
  omega

theorem TreeHts.nil {m0 : MachineData} : TreeHts m0 [] := fun _ hj => absurd hj (by simp)

/-- An empty form's clone keeps `TreeHts`. -/
theorem TreeHts.snoc_none {m0 : MachineData} {ts' : List (Option Node)} (h : TreeHts m0 ts') :
    TreeHts m0 (ts' ++ [none]) := fun j hj n hn => by
  rcases Nat.lt_or_ge j ts'.length with hl | hl
  · rw [List.getElem_append_left hl] at hn
    exact h j hl n hn
  · have : j = ts'.length := by simp at hj; omega
    subst this
    simp at hn

/-- A clone `n` whose height is the source's word keeps `TreeHts`. -/
theorem TreeHts.snoc_some {m0 : MachineData} {ts' : List (Option Node)} (h : TreeHts m0 ts') {n : Node}
    (hn : ∀ d hh par, NodeAt d hh par n → UsizeAt m0.dmem (off (reg m0 .rsi) (24 * ts'.length + 8)) hh) :
    TreeHts m0 (ts' ++ [some n]) := fun j hj n' hn' => by
  rcases Nat.lt_or_ge j ts'.length with hl | hl
  · rw [List.getElem_append_left hl] at hn'
    exact h j hl n' hn'
  · have : j = ts'.length := by simp at hj; omega
    subst this
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
      Option.some.injEq] at hn'
    subst hn'
    exact hn

/-! ## Bytes of a block -/

/-- Two offsets into a range that does not wrap name the same byte only if they are equal. -/
theorem ofs_eq {p : BitVec 64} {n o1 o2 : Nat} (hnw : NoWrap p n) (h1 : o1 < n) (h2 : o2 < n)
    (he : p + BitVec.ofNat 64 o1 = p + BitVec.ofNat 64 o2) : o1 = o2 := by
  unfold NoWrap at hnw
  have e1 := toNat_add_ofNat p o1 (by omega)
  have e2 := toNat_add_ofNat p o2 (by omega)
  rw [he] at e1
  omega

/-- The live blocks with a buffer's block first, it live. -/
theorem live_split {σ : RtState} {b : Buf} (h : ∀ x ∈ b.block 24, x ∈ σ.live) :
    σ.live.Perm (b.block 24 ++ (b.block 24).foldl List.erase σ.live) := by
  unfold Buf.block at h ⊢
  split
  · exact List.Perm.refl _
  · rename_i hc
    exact List.perm_cons_erase (h _ (by simp [hc]))

/-- A buffer of nonzero capacity has its one block. -/
theorem buf_block_mem {b : Buf} (h : 0 < b.cap) : (b.ptr, 24 * b.cap) ∈ b.block 24 := by
  unfold Buf.block
  simp [show b.cap ≠ 0 by omega]

section
variable [Kraken.Labels] {rt : Runtime} {σ0 σ : RtState} {b b' : Buf} {l : Nat} {fs fs' : List FormRs}
  {ts' : List (Option Node)} {m0 d d' : MachineData}

omit [Kraken.Labels] in
/-- **A byte of the buffer `b'`**: `σX`'s or unmapped at the entry, none of the runtime's, data memory. -/
theorem buf_byte (hnb : ∀ x ∈ b'.block 24 ++ ts'.flatMap formBlocks, NewBlk (σX σ0 b) m0 σ d x.1 x.2)
    {o : Nat} (ho : o < 24 * b'.cap) :
    ((σX σ0 b).own (b'.ptr + BitVec.ofNat 64 o) ∨ Unm m0 (b'.ptr + BitVec.ofNat 64 o)) ∧
      ¬σ.own (b'.ptr + BitVec.ofNat 64 o) ∧ (d.dmem.get? (b'.ptr + BitVec.ofNat 64 o)).isSome ∧
      NoWrap b'.ptr (24 * b'.cap) := by
  have hx := hnb _ (List.mem_append_left _ (buf_block_mem (b := b') (by omega)))
  exact ⟨(hx.2.2 o ho).1, (hx.2.2 o ho).2, hx.1 o ho, hx.2.1⟩

omit [Kraken.Labels] in
/-- A byte `σX`'s or unmapped at the entry is not one data memory then and not `σX`'s. -/
theorem not_mine_of_new {a : BitVec 64} (h : (σX σ0 b).own a ∨ Unm m0 a)
    (h' : (m0.dmem.get? a).isSome ∧ ¬(σX σ0 b).own a) : False := by
  rcases h with h | h
  · exact h'.2 h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at h'
    exact absurd h'.1 (by simp)

/-- **The heap across writes** off the `Vec`, off the old elements and the clones `fs'` so far (the ones after
`l`, their trees `ts1` among the heap's): to bytes that were data memory and not `σX`'s at the entry (the frame),
or to the next slot. The heap's trees keep their bytes. -/
theorem heap_frame (hH : Heap rt σ0 b l fs m0 b' ts' d) {ts1 : List (Option Node)}
    (hsl : FormSliceAt d.dmem (off b'.ptr (24 * l)) fs' ts1)
    (hsub : ∀ x ∈ ts1.flatMap formBlocks, x ∈ ts'.flatMap formBlocks) (hle : l + fs'.length ≤ b'.cap)
    {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hh : HoleKept d d')
    (hR : ∀ a, R a → ¬InRange (reg m0 .rdi) 24 a ∧ ((m0.dmem.get? a).isSome ∧ ¬(σX σ0 b).own a ∨
      ∃ j < 24, l + fs'.length < b'.cap ∧ a = b'.ptr + BitVec.ofNat 64 (24 * (l + fs'.length) + j)))
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i)) :
    Heap rt σ0 b l fs m0 b' ts' d' ∧ FormSliceAt d'.dmem (off b'.ptr (24 * l)) fs' ts1 ∧
      Agree d.dmem d'.dmem (ts'.flatMap formBlocks) := by
  obtain ⟨σ, hrt, hv, hcap, hsz, hby, hsw, hnb, hpw, hno⟩ := hH
  -- a byte of the buffer below the next slot, or of a tree, is not written
  have hbuf : ∀ o < 24 * (l + fs'.length), o < 24 * b'.cap → ¬R (b'.ptr + BitVec.ofNat 64 o) := fun o ho hoc hr => by
    obtain ⟨hn, -, -, hnw⟩ := buf_byte hnb hoc
    rcases (hR _ hr).2 with h | ⟨j, hj, hlt, he⟩
    · exact not_mine_of_new hn h
    · have := ofs_eq hnw hoc (by omega) he
      omega
  have htree : ∀ x ∈ ts'.flatMap formBlocks, ∀ i < x.2, ¬R (x.1 + BitVec.ofNat 64 i) := fun x hx i hi hr => by
    have hx' := hnb x (List.mem_append_right _ hx)
    rcases (hR _ hr).2 with h | ⟨j, hj, hlt, he⟩
    · exact not_mine_of_new (hx'.2.2 i hi).1 h
    · have hbm := buf_block_mem (b := b') (by omega)
      have hap := (List.pairwise_append.mp hpw).2.2 _ hbm x hx
      exact Counted.ne_of_apart hap (buf_byte hnb (o := 0) (by omega)).2.2.2 hx'.2.1 (by omega) hi he.symm
  have hown : ∀ a, R a → ¬σ.own a := fun a hr ho => by
    rcases (hR a hr).2 with h | ⟨j, hj, hlt, rfl⟩
    · exact not_mine_of_new (hrt.2 a ho) h
    · exact (buf_byte hnb (o := 24 * (l + fs'.length) + j) (by omega)).2.1 ho
  have hsame : ∀ o n, o + n ≤ 24 * (l + fs'.length) → o + n ≤ 24 * b'.cap →
      Same d.dmem d'.dmem (b'.ptr + BitVec.ofNat 64 o) (b'.ptr + BitVec.ofNat 64 o) n := fun o n h1 h2 i hi => by
    rw [addr_add]
    exact hs _ (hbuf (o + i) (by omega) (by omega))
  refine ⟨⟨σ, hrt.frame hs hk hh hown hg, hv.move fun i hi => hs _ fun hr => (hR _ hr).1 (inRange_add hi), hcap, hsz,
    ?_, hsw, fun x hx => (hnb x hx).kept hk, hpw, hno⟩, ⟨hsl.1, fun i hi hi' => ?_⟩, fun p hp => ?_⟩
  · refine BytesAt.move hby fun i hi => ?_
    have : i < 24 * l := by simpa [NativeRustcX64.bytesOf] using hi
    exact hs _ (hbuf i (by omega) (by omega))
  · have hf := hsl.2 i hi hi'
    refine hf.move ?_ fun p hp => ?_
    · have := hsame (24 * l + 24 * i) 24 (by omega) (by omega)
      rwa [← addr_add] at this
    · obtain ⟨x, hx, j, hj, rfl⟩ := InRegions.cases hp
      exact hs _ (htree x (hsub x (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩)) j hj)
  · obtain ⟨x, hx, j, hj, rfl⟩ := InRegions.cases hp
    exact hs _ (htree x hx j hj)

end

end

end ProverAsm.Bus.X64.LayoutTables.Extend
