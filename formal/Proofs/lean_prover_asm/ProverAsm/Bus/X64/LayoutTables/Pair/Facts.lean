module

public import ProverAsm.Bus.X64.LayoutTables.Pair.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `pair`: memory and the entry state

`grow_one` may take back the old blocks (`realloc` regrows a block in place or frees it), so to the
function the old blocks are the runtime's: `σX` is the runtime's memory at the entry with the old
blocks. The function's outer memory `Out` is `σX`'s and the stack below the frame; its heap part `Hp`
`σX`'s and what was not data memory at the entry, where every buffer the run uses lies. A byte the
function only reads (`Mine`: the moved `Vec`s) or writes itself (the `Flushes`) is data memory at the
entry, not `σX`'s and not on the stack.

Along the run each `Vec`'s buffer is `BufOk`: below `2^63` bytes, its pointer nonzero and 8-aligned,
its block live and handed out of `σX`'s memory or unmapped memory, holding the bytes the run has put
there; the runtime at some `σ` (`RtOk` against `σX`), its live blocks the entry's with the old blocks
replaced by the current ones (`LiveSwap`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The old blocks. -/
abbrev old (bP bL : Buf) : List (BitVec 64 × Nat) := bP.block 24 ++ bL.block 24

/-- The runtime's memory at the entry with the old blocks, which `grow_one` may take back. -/
def σX (σ0 : RtState) (bP bL : Buf) : RtState := ⟨fun a => σ0.own a ∨ InRegions (old bP bL) a, σ0.live⟩

/-- The function's outer memory: `σX`'s and the stack below the frame. -/
def Out (σ0 : RtState) (bP bL : Buf) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (σX σ0 bP bL).own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a

/-- The heap part of the frame: `σX`'s memory and what was not data memory at the entry. -/
def Hp (σ0 : RtState) (bP bL : Buf) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => (σX σ0 bP bL).own a ∨ Unm m0 a

/-- A byte of the function's own: data memory at the entry, not `σX`'s, not the stack's. -/
def Mine (σ0 : RtState) (bP bL : Buf) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬(σX σ0 bP bL).own a ∧ ¬scratchRet m0 S a

/-- A `Vec`'s buffer along the run, the runtime at `σ` in `d`: below `2^63` bytes, its pointer nonzero and
8-aligned; its block live and handed out of `σX`'s memory or unmapped memory (`NewBlk`); `bytes` from its
start, no more than the block. -/
def BufOk (σ0 : RtState) (bP bL : Buf) (m0 : MachineData) (σ : RtState) (d : MachineData) (b : Buf)
    (bytes : List UInt8) : Prop :=
  24 * b.cap < 2 ^ 63 ∧ b.ptr ≠ 0 ∧ b.ptr.toNat % 8 = 0 ∧ bytes.length ≤ 24 * b.cap ∧
    (∀ x ∈ b.block 24, x ∈ σ.live ∧ NewBlk (σX σ0 bP bL) m0 σ d x.1 x.2) ∧ BytesAt d.dmem b.ptr bytes

/-- **The run's heap** in `d`: the runtime at some `σ`, its live blocks the buffers `cP` and `cL`, which hold
`xP` and `xL`, and the entry's others (the entry's less the old blocks), in some order. -/
def Heap [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (bP bL : Buf) (m0 : MachineData) (cP cL : Buf)
    (xP xL : List UInt8) (d : MachineData) : Prop :=
  ∃ σ, RtOk rt (σX σ0 bP bL) m0 σ d ∧
    σ.live.Perm (cP.block 24 ++ cL.block 24 ++ (old bP bL).foldl List.erase σ0.live) ∧
    BufOk σ0 bP bL m0 σ d cP xP ∧ BufOk σ0 bP bL m0 σ d cL xL

/-- The buffer of the capacity and pointer ghosts `c` and `p`. -/
def bufOf (g : Nat → BitVec 64) (c p : Nat) : Buf := ⟨(g c).toNat, g p⟩

/-! ## Lists of blocks -/

/-- An element related to itself by no relation the list is pairwise in is not in the list once erased. -/
theorem not_mem_erase_self {α : Type} [BEq α] [LawfulBEq α] {R : α → α → Prop} {l : List α} {y : α}
    (h : l.Pairwise R) (hy : ¬R y y) : y ∉ l.erase y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hay : a = y
    · subst hay
      rw [List.erase_cons_head]
      exact fun hm => hy (List.rel_of_pairwise_cons h hm)
    · rw [List.erase_cons_tail (by simpa using hay)]
      intro hm
      rcases List.mem_cons.mp hm with h1 | h1
      · exact hay h1.symm
      · exact ih h.of_cons h1

theorem mem_erase_iff {α : Type} [BEq α] [LawfulBEq α] {R : α → α → Prop} {l : List α} {x y : α}
    (h : l.Pairwise R) (hy : ¬R y y) : x ∈ l.erase y ↔ x ∈ l ∧ x ≠ y := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨fun hm => absurd hm (not_mem_erase_self h hy), fun h => absurd rfl h.2⟩
  · rw [List.mem_erase_of_ne hxy]
    exact ⟨fun h => ⟨h, hxy⟩, fun h => h.1⟩

/-- A block of positive size is not apart from itself. -/
theorem not_apart_self {x : BitVec 64 × Nat} (h : 0 < x.2) : ¬Apart x.1 x.2 x.1 x.2 := by
  unfold Apart; omega

/-- A buffer's block: its pointer and `24 · cap` bytes, of positive size. -/
theorem mem_block {b : Buf} {x : BitVec 64 × Nat} (h : x ∈ b.block 24) :
    x = (b.ptr, 24 * b.cap) ∧ 0 < b.cap := by
  unfold Buf.block at h
  split at h
  · cases h
  · exact ⟨List.mem_singleton.mp h, by omega⟩

/-! ## `grow_one` -/

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {bP bL : Buf} {m0 : MachineData}

omit [Kraken.Labels] in
/-- A range's bytes read back. -/
theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {xs : List UInt8} (h : BytesAt d a xs) :
    NativeRustcX64.bytesOf d a xs.length = xs := by
  apply List.ext_getElem (by simp [NativeRustcX64.bytesOf])
  intro i h1 h2
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

omit [Kraken.Labels] in
/-- A buffer's block as `RawVec`'s header has it. -/
theorem hdr_block (b : Buf) (h : b.cap < 2 ^ 64) :
    (⟨BitVec.ofNat 64 b.cap, b.ptr⟩ : Statement.TranscriptTier.VecHdr).block 24 = b.block 24 := by
  have h1 : (BitVec.ofNat 64 b.cap).toNat = b.cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have h2 : BitVec.ofNat 64 b.cap = (0 : BitVec 64) ↔ b.cap = 0 := by
    rw [← BitVec.toNat_inj, h1]; rfl
  unfold Statement.TranscriptTier.VecHdr.block Buf.block
  rw [h1]
  by_cases hc : b.cap = 0
  · simp [hc]
  · simp only [hc, ite_false]
    exact ite_eq_right_iff.mpr fun h => absurd (h2.mp h) hc

omit [Kraken.Labels] in
/-- A header's block as a buffer's. -/
theorem buf_block (h : Statement.TranscriptTier.VecHdr) :
    (⟨h.cap.toNat, h.ptr⟩ : Buf).block 24 = h.block 24 := by
  have h2 : h.cap.toNat = 0 ↔ h.cap = (0 : BitVec 64) := by rw [← BitVec.toNat_inj]; rfl
  unfold Statement.TranscriptTier.VecHdr.block Buf.block
  by_cases hc : h.cap = 0
  · simp [hc]
  · simp only [hc, ite_false]
    exact ite_eq_right_iff.mpr fun h => absurd (h2.mp h) hc

omit [Kraken.Labels] in
/-- A byte of a block handed out of `σX`'s memory or unmapped memory is neither a byte the function
holds of its own nor apart-tested data: `σX`'s or unmapped at the entry. -/
theorem newBlk_byte {σ : RtState} {d : MachineData} {b : BitVec 64} {n : Nat}
    (h : NewBlk (σX σ0 bP bL) m0 σ d b n) {a : BitVec 64} (ha : InRange b n a) :
    ((σX σ0 bP bL).own a ∨ Unm m0 a) ∧ ¬σ.own a := by
  have hnw := h.2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at ha
  obtain ⟨i, hi, rfl⟩ := addr_of_range ha.1 ha.2
  exact h.2.2 i hi

/-- **A `Vec` grown by `grow_one`**, its buffer `c` full (`xc` its `24 · cap` bytes), the other `Vec`'s `o`
kept: the runtime at `σ'`, the buffer a new `c'` of capacity `max (2 · cap) 4` holding `xc`, the header at
RDI holding it; `o` and its bytes as they were. The header and the callee's stack are neither `σX`'s nor
unmapped at the entry (`hv`, `hscr`), so neither is in a block. -/
theorem heap_grow {σ : RtState} {d1 d2 : MachineData} {Sg : Nat} {c o : Buf} {xc xo : List UInt8}
    {R : List (BitVec 64 × Nat)} (hrt : RtOk rt (σX σ0 bP bL) m0 σ d1) (hk0 : Kept m0.dmem d1.dmem)
    (hperm : σ.live.Perm (c.block 24 ++ o.block 24 ++ R))
    (hc : BufOk σ0 bP bL m0 σ d1 c xc) (ho : BufOk σ0 bP bL m0 σ d1 o xo) (hfull : xc.length = 24 * c.cap)
    (hv : ∀ a, InRange (reg d1 .rdi) 16 a → ¬(σX σ0 bP bL).own a ∧ ¬Unm m0 a)
    (hscr : ∀ a, scratch d1 Sg a → ¬(σX σ0 bP bL).own a ∧ ¬Unm m0 a)
    (hpost : Statement.RawVec.GrowOnePostFor 24 8 rt Sg σ ⟨BitVec.ofNat 64 c.cap, c.ptr⟩ d1 d2) :
    ∃ σ' c', c'.cap = max (2 * c.cap) 4 ∧
      RtPost rt Sg σ σ' (fun p ↦ InRange (reg d1 .rdi) 16 p ∨ InRegions (c.block 24) p) d1 d2 ∧
      RtOk rt (σX σ0 bP bL) m0 σ' d2 ∧ σ'.live.Perm (c'.block 24 ++ o.block 24 ++ R) ∧
      BufOk σ0 bP bL m0 σ' d2 c' xc ∧ BufOk σ0 bP bL m0 σ' d2 o xo ∧
      Statement.RawVec.RawVecAt d2.dmem (reg d1 .rdi) ⟨BitVec.ofNat 64 c'.cap, c'.ptr⟩ ∧ d2.df = false := by
  obtain ⟨σ', h', hpost, hraw, hcap', hsz, hal, hbl, hby, hlive, hmov, hno, -, hdf⟩ := hpost
  obtain ⟨hcs, -, -, -, hcb, hcx⟩ := hc
  obtain ⟨hos, hop0, hop8, hol, hob, hox⟩ := ho
  have hcn : c.cap < 2 ^ 64 := by omega
  rw [hdr_block c hcn] at hpost hlive hmov
  have hcap : (BitVec.ofNat 64 c.cap).toNat = c.cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcn]
  rw [hcap] at hcap' hby
  let c' : Buf := ⟨h'.cap.toNat, h'.ptr⟩
  have hb' : c'.block 24 = h'.block 24 := buf_block h'
  rw [← hb'] at hbl hlive hmov
  obtain ⟨-, hinv, hla, hso, hown, hgs⟩ := id hpost
  have hrt' : RtAt rt σ' d2.dmem := ⟨hinv, hla, hgs⟩
  -- the live blocks: `c`'s erased, `c'`'s first
  have hpw : (c.block 24 ++ o.block 24 ++ R).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
    (hperm.pairwise_iff fun {a b} h ↦ by unfold Apart at h ⊢; omega).mp hrt.1.2.1.2.1
  have hperm' : σ'.live.Perm (c'.block 24 ++ o.block 24 ++ R) := by
    rw [hlive, List.append_assoc]
    refine List.Perm.append_left _ ?_
    rcases (show c.block 24 = [] ∨ c.block 24 = [(c.ptr, 24 * c.cap)] by
      unfold Buf.block; split <;> simp) with h0 | h1
    · rw [h0] at hperm ⊢
      simpa using hperm
    · rw [h1] at hperm ⊢
      simp only [List.foldl_cons, List.foldl_nil]
      refine (hperm.erase _).trans ?_
      simp only [List.cons_append, List.erase_cons_head]
      exact List.Perm.refl _
  -- the bytes `σ` did not own and the call did not give it stay
  have hkeep : ∀ a, ¬σ.own a → (d1.dmem.get? a).isSome → ¬InRange (reg d1 .rdi) 16 a →
      ¬InRegions (c.block 24) a → ¬scratch d1 Sg a → d2.dmem.get? a = d1.dmem.get? a :=
    fun a h1 h2 h3 h4 h5 ↦ hso a fun h ↦ by
      rcases h with h | h | h | h
      · exact h1 h
      · exact h5 h
      · exact h.elim h3 h4
      · rw [Option.isNone_iff_eq_none.mp h] at h2; cases h2
  -- a byte of a block of the run's: `σX`'s or unmapped at the entry
  have hblk : ∀ {b : Buf} {σ1 : RtState} {d : MachineData},
      (∀ x ∈ b.block 24, x ∈ σ1.live ∧ NewBlk (σX σ0 bP bL) m0 σ1 d x.1 x.2) → ∀ a,
      InRegions (b.block 24) a → ((σX σ0 bP bL).own a ∨ Unm m0 a) ∧ ¬σ1.own a :=
    fun hb a ⟨x, hx, ha⟩ ↦ newBlk_byte (hb x hx).2 ha
  have hown' : ∀ a, σ'.own a → (σX σ0 bP bL).own a ∨ Unm m0 a := fun a h ↦ by
    rcases hown a h with h1 | h1 | h1
    · exact hrt.2 a h1
    · exact .inr (unm_of_kept hk0 h1)
    · rcases h1 with h1 | h1
      · exact absurd h (hno a ⟨_, List.mem_singleton_self _, h1⟩)
      · exact (hblk hcb a h1).1
  have hc'pos : 0 < c'.cap := by show 0 < h'.cap.toNat; omega
  have hc'mem : (c'.ptr, 24 * c'.cap) ∈ σ'.live := by
    refine (hbl (c'.ptr, 24 * c'.cap) ?_).1
    unfold Buf.block
    simp [show c'.cap ≠ 0 by omega]
  have hxc : xc.length ≤ 24 * c'.cap := by show xc.length ≤ 24 * h'.cap.toNat; rw [hcap', hfull]; omega
  refine ⟨σ', c', hcap', ?_, ⟨hrt', hown'⟩, hperm', ⟨hsz, ?_, hal, hxc, fun x hx ↦ ⟨(hbl x hx).1, ?_⟩, ?_⟩,
    ⟨hos, hop0, hop8, hol, fun x hx ↦ ⟨?_, ?_⟩, fun i hi ↦ ?_⟩, ?_, hdf⟩
  · exact hpost
  · exact (hla.2.2 _ hc'mem).2.2
  · -- `c'`'s block: `c`'s, or handed out of `σ`'s memory, unmapped memory or `c`'s block
    obtain ⟨hxl, hxm, hxn⟩ := hbl x hx
    refine ⟨hxm, hxn, fun i hi => ⟨?_, hla.1 x hxl i hi⟩⟩
    rcases hmov with he | hh
    · rw [he] at hx
      exact ((hcb x hx).2.2.2 i hi).1
    · rcases ((hh x hx).2.2 i hi).1 with h | h | h
      · exact hrt.2 _ h
      · exact .inr (unm_of_kept hk0 h)
      · exact (hblk hcb _ h).1
  · have hx := bytesOf_of_bytesAt hcx
    rw [hfull] at hx
    exact hx ▸ hby
  · exact hperm'.mem_iff.mpr (by simp [hx])
  · have hxl : x ∈ σ'.live := hperm'.mem_iff.mpr (by simp [hx])
    obtain ⟨hxm, hxn, hxb⟩ := (hob x hx).2
    exact ⟨fun i hi => hpost.1.2 _ (hxm i hi), hxn, fun i hi => ⟨(hxb i hi).1, hla.1 x hxl i hi⟩⟩
  · -- `o`'s bytes: in its block, apart from `c`'s, from the header and from the callee's stack
    have hcap0 : 0 < o.cap := by have := hi; omega
    have hob' : (o.ptr, 24 * o.cap) ∈ o.block 24 := by unfold Buf.block; simp [show o.cap ≠ 0 by omega]
    have hnw : NoWrap o.ptr (24 * o.cap) := (hob _ hob').2.2.1
    unfold NoWrap at hnw
    have hin : InRange o.ptr (24 * o.cap) (o.ptr + BitVec.ofNat 64 i) := by
      rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]; omega
    obtain ⟨hxo, hno'⟩ := newBlk_byte (hob _ hob').2 hin
    rw [hkeep _ hno' (by rw [hox i hi]; rfl) (fun h => (hv _ h).1.elim (hxo.resolve_right (hv _ h).2))
      ?_ (fun h => (hscr _ h).1.elim (hxo.resolve_right (hscr _ h).2))]
    · exact hox i hi
    · rintro ⟨y, hy, hiny⟩
      have hap := (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2 y hy _ hob'
      obtain ⟨-, hynw, -⟩ := (hcb y hy).2
      unfold NoWrap at hynw
      unfold Apart at hap
      rw [inRange_iff hynw, toNat_add_ofNat _ _ (by omega)] at hiny
      simp only at hap
      omega
  · have he : (⟨BitVec.ofNat 64 c'.cap, c'.ptr⟩ : Statement.TranscriptTier.VecHdr) = h' := by
      cases h'
      simp [c']
    rw [he]
    exact hraw

omit [Kraken.Labels] in
/-- A buffer across writes that keep data memory and miss the bytes it holds. -/
theorem BufOk.frame {σ : RtState} {d d' : MachineData} {b : Buf} {xs : List UInt8}
    (h : BufOk σ0 bP bL m0 σ d b xs) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ i < xs.length, ¬R (b.ptr + BitVec.ofNat 64 i)) :
    BufOk σ0 bP bL m0 σ d' b xs :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx => ⟨(h.2.2.2.2.1 x hx).1, (h.2.2.2.2.1 x hx).2.kept hk⟩,
    fun i hi => (hs _ (hR i hi)).trans (h.2.2.2.2.2 i hi)⟩

/-- **The heap across writes** that keep data memory and touch neither the runtime's memory nor its GOT
slots nor the bytes the buffers hold. -/
theorem Heap.frame {rt : Runtime} {cP cL : Buf} {xP xL : List UInt8} {d d' : MachineData}
    (h : Heap rt σ0 bP bL m0 cP cL xP xL d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → ¬(σX σ0 bP bL).own a ∧ ¬Unm m0 a)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i))
    (hP : ∀ i < xP.length, ¬R (cP.ptr + BitVec.ofNat 64 i)) (hL : ∀ i < xL.length, ¬R (cL.ptr + BitVec.ofNat 64 i)) :
    Heap rt σ0 bP bL m0 cP cL xP xL d' := by
  obtain ⟨σ, hrt, hperm, hP0, hL0⟩ := h
  exact ⟨σ, hrt.frame hs hk (fun a ha ho => (hrt.2 a ho).elim (hR a ha).1 (hR a ha).2) hg, hperm,
    hP0.frame hs hk hP, hL0.frame hs hk hL⟩

omit [Kraken.Labels] in
/-- **A buffer's bytes grown by a store** of `ys` right after them, within the block. -/
theorem BufOk.store {σ : RtState} {d : MachineData} {b : Buf} {xs ys : List UInt8}
    (h : BufOk σ0 bP bL m0 σ d b xs) (hlen : xs.length + ys.length ≤ 24 * b.cap)
    (hy : BytesAt d.dmem (b.ptr + BitVec.ofNat 64 xs.length) ys) : BufOk σ0 bP bL m0 σ d b (xs ++ ys) := by
  refine ⟨h.1, h.2.1, h.2.2.1, by simpa using hlen, h.2.2.2.2.1, fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases hix : i < xs.length
  · rw [List.getElem_append_left hix]
    exact h.2.2.2.2.2 i hix
  · rw [List.getElem_append_right (by omega)]
    have := hy (i - xs.length) (by omega)
    rwa [addr_add, show xs.length + (i - xs.length) = i by omega] at this

end

/-! ## The cuts' facts -/

/-- At `j1` and `t1`: `push`'s length `lP` below its capacity, `pull`'s `lL` at most its own; the heap with
the old elements. -/
def PJ1 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (bP bL : Buf) (lP lL : Nat) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ (g 22).toNat = lP ∧ lP < (g 20).toNat ∧ (g 26).toNat = lL ∧ lL ≤ (g 24).toNat ∧
    Heap rt σ0 bP bL m0 (bufOf g 20 21) (bufOf g 24 25) (bytesOf m0.dmem bP.ptr (24 * lP))
      (bytesOf m0.dmem bL.ptr (24 * lL)) d

/-- At `t1`: `j1`'s, and the slot (ghost 23) after `push`'s elements. -/
def PT1 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (bP bL : Buf) (lP lL : Nat) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => PJ1 rt σ0 bP bL lP lL m0 g d ∧ g 23 = g 21 + BitVec.ofNat 64 (24 * lP)

/-- At `j2` and `t2`: `push` pushed, `pull`'s length `lL` below its capacity; the heap with `push`'s old
elements and the moved bytes. -/
def PJ2 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (bP bL : Buf) (lP lL : Nat) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ (g 22).toNat = lP ∧ lP < (g 20).toNat ∧ (g 26).toNat = lL ∧ lL < (g 24).toNat ∧
    Heap rt σ0 bP bL m0 (bufOf g 20 21) (bufOf g 24 25)
      (bytesOf m0.dmem bP.ptr (24 * lP) ++ bytesOf m0.dmem (reg m0 .rsi) 24) (bytesOf m0.dmem bL.ptr (24 * lL)) d

/-- At `t2`: `j2`'s, and the slot (ghost 27) after `pull`'s elements. -/
def PT2 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (bP bL : Buf) (lP lL : Nat) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => PJ2 rt σ0 bP bL lP lL m0 g d ∧ g 27 = g 25 + BitVec.ofNat 64 (24 * lL)

/-! ## The entry state -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {m0 : MachineData}

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : PairPre rt S σ0 bP bL lP lL m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

/-- The regions the precondition sets apart: the `Flushes`, the moved `Vec`s, the stack, the old blocks. -/
theorem pre_disjoint (hpre : PairPre rt S σ0 bP bL lP lL m0) :
    Statement.TranscriptTier.Disjoint ((reg m0 .rdi, 48) :: (reg m0 .rsi, 24) :: (reg m0 .rdx, 24) ::
      stackRegion m0 S :: old bP bL) :=
  hpre.2.2.2.2.2.2.2.2.2.1

/-- An old block is live, data memory, not wrapping, none of it the runtime's. -/
theorem old_live (hpre : PairPre rt S σ0 bP bL lP lL m0) {x : BitVec 64 × Nat} (hx : x ∈ old bP bL) :
    x ∈ σ0.live ∧ Mapped m0.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧ ∀ i < x.2, ¬σ0.own (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hl, hm, hn⟩ := hpre.2.2.2.2.2.2.1 x hx
  exact ⟨hl, hm, hn, hpre.1.2.2.1.1 x hl⟩

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem stack_ok (hpre : PairPre rt S σ0 bP bL lP lL m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  refine ⟨?_, hpre.1.2.2.2.1 a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact hpre.1.1.2.2 i hi

omit [Host] in
/-- A byte of a region apart from regions that do not wrap is in none of them. -/
theorem not_in_regions {rs : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat}
    (h : ∀ x ∈ rs, NoWrap x.1 x.2 ∧ Apart r.1 r.2 x.1 x.2) (hnw : NoWrap r.1 r.2) {i : Nat} (hi : i < r.2) :
    ¬InRegions rs (r.1 + BitVec.ofNat 64 i) := by
  rintro ⟨x, hx, hin⟩
  obtain ⟨hnwx, hap⟩ := h x hx
  unfold NoWrap at hnw hnwx
  unfold Apart at hap
  rw [inRange_iff hnwx, toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- **The stack is the function's**: a byte of the stack is data memory at the entry, not `σX`'s. -/
theorem stack_not_x (hpre : PairPre rt S σ0 bP bL lP lL m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬(σX σ0 bP bL).own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hm, ho⟩ := stack_ok hpre h
  refine ⟨hm, fun hx => hx.elim ho fun hin => ?_⟩
  obtain ⟨hnw, hpw⟩ := pre_disjoint hpre
  have hs : ∀ x ∈ old bP bL, Apart (stackRegion m0 S).1 (stackRegion m0 S).2 x.1 x.2 :=
    fun _ hx => List.rel_of_pairwise_cons (List.Pairwise.of_cons (List.Pairwise.of_cons
      (List.Pairwise.of_cons hpw))) hx
  have hnws : NoWrap (stackRegion m0 S).1 (stackRegion m0 S).2 := hnw _ (by simp)
  have hlo := rsp_sub (x := rspOf m0) hS0
  unfold scratchRet at h
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact not_in_regions (r := stackRegion m0 S) (fun x hx => ⟨hnw x (by simp [hx]), hs x hx⟩) hnws hi hin

omit [Host] in
/-- Mapped bytes read back. -/
theorem bytesAt_bytesOf {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) :
    BytesAt d a (NativeRustcX64.bytesOf d a n) := fun i hi => by
  simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h i hi)
  rw [hy]
  rfl

/-- A `Vec`'s buffer at the entry, holding its elements. -/
theorem buf_entry (hpre : PairPre rt S σ0 bP bL lP lL m0) {b : Buf} {l : Nat} {a : BitVec 64}
    (hb : b.block 24 ⊆ old bP bL) (hv : VecHdrAt m0.dmem a b l) (hs : 24 * b.cap < 2 ^ 63) :
    BufOk σ0 bP bL m0 σ0 m0 b (NativeRustcX64.bytesOf m0.dmem b.ptr (24 * l)) := by
  obtain ⟨-, -, -, hle, -, hp0, hp8⟩ := hv
  have hlen : (NativeRustcX64.bytesOf m0.dmem b.ptr (24 * l)).length = 24 * l := by
    simp [NativeRustcX64.bytesOf]
  refine ⟨hs, hp0, hp8, by omega, fun x hx => ?_, bytesAt_bytesOf fun i hi => ?_⟩
  · obtain ⟨hl, hm, hn, ho⟩ := old_live hpre (hb hx)
    exact ⟨hl, hm, hn, fun i hi => ⟨.inl (.inr ⟨x, hb hx, by
      unfold NoWrap at hn; rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]; omega⟩), ho i hi⟩⟩
  · have hx : (b.ptr, 24 * b.cap) ∈ b.block 24 := by unfold Buf.block; simp [show b.cap ≠ 0 by omega]
    exact (old_live hpre (hb hx)).2.1 i (by simp only; omega)

/-- **The heap at the entry**: the runtime at `σ0`, the buffers the old ones, holding the old elements. -/
theorem heap_entry (hpre : PairPre rt S σ0 bP bL lP lL m0) :
    Heap rt σ0 bP bL m0 bP bL (NativeRustcX64.bytesOf m0.dmem bP.ptr (24 * lP))
      (NativeRustcX64.bytesOf m0.dmem bL.ptr (24 * lL)) m0 := by
  obtain ⟨hrt, -, hvP, hvL, hsP, hsL, -⟩ := id hpre
  refine ⟨σ0, ⟨⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩, fun a h => .inl (.inl h)⟩, ?_,
    buf_entry hpre (List.subset_append_left _ _) hvP hsP, buf_entry hpre (List.subset_append_right _ _) hvL hsL⟩
  -- the old blocks are live, once each: positive and apart
  have hpw : σ0.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := hrt.2.2.1.2.1
  have hlive : ∀ x ∈ old bP bL, x ∈ σ0.live := fun x hx => (old_live hpre hx).1
  have hdis := (pre_disjoint hpre).2
  have hPL : ∀ x ∈ bP.block 24, ∀ y ∈ bL.block 24, Apart x.1 x.2 y.1 y.2 := fun x hx y hy =>
    (List.pairwise_append.mp (List.Pairwise.of_cons (List.Pairwise.of_cons (List.Pairwise.of_cons
      (List.Pairwise.of_cons hdis))))).2.2 x hx y hy
  rw [old, List.foldl_append]
  rcases (show bP.block 24 = [] ∨ ∃ x, bP.block 24 = [x] ∧ 0 < x.2 by
      unfold Buf.block; split <;> simp; omega) with hP | ⟨x, hP, hx⟩ <;>
    rcases (show bL.block 24 = [] ∨ ∃ y, bL.block 24 = [y] ∧ 0 < y.2 by
      unfold Buf.block; split <;> simp; omega) with hL | ⟨y, hL, hy⟩ <;>
    simp only [hP, hL, List.foldl_nil, List.foldl_cons, List.nil_append, List.append_nil,
      List.cons_append] at hPL ⊢
  · exact List.Perm.refl _
  · exact List.perm_cons_erase (hlive y (by simp [hP, hL]))
  · exact List.perm_cons_erase (hlive x (by simp [hP, hL]))
  · have hxy : y ≠ x := fun he => not_apart_self hx (he ▸ hPL x (by simp) y (by simp))
    have hy' : y ∈ σ0.live.erase x := (List.mem_erase_of_ne hxy).mpr (hlive y (by simp [hP, hL]))
    exact (List.perm_cons_erase (hlive x (by simp [hP, hL]))).trans (List.Perm.cons _ (List.perm_cons_erase hy'))

end

end

end ProverAsm.Bus.X64.LayoutTables.Pair
