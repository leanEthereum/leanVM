/-
  Rv64mcFaithful.ProofF.StackedOpening.Defs

  What the drop region of `verify_stacked_opening` (labels 1326 to 1449 of
  `Rv64mc.GenF.Verifier.VerifyStackedOpening`, the drops of its locals before the epilogue) assumes of its callee
  `HoleList::deallocate`, and the ghost blocks it frees.

  **`deallocate`'s contract** (`DeallocSpecT`), derived from the proved one, `DeallocSpecTC`, on the image's
  allocator (`deallocSpecT_of_specTC`, review R1-5): from the allocator in memory (`AllocAt`) with the block `b` in
  use, `a0` the `HoleList` (the allocator's static plus 8), `a1` the block's address, `a2` the alignment 8 and `a3`
  a size whose `alignSize` is `b`'s, it returns the block's size in `a1` and leaves the allocator in memory without
  `b`, but for the word `used`, which is larger by the block's size (`AllocPend`): the caller's inlined
  `GlobalAlloc::dealloc` subtracts it. It writes its stack, the allocator's static and the heap outside the blocks in
  use but `b` (`HeapW`), and never stops.

  **`AllocPend ae m h live s`** is `AllocAt` of `m` with its `used` word put back to `h.used`, the word being
  `h.used + s`. `AllocPend.sub` is the caller's store of `used - s`.

  ## Main definitions

  * `DeallocPre`, `DeallocPost`, `DeallocW`, `DeallocSpecT`, `AllocPend`
  * `vecBlocks`: the block of a `Vec` from its pointer and its size in bytes, none where its capacity is zero

  ## Main results

  * `holdsTH_of_forall_frame`, `size_le_sum`
  * `deallocSpecT_of_specTC`: the region's `DeallocSpecT` from `DeallocSpecTC`
  * `AllocPend.sub`
-/

import Rv64mc.CoreH.Contract
import Rv64mc.CoreH.Tactic
import Rv64mcFaithful.ProofF.Heap.Step

namespace Rv64mc.ProofF.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

/-- The address of the allocator's `used` word. -/
def usedAddr (ae : AllocEnv) : Word := BitVec.ofNat 64 (ae.heap + ae.usedOff)

/-- **The allocator in memory, `used` larger by `s`**: `AllocAt` of `m` with `used` put back. -/
def AllocPend (ae : AllocEnv) (m : MachineState) (h : LHeap) (live : List Hole) (s : Nat) : Prop :=
  AllocAt ae (m.setMem (usedAddr ae) (BitVec.ofNat 64 h.used)) h live ∧ memNat m (ae.heap + ae.usedOff) = h.used + s

/-- **`deallocate`'s precondition** for the block `b`, with the blocks in use `live`. -/
def DeallocPre (env : EnvH) (live : List Hole) (b : Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  (∃ h, AllocAt env.alloc m h live) ∧ b ∈ live ∧ (regs .x10).toNat = env.alloc.heap + 8 ∧
    (regs .x11).toNat = b.addr ∧ regs .x12 = 8#64 ∧ alignSize (regs .x13).toNat = b.size

/-- **`deallocate`'s postcondition**: the size in `a1`, the allocator without `b` but for `used`. -/
def DeallocPost (env : EnvH) (live : List Hole) (b : Hole) (_regs : Reg → Word) (_m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  (r' .x11).toNat = b.size ∧ ∃ h, AllocPend env.alloc m' h (live.erase b) b.size

/-- **`deallocate`'s write set**: its stack, the allocator's static, the heap outside the blocks in use but `b`. -/
def DeallocW (env : EnvH) (live : List Hole) (b : Hole) : (Reg → Word) → MachineState → Word → Prop :=
  HeapW env live [b] fun _ _ _ => False

/-- **`deallocate`'s total contract**, needing `need` bytes of stack, never stopping. -/
def DeallocSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ live b, HoldsTH env p i need (DeallocPre env live b) (DeallocPost env live b) (DeallocW env live b)

/-- **A contract for every ghost `x` gives one whose precondition names some `x`**, the postcondition and the write
set weakened together (the weakening reads the frame). -/
theorem holdsTH_of_forall_frame {X : Type} {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat}
    {Pre : X → (Reg → Word) → MachineState → Prop}
    {Post Stop : X → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {W : X → (Reg → Word) → MachineState → Word → Prop}
    {Pre' : (Reg → Word) → MachineState → Prop}
    {Post' Stop' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {W' : (Reg → Word) → MachineState → Word → Prop}
    (h : ∀ x, HoldsTH env p f need (Pre x) (Post x) (W x) (Stop x))
    (hc : ∀ top regs m, WindowsH env top m → Pre' regs m → ∃ x, Pre x regs m ∧
      (∀ r' m', FrameW (W x regs m) m m' → Post x regs m r' m' → Post' regs m r' m' ∧ FrameW (W' regs m) m m') ∧
      (∀ r' m', Stop x regs m r' m' → Stop' regs m r' m')) :
    HoldsTH env p f need Pre' Post' W' Stop' := by
  intro Q ret top rest regs m ⟨⟨he, hs, hst, hP, hal⟩, hw⟩ hstop hk
  obtain ⟨x, hx, hpo, hS⟩ := hc top regs m hw hP
  exact h x Q ret top rest regs m ⟨⟨he, hs, hst, hx, hal⟩, hw⟩
    (fun fr st r' m' hs' ha => hstop fr st r' m' (hS r' m' hs') ha)
    fun r' m' ⟨⟨ha, hf, hs', hq⟩, hc'⟩ => by
      obtain ⟨hq', hf'⟩ := hpo r' m' hf hq
      exact hk r' m' ⟨⟨ha, hf', hs', hq'⟩, hc'⟩

/-- A block in use is at most the blocks' total size. -/
theorem size_le_sum {b : Hole} : ∀ {l : List Hole}, b ∈ l → b.size ≤ (l.map Hole.size).sum
  | [], h => absurd h List.not_mem_nil
  | c :: t, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := size_le_sum h; omega

/-- **The region's `DeallocSpecT` from `deallocate`'s proved contract** (`DeallocSpecTC`) on the image's allocator
(review R1-5): `AllocAt` with the freed block in use gives `DeallocPreC` (`deallocPreC_of_allocAt`); the inlined
step (`dealloc_site`, with `used` put back) gives `AllocPend`; every heap word the contract writes is in a hole of
the model's result or in the freed block (`deallocate_free`), apart from the other blocks in use; the stop is ruled
out at a free of a block in use (`deallocStop_false`). -/
theorem deallocSpecT_of_specTC {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (hae : env.alloc = AllocEnv.image) (hD : Alloc.Deallocate.DeallocSpecTC env p i need) :
    DeallocSpecT env p i need := by
  intro live b
  have hO := Heap.offs_of_image hae
  refine holdsTH_of_forall_frame (X := HoleList) (fun l => hD l) fun _ regs m _ hP => ?_
  obtain ⟨⟨h, hat⟩, hb, h10, h11, h12, h13⟩ := hP
  have hc := hat.1.2.2.1
  have hk := hc.block b hb
  have hal : (regs .x12).toNat ∣ 8 := by rw [h12]; decide
  have hpre := Alloc.Deallocate.deallocPreC_of_allocAt hae hat hb h10 h11 h13 hal
  obtain ⟨l', hd, -, -, -⟩ := deallocate_canon h.list live _ hc hb
  have hfr := deallocate_free h.list l' live _ hc hb hd
  have hfb : Alloc.Hyps.freed regs = b := by
    unfold Alloc.Hyps.freed; rw [h11, h13]
  obtain ⟨hOs, hOn, hOfs, hOfn, hOb, hOt, hOp, hOu⟩ := hO
  have hsl := env.stat_le_stack
  have hlt := env.stackLimit.isLt
  obtain ⟨-, -, hfo, -, -, -, -, -, -⟩ := env.alloc_fields
  have hf16 := hfo env.alloc.firstNextOff (by simp)
  have hf0 := hfo env.alloc.usedOff (by simp)
  have hbt := hat.1.1
  have htp := hat.1.2.1
  have hlay := env.layout
  have hsep := env.alloc_ok.2.2.1
  -- every word `deallocate` writes is the region's
  have hW : ∀ a, Alloc.Hyps.DeallocW env h.list regs m a → DeallocW env live b regs m a := fun a ha => by
    have key : ∀ x, Free h.list.holes x ∨ b.Mem x → env.alloc.bottom ≤ x ∧ x < env.alloc.top ∧
        ∀ c ∈ live, c.Mem x → c ∈ [b] := fun x hx => by
      rcases hx with ⟨g, hg, hm⟩ | hm
      · obtain ⟨h1, h2, h3⟩ := Heap.hole_free hat.1 hg hm
        exact ⟨h1, h2, fun c hcm hcx => absurd hcx (h3 c hcm)⟩
      · refine ⟨?_, ?_, fun c hcm hcx => List.mem_singleton.2
          (hc.eq_of_mem (List.mem_append_right _ hcm) (List.mem_append_right _ hb) hcx hm)⟩ <;>
          simp only [Hole.Mem, Hole.stop] at hm hk <;> omega
    simp only [Alloc.Hyps.DeallocW, hfb, h11, h13] at ha
    rcases ha with ha | ha | ⟨g, hg, hm⟩ | hm | ⟨l'', hl'', g, hg, hm⟩
    · exact HeapW.stack ha.1 ha.2
    · subst ha
      refine HeapW.static ?_ ?_ <;>
        rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] <;> omega
    · obtain ⟨h1, h2, h3⟩ := key _ (.inl ⟨g, hg, hm⟩)
      exact HeapW.owned h1 h2 h3
    · obtain ⟨h1, h2, h3⟩ := key _ (.inr hm)
      exact HeapW.owned h1 h2 h3
    · rw [hd, Option.some.injEq] at hl''
      subst hl''
      obtain ⟨h1, h2, h3⟩ := key _ ((hfr _).1 ⟨g, hg, hm⟩)
      exact HeapW.owned h1 h2 h3
  refine ⟨h.list, hpre, fun r' m' hf hq => ⟨?_, hf.mono hW⟩,
    fun r' m' hs => (Heap.deallocStop_false hat hb h11 h13 hs).elim⟩
  have hU : (usedAddr env.alloc).toNat = env.alloc.heap := by
    unfold usedAddr; rw [hOu, Nat.add_zero, BitVec.toNat_ofNat]; omega
  -- `deallocate` keeps `used`
  have hu : m'.getMem (usedAddr env.alloc) = m.getMem (usedAddr env.alloc) := hf _ fun hw => by
    have hfree : ∀ x, Free h.list.holes x ∨ b.Mem x → env.alloc.bottom ≤ x ∧ x < env.alloc.top := fun x hx => by
      rcases hx with ⟨g, hg, hm⟩ | hm
      · obtain ⟨h1, h2, -⟩ := Heap.hole_free hat.1 hg hm; exact ⟨h1, h2⟩
      · simp only [Hole.Mem, Hole.stop] at hm hk; omega
    simp only [Alloc.Hyps.DeallocW, hfb, h11, h13, hd, Option.some.injEq, exists_eq_left'] at hw
    rcases hw with hw | hw | ⟨g, hg, hm⟩ | hm | ⟨g, hg, hm⟩
    · omega
    · have e := congrArg BitVec.toNat hw
      rw [hU, BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at e; omega
    · have := hfree _ (.inl ⟨g, hg, hm⟩); omega
    · have := hfree _ (.inr hm); omega
    · have := hfree _ ((hfr _).1 ⟨g, hg, hm⟩); omega
  obtain ⟨l₁, hd₁, hs₁, -, hA₁, -⟩ :=
    Heap.dealloc_site (a := usedAddr env.alloc) (Heap.offs_of_image hae) hat hb h10 h11 h13 hf hq hU rfl
  have hused : (m.getMem (usedAddr env.alloc)).toNat = h.used := by
    have := hat.2.2.2.2.2.1; unfold memNat at this; rw [hOu, Nat.add_zero] at this
    unfold usedAddr; rw [hOu, Nat.add_zero]; exact this
  have hle : b.size ≤ h.used := hat.1.2.2.2 ▸ size_le_sum hb
  have hult := Heap.GhostOk.used_lt hat.1 (by have := env.alloc_ok; rw [hae]; decide)
  refine ⟨hs₁, ⟨l₁, h.used - b.size⟩, ?_, ?_⟩
  · have hv : m'.getMem (usedAddr env.alloc) - r' .x11 = BitVec.ofNat 64 (h.used - b.size) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hu, hused, hs₁, BitVec.toNat_ofNat]; omega
    rw [← hv]; exact hA₁
  · show memNat m' (env.alloc.heap + env.alloc.usedOff) = h.used - b.size + b.size
    unfold memNat; rw [hOu, Nat.add_zero, show BitVec.ofNat 64 env.alloc.heap = usedAddr env.alloc by
      unfold usedAddr; rw [hOu, Nat.add_zero], hu, hused]; omega

/-- The block of a `Vec` at `ptr` of `bytes` bytes (the capacity times the element's size, as the code computes
it), none where the capacity `cap` is zero. -/
def vecBlocks (cap ptr bytes : Word) : List Hole :=
  if cap = 0#64 then [] else [⟨ptr.toNat, alignSize bytes.toNat⟩]

/-- **The caller's update of `used`**: storing `used - s` puts the allocator in memory. -/
theorem AllocPend.sub {ae : AllocEnv} {m : MachineState} {h : LHeap} {live : List Hole} {s : Nat}
    {a v : Word} (hp : AllocPend ae m h live s) (ha : a = usedAddr ae) (hv : v = m.getMem a - BitVec.ofNat 64 s) :
    AllocAt ae (m.setMem a v) h live := by
  obtain ⟨hat, hu⟩ := hp
  subst ha hv
  have hb : m.getMem (usedAddr ae) - BitVec.ofNat 64 s = BitVec.ofNat 64 h.used := by
    unfold memNat at hu
    apply BitVec.eq_of_toNat_eq
    have hu' : (m.getMem (usedAddr ae)).toNat = h.used + s := hu
    rw [BitVec.toNat_sub, hu', BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : h.used + s < 2 ^ 64 := hu' ▸ (m.getMem (usedAddr ae)).isLt
    rw [Nat.mod_eq_of_lt (by omega : s < 2 ^ 64)]
    omega
  rw [hb]
  exact hat

/-- info: 'Rv64mc.ProofF.StackedOpening.deallocSpecT_of_specTC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deallocSpecT_of_specTC

end Rv64mc.ProofF.StackedOpening
