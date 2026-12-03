/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Clone

  **The insert path's clone of `other`'s monomial** (labels 167 to 193, from the search's `INS` exit at pc 334 to
  label 194): the next term stored at `sp + 0x30`; an empty monomial gets the dangling pointer 8; otherwise the
  inlined `GlobalAlloc::alloc(8 |b|, 8)` (`allocate_first_fit` by `AffSpecT`, `halt` where `galloc` fails, `used`
  raised: `alloc_site`), and `memcpy` of the monomial's words into the new block (`MemcpyGH`). Its exit (`CloneOut`):
  the pointer at `sp + 0x28`, the allocator in memory with the new block in use, fresh, its top at most `τ` plus its
  size, the monomial's words in it, the memory changed only in `CloneW`.

  ## Main definitions

  * `CloneW`, `CloneOut`, `KeepC`

  ## Main results

  * `fresh_disj`, `aff_ok`, `clone_post`, `clone`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Head
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)
open Rv64mc.ProofF.Shared (word_of_bytes)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {top : Word} {m0 : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **The clone's write set**: a step's (`StepW` at the function's `sp`) and the frame's words from `sp + 0x28` to the
allocation's result slot's end, but the length slot `sp + 0x38`. -/
def CloneW (env : EnvH) (lv : List Hole) (sp : Word) (a : Word) : Prop :=
  StepW env lv sp a ∨ (sp.toNat + 0x28 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x58 ∧ a.toNat ≠ sp.toNat + 0x38)

/-- **After the clone** (label 194): the monomial's buffer `q` at `sp + 0x28` (8 for an empty monomial, else the
block `galloc` returns, holding `b`), `v30` at `sp + 0x30`, the allocator in memory with the block in use, the memory
changed only in `CloneW`. -/
def CloneOut (env : EnvH) (sp v30 : Word) (lv : List Hole) (g : LHeap) (τ : Nat) (b : List Nat)
    (M M' : MachineState) (g' : LHeap) (lv' : List Hole) : Prop :=
  ∃ q : Nat, M'.getMem (sp + 0x28#64) = BitVec.ofNat 64 q ∧ M'.getMem (sp + 0x30#64) = v30 ∧
    FrameW (CloneW env lv sp) M M' ∧ AllocAt env.alloc M' g' lv' ∧ env.Static M' ∧ M'.code = M.code ∧
    ((b = [] ∧ q = 8 ∧ g' = g ∧ lv' = lv) ∨
      (0 < b.length ∧ galloc g (8 * b.length) 8 = some (q, g') ∧ lv' = ⟨q, alignSize (8 * b.length)⟩ :: lv ∧
        (⟨q, alignSize (8 * b.length)⟩ : Hole) ∉ lv ∧ g'.list.hi ≤ τ + alignSize (8 * b.length) ∧
        env.alloc.bottom ≤ q ∧ q + alignSize (8 * b.length) ≤ env.alloc.top ∧ UsizesAt M' q b))

/-- **The registers the clone keeps**: `sp`, the search's results and `other`'s term (`x9`, `x18` to `x20`, `x23`,
`x24`), and `x25` to `x27`. -/
def KeepC (r r' : Reg → Word) : Prop :=
  r' .x2 = r .x2 ∧ r' .x9 = r .x9 ∧ r' .x18 = r .x18 ∧ r' .x19 = r .x19 ∧ r' .x20 = r .x20 ∧ r' .x23 = r .x23 ∧
    r' .x24 = r .x24 ∧ r' .x25 = r .x25 ∧ r' .x26 = r .x26 ∧ r' .x27 = r .x27

/-- Word sums below `2^64` as numbers, then `omega`. -/
local macro "ta" : tactic => `(tactic| ((repeat rw [toNat_add_ofNat (by omega)]) <;> try omega))

theorem alignSize_ge (x : Nat) : x ≤ alignSize x := by
  unfold alignSize
  exact (le_max_left x minSize).trans (le_alignUp _ 8 (by norm_num))

/-- **A block allocated beside the blocks in use is apart from each of them.** -/
theorem fresh_disj {ae : AllocEnv} {M : MachineState} {g : LHeap} {blk : Hole} {lv : List Hole}
    (hA : AllocAt ae M g (blk :: lv)) {c : Hole} (hc : c ∈ lv) : Disj blk c :=
  (List.pairwise_cons.1 (List.pairwise_append.1 hA.1.2.2.1.disj).2.1).1 c hc

/-- **The clone's allocation, `Ok`** (`alloc_site`'s facts the copy's arguments need): the block's address at
`sp + 64`, in the heap, 8-aligned, apart from every block in use. -/
theorem aff_ok (hae : env.alloc = AllocEnv.image) {M m1 : MachineState} {g : LHeap} {lv : List Hole}
    {τ : Nat} {n : Nat} {sp v30 : Word} {R r1 : Reg → Word}
    (hA : AllocAt env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (hspl : env.stackLimit.toNat ≤ sp.toNat) (hsp : sp.toNat + 0x58 ≤ 0xc0000000)
    (hR10 : R .x10 = sp + 64#64) (hR11 : (R .x11).toNat = env.alloc.heap + 8) (hR12 : R .x12 = 8#64)
    (hR13 : (R .x13).toNat = n)
    (hf : FrameW (AffW g.list.holes R (M.setMem (sp + 48#64) v30)) (M.setMem (sp + 48#64) v30) m1)
    (hpost : AffPost g.list.holes R (M.setMem (sp + 48#64) v30) r1 m1)
    (hok : m1.getMem (sp + 72#64) ≠ 0) :
    env.alloc.bottom ≤ (m1.getMem (sp + 64#64)).toNat ∧
      (m1.getMem (sp + 64#64)).toNat + alignSize n ≤ env.alloc.top ∧ (m1.getMem (sp + 64#64)).toNat % 8 = 0 ∧
      ∀ c ∈ lv, Disj ⟨(m1.getMem (sp + 64#64)).toNat, alignSize n⟩ c := by
  have hss := env.stat_le_stack
  obtain ⟨Ih, Is, -, -, -, -, -, -, -, -, Ib, It⟩ := imgFacts hae
  have hA1 : AllocAt env.alloc (M.setMem (sp + 48#64) v30) g lv :=
    allocAt_keep (W := fun a => a = sp + 48#64) hA (fun a ha => MachineState.getMem_setMem_ne ha) fun a ha => by
      subst ha; ta
  obtain ⟨q, g', -, hq, hAt, -, -, ⟨hqb, hqt, hq8⟩, -⟩ := alloc_site (sp := sp + 88#64)
    (a := BitVec.ofNat 64 env.alloc.heap) (s := sp + 80#64) (s8 := sp + 72#64)
    (v := m1.getMem (BitVec.ofNat 64 env.alloc.heap) + m1.getMem (sp + 80#64)) (offs_of_image hae) hA1 hτ hR11
    (by rw [hR10]; ta) (by rw [hR10]; ta) (by rw [hR12]; exact ⟨1, rfl⟩) hf hpost (by rw [hR10]; ta) hok
    (by rw [BitVec.toNat_ofNat]; have := env.stackLimit.isLt; omega) (by rw [hR10]; ta) rfl
  rw [hR10] at hq
  rw [hR13] at hAt hqt
  subst hq
  exact ⟨hqb, hqt, hq8, fun c hc => fresh_disj hAt hc⟩

/-- **The clone's allocation and copy, in memory** (labels 181 to 191): from `allocate_first_fit`'s frame and post
on the memory `M1` (the next term stored at `sp + 0x30`), its `Ok`, the `used` and slot stores, and `memcpy`'s frame
and bytes, the `CloneOut` of the allocated block. -/
theorem clone_post (hae : env.alloc = AllocEnv.image) {M m1 m3 : MachineState} {g : LHeap} {lv : List Hole}
    {τ : Nat} {b : List Nat} {pb : Nat} {sp v30 A : Word} {R r1 : Reg → Word}
    (hA : AllocAt env.alloc M g lv) (hτ : g.list.hi ≤ τ) (hS3 : env.Static m3)
    (hspl : env.stackLimit.toNat ≤ sp.toNat) (hsp : sp.toNat + 0x58 ≤ 0xc0000000)
    (hA' : A.toNat = env.alloc.heap)
    (hR10 : R .x10 = sp + 64#64) (hR11 : (R .x11).toNat = env.alloc.heap + 8) (hR12 : R .x12 = 8#64)
    (hR13 : (R .x13).toNat = 8 * b.length)
    (hf : FrameW (AffW g.list.holes R (M.setMem (sp + 48#64) v30)) (M.setMem (sp + 48#64) v30) m1)
    (hpost : AffPost g.list.holes R (M.setMem (sp + 48#64) v30) r1 m1)
    (hok : m1.getMem (sp + 72#64) ≠ 0) (hpos : 0 < b.length)
    (hb : UsizesAt M pb b) (hc : ∃ c ∈ lv, c.addr ≤ pb ∧ pb + 8 * b.length ≤ c.stop)
    (hf3 : ∀ a, ¬ StackW env sp (fun a => (m1.getMem (sp + 64#64)).toNat / 8 * 8 ≤ a.toNat ∧
        a.toNat < (m1.getMem (sp + 64#64)).toNat + 8 * b.length) a →
      m3.getMem a = ((m1.setMem A (m1.getMem A + m1.getMem (sp + 80#64))).setMem (sp + 40#64)
        (m1.getMem (sp + 64#64))).getMem a)
    (hby : ∀ k, k < 8 * b.length → m3.getByte (m1.getMem (sp + 64#64) + BitVec.ofNat 64 k) =
      ((m1.setMem A (m1.getMem A + m1.getMem (sp + 80#64))).setMem (sp + 40#64)
        (m1.getMem (sp + 64#64))).getByte (BitVec.ofNat 64 pb + BitVec.ofNat 64 k))
    (hcd : m3.code = M.code) :
    ∃ g' q, CloneOut env sp v30 lv g τ b M m3 g' (⟨q, alignSize (8 * b.length)⟩ :: lv) := by
  have I := imgFacts hae
  obtain ⟨Ih, Is, -, -, -, -, -, -, -, -, Ib, It⟩ := I
  have hss := env.stat_le_stack
  have hO := offs_of_image hae
  -- the allocator at `M1`: a store into the stack
  have hA1 : AllocAt env.alloc (M.setMem (sp + 48#64) v30) g lv :=
    allocAt_keep (W := fun a => a = sp + 48#64) hA (fun a ha => MachineState.getMem_setMem_ne ha) fun a ha => by
      subst ha; ta
  obtain ⟨q, g', hga, hq, hAt, hfresh, hhi, ⟨hqb, hqt, hq8⟩, -⟩ := alloc_site (sp := sp + 88#64) (a := A)
    (s := sp + 80#64) (s8 := sp + 72#64) (v := m1.getMem A + m1.getMem (sp + 80#64)) hO hA1 hτ hR11
    (by rw [hR10]; ta) (by rw [hR10]; ta) (by rw [hR12]; exact ⟨1, rfl⟩) hf hpost (by rw [hR10]; ta) hok hA'
    (by rw [hR10]; ta) rfl
  rw [hR13] at hga hAt hfresh hhi hqt
  rw [hR12] at hga
  have hq' : m1.getMem (sp + 64#64) = BitVec.ofNat 64 q := by
    rw [← hq, hR10, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hqn : (m1.getMem (sp + 64#64)).toNat = q := by rw [hq', BitVec.toNat_ofNat]; omega
  obtain ⟨c, hcl, hc1, hc2⟩ := hc
  have hbk := hA.1.2.2.1.block c hcl
  rw [hA.1.1, hA.1.2.1, Ib, It] at hbk
  have hal := alignSize_ge (8 * b.length)
  -- the words of `M2`
  set M2 := (m1.setMem A (m1.getMem A + m1.getMem (sp + 80#64))).setMem (sp + 40#64) (m1.getMem (sp + 64#64))
  have hAt2 : AllocAt env.alloc M2 g' (⟨q, alignSize (8 * b.length)⟩ :: lv) :=
    allocAt_keep (W := fun a => a = sp + 40#64) hAt (fun a ha => MachineState.getMem_setMem_ne ha) fun a ha => by
      subst ha; ta
  have hdisj : ∀ c ∈ lv, Disj ⟨q, alignSize (8 * b.length)⟩ c := fun c hc => fresh_disj hAt hc
  have hAt3 : AllocAt env.alloc m3 g' (⟨q, alignSize (8 * b.length)⟩ :: lv) := by
    refine allocAt_keep' hAt2 (fun a ha => hf3 a ha) fun a ha => ?_
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by omega, fun g hg hm => by
        have := hAt2.1.2.2.1.hole g hg; rw [hAt2.1.1, hAt2.1.2.1, Ib, It] at this
        simp only [Hole.Mem, Hole.stop] at hm this; omega⟩
    · rw [hqn] at h1 h2
      refine ⟨by omega, fun g hg hm => ?_⟩
      have := (List.pairwise_append.1 hAt2.1.2.2.1.disj).2.2 g hg _ (List.mem_cons_self ..)
      exact this.not_mem hm ⟨by dsimp only; omega, by dsimp only [Hole.stop]; omega⟩
  -- the words `M2` keeps from `M`
  have hns : ∀ {a : Word} {k : Nat}, a = sp + BitVec.ofNat 64 k → k < 0x58 → a.toNat = sp.toNat + k :=
    fun h hk => by subst h; ta
  have hM2 : ∀ a : Word, ¬ CloneW env lv sp a → M2.getMem a = M.getMem a := by
    intro a ha
    have hst : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) := fun h => ha (.inl (StepW.stack h.1 h.2))
    have hsl : ¬ (sp.toNat + 0x28 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x58 ∧ a.toNat ≠ sp.toNat + 0x38) := fun h =>
      ha (.inr h)
    have hsa : ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) := fun h =>
      ha (.inl (StepW.static h.1 h.2))
    have hne : ∀ {k : Nat}, 0x28 ≤ k → k < 0x58 → k ≠ 0x38 → a ≠ sp + BitVec.ofNat 64 k := fun h1 h2 h3 he =>
      hsl (by have := hns he h2; omega)
    rw [show M2 = _ from rfl, MachineState.getMem_setMem_ne (hne (k := 40) (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (fun he => hsa (by subst he; omega))]
    rw [hf a fun hw => ?_, MachineState.getMem_setMem_ne fun he => hst (by have := hns he (by omega); omega)]
    rcases hw with h | h | h | h | ⟨g0, hg0, hgm⟩
    · exact hne (k := 64) (by omega) (by omega) (by omega) (by rw [h, hR10])
    · exact hne (k := 72) (by omega) (by omega) (by omega) (by rw [h, hR10, BitVec.add_assoc]; rfl)
    · exact hne (k := 80) (by omega) (by omega) (by omega) (by rw [h, hR10, BitVec.add_assoc]; rfl)
    · exact hsa (by rw [h, BitVec.toNat_add, hR11]; have : (8 : Word).toNat = 8 := rfl; omega)
    · have := hole_free hA1.1 hg0 hgm
      exact ha (.inl (StepW.free this.1 this.2.1 this.2.2))
  have hfree : ∀ {a : Word}, q ≤ a.toNat → a.toNat < q + 8 * b.length → StepW env lv sp a := fun h1 h2 =>
    StepW.free (by omega) (by omega) fun c hc hm =>
      (hdisj c hc).not_mem ⟨by dsimp only; omega, by dsimp only [Hole.stop]; omega⟩ hm
  have hm3 : ∀ a : Word, ¬ CloneW env lv sp a → m3.getMem a = M.getMem a := fun a ha => by
    rw [hf3 a fun hw => ha (by
      rcases hw with h | ⟨h1, h2⟩
      · exact .inl (StepW.stack h.1 h.2)
      · rw [hqn] at h1 h2; exact .inl (hfree (by omega) h2)), hM2 a ha]
  -- `b`'s words in the heap: kept up to `M2`
  have hbw : ∀ j (h : j < b.length), M2.getMem (BitVec.ofNat 64 pb + BitVec.ofNat 64 (8 * j)) =
      BitVec.ofNat 64 b[j] := fun j h => by
    have e : BitVec.ofNat 64 pb + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (pb + 8 * j) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    obtain ⟨-, hb1, hb2, hb3⟩ := hb
    have ex : (BitVec.ofNat 64 (pb + 8 * j)).toNat = pb + 8 * j := by rw [BitVec.toNat_ofNat]; omega
    rw [e, hM2 _ fun hw => ?_, (hb3 j h).2]
    rcases hw with (h | h | h | ⟨-, -, hp⟩) | h
    · rw [ex] at h; omega
    · exact h.elim
    · rw [ex] at h; omega
    · exact hp ⟨c, hcl, by simp, by rw [ex]; exact ⟨by omega, by omega⟩⟩
    · rw [ex] at h; omega
  have hnd : ∀ {k : Nat}, k < 0x58 → ¬ StackW env sp (fun a => (m1.getMem (sp + 64#64)).toNat / 8 * 8 ≤
      a.toNat ∧ a.toNat < (m1.getMem (sp + 64#64)).toNat + 8 * b.length) (sp + BitVec.ofNat 64 k) := by
    intro k hk h
    have e := toNat_add_ofNat (a := sp) (k := k) (by omega)
    rw [hqn] at h; rcases h with h | h <;> omega
  refine ⟨g', q, q, ?_, ?_, hm3, hAt3, hS3, hcd, .inr ⟨hpos, hga, rfl, hfresh, hhi, hqb, hqt, ?_⟩⟩
  · rw [hf3 _ (hnd (k := 40) (by omega)), MachineState.getMem_setMem_eq, hq']
  · have e48 := hns (a := sp + 48#64) (k := 48) rfl (by omega)
    rw [hf3 _ (hnd (k := 48) (by omega)), MachineState.getMem_setMem_ne fun he => by
        have := hns he (by omega); omega,
      MachineState.getMem_setMem_ne fun he => by have h1 := congrArg BitVec.toNat he; omega, hf _ fun hw => ?_,
      MachineState.getMem_setMem_eq]
    rcases hw with h | h | h | h | ⟨g0, hg0, hgm⟩
    · rw [hR10] at h; have := hns h (by omega); omega
    all_goals try (rw [hR10] at h; have h1 := congrArg BitVec.toNat h
                   rw [e48, BitVec.toNat_add, BitVec.toNat_add] at h1
                   have t8 : (8 : Word).toNat = 8 := rfl; have t16 : (16 : Word).toNat = 16 := rfl
                   have t64 : (64#64 : Word).toNat = 64 := rfl; omega)
    · have := congrArg BitVec.toNat h
      rw [e48, BitVec.toNat_add, hR11] at this; have : (8 : Word).toNat = 8 := rfl; omega
    · have := hole_free hA1.1 hg0 hgm; omega
  · have hpb := hb.1
    have hpb2 := hb.2.2.1
    refine ⟨hq8, by omega, by omega, fun j h => ⟨(hb.2.2.2 j h).1, ?_⟩⟩
    have e : BitVec.ofNat 64 (q + 8 * j) = m1.getMem (sp + 64#64) + BitVec.ofNat 64 (8 * j) := by
      rw [hq']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [e, word_of_bytes (n := 8 * b.length) (by rw [hqn]; exact hq8) (by rw [BitVec.toNat_ofNat]; omega)
      (by rw [hqn]; omega) (by rw [BitVec.toNat_ofNat]; omega) (by omega) (by omega) hby]
    exact hbw j h

/-- **The clone of `other`'s monomial** (labels 167 to 193): `sp + 0x30` the next term (`x24`); for an empty monomial
the dangling pointer 8, else the inlined allocation of `8 |b|` bytes at alignment 8 (`halt` where `galloc` fails),
the bytes copied by `memcpy`, the pointer at `sp + 0x28`; then label 194 (`CloneOut`). -/
theorem clone (F : Fx env p i L top m0) (hae : env.alloc = AllocEnv.image)
    (hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) {needM : Nat}
    (hMc : BytecodeNew.MemcpyGH env p L.memcpy.idx needM)
    (hroomM : env.stackLimit.toNat + 0xc0 + needM ≤ top.toNat)
    {M : MachineState} {r : Reg → Word} {g : LHeap} {lv : List Hole} {τ : Nat} {b : List Nat} {pb : Nat}
    (h2 : r .x2 = top + 0xffffffffffffff40#64) (hS : env.Static M) (hcode : M.code = m0.code)
    (hA : AllocAt env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (h18 : r .x18 = BitVec.ofNat 64 b.length)
    (hgp : M.getMem (r .x23 + 8#64) = BitVec.ofNat 64 pb)
    (hgt : (r .x23).toNat + 40 ≤ 0x78000000) (hgt0 : 0x10000000 ≤ (r .x23).toNat) (hgt8 : (r .x23).toNat % 8 = 0)
    (hb : b = [] ∨ (UsizesAt M pb b ∧ ∃ c ∈ lv, c.addr ≤ pb ∧ pb + 8 * b.length ≤ c.stop))
    (hstop : ∀ fr st r' m', r' .x10 = 2 → b ≠ [] → galloc g (8 * b.length) 8 = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' M' g' lv', CloneOut env (r .x2) (r .x24) lv g τ b M M' g' lv' → KeepC r r' →
      At p i Q ret top rest 388 r' M') :
    At p i Q ret top rest 334 r M := by
  have hp := F.hp
  have hL := F.hL
  have hF' := hF g.list.holes
  obtain ⟨wf1, -, -, -, -, -, -, wf8, -⟩ := F.win.winFacts
  have hroom := F.room
  have hsp : (r .x2).toNat = top.toNat - 192 := by rw [h2]; exact Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have hbl : 8 * b.length ≤ 0x78000000 := by
    rcases hb with rfl | ⟨⟨-, h1, h2, -⟩, -⟩
    · simp
    · omega
  have I := imgFacts hae
  obtain ⟨Ih, Is, -, -, -, -, -, -, -, -, Ib, It⟩ := I
  have hss := env.stat_le_stack
  have hal := F.al
  have hlay := env.layout
  have hstk := env.stackLimit.isLt
  have hx18 : (r .x18 <<< 3).toNat = 8 * b.length := by
    rw [h18, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, Ih]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, Ih]; rfl
  have e48 : (r .x2 + 48#64).toNat = (r .x2).toNat + 48 := toNat_add_ofNat (by omega)
  have e40 : (r .x2 + 40#64).toNat = (r .x2).toNat + 40 := toNat_add_ofNat (by omega)
  have e64 : (r .x2 + 64#64).toNat = (r .x2).toNat + 64 := toNat_add_ofNat (by omega)
  have e72 : (r .x2 + 72#64).toNat = (r .x2).toNat + 72 := toNat_add_ofNat (by omega)
  have eg8 : (r .x23 + 8#64).toNat = (r .x23).toNat + 8 := toNat_add_ofNat (by omega)
  have hsrc : (M.setMem (r .x2 + 48#64) (r .x24)).getMem (r .x23 + 8#64) = BitVec.ofNat 64 pb := by
    rw [MachineState.getMem_setMem_ne fun he => by have := congrArg BitVec.toNat he; omega, hgp]
  have hA1 : AllocAt env.alloc (M.setMem (r .x2 + 48#64) (r .x24)) g lv :=
    allocAt_keep (W := fun a => a = r .x2 + 48#64) hA (fun a ha => MachineState.getMem_setMem_ne ha)
      fun a ha => by subst ha; omega
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  unfold At
  rv_symT hp stop [388] with [hL, hA8] using [hF', hH, hMc]
  all_goals try first
    | omega
    | exact hHO.2
    | exact fun g hg => hHO.1 g hg
    | exact ⟨1, rfl⟩
    | exact env.static_setMem_stack hS (by omega)
    | (rw [hx18]; have : (8#64 : Word).toNat = 8 := rfl; omega)
    | exact (F.win.callee (by omega)).after (by rw [MachineState.code_setMem, hcode])
    | exact (F.win.callee (by omega)).after (by rw [hret1_17, MachineState.code_setMem, hcode])
  · exact (F.win.after hcode).noCodeAt (by rw [inWindow_iff, e48]; omega) (by decide)
  · exact (F.win.after (by rw [MachineState.code_setMem, hcode])).noCodeAt (by rw [inWindow_iff, e40]; omega)
      (by decide)
  · -- an empty monomial: the dangling pointer
    have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat (h18.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega)
    refine hk _ _ g lv ⟨8, MachineState.getMem_setMem_eq, ?_, fun a ha => ?_, ?_, ?_, ?_, .inl ⟨hb0, rfl, rfl, rfl⟩⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [MachineState.getMem_setMem_ne fun he => by have := congrArg BitVec.toNat he; omega,
        MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne fun he => ha (.inr (by rw [he, e40]; omega)),
        MachineState.getMem_setMem_ne fun he => ha (.inr (by rw [he, e48]; omega))]
    · exact allocAt_keep (W := fun a => a = r .x2 + 40#64) hA1 (fun a ha => MachineState.getMem_setMem_ne ha)
        fun a ha => by subst ha; omega
    · exact env.static_setMem_stack (env.static_setMem_stack hS (by omega)) (by omega)
    · simp only [MachineState.code_setMem]
  · have h6 := hA1.2.2.2.2.2.2
    obtain ⟨-, -, Iso, Ino, -, Ifn, -, -, -, -, -, -⟩ := imgFacts hae
    rw [Iso, Ino, Ifn] at h6
    rw [eA8]; exact h6
  · intro fr st r' m' h10 hacc
    refine hstop fr st r' m' h10 (fun hb => by subst hb; rw [List.length_nil] at h18; contradiction) ?_ hacc
    rw [← hx18]
    unfold galloc LHeap.alloc HoleList.allocate
    rcases hff : firstFit g.list.holes (alignSize (r .x18 <<< 3).toNat) 8 with _ | ⟨q, hs'⟩
    · rfl
    · exfalso
      have h16 := hret1_16
      rw [show ((8#64 : Word).toNat) = 8 from rfl, hff] at h16
      have h1 := h16.2.1
      rw [memNat_word (a := r .x2 + 72#64) (by rw [e72, e64]), hc] at h1
      simp at h1
  · exact (F.win.after (by rw [hret1_17, MachineState.code_setMem, hcode])).noCodeAt
      (by rw [inWindow_iff, eA]; omega) (by decide)
  · exact (F.win.after (by rw [MachineState.code_setMem, hret1_17, MachineState.code_setMem, hcode])).noCodeAt
      (by rw [inWindow_iff, e40]; omega) (by decide)
  · have hok := env.alloc_ok.2.2.2.2
    exact env.static_setMem_stack (env.static_setMem hret1_15 (by rw [eA]; omega)) (by omega)
  all_goals have hbn : b ≠ [] := fun h => hc_1 (by rw [h18, h]; rfl)
  all_goals obtain ⟨hbw, c, hcl, hc1, hc2⟩ := hb.resolve_left hbn
  all_goals obtain ⟨hpb8, hpb0, hpbt, -⟩ := hbw
  all_goals obtain ⟨hqb, hqt, hq8, hqd⟩ := aff_ok (hf := hret1_14) (hpost := hret1_16) (hok := hc) (r1 := r1)
              (n := 8 * b.length) (sp := r .x2) (v30 := r .x24) hae hA hτ (by omega) (by omega) (by rfl)
              (by exact eA8) (by rfl) (by exact hx18)
  all_goals have hal8 := alignSize_ge (8 * b.length)
  all_goals have hcb := hA.1.2.2.1.block c hcl
  all_goals rw [hA.1.1, hA.1.2.1] at hcb
  all_goals have hdc := hqd c hcl
  all_goals simp only [Disj, Hole.stop] at hdc hcb hc2
  · rw [hsrc, hx18]
    refine .inr ⟨?_, .inl ?_⟩
    · rw [inWindow_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_ofNat]; omega
  · rw [hx18]; refine .inr (.inr ⟨?_, ?_⟩) <;> omega
  · rw [hsrc, hx18, BitVec.toNat_ofNat]; omega
  · exact (F.win.callee (by omega)).after
      (by rw [MachineState.code_setMem, MachineState.code_setMem, hret1_17, MachineState.code_setMem, hcode])
  · obtain ⟨g', q, hout⟩ := clone_post (pb := pb) (sp := r .x2) (v30 := r .x24) (hf := hret1_14) (r1 := r1)
      (hpost := hret1_16) (A := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) hae hA hτ hret3_15
      (by omega) (by omega) eA (by rfl) (by exact eA8) (by rfl) (by exact hx18) hc (by
        cases b with | nil => exact absurd rfl hbn | cons _ _ => simp) (hb.resolve_left hbn).1
      ⟨c, hcl, hc1, hc2⟩ (by rw [hx18] at hret3_14; exact hret3_14) (by rw [hx18, hsrc] at hret3_16; exact hret3_16)
      (by rw [hret3_18, MachineState.code_setMem, MachineState.code_setMem, hret1_17, MachineState.code_setMem])
    exact hk _ _ _ _ hout ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Rv64mc.ProofF.Layout.AddScaled

/-- info: 'Rv64mc.ProofF.Layout.AddScaled.clone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.AddScaled.clone
