/-
  Rv64mcFaithful.ProofF.BytecodeNew.Group.GDefs

  **The grouping loop's state** in `Bytecode::new` (`group_by_word`'s `for (word, position) in pairs`, labels 498 to
  561) and the lemmas its steps share: the model's single steps (`run` of one `.alloc`, `.grow`, `.free` as the
  allocator calls' `galloc`, `growStep`, `deallocate`), the groups in memory (`Cut.ResultAt`, each group's capacity
  `posCap` of its length: `CapsAt`) across a halfword pushed, a group pushed, `members` moved, and the frame part every
  state carries (`Fm`).

  **The heap** (`Hp`): `run` of the trace so far from the block's entry list, the keys naming the pairs (`kPairs`),
  `members`' buffer (`kMembers`, none while it has none) and the groups' position vectors (`kPos g`), the allocator
  in memory with exactly those blocks and the caller's `E` in use.

  ## Main definitions

  * `Fm`, `Hp`, `CapsAt`, `msOf`, `GSt`

  ## Main results

  * `run_alloc1`, `run_alloc1_none`, `run_grow1`, `run_grow1_none`, `run_free1`
  * `Fm.keep`, `halvesAt_iff`, `halves_push`, `resultAt_snoc`, `resultAt_copy`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Group.Defs
import Rv64mc.Proof.Bytecode.GroupByWordB

namespace Rv64mc.ProofF.BytecodeNew.Grp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.Heap.BlockMembers
open Rv64mc.Model (groupStep groupByWordRust wordPairs chunksW)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Spec.Walk (HalvesAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.ProofF.Alloc.Hyps (growStep)

/-! ## The model's single steps -/

theorem allocate_size {l l' : HoleList} {s a p t : Nat} (h : l.allocate s a = some (p, t, l')) : t = alignSize s := by
  unfold HoleList.allocate at h
  rcases hf : firstFit l.holes (alignSize s) a with _ | r <;> simp [hf] at h
  exact h.2.1.symm

theorem galloc_allocate {h h' : LHeap} {s a p : Nat} (hg : galloc h s a = some (p, h')) :
    h.list.allocate s a = some (p, alignSize s, h'.list) := by
  unfold galloc LHeap.alloc at hg
  rcases ha : h.list.allocate s a with _ | ⟨p', t, l'⟩ <;> rw [ha] at hg <;> simp at hg
  rw [allocate_size ha, hg.1, ← hg.2]

theorem galloc_none {h : LHeap} {s a : Nat} (hg : galloc h s a = none) : h.list.allocate s a = none := by
  unfold galloc LHeap.alloc at hg
  rcases ha : h.list.allocate s a with _ | r
  · rfl
  · simp [ha] at hg

/-- **One `.alloc`** as the allocator's `galloc`. -/
theorem run_alloc1 {h h' : LHeap} {s a p k : Nat} {e : Nat → Option Hole} (hg : galloc h s a = some (p, h')) :
    ∃ pk, run [.alloc k s a] h.list e = some (h'.list, Function.update e k (some ⟨p, alignSize s⟩), pk) := by
  simp only [run, galloc_allocate hg, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  exact ⟨_, rfl⟩

theorem run_alloc1_none {h : LHeap} {s a k : Nat} {e : Nat → Option Hole} (hg : galloc h s a = none) :
    run [.alloc k s a] h.list e = none := by
  simp only [run, galloc_none hg, Option.bind_eq_bind, Option.bind_none]

/-- The key a grow frees: none where the vector has no buffer, else its buffer. -/
def oldKey (cap ptr sz : Nat) : Option Hole := if cap = 0 then none else some ⟨ptr, alignSize (sz * cap)⟩

/-- **One `.grow`** as the allocator's `growStep`. -/
theorem run_grow1 {h h' : LHeap} {cap ptr nc al sz q k : Nat} {e : Nat → Option Hole}
    (hk : e k = oldKey cap ptr sz) (hg : growStep h cap ptr nc al sz = some (q, h')) :
    ∃ pk, run [.grow k (sz * nc) al] h.list e =
      some (h'.list, Function.update e k (some ⟨q, alignSize (sz * nc)⟩), pk) := by
  unfold growStep at hg
  unfold oldKey at hk
  by_cases hc : cap = 0
  · simp only [hc, ite_true] at hg hk
    simp only [run, galloc_allocate hg, freeK, hk, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact ⟨_, rfl⟩
  · simp only [hc, ite_false] at hg hk
    unfold grealloc gdealloc LHeap.dealloc at hg
    rcases ha : galloc h (sz * nc) al with _ | ⟨p, h₁⟩
    · rw [ha] at hg; cases hg
    rw [ha] at hg
    rcases hd : h₁.list.deallocate ptr (alignSize (sz * cap)) with _ | l₂
    · simp [hd] at hg
    simp only [hd, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hg
    simp only [run, galloc_allocate ha, freeK, hk, hd, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      hg.1, ← hg.2]
    exact ⟨_, rfl⟩

theorem run_grow1_none {h : LHeap} {cap ptr nc al sz k : Nat} {e : Nat → Option Hole}
    (hk : e k = oldKey cap ptr sz) (hg : growStep h cap ptr nc al sz = none) :
    run [.grow k (sz * nc) al] h.list e = none := by
  unfold growStep at hg
  unfold oldKey at hk
  by_cases hc : cap = 0
  · simp only [hc, ite_true] at hg hk
    simp only [run, galloc_none hg, Option.bind_eq_bind, Option.bind_none]
  · simp only [hc, ite_false] at hg hk
    unfold grealloc gdealloc LHeap.dealloc at hg
    rcases ha : galloc h (sz * nc) al with _ | ⟨p, h₁⟩
    · simp only [run, galloc_none ha, Option.bind_eq_bind, Option.bind_none]
    rw [ha] at hg
    rcases hd : h₁.list.deallocate ptr (alignSize (sz * cap)) with _ | l₂
    · simp only [run, galloc_allocate ha, freeK, hk, hd, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
    · simp [hd] at hg

/-- **One `.free`** of a key naming a block. -/
theorem run_free1 {l l' : HoleList} {k : Nat} {b : Hole} {e : Nat → Option Hole} (hk : e k = some b)
    (hd : l.deallocate b.addr b.size = some l') :
    ∃ pk, run [.free k] l e = some (l', Function.update e k none, pk) :=
  ⟨_, by simp only [run, freeK, hk, hd, Option.bind_eq_bind, Option.bind_some]; rfl⟩

/-! ## Halfwords -/

open Rv64mc.Proof.Bytecode.StartsB (add_ofNat)

theorem getHalfword_setHalfword_eq (M : MachineState) (a : Word) (h : BitVec 16) :
    (M.setHalfword a h).getHalfword a = h :=
  Rv64mc.Proof.Bytecode.GroupByWordB.half_store2

theorem getHalfword_setHalfword_ne {M : MachineState} {a b : Word} {h : BitVec 16} (ha : a.toNat % 2 = 0)
    (hb : b.toNat % 2 = 0) (hne : a ≠ b) : (M.setHalfword a h).getHalfword b = M.getHalfword b :=
  Rv64mc.Proof.Bytecode.GroupByWordB.half_keep2 ha hb hne

/-- A halfword read through a frame that keeps its doubleword. -/
theorem getHalfword_keep {W : Word → Prop} {M M' : MachineState} (hf : FrameW W M M') {b : Word}
    (hb : ¬ W (alignToDword b)) : M'.getHalfword b = M.getHalfword b := by
  simp only [MachineState.getHalfword, hf _ hb]

/-- **Positions in halfword form** at an even address. -/
theorem halvesAt_iff {M : MachineState} {p : Word} {hs : List (BitVec 16)} (hp : p.toNat % 2 = 0)
    (hfit : p.toNat + 2 * hs.length < 2 ^ 64) :
    HalvesAt M p hs ↔ ∀ k (h : k < hs.length), M.getHalfword (p + BitVec.ofNat 64 (2 * k)) = hs[k] := by
  have e : ∀ k, k < hs.length → M.getHalfword (p + BitVec.ofNat 64 (2 * k)) =
      M.getByte (p + BitVec.ofNat 64 (2 * k + 1)) ++ M.getByte (p + BitVec.ofNat 64 (2 * k)) := fun k hk => by
    have ea : (p + BitVec.ofNat 64 (2 * k)).toNat = p.toNat + 2 * k := toNat_add_ofNat (by omega)
    rw [Rv64mc.Proof.Bytecode.GroupByWordB.half_bytes (by rw [ea]; omega) (by rw [ea]; omega),
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc, add_ofNat]
  refine ⟨fun ⟨_, h⟩ k hk => by rw [e k hk]; exact h k hk, fun h => ⟨hfit, fun k hk => by rw [← e k hk]; exact h k hk⟩⟩

/-- **A position pushed**: the halfword after the old ones written, the old ones kept. -/
theorem halves_push {M M' : MachineState} {p : Word} {hs : List (BitVec 16)} {h : BitVec 16}
    (hp : p.toNat % 2 = 0) (hfit : p.toNat + 2 * (hs.length + 1) < 2 ^ 64) (hH : HalvesAt M p hs)
    (hnew : M'.getHalfword (p + BitVec.ofNat 64 (2 * hs.length)) = h)
    (hold : ∀ k, k < hs.length →
      M'.getHalfword (p + BitVec.ofNat 64 (2 * k)) = M.getHalfword (p + BitVec.ofNat 64 (2 * k))) :
    HalvesAt M' p (hs ++ [h]) := by
  rw [halvesAt_iff hp (by simp; omega)]
  rw [halvesAt_iff hp (by omega)] at hH
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k hs.length with h1 | h1
  · rw [List.getElem_append_left h1, hold k h1, hH k h1]
  · have : k = hs.length := by omega
    subst this
    rw [List.getElem_append_right (by omega)]
    simpa using hnew

/-- **Positions copied** byte by byte. -/
theorem halves_copy {M M' : MachineState} {p p' n : Nat} {hs : List (BitVec 16)}
    (hH : HalvesAt M (BitVec.ofNat 64 p) hs) (hp : p + 2 * hs.length < 2 ^ 64) (hp' : p' + 2 * hs.length < 2 ^ 64)
    (hn : 2 * hs.length ≤ n)
    (hcp : ∀ k, k < n → M'.getByte (BitVec.ofNat 64 (p' + k)) = M.getByte (BitVec.ofNat 64 (p + k))) :
    HalvesAt M' (BitVec.ofNat 64 p') hs := by
  obtain ⟨-, hv⟩ := hH
  refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, fun k hk => ?_⟩
  rw [add_ofNat p' (2 * k + 1), add_ofNat p' (2 * k), hcp _ (by omega), hcp _ (by omega), ← add_ofNat p,
    ← add_ofNat p]
  exact hv k hk

/-! ## The groups -/

/-- **Each group's capacity** (the `Vec<u16>`'s `cap` word) is `posCap` of its length. -/
def CapsAt (M : MachineState) (q : Word) (ms : List (Word × List (BitVec 16))) : Prop :=
  ∀ r (h : r < ms.length), M.getMem (q + BitVec.ofNat 64 (32 * r) + 8#64) = BitVec.ofNat 64 (posCap ms[r].2.length)

theorem resultAt_snoc {M : MachineState} {q : Word} {ms : List (Word × List (BitVec 16))} {pbs : List Hole}
    {x : Word × List (BitVec 16)} {b : Hole} (h : ResultAt M q ms pbs)
    (hx : MemberAtH M (q + BitVec.ofNat 64 (32 * ms.length)) x b) (hfit : q.toNat + 32 * (ms.length + 1) < 2 ^ 64) :
    ResultAt M q (ms ++ [x]) (pbs ++ [b]) := by
  obtain ⟨hl, -, hm⟩ := h
  refine ⟨by simp [hl], by simp; omega, fun r hr hr' => ?_⟩
  simp only [List.length_append, List.length_singleton] at hr
  rcases Nat.lt_or_ge r ms.length with h1 | h1
  · rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
    exact hm r h1 (by omega)
  · have : r = ms.length := by omega
    subst this
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simpa [hl] using hx

theorem resultAt_split {M : MachineState} {q : Word} {ms : List (Word × List (BitVec 16))} {pbs : List Hole}
    {x : Word × List (BitVec 16)} (h : ResultAt M q (ms ++ [x]) pbs) :
    ∃ pbs₀ b, pbs = pbs₀ ++ [b] ∧ ResultAt M q ms pbs₀ ∧ MemberAtH M (q + BitVec.ofNat 64 (32 * ms.length)) x b := by
  obtain ⟨hl, hfit, hm⟩ := h
  simp only [List.length_append, List.length_singleton] at hl hfit
  obtain ⟨pbs₀, b, rfl⟩ : ∃ pbs₀ b, pbs = pbs₀ ++ [b] := by
    rcases List.eq_nil_or_concat pbs with h0 | ⟨L, b, hb⟩
    · subst h0; simp at hl
    · exact ⟨L, b, by rw [hb, List.concat_eq_append]⟩
  simp only [List.length_append, List.length_singleton] at hl
  refine ⟨pbs₀, b, rfl, ⟨by omega, by omega, fun r hr hr' => ?_⟩, ?_⟩
  · have := hm r (by simp; omega) (by simp; omega)
    rwa [List.getElem_append_left hr, List.getElem_append_left hr'] at this
  · have := hm ms.length (by simp) (by simp; omega)
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at this
    simpa [hl] using this

theorem capsAt_snoc {M : MachineState} {q : Word} {ms : List (Word × List (BitVec 16))}
    {x : Word × List (BitVec 16)} (h : CapsAt M q ms)
    (hx : M.getMem (q + BitVec.ofNat 64 (32 * ms.length) + 8#64) = BitVec.ofNat 64 (posCap x.2.length)) :
    CapsAt M q (ms ++ [x]) := by
  intro r hr
  simp only [List.length_append, List.length_singleton] at hr
  rcases Nat.lt_or_ge r ms.length with h1 | h1
  · rw [List.getElem_append_left h1]; exact h r h1
  · have : r = ms.length := by omega
    subst this
    rw [List.getElem_append_right (by omega)]
    simpa using hx

theorem capsAt_init {M : MachineState} {q : Word} {ms : List (Word × List (BitVec 16))}
    {x : Word × List (BitVec 16)} (h : CapsAt M q (ms ++ [x])) : CapsAt M q ms := fun r hr => by
  have := h r (by simp; omega)
  rwa [List.getElem_append_left hr] at this

theorem capsAt_keep {M M' : MachineState} {q : Word} {ms : List (Word × List (BitVec 16))} (h : CapsAt M q ms)
    (hk : ∀ r, r < ms.length → M'.getMem (q + BitVec.ofNat 64 (32 * r) + 8#64) =
      M.getMem (q + BitVec.ofNat 64 (32 * r) + 8#64)) : CapsAt M' q ms := fun r hr => by
  rw [hk r hr]; exact h r hr

/-- **The groups copied** to a new buffer byte by byte (`members` grown), their positions kept. -/
theorem resultAt_copy {M M' : MachineState} {q q' : Word} {ms : List (Word × List (BitVec 16))} {pbs : List Hole}
    (h : ResultAt M q ms pbs) (hc : CapsAt M q ms) (hq : q.toNat % 8 = 0) (hq' : q'.toNat % 8 = 0)
    (hfit' : q'.toNat + 32 * ms.length < 2 ^ 64)
    (hcp : ∀ k, k < 32 * ms.length → M'.getByte (q' + BitVec.ofNat 64 k) = M.getByte (q + BitVec.ofNat 64 k))
    (hb8 : ∀ b ∈ pbs, b.addr % 8 = 0 ∧ b.addr < 2 ^ 64)
    (hpb : ∀ y : Word, (∃ b ∈ pbs, b.Mem y.toNat) → M'.getMem y = M.getMem y) :
    ResultAt M' q' ms pbs ∧ CapsAt M' q' ms := by
  obtain ⟨hl, hfit, hm⟩ := h
  have dw : ∀ o, o + 8 ≤ 32 * ms.length → o % 8 = 0 →
      M'.getMem (q' + BitVec.ofNat 64 o) = M.getMem (q + BitVec.ofNat 64 o) := fun o ho h8 =>
    Rv64mc.Proof.Bytecode.CountingSortPairsB.dword_of_bytes (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega) fun b hb => by
        rw [BitVec.add_assoc, BitVec.add_assoc, add_ofNat]; exact hcp _ (by omega)
  have dw' : ∀ r o, r < ms.length → o < 4 →
      M'.getMem (q' + BitVec.ofNat 64 (32 * r) + BitVec.ofNat 64 (8 * o)) =
        M.getMem (q + BitVec.ofNat 64 (32 * r) + BitVec.ofNat 64 (8 * o)) := fun r o hr ho => by
    rw [BitVec.add_assoc, BitVec.add_assoc, add_ofNat]
    exact dw _ (by nlinarith) (by omega)
  refine ⟨⟨hl, hfit', fun r hr hr' => ?_⟩, fun r hr => ?_⟩
  · obtain ⟨h0, c, h8, h16, h24, hlc, hsz, hh⟩ := hm r hr hr'
    have hbp := hb8 _ (List.getElem_mem hr')
    refine ⟨?_, c, ?_, ?_, ?_, hlc, hsz, ?_⟩
    · have := dw' r 0 hr (by norm_num); simp only [Nat.mul_zero, BitVec.add_zero] at this
      rw [this, h0]
    · have := dw' r 1 hr (by norm_num); rw [this, ← h8]
    · have := dw' r 2 hr (by norm_num); rw [this, ← h16]
    · have := dw' r 3 hr (by norm_num); rw [this, ← h24]
    · obtain ⟨hhf, hhv⟩ := hh
      have hsz2 : 2 * ms[r].2.length ≤ pbs[r].size := by
        rw [hsz]; unfold alignSize alignUp minSize; omega
      have hbt : (BitVec.ofNat 64 pbs[r].addr).toNat = pbs[r].addr := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨hhf, fun k hk' => ?_⟩
      rw [← hhv k hk']
      have hbyte : ∀ j, j < 2 * ms[r].2.length →
          M'.getByte (BitVec.ofNat 64 pbs[r].addr + BitVec.ofNat 64 j) =
            M.getByte (BitVec.ofNat 64 pbs[r].addr + BitVec.ofNat 64 j) := fun j hj => by
        simp only [MachineState.getByte]
        congr 1
        apply hpb
        refine ⟨_, List.getElem_mem hr', ?_⟩
        rw [toNat_alignToDword, toNat_add_ofNat (by omega), hbt]
        simp only [Hole.Mem, Hole.stop]
        omega
      rw [hbyte (2 * k + 1) (by omega), hbyte (2 * k) (by omega)]
  · rw [show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, dw' r 1 hr (by norm_num)]
    exact hc r hr

/-! ## The states -/

/-- The groups after `t` sorted pairs. -/
def msOf (b : List Word) (t : Nat) : List (Word × List (BitVec 16)) := ((sortedPairs b).take t).foldl groupStep []

theorem msOf_succ {b : List Word} {t : Nat} (ht : t < (sortedPairs b).length) :
    msOf b (t + 1) = groupStep (msOf b t) (sortedPairs b)[t] := by
  unfold msOf
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.foldl_append]
  rfl

/-- The trace after `t` pairs grouped: the collect, the passes, the grouping of `t` pairs. -/
def gOps (b : List Word) (t : Nat) : List Op :=
  opsC (sortedPairs b).length ++ opsS (sortedPairs b).length ++ groupOpsP ((sortedPairs b).take t)

theorem gOps_succ {b : List Word} {t : Nat} (ht : t < (sortedPairs b).length) :
    gOps b (t + 1) = gOps b t ++ groupOp1 (msOf b t) (sortedPairs b)[t] := by
  unfold gOps msOf
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, groupOpsP_snoc]
  simp only [List.append_assoc]

/-- `members`' buffer as a key: none while it has no group. -/
def mbOf (ms : List (Word × List (BitVec 16))) (q : Word) : Option Hole := (membersBuf ms q (memCap ms.length)).head?

/-- **The frame part** every state of the grouping loop carries: the slots, the words, the sorted pairs at `N`, the
frame since the block's entry `M0`. -/
structure Fm (env : EnvH) (sp res base bp : Word) (ws : List Word) (ib : Nat) (E : List Hole) (M0 : MachineState)
    (N : Word) (M : MachineState) : Prop where
  slots : Slots sp res base bp ws ib M
  input : InputAt env sp E M base ws
  pairs : ArrayAt 16 PairAt M N (sortedPairs (blk ws ib))
  frame : FrameW (WrN env sp E) M0 M
  static : env.Static M
  code : M.code = M0.code

/-- **The frame part kept** by a step whose writes lie in `WrN`, below `sp` or above the slots, and off the pairs. -/
theorem Fm.keep {env : EnvH} {sp res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole}
    {M0 M M' : MachineState} {N : Word} (h : Fm env sp res base bp ws ib E M0 N M) {W : Word → Prop}
    (hf : FrameW W M M') (hW : ∀ a, W a → WrN env sp E a)
    (hlow : ∀ a, W a → ¬ (sp.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0x80))
    (hN : ∀ a, W a → ¬ (N.toNat ≤ a.toNat ∧ a.toNat < N.toNat + 16 * (sortedPairs (blk ws ib)).length))
    (hst : env.Static M') (hc : M'.code = M.code) (hal : sp.toNat % 8 = 0) (hsp : sp.toNat + 0x80 < 2 ^ 64)
    (hN8 : N.toNat % 8 = 0) (hNn : N.toNat + 16 * (sortedPairs (blk ws ib)).length < 2 ^ 64) :
    Fm env sp res base bp ws ib E M0 N M' :=
  ⟨slots_keep h.slots hal hsp (keep_low hf hsp hlow), h.input.keep (fun _ hb => hb) (hf.mono hW),
    arrayAt_keep hN8 hNn h.pairs fun x h1 h2 => hf x fun hw => hN x hw ⟨h1, h2⟩,
    h.frame.trans hf hW, hst, hc.trans h.code⟩

/-- **The heap** after the trace `ops` from the block's entry list: the keys naming the pairs, `members`' buffer `mb`
and the groups' position vectors `pbs`, the allocator in memory with exactly those and `E` in use. -/
def Hp (env : EnvH) (E : List Hole) (h₀ : LHeap) (N : Word) (m : Nat) (ops : List Op) (mb : Option Hole)
    (pbs : List Hole) (M : MachineState) : Prop :=
  ∃ l e pk u, run ops h₀.list (fun _ => none) = some (l, e, pk) ∧ e kPairs = some ⟨N.toNat, 16 * m⟩ ∧
    e kMembers = mb ∧ (∀ g (h : g < pbs.length), e (kPos g) = some pbs[g]) ∧
    AllocAt env.alloc M ⟨l, u⟩ (⟨N.toNat, 16 * m⟩ :: mb.toList ++ pbs ++ E)

/-- The loop's registers: the pairs `N` (`m` of them, in `s7`, the end in `s6`, `16 m` in `s2`), the cursor at pair
`t` (`s8`), `nms` groups (`s5`), `members`' buffer `q` (`s9`). -/
def GReg (env : EnvH) (sp N : Word) (m t nms : Nat) (q : Word) (R : Reg → Word) : Prop :=
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x19 = 2056#64 ∧ R .x23 = N ∧
    R .x18 = BitVec.ofNat 64 (16 * m) ∧ R .x22 = N + BitVec.ofNat 64 (16 * m) ∧
    R .x24 = N + BitVec.ofNat 64 (16 * t) ∧ R .x21 = BitVec.ofNat 64 nms ∧ R .x25 = q

/-- The groups after `t` pairs in memory: `members`' header `(memCap, q, len)` at `sp + 0x80`, the groups at `q`
with their capacities, the heap after `gOps b t`. -/
def GMem (env : EnvH) (sp res base bp : Word) (ws : List Word) (ib : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (N : Word) (t : Nat) (q : Word) (pbs : List Hole) (M : MachineState) : Prop :=
  let b := blk ws ib
  let ms := msOf b t
  Fm env sp res base bp ws ib E M0 N M ∧ M.getMem (sp + 0x80#64) = BitVec.ofNat 64 (memCap ms.length) ∧
    M.getMem (sp + 0x88#64) = q ∧ M.getMem (sp + 0x90#64) = BitVec.ofNat 64 ms.length ∧ (ms = [] → q = 8#64) ∧
    ResultAt M q ms pbs ∧ CapsAt M q ms ∧ Hp env E h₀ N (sortedPairs b).length (gOps b t) (mbOf ms q) pbs M

/-- **The grouping loop's state** after `t` of the `m` sorted pairs (label 518 for `t < m`, label 562 for
`t = m`). -/
def GSt (env : EnvH) (sp res base bp : Word) (ws : List Word) (ib : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (N : Word) (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let b := blk ws ib
  let m := (sortedPairs b).length
  t ≤ m ∧ 0 < m ∧ m ≤ 16384 ∧
    ∃ q pbs, GReg env sp N m t (msOf b t).length q R ∧ GMem env sp res base bp ws ib E h₀ M0 N t q pbs M

/-- **A new group's entry** (label 537): pair `t` opens a group (`groupOp1` is `newMemberOps`), its word in `s4`, its
position in `s10`, `32 |ms|` in `s11`. -/
def NewSt (env : EnvH) (sp res base bp : Word) (ws : List Word) (ib : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (N : Word) (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let b := blk ws ib
  let ps := sortedPairs b
  let ms := msOf b t
  ∃ ht : t < ps.length, ps.length ≤ 16384 ∧
    groupOp1 ms ps[t] = newMemberOps ms.length (memCap ms.length) ∧ msOf b (t + 1) = ms ++ [(ps[t].1, [ps[t].2])] ∧
    R .x20 = ps[t].1 ∧ R .x26 = BitVec.zeroExtend 64 ps[t].2 ∧ R .x27 = BitVec.ofNat 64 (32 * ms.length) ∧
    ∃ q pbs, GReg env sp N ps.length t ms.length q R ∧ GMem env sp res base bp ws ib E h₀ M0 N t q pbs M

/-- **The new group's push** (label 508): its position vector `⟨pn, 16⟩` allocated holding the position, `members`
at `q'` with room (capacity `memCap (|ms| + 1)`), the trace `gOps b (t + 1)`. -/
def PushSt (env : EnvH) (sp res base bp : Word) (ws : List Word) (ib : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (N : Word) (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let b := blk ws ib
  let ps := sortedPairs b
  let ms := msOf b t
  ∃ ht : t < ps.length, ps.length ≤ 16384 ∧ msOf b (t + 1) = ms ++ [(ps[t].1, [ps[t].2])] ∧
    Fm env sp res base bp ws ib E M0 N M ∧
    ∃ q' pbs pn, GReg env sp N ps.length t ms.length q' R ∧ R .x20 = ps[t].1 ∧
      R .x27 = BitVec.ofNat 64 (32 * ms.length) ∧ R .x8 = BitVec.ofNat 64 pn ∧
      M.getMem (sp + 0x80#64) = BitVec.ofNat 64 (memCap (ms.length + 1)) ∧ M.getMem (sp + 0x88#64) = q' ∧
      M.getMem (sp + 0x90#64) = BitVec.ofNat 64 ms.length ∧ ResultAt M q' ms pbs ∧ CapsAt M q' ms ∧
      HalvesAt M (BitVec.ofNat 64 pn) [ps[t].2] ∧
      Hp env E h₀ N ps.length (gOps b (t + 1)) (some ⟨q'.toNat, alignSize (32 * memCap (ms.length + 1))⟩)
        (pbs ++ [⟨pn, 16⟩]) M

/-- **A full group's growth** (label 558): pair `t` joins the last group `(w, pos)`, whose vector is full
(`|pos| = posCap |pos|`); `s0` past the last group, `s4` its length, `s10` the position. -/
def GrowSt (env : EnvH) (sp res base bp : Word) (ws : List Word) (ib : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (N : Word) (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let b := blk ws ib
  let ps := sortedPairs b
  let ms := msOf b t
  ∃ ht : t < ps.length, ps.length ≤ 16384 ∧ ∃ ms₀ pos, ms = ms₀ ++ [(ps[t].1, pos)] ∧
    pos.length = posCap pos.length ∧ R .x8 = R .x25 + BitVec.ofNat 64 (32 * ms.length) ∧
    R .x20 = BitVec.ofNat 64 pos.length ∧ R .x26 = BitVec.zeroExtend 64 ps[t].2 ∧
    ∃ q pbs, GReg env sp N ps.length t ms.length q R ∧ GMem env sp res base bp ws ib E h₀ M0 N t q pbs M

/-- **A position's push** (label 528): pair `t` joins the last group `(w, pos)`, whose vector `b'` (capacity `c'`)
has room; the trace `gOps b (t + 1)` (with the growth, if there was one). -/
def RepSt (env : EnvH) (sp res base bp : Word) (ws : List Word) (ib : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (N : Word) (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let b := blk ws ib
  let ps := sortedPairs b
  let ms := msOf b t
  ∃ ht : t < ps.length, ps.length ≤ 16384 ∧ ∃ ms₀ pos, ms = ms₀ ++ [(ps[t].1, pos)] ∧
    Fm env sp res base bp ws ib E M0 N M ∧
    ∃ q pbs₀ b' c', GReg env sp N ps.length t ms.length q R ∧ R .x8 = q + BitVec.ofNat 64 (32 * ms.length) ∧
      R .x20 = BitVec.ofNat 64 pos.length ∧ R .x26 = BitVec.zeroExtend 64 ps[t].2 ∧
      M.getMem (sp + 0x80#64) = BitVec.ofNat 64 (memCap ms.length) ∧ M.getMem (sp + 0x88#64) = q ∧
      M.getMem (sp + 0x90#64) = BitVec.ofNat 64 ms.length ∧ ResultAt M q ms₀ pbs₀ ∧ CapsAt M q ms₀ ∧
      M.getMem (q + BitVec.ofNat 64 (32 * ms₀.length)) = ps[t].1 ∧
      M.getMem (q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64) = BitVec.ofNat 64 c' ∧
      M.getMem (q + BitVec.ofNat 64 (32 * ms₀.length) + 16#64) = BitVec.ofNat 64 b'.addr ∧
      M.getMem (q + BitVec.ofNat 64 (32 * ms₀.length) + 24#64) = BitVec.ofNat 64 pos.length ∧
      pos.length < c' ∧ c' = posCap (pos.length + 1) ∧ b'.size = alignSize (2 * c') ∧
      HalvesAt M (BitVec.ofNat 64 b'.addr) pos ∧ q.toNat + 32 * ms.length < 2 ^ 64 ∧
      Hp env E h₀ N ps.length (gOps b (t + 1)) (mbOf ms q) (pbs₀ ++ [b']) M

/-! ## Facts the steps share -/

theorem shl5_toNat {v : Nat} (hv : 32 * v < 2 ^ 64) : (BitVec.ofNat 64 v <<< 5).toNat = 32 * v := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem shl1_toNat {v : Nat} (hv : 2 * v < 2 ^ 64) : (BitVec.ofNat 64 v <<< 1).toNat = 2 * v := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

/-- The block sizes the loop's bounds need. -/
theorem sorted_le (b : List Word) : (sortedPairs b).length ≤ b.length := by
  rw [sortedPairs_length, wordPairs_length]; exact List.countP_le_length

/-- Every group has a position. -/
theorem msOf_ne (b : List Word) (t : Nat) : ∀ g ∈ msOf b t, g.2 ≠ [] :=
  foldl_groupStep_ne _ [] (by simp)

/-- The groups' count is at most the pairs grouped. -/
theorem msOf_length (b : List Word) (t : Nat) : (msOf b t).length ≤ min t (sortedPairs b).length := by
  have h := Rv64mc.Model.pairsOf_foldl_groupStep ((sortedPairs b).take t) []
  have hl : (msOf b t).length ≤ (Rv64mc.Model.pairsOf (msOf b t)).length := by
    have hne := msOf_ne b t
    generalize msOf b t = ms at hne
    induction ms with
    | nil => simp
    | cons g ms ih =>
      have h1 := ih fun g' hg' => hne g' (by simp [hg'])
      have h2 : g.2.length ≥ 1 := List.length_pos_iff.mpr (hne g (by simp))
      show _ ≤ (g.2.map _ ++ Rv64mc.Model.pairsOf ms).length
      simp only [List.length_cons, List.length_append, List.length_map]; omega
  unfold msOf at hl ⊢
  rw [h] at hl
  simp [Rv64mc.Model.pairsOf] at hl
  omega

/-- A position vector's capacity after a push: unchanged where it had room, else `newCap`. -/
theorem posCap_succ {n : Nat} (hn : 1 ≤ n) :
    posCap (n + 1) = if n = posCap n then newCap (posCap n) else posCap n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

/-- A fact hidden from the executor's closers (which rewrite and decide with the context's hypotheses: a `run`
equation among them makes them time out). -/
structure Bag (P : Prop) : Prop where
  get : P

end Rv64mc.ProofF.BytecodeNew.Grp

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.run_alloc1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.run_alloc1

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.run_grow1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.run_grow1

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.halves_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.halves_push

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.resultAt_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.resultAt_copy

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.Fm.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.Fm.keep

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.msOf_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.msOf_length
