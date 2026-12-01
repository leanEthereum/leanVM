/-
  Rv64mcFaithful.ProofF.BytecodeNew.Head

  **A pass's head** in `Bytecode::new`'s sort loop (labels 398 to 419): `counting_sort`'s `starts` allocated by the
  inlined `GlobalAlloc::alloc` (`allocate_first_fit`, `halt` on `Err`, `used` raised) and zeroed (`memset`), to the
  count loop's head (label 420). The heap's post is exact: the model's `h.list.allocate 2056 8` gives `starts`, the
  allocator in memory is that step's with `used + 2056`, the blocks in use `starts :: x :: E` (`alloc_step`, the first
  step of `Heap.countingSortT`). The run stops (`halt`, `a0 = 2`) only where that allocation is `none`.

  **The state** (`Hd`): the registers the loop keeps (the allocator's static in `s1`, its `HoleList` in `s0`, the
  pairs' count and size, `starts`' size, the pass counter `j`, the old copy's capacity `c`), the allocator in memory
  with the current copy `x` and the caller's blocks `E` in use, the copy holding the pairs `ps`, and the memory kept
  since the region's entry outside `Wr` (the stack below `sp`, the result slots, the allocator's static, the heap
  outside `E`). The bound on `used` the store `used += size` needs comes from `GhostOk` (`GhostOk.used_lt`).

  ## Main definitions

  * `Fx`, `Wr`, `Hd`, `HdOut`, `Img`

  ## Main results

  * `arrayAt_keep`, `canon_apart`, `memNat_word`, `affW_sub`, `alloc_facts`, `head_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Heap
import Rv64mcFaithful.ProofF.BytecodeNew.Used
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The sort loop's fixed facts: the template, its links, the image's allocator, the callees' contracts, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needS needC needD : Nat) (sp : Word) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  haff : AffSpecT env p L.allocateFirstFit.idx
  hset : MemsetH env p L.memset.idx needS
  hcpy : MemcpyH env p L.memcpy.idx needC
  hdea : Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx needD
  hhalt : HaltH env p L.halt.idx
  stk : env.stackLimit.toNat + max needS (max needC needD) ≤ sp.toNat
  al : sp.toNat % 16 = 0
  top : sp.toNat + 0xc8 ≤ 0xc0000000

/-- The region's write set: the stack below `sp`, the result slots `[sp + 0xb0, sp + 0xc8)`, the allocator's static,
and the heap outside the blocks `E`. -/
def Wr (env : EnvH) (sp : Word) (E : List Hole) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
    (sp.toNat + 0xb0 ≤ a.toNat ∧ a.toNat < sp.toNat + 0xc8) ∨
    (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
    (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ E, ¬ b.Mem a.toNat)

/-- **A pass's entry** (label 398): pass `j`, the current copy `x` (at `s6`, `x22`, its capacity `c` in `s11`)
holding the pairs `ps`, the allocator in memory with `x` and the caller's blocks `E` in use. -/
def Hd (env : EnvH) (sp : Word) (M0 : MachineState) (E : List Hole) (ps : List (Word × BitVec 16)) (j c : Nat)
    (h : LHeap) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
    R .x18 = BitVec.ofNat 64 ps.length <<< 4 ∧ R .x19 = 2056#64 ∧ R .x21 = BitVec.ofNat 64 ps.length ∧
    R .x26 = BitVec.ofNat 64 j ∧ R .x27 = BitVec.ofNat 64 c ∧
    AllocAt env.alloc M h (⟨(R .x22).toNat, alignSize (16 * c)⟩ :: E) ∧ ArrayAt 16 PairAt M (R .x22) ps ∧
    0 < ps.length ∧ ps.length ≤ c ∧ 16 * c < 2 ^ 32 ∧ j < 8 ∧
    FrameW (Wr env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- The image's allocator's numbers. -/
structure Img (ae : AllocEnv) : Prop where
  heap : ae.heap = 0xa0002008
  stat : ae.statSize = 48
  so : ae.sizeOff = 0
  no : ae.nextOff = 8
  fs : ae.firstSizeOff = 8
  fn : ae.firstNextOff = 16
  bo : ae.bottomOff = 24
  tpo : ae.topOff = 32
  po : ae.pendingOff = 40
  uo : ae.usedOff = 0
  bot : ae.bottom = 0x20000000
  top : ae.top = 0x78000000

theorem img_of {ae : AllocEnv} (h : ae = AllocEnv.image) : Img ae := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **After `starts` is allocated and zeroed** (label 420, the count loop's head with nothing counted): the model's
allocation `h.list.allocate 2056 8 = some (q, 2056, l₁)`, `used` raised, `starts` at `q` in use, zero, the pairs
kept. -/
def HdOut (env : EnvH) (sp : Word) (M0 : MachineState) (E : List Hole) (ps : List (Word × BitVec 16)) (j c : Nat)
    (h : LHeap) (P : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x22 = P ∧ R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
    R .x18 = BitVec.ofNat 64 ps.length <<< 4 ∧ R .x19 = 2056#64 ∧ R .x21 = BitVec.ofNat 64 ps.length ∧
    R .x26 = BitVec.ofNat 64 j ∧ R .x27 = BitVec.ofNat 64 c ∧ R .x25 = BitVec.ofNat 64 j <<< 3 ∧
    R .x10 = R .x22 ∧ (R .x20).toNat = (R .x22).toNat + 16 * ps.length ∧
    ∃ l₁, h.list.allocate 2056 8 = some ((R .x24).toNat, 2056, l₁) ∧
      AllocAt env.alloc M ⟨l₁, h.used + 2056⟩
        (⟨(R .x24).toNat, 2056⟩ :: ⟨(R .x22).toNat, alignSize (16 * c)⟩ :: E) ∧
      StartsAt 256 M (R .x24) (cntG (keyF j ps) 0) ∧ ArrayAt 16 PairAt M (R .x22) ps ∧
      0 < ps.length ∧ ps.length ≤ c ∧ 16 * c < 2 ^ 32 ∧ j < 8 ∧
      FrameW (Wr env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- The pairs are kept where their block's words are. -/
theorem arrayAt_keep {M M' : MachineState} {P : Word} {ps : List (Word × BitVec 16)} (hP8 : P.toNat % 8 = 0)
    (hPn : P.toNat + 16 * ps.length < 2 ^ 64) (hA : ArrayAt 16 PairAt M P ps)
    (hk : ∀ x : Word, P.toNat ≤ x.toNat → x.toNat < P.toNat + 16 * ps.length → M'.getMem x = M.getMem x) :
    ArrayAt 16 PairAt M' P ps := by
  intro k hk'
  have ea : (P + BitVec.ofNat 64 (16 * k)).toNat = P.toNat + 16 * k := toNat_add_ofNat (by omega)
  have ea8 : (P + BitVec.ofNat 64 (16 * k) + 8#64).toNat = P.toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by omega), ea]
  obtain ⟨h1, h2⟩ := hA k hk'
  refine ⟨by rw [hk _ (by omega) (by omega)]; exact h1, ?_⟩
  rw [← h2]
  exact Rv64mc.Proof.Bytecode.CountingSortPairsB.half_of_dword (by rw [ea8]; omega) (by rw [ea8]; omega)
    (hk _ (by omega) (by omega))

/-- A block in use is apart from every hole and every other block in use. -/
theorem canon_apart {l : HoleList} {b : Hole} {live : List Hole} (hc : Canon l (b :: live)) {x : Nat}
    (hx : b.Mem x) : (∀ g ∈ l.holes, ¬ g.Mem x) ∧ ∀ e ∈ live, ¬ e.Mem x := by
  have hd := hc.disj
  refine ⟨fun g hg hgx => ?_, fun e he hex => ?_⟩
  · have h2 := (List.pairwise_append.1 hd).2.2 g hg b (by simp)
    simp only [Disj, Hole.Mem, Hole.stop] at h2 hgx hx; omega
  · have h2 := (List.pairwise_cons.1 (List.pairwise_append.1 hd).2.1).1 e he
    simp only [Disj, Hole.Mem, Hole.stop] at h2 hex hx; omega

/-- A word of memory read through `memNat`. -/
theorem memNat_word {m : MachineState} {a : Word} {n : Nat} (h : a.toNat = n) : memNat m n = (m.getMem a).toNat := by
  unfold memNat
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt a.isLt]

/-- **`allocate_first_fit`'s write set at the head's call**: the result's three words, `first.next`, the holes. -/
theorem affW_sub {hs : List Hole} {regs : Reg → Word} {m : MachineState} {sp a : Word} {heap : Nat}
    (h10 : regs .x10 = sp + 176#64) (h11 : regs .x11 = BitVec.ofNat 64 heap + 8#64)
    (e176 : (sp + 176#64).toNat = sp.toNat + 176) (hsp : sp.toNat + 200 < 2 ^ 64) (hh : heap + 16 < 2 ^ 64)
    (hw : AffW hs regs m a) :
    (sp.toNat + 176 ≤ a.toNat ∧ a.toNat < sp.toNat + 200) ∨ a.toNat = heap + 16 ∨ ∃ g ∈ hs, g.Mem a.toNat := by
  have t8 : (8 : BitVec 64).toNat = 8 := rfl
  have t16 : (16 : BitVec 64).toNat = 16 := rfl
  rcases hw with e | e | e | e | e
  · rw [e, h10]; omega
  · rw [e, h10]; left; simp only [BitVec.toNat_add, e176, t8, t16] at *; omega
  · rw [e, h10]; left; simp only [BitVec.toNat_add, e176, t8, t16] at *; omega
  · rw [e, h11]; right; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, t8]; omega
  · exact .inr (.inr e)

/-- **`starts`' allocation on the model**: where first fit finds a hole for 2056 bytes, `allocate`'s result, the
canonical form with `starts` in use, and `starts` 8-aligned inside the heap. -/
theorem alloc_facts {l : HoleList} {live : List Hole} {q : Nat} {hs' : List Hole} (hc : Canon l live)
    (hff : firstFit l.holes 2056 8 = some (q, hs')) :
    l.allocate 2056 8 = some (q, 2056, { l with holes := hs' }) ∧
      Canon { l with holes := hs' } (⟨q, 2056⟩ :: live) ∧ l.bottom ≤ q ∧ q + 2056 ≤ l.top ∧ q % 8 = 0 := by
  have ha : l.allocate 2056 8 = some (q, 2056, { l with holes := hs' }) := by
    unfold HoleList.allocate; rw [show alignSize 2056 = 2056 by decide, hff]; rfl
  have hc' := allocate_canon _ _ _ _ _ _ _ hc ⟨3, rfl⟩ ha
  obtain ⟨-, h8, -, hb, ht⟩ := hc'.block ⟨q, 2056⟩ (by simp)
  exact ⟨ha, hc', hb, ht, Nat.mod_eq_zero_of_dvd h8⟩

set_option maxHeartbeats 240000 in
set_option rv_sym.heap true in
/-- **A pass's head** (labels 398 to 419): `starts` allocated (`allocate_first_fit`, the halt on `Err`, `used`
raised) and zeroed (`memset`), to the count loop's head; the run halts only where the model's allocation fails. -/
theorem head_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {E : List Hole} {ps : List (Word × BitVec 16)} {j c : Nat} {h : LHeap}
    (hstop : ∀ fr st r' m', r' .x10 = 2 → h.list.allocate 2056 8 = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {P : Word} (hx : ∀ R M, HdOut env sp M0 E ps j c h P R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 840, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Hd env sp M0 E ps j c h R M → R .x22 = P →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hPx
  have hp := F.hp
  have hL := F.hL
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  have hstk := F.stk
  have hal := F.al
  have htop := F.top
  have I := img_of F.hae
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  have hok := env.alloc_ok
  obtain ⟨h2, h9, h8, h18, h19, h21, h26, h27, hA, hArr, hm, hmc, hc32, hj, hF, hSt, hcode⟩ := id hI
  have hu63 := GhostOk.used_lt hA.1 hle
  have hA' := hA
  obtain ⟨⟨hbot, htp, hcan, hused⟩, hfs, hpo, hbo, hto, huo, hHA0⟩ := hA'
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hHA : HolesAt (memNat M) 0 8 ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 8) h.list.holes := by
    rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + env.alloc.firstNextOff by rw [I.fn]]
    rw [I.so, I.no] at hHA0; exact hHA0
  have hHO := holesOk_of_canon hcan
  rw [hbot, htp] at hHO
  have e176 : (sp + 176#64).toNat = sp.toNat + 176 := toNat_add_ofNat (by omega)
  have e184 : (sp + 184#64).toNat = sp.toNat + 184 := toNat_add_ofNat (by omega)
  have e192 : (sp + 192#64).toNat = sp.toNat + 192 := toNat_add_ofNat (by omega)
  have ha := F.haff h.list.holes
  have hs := F.hset
  have hhalt := F.hhalt
  have hheap := I.heap
  have hstat := I.stat
  have hok' : env.alloc.heap + env.alloc.statSize ≤ env.staticLo.toNat ∨ env.staticHi.toNat ≤ env.alloc.heap :=
    hok.2.2.2.2
  have hm0 : BitVec.ofNat 64 ps.length ≠ 0#64 := fun e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ps.length < 2 ^ 64 by omega)] at this
    have : ps.length = 0 := this
    omega
  have hal2 : alignSize (2056#64).toNat = 2056 := by decide
  have t2056 : (2056#64).toNat = 2056 := rfl
  have h8n : (8#64).toNat = 8 := rfl
  rv_introT hI
  rv_symT hp stop [840] with [hL] using [ha, hs, hhalt]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | exact hw.after (by simp only [MachineState.code_setMem, *])
    | exact hw.alloc (by omega) (by omega) (by omega)
    | exact (hw.after (by simp only [*])).noCodeAt
        (hw.alloc (by omega) (by omega) (by omega)) (by omega)
    | exact EnvH.static_setMem (by assumption) (by omega)
    | (exfalso; exact hm0 (by assumption))
    | omega
  all_goals
    rcases hff : firstFit h.list.holes 2056 8 with _ | ⟨q, hs'⟩ <;> simp only [hal2, h8n, hff] at hret1_16
  -- the halt, where the model's allocation fails
  · intro fr st r' m' h2' hacc
    exact hstop fr st r' m' h2' (by unfold HoleList.allocate; rw [show alignSize 2056 = 2056 by decide, hff]; rfl)
      hacc
  · exfalso
    have h1 := hret1_16.2.1
    rw [memNat_word (a := sp + 184#64) (by omega), (by assumption : m1.getMem (sp + 184#64) = 0#64)] at h1
    exact absurd h1 (by decide)
  all_goals try (
    exfalso
    refine (by assumption : ¬ m1.getMem (sp + 184#64) = 0#64) (BitVec.eq_of_toNat_eq ?_)
    have h1 := hret1_16.1
    rw [memNat_word (m := m1) (show (sp + 184#64).toNat = (sp + 176#64).toNat + 8 by omega)] at h1
    exact h1)
  all_goals try (
    have hq := hret1_16.1
    rw [memNat_word (a := sp + 176#64) rfl] at hq
    obtain ⟨-, -, hqb, hqt, hq8⟩ := alloc_facts hcan hff
    have : (2056#64).toNat = 2056 := rfl
    rw [hq]; omega)
  -- the continuation: `starts` allocated, `used` raised, zeroed
  obtain ⟨hq, -, hq16, hH1⟩ := hret1_16
  rw [memNat_word (a := sp + 176#64) rfl] at hq
  rw [memNat_word (a := sp + 192#64) (by omega)] at hq16
  obtain ⟨hal1, hc1, hqb, hqt, hq8⟩ := alloc_facts hcan hff
  have hbx := hcan.block _ (List.mem_cons_self ..)
  simp only [Hole.stop] at hbx
  have hxa : 16 * c ≤ alignSize (16 * c) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hkA : ∀ a : Word, ¬ ((sp.toNat + 176 ≤ a.toNat ∧ a.toNat < sp.toNat + 200) ∨
      a.toNat = env.alloc.heap + 16 ∨ ∃ g ∈ h.list.holes, g.Mem a.toNat) → m1.getMem a = M.getMem a :=
    fun a ha => hret1_14 a (fun hw => ha (affW_sub rfl rfl e176 (by omega) (by omega) hw))
  have hkeep : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat m1 (env.alloc.heap + o) = memNat M (env.alloc.heap + o) := by
    intro o ho
    rw [I.fs, I.bo, I.tpo, I.po] at ho
    have ho' : o = 8 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by simpa using ho
    unfold memNat
    rw [hkA _ ?_]
    rintro (⟨h1, -⟩ | h1 | ⟨g, hg, hgm⟩)
    · rw [BitVec.toNat_ofNat] at h1; omega
    · rw [BitVec.toNat_ofNat] at h1; omega
    · have := hcan.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      rw [BitVec.toNat_ofNat] at hgm; omega
  have hH1' : HolesAt (memNat m1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff)
      hs' := by
    rw [I.so, I.no, I.fn]; rw [e8] at hH1; exact hH1
  have hu0 : (m1.getMem (BitVec.ofNat 64 env.alloc.heap)).toNat = h.used := by
    rw [hkA _ ?_, ← memNat_word eH, ← huo, I.uo]
    · rfl
    rintro (⟨h1, -⟩ | h1 | ⟨g, hg, hgm⟩)
    · rw [eH] at h1; omega
    · rw [eH] at h1; omega
    · have := hcan.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      rw [eH] at hgm; omega
  have hv : (m1.getMem (BitVec.ofNat 64 env.alloc.heap) + m1.getMem (sp + 192#64)).toNat =
      h.used + alignSize 2056 := by
    rw [BitVec.toNat_add, hu0, hq16, show alignSize 2056 = 2056 by decide]; omega
  obtain ⟨hA2, -, -, -⟩ := alloc_step (own := []) (τ := h.list.hi) hA le_rfl ⟨1, rfl⟩
    (by rw [show alignSize 2056 = 2056 by decide]; exact hff) hH1' hkeep I.uo eH hv
  rw [show alignSize 2056 = 2056 by decide] at hA2
  have hz : BitVec.truncate 8 (0#64) = 0#8 := rfl
  have hapq := fun z (hz : (⟨q, 2056⟩ : Hole).Mem z) => canon_apart hc1 hz
  have hW3 : ∀ a : Word, StackW env sp (blkW (m1.getMem (sp + 176#64)).toNat (2056#64).toNat) a →
      a.toNat < env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ a.toNat := by
    rintro a (⟨h1, -⟩ | ⟨h1, h2⟩)
    · omega
    · rw [hq] at h1 h2; omega
  refine hx _ _ ⟨hPx, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, { h.list with holes := hs' },
    ?_, ?_, ?_, ?_,
    hm, hmc, hc32, hj, ?_, hret3_15, ?_⟩
  · simp only [Tactic.rf]
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  · simp only [Tactic.rf]; rw [hq]; exact hal1
  · simp only [Tactic.rf]
    rw [hq]
    refine allocAt_keep' hA2 hret3_14 fun a ha => ⟨fun h1 => ?_, fun g hg hgm => ?_⟩
    · have := hW3 a ha; omega
    · rcases ha with ⟨h1, -⟩ | ⟨h1, h2⟩
      · have := hc1.hole g hg
        simp only [Hole.Mem, Hole.stop] at hgm this; omega
      · rw [hq] at h1 h2
        exact (hapq a.toNat ⟨h1, by simp only [Hole.stop]; exact h2⟩).1 g hg hgm
  · simp only [Tactic.rf]
    refine (starts_zero (by rw [hq]; omega) (by rw [hq]; omega) fun k hk => ?_).congr fun b _ => (cntG_zero _ b).symm
    rw [hret3_16 k (by show k < 2056; omega), hz]
  · simp only [Tactic.rf]
    refine arrayAt_keep (by have := hbx.2.1; omega) (by omega) hArr fun z hz1 hz2 => ?_
    have hxm : (⟨(R .x22).toNat, alignSize (16 * c)⟩ : Hole).Mem z.toNat := ⟨hz1, by simp only [Hole.stop]; omega⟩
    rw [hret3_14 z ?_, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eH]; omega)), hkA z ?_]
    · rintro (⟨h1, -⟩ | h1 | ⟨g, hg, hgm⟩)
      · omega
      · omega
      · exact (canon_apart hcan hxm).1 g hg hgm
    · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
      · omega
      · rw [hq] at h1 h2
        exact (hapq z.toNat ⟨h1, by simp only [Hole.stop]; exact h2⟩).2 _ (List.mem_cons_self ..) hxm
  · refine FrameW.trans (FrameW.setMem (FrameW.trans hF hret1_14 fun a hw => ?_) (Or.inr (Or.inr (Or.inl
      ⟨by rw [eH], by rw [eH]; omega⟩)))) hret3_14 fun a hw => ?_
    · rcases affW_sub rfl rfl e176 (by omega) (by omega) hw with ⟨h1, h2⟩ | h1 | ⟨g, hg, hgm⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · have := hcan.hole g hg
        simp only [Hole.Mem, Hole.stop] at hgm this
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
        exact (hcan.hole_live hg (List.mem_cons_of_mem _ hb)).not_mem ⟨hgm.1, by simp only [Hole.stop]; omega⟩ hbm
    · rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · rw [hq] at h1 h2
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
        exact (hapq a.toNat ⟨h1, by simp only [Hole.stop]; exact h2⟩).2 b (List.mem_cons_of_mem _ hb) hbm
  · simp only [hret3_17, MachineState.code_setMem, hret1_17, hcode]

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.head_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.head_ok
