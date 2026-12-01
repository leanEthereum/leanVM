/-
  Rv64mcFaithful.ProofF.BytecodeNew.Group.Collect

  **`group_by_word`'s `Filter` collect** in `Bytecode::new` (labels 327 to 393), with the heap exact against the
  block's trace: the pilot's `BytecodeNew.Collect` restated so that each cut names the model's `run (opsC n)` from the
  block's entry list (`CTr`), the registers and slots the later regions read are kept, and the run stops (`a0 = 2`)
  only where that trace is `none`.

  * `scanX_ok` (labels 332 to 341): the search for the first nonzero word (the pilot's `Found`), or every word zero
    (`AllZeroX`, label 387, `s6` and `s0` kept).
  * `firstX_ok` (labels 345 to 359): `__rust_alloc(64, 8)`, the first growth `opsC 1`.
  * `pushX_ok`, `loopX_ok` (head 360, exit 385): each word read, a nonzero one pushed, the buffer grown by
    `do_reserve_and_handle` where full (`growStep` is `run`'s `.grow kPairs`).
  * `tailX_ok` (labels 385 to 393): to the sort loop's entry with `HdC`; `zeroX_ok` (labels 387 to 393): to the idle
    passes' entry with `HdZ` for pass 0.
  * `collectX_ok`: from `BlkIn`.

  ## Main definitions

  * `ScanInvX`, `AllZeroX`, `LpAt`, `PushAt`

  ## Main results

  * `run_growC`, `run_growC_none`, `run_first`, `opsC_none_mono`
  * `scanX_ok`, `pushX_ok`, `loopX_ok`, `firstX_ok`, `tailX_ok`, `zeroX_ok`, `collectX_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Group.Defs

namespace Rv64mc.ProofF.BytecodeNew.Grp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.Heap.BlockMembers
open Rv64mc.Model (wordPairs chunksW)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Bytecode.StartsB (add_ofNat)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-! ## The model's steps -/

/-- **A growth of the pairs' buffer is `run`'s `.grow kPairs`.** -/
theorem run_growC {h h' : LHeap} {e : Nat → Option Hole} {cap ptr q nc : Nat} (hc : cap ≠ 0)
    (he : e kPairs = some ⟨ptr, alignSize (16 * cap)⟩)
    (hg : Alloc.Hyps.growStep h cap ptr nc 8 16 = some (q, h')) :
    ∃ pk, run [.grow kPairs (16 * nc) 8] h.list e =
      some (h'.list, Function.update e kPairs (some ⟨q, alignSize (16 * nc)⟩), pk) := by
  simp only [Alloc.Hyps.growStep, hc, ite_false, grealloc, galloc, gdealloc, LHeap.alloc, LHeap.dealloc,
    Option.bind_eq_bind] at hg
  rcases ha : h.list.allocate (16 * nc) 8 with _ | ⟨p, t, l₁⟩
  · simp [ha] at hg
  have ht : t = alignSize (16 * nc) := by
    unfold HoleList.allocate at ha
    rcases hf : firstFit h.list.holes (alignSize (16 * nc)) 8 with _ | ⟨a, b⟩ <;> simp [hf] at ha
    exact ha.2.1.symm
  rcases hd : l₁.deallocate ptr (alignSize (16 * cap)) with _ | l₂
  · simp [ha, hd] at hg
  simp only [ha, hd, Option.map_some, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, rfl⟩ := hg
  refine ⟨max l₁.hi l₂.hi, ?_⟩
  simp [run, ha, freeK, he, hd, ht]

theorem run_growC_none {h : LHeap} {e : Nat → Option Hole} {cap ptr nc : Nat} (hc : cap ≠ 0)
    (he : e kPairs = some ⟨ptr, alignSize (16 * cap)⟩)
    (hg : Alloc.Hyps.growStep h cap ptr nc 8 16 = none) : run [.grow kPairs (16 * nc) 8] h.list e = none := by
  simp only [Alloc.Hyps.growStep, hc, ite_false, grealloc, galloc, gdealloc, LHeap.alloc, LHeap.dealloc,
    Option.bind_eq_bind] at hg
  rcases ha : h.list.allocate (16 * nc) 8 with _ | ⟨p, t, l₁⟩
  · simp [run, ha]
  rcases hd : l₁.deallocate ptr (alignSize (16 * cap)) with _ | l₂
  · simp [run, ha, freeK, he, hd]
  · simp [ha, hd] at hg

/-- **The first push's allocation is `opsC 1`.** -/
theorem run_first {h h' : LHeap} {q : Nat} (hg : galloc h 64 8 = some (q, h')) :
    ∃ pk, run (opsC 1) h.list (fun _ => none) =
      some (h'.list, Function.update (fun _ => none) kPairs (some ⟨q, alignSize (16 * 4)⟩), pk) := by
  simp only [galloc, LHeap.alloc] at hg
  rcases ha : h.list.allocate 64 8 with _ | ⟨p, t, l₁⟩
  · simp [ha] at hg
  have ht : t = alignSize 64 := by
    unfold HoleList.allocate at ha
    rcases hf : firstFit h.list.holes (alignSize 64) 8 with _ | ⟨a, b⟩ <;> simp [hf] at ha
    exact ha.2.1.symm
  simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, rfl⟩ := hg
  refine ⟨max l₁.hi l₁.hi, ?_⟩
  simp [opsC, pushOps, run, ha, freeK, ht, newCap]

theorem run_first_none {h : LHeap} (hg : galloc h 64 8 = none) :
    run (opsC 1) h.list (fun _ => none) = none := by
  simp only [galloc, LHeap.alloc, Option.map_eq_none_iff] at hg
  simp [opsC, pushOps, run, newCap, hg]

/-- A failing prefix of the collect's trace fails it. -/
theorem opsC_none_mono {l : HoleList} {a b : Nat} (hab : a ≤ b) (h : run (opsC a) l (fun _ => none) = none) :
    run (opsC b) l (fun _ => none) = none := by
  obtain ⟨r, hr⟩ := opsC_prefix hab
  rw [hr]; exact run_append_none r h

theorem pairsOf_length_mono {ws : List Word} : ∀ {a b : Nat}, a ≤ b → b ≤ ws.length →
    (pairsOf ws a).length ≤ (pairsOf ws b).length
  | a, 0, h, _ => by rw [show a = 0 by omega]
  | a, b + 1, h, hb => by
    rcases Nat.lt_or_ge b a with h' | h'
    · rw [show a = b + 1 by omega]
    · have := pairsOf_length_mono (ws := ws) h' (by omega)
      rw [pairsOf_succ (by omega)]
      simp only [List.length_append]; omega

theorem sub_ofNat' {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  omega

/-! ## The trace's steps -/

theorem memCap_succ (n : Nat) : memCap (n + 1) = if n = memCap n then newCap (memCap n) else memCap n := rfl

/-- **A push into room**: the trace unchanged, the capacity the same. -/
theorem ctr_nogrow {h₀ hh : LHeap} {n c P : Nat} (h : CTr h₀ n c P hh) (hn : n ≠ c) : CTr h₀ (n + 1) c P hh := by
  obtain ⟨hc, e, pk, hr, hk, ho⟩ := h
  have hn' : n ≠ memCap n := hc ▸ hn
  refine ⟨by rw [memCap_succ]; simp [hn', hc], e, pk, ?_, hk, ho⟩
  rw [opsC_succ]; simp only [hn', ite_false, List.append_nil]; exact hr

/-- **A push onto a full buffer**: the trace's `.grow kPairs` to twice the capacity. -/
theorem ctr_grow {h₀ hh h' : LHeap} {n c P q : Nat} (h : CTr h₀ n c P hh) (hn : n = c) (hc4 : 4 ≤ c)
    (hg : Alloc.Hyps.growStep hh c P (2 * c) 8 16 = some (q, h')) : CTr h₀ (n + 1) (2 * c) q h' := by
  obtain ⟨hc, e, pk, hr, hk, ho⟩ := h
  have hn' : n = memCap n := hc ▸ hn
  have hnc : newCap (memCap n) = 2 * c := by rw [← hc]; unfold newCap; omega
  obtain ⟨pk', hr'⟩ := run_growC (by omega) hk hg
  obtain ⟨pk'', hr''⟩ := run_app_some hr hr'
  refine ⟨by rw [memCap_succ, ite_eq_left_of_eq_true _ _ (eq_true hn'), hnc], Function.update e kPairs _, pk'', ?_,
    Function.update_self .., fun k hk' => ?_⟩
  · rw [opsC_succ, ite_eq_left_of_eq_true _ _ (eq_true hn'), hnc]; exact hr''
  · rw [Function.update_of_ne hk']; exact ho k hk'

theorem ctr_grow_none {h₀ hh : LHeap} {n c P : Nat} (h : CTr h₀ n c P hh) (hn : n = c) (hc4 : 4 ≤ c)
    (hg : Alloc.Hyps.growStep hh c P (2 * c) 8 16 = none) : run (opsC (n + 1)) h₀.list (fun _ => none) = none := by
  obtain ⟨hc, e, pk, hr, hk, -⟩ := h
  have hn' : n = memCap n := hc ▸ hn
  have hnc : newCap (memCap n) = 2 * c := by rw [← hc]; unfold newCap; omega
  rw [opsC_succ, ite_eq_left_of_eq_true _ _ (eq_true hn'), hnc]
  exact run_app_none hr (run_growC_none (by omega) hk hg)

/-! ## The scan -/

/-- The scan's head, with `s6` kept. -/
def ScanInvX (M0 : MachineState) (base : Word) (ws : List Word) (R0 : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ScanInv M0 base ws R0 k R M ∧ R .x22 = R0 .x22

/-- Every word zero (label 387): the pilot's `AllZero`, `s6` kept and `s0` the allocator's `HoleList`. -/
def AllZeroX (ws : List Word) (R0 : Reg → Word) (R : Reg → Word) : Prop :=
  AllZero ws R0 R ∧ R .x22 = R0 .x22 ∧ R .x8 = R0 .x9 + 8#64

set_option rv_sym.heap true in
/-- **The scan for the first nonzero word** (labels 332 to 341). -/
theorem scanX_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {sp : Word} {M0 : MachineState}
    {E : List Hole} {base : Word} {ws : List Word} {R0 : Reg → Word} (hb : BlkAt env sp E M0 base ws)
    (hfd : ∀ R, Found base ws R0 R → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 690, ret, top⟩ :: rest, R, M0⟩)
    (hzr : ∀ R, AllZeroX ws R0 R → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 774, ret, top⟩ :: rest, R, M0⟩) :
    ∀ k R M, ScanInvX M0 base ws R0 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 664, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (ScanInvX M0 base ws R0) fun k R M hI ih => ?_
  obtain ⟨⟨-, -, -, -, -, -, -, rfl, f, hf, h18, h20, h10, hz⟩, -⟩ := id hI
  have hfit := hb.fit
  have hfl : f < ws.length := by omega
  have e18 : (R .x18 + 18446744073709551608#64).toNat = (R .x18).toNat - 8 :=
    Rv64mc.Proof.Runtime.CloneT.toNat_add_neg rfl (by omega)
  have eA : R .x18 + 18446744073709551608#64 = base + BitVec.ofNat 64 (8 * f) :=
    BitVec.eq_of_toNat_eq (by rw [e18, toNat_add_ofNat (by omega)]; omega)
  have hwin := hb.win f hfl
  have hw := hb.val f hfl
  have e10 : (R .x10 + 18446744073709551608#64).toNat = 8 * k := by
    rw [Rv64mc.Proof.Runtime.CloneT.toNat_add_neg (k := 8) rfl (by rw [h10, BitVec.toNat_ofNat]; omega), h10,
      BitVec.toNat_ofNat]
    omega
  rw [← eA] at hwin hw
  have e18' : (R .x18 + 8#64).toNat = (R .x18).toNat + 8 := toNat_add_ofNat (by omega)
  have e20 : R .x20 + 1#64 = BitVec.ofNat 64 (f + 1) := by rw [h20, add_ofNat]
  rv_introT hI
  rv_symT hp stop [664, 690, 774] with [_hL]
  · exact hwin
  · exact hfd _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, f, hfl, hw, by rw [← hw]; exact hc, h18, h20, hz⟩
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e10, h0]; rfl))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, f + 1, by omega,
      by simp only [Tactic.rf]; rw [e18', h18]; omega, e20,
      BitVec.eq_of_toNat_eq (by simp only [Tactic.rf]; rw [e10, BitVec.toNat_ofNat]; omega), fun g hg => ?_⟩, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hg | rfl
    · exact hz g hg
    · rw [List.getElem?_eq_getElem hfl, ← hw, hc_1]
  · have hk0 : k = 0 := by
      have := congrArg BitVec.toNat hc
      rw [e10] at this; simpa using this
    refine hzr _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun g hg => ?_⟩, rfl, rfl⟩
    rcases Nat.lt_or_ge g f with hg' | hg'
    · exact hz g hg'
    · have : g = f := by omega
      subst this
      rw [List.getElem?_eq_getElem hfl, ← hw, hc_1]

/-- **The collect's loop head** (label 360) with `k` words left: the first `j` words read, the vector's header in
the result slots (`cap` at `sp + 176`, the buffer at `sp + 184` and in `a0`, `len` at `sp + 192` and in `s5`), its
buffer holding `pairsOf ws j`, the allocator in memory with the buffer and `E` in use. -/
def LpInvX (env : EnvH) (h₀ : LHeap) (sp : Word) (M0 : MachineState) (E : List Hole) (base : Word) (ws : List Word)
    (R0 : Reg → Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
    R .x19 = R0 .x19 ∧ R .x24 = R0 .x24 ∧ R .x26 = R0 .x26 ∧ (R .x25).toNat = base.toNat + 8 * ws.length ∧
    ∃ j cap, ∃ h : LHeap, j + k = ws.length ∧ (R .x11).toNat = base.toNat + 8 * j ∧ R .x18 = R .x11 ∧
      R .x20 - R .x23 = BitVec.ofNat 64 j ∧ R .x21 = BitVec.ofNat 64 (pairsOf ws j).length ∧
      M.getMem (sp + 176#64) = BitVec.ofNat 64 cap ∧ M.getMem (sp + 184#64) = R .x10 ∧
      M.getMem (sp + 192#64) = R .x21 ∧
      0 < (pairsOf ws j).length ∧ (pairsOf ws j).length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 2 * (pairsOf ws j).length + 2 ∧
      AllocAt env.alloc M h (⟨(R .x10).toNat, alignSize (16 * cap)⟩ :: E) ∧
      ArrayAt 16 PairAt M (R .x10) (pairsOf ws j) ∧
      FrameW (Wr env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code ∧ CTr h₀ (pairsOf ws j).length cap (R .x10).toNat h

/-- **A push's state** (label 368): word `j` nonzero in `s6`, the buffer with room for it. -/
def PushStX (env : EnvH) (h₀ : LHeap) (sp : Word) (M0 : MachineState) (E : List Hole) (base : Word) (ws : List Word)
    (R0 : Reg → Word) (j cap : Nat) (h : LHeap) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
    R .x19 = R0 .x19 ∧ R .x24 = R0 .x24 ∧ R .x26 = R0 .x26 ∧ (R .x25).toNat = base.toNat + 8 * ws.length ∧
    ∃ hj : j < ws.length, (R .x18).toNat = base.toNat + 8 * (j + 1) ∧
      R .x20 - R .x23 = BitVec.ofNat 64 (j + 1) ∧ R .x21 = BitVec.ofNat 64 (pairsOf ws j).length ∧
      R .x22 = ws[j] ∧ ws[j] ≠ 0#64 ∧
      M.getMem (sp + 176#64) = BitVec.ofNat 64 cap ∧ M.getMem (sp + 184#64) = R .x10 ∧
      M.getMem (sp + 192#64) = R .x21 ∧
      0 < (pairsOf ws j).length ∧ (pairsOf ws j).length < cap ∧ 4 ≤ cap ∧ cap ≤ 2 * (pairsOf ws j).length + 2 ∧
      AllocAt env.alloc M h (⟨(R .x10).toNat, alignSize (16 * cap)⟩ :: E) ∧
      ArrayAt 16 PairAt M (R .x10) (pairsOf ws j) ∧
      FrameW (Wr env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code ∧
      CTr h₀ ((pairsOf ws j).length + 1) cap (R .x10).toNat h

set_option rv_sym.heap true in
/-- **A push** (labels 368 to 376, then 358 to 359): the pair stored at the buffer's end, the length raised. -/
theorem pushX_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {E : List Hole} {base : Word} {ws : List Word} {R0 : Reg → Word}
    {j cap : Nat} {h h₀ : LHeap}
    (hk : ∀ R M, LpInvX env h₀ sp M0 E base ws R0 (ws.length - (j + 1)) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 720, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PushStX env h₀ sp M0 E base ws R0 j cap h R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 736, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  have htop := F.top
  have hal16 := F.al
  have hstk := F.stk
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  have I := img_of F.hae
  have hheap := I.heap
  have hstat := I.stat
  obtain ⟨h2, h9, h8, h19, h24, h26, h25, hj, h18, h2023, h21, h22, hwj, hs0, hs1, hs2, hlen0, hlc, hc4, hc2, hA,
    hArr, hF, hSt, hcode, hct⟩ := id hI
  have hcan := hA.1.2.2.1
  have hbP := hcan.block _ (List.mem_cons_self ..)
  have hbot := hA.1.1
  have htp := hA.1.2.1
  simp only [Hole.stop] at hbP
  have hxa : 16 * cap ≤ alignSize (16 * cap) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hl64 : (pairsOf ws j).length < 2 ^ 32 := by omega
  have e21 : (R .x21 <<< 4).toNat = 16 * (pairsOf ws j).length := by rw [h21]; exact shl4_toNat (by omega)
  have eA : (R .x10 + R .x21 <<< 4).toNat = (R .x10).toNat + 16 * (pairsOf ws j).length := by
    rw [BitVec.toNat_add, e21]; omega
  have eA8 : (R .x10 + R .x21 <<< 4 + 8#64).toNat = (R .x10).toNat + 16 * (pairsOf ws j).length + 8 := by
    rw [toNat_add_ofNat (by omega), eA]
  have e192 : (sp + 192#64).toNat = sp.toNat + 192 := toNat_add_ofNat (by omega)
  have e176 : (sp + 176#64).toNat = sp.toNat + 176 := toNat_add_ofNat (by omega)
  have e184 : (sp + 184#64).toNat = sp.toNat + 184 := toNat_add_ofNat (by omega)
  have hPin : InHeap env (R .x10).toNat (16 * cap) :=
    ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd hbP.2.1⟩
  have hv : BitVec.truncate 16 (R .x20 - R .x23 + 18446744073709551615#64) = BitVec.ofNat 16 j := by
    rw [h2023, dec_ofNat, trunc_ofNat]
  have hsucc := pairsOf_succ (ws := ws) hj
  simp only [hwj, ite_false] at hsucc
  have hlen1 : (pairsOf ws (j + 1)).length = (pairsOf ws j).length + 1 := by rw [hsucc]; simp
  -- the memory after the three stores
  have hM : ∀ v : Word, ∀ hv16 : BitVec 16, ∀ w : Word,
      FrameW (fun a => ((R .x10).toNat ≤ a.toNat ∧ a.toNat < (R .x10).toNat + 16 * cap) ∨ a = sp + 192#64) M
        (((M.setMem (R .x10 + R .x21 <<< 4) v).setHalfword (R .x10 + R .x21 <<< 4 + 8#64) hv16).setMem
          (sp + 192#64) w) := by
    intro v hv16 w
    rw [setHalfword_al (by rw [eA8]; omega)]
    exact ((FrameW.refl _ _ |>.setMem (Or.inl ⟨by omega, by omega⟩)).setMem
      (Or.inl ⟨by rw [eA8]; omega, by rw [eA8]; omega⟩)).setMem (Or.inr rfl)
  have hapP := fun z (hz : (⟨(R .x10).toNat, alignSize (16 * cap)⟩ : Hole).Mem z) => canon_apart hcan hz
  rv_introT hI
  rv_symT hp stop [716, 720] with [hL]
  all_goals try first
    | exact win_blk hw hPin (o := 16 * (pairsOf ws j).length) (by omega) (by omega)
    | exact win_blk hw hPin (o := 16 * (pairsOf ws j).length + 8) (by omega) (by omega)
    | exact noCode_blk hw (by simp only [MachineState.code_setMem, *]) hPin (o := 16 * (pairsOf ws j).length)
        (by omega) (by omega) (by omega)
    | exact noCode_blk hw (by simp only [MachineState.code_setMem, *]) hPin
        (o := 16 * (pairsOf ws j).length + 8) (by omega) (by omega) (by omega)
    | exact (hw.after (by simp only [MachineState.code_setMem, MachineState.code_setHalfword, *])).noCodeAt
        (hw.stackObj (by omega) (by omega)) (by omega)
  rv_symT hp stop [720] with [hL]
  have hPsp : (R .x10).toNat + 16 * cap < sp.toNat := by omega
  have hne176 : sp + 176#64 ≠ sp + 192#64 := Tactic.ne_of_toNat (by omega)
  have hne184 : sp + 184#64 ≠ sp + 192#64 := Tactic.ne_of_toNat (by omega)
  have hW : ∀ a : Word, (((R .x10).toNat ≤ a.toNat ∧ a.toNat < (R .x10).toNat + 16 * cap) ∨ a = sp + 192#64) →
      Wr env sp E a := by
    rintro a (⟨h3, h4⟩ | rfl)
    · refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
      exact (hapP a.toNat ⟨h3, by simp only [Hole.stop]; omega⟩).2 b hb hbm
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hFM := hM (R .x22) (BitVec.truncate 16 (R .x20 - R .x23 + 18446744073709551615#64)) (R .x21 + 1#64)
  refine hk _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, h25, j + 1, cap, h, by omega, by simp only [Tactic.rf]; omega, rfl,
    by simp only [Tactic.rf]; rw [BitVec.sub_zero, h2023], by simp only [Tactic.rf]; rw [h21, hlen1, add_ofNat],
    ?_, ?_, ?_, by omega, by omega, hc4, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFM _ fun hx => by rcases hx with ⟨-, h3⟩ | h3 <;> [(rw [e176] at h3; omega); exact hne176 h3]]
    exact hs0
  · rw [hFM _ fun hx => by rcases hx with ⟨-, h3⟩ | h3 <;> [(rw [e184] at h3; omega); exact hne184 h3]]
    exact hs1
  · exact MachineState.getMem_setMem_eq
  · refine allocAt_keep' hA hFM fun a ha => ⟨fun h3 => ?_, fun g hg hgm => ?_⟩
    · rcases ha with ⟨h4, h5⟩ | rfl <;> [omega; omega]
    · rcases ha with ⟨h4, h5⟩ | rfl
      · exact (hapP a.toNat ⟨h4, by simp only [Hole.stop]; omega⟩).1 g hg hgm
      · have := hcan.hole g hg
        simp only [Hole.Mem, Hole.stop] at hgm this; omega
  · rw [hsucc]
    refine arr_push (N := R .x10) (l := pairsOf ws j) (Sa := sp + 192#64) hArr (Nat.mod_eq_zero_of_dvd hbP.2.1)
      (by omega) eA h22 ?_ (by omega)
    rw [hv]
  · exact FrameW.trans hF hFM hW
  · rw [setHalfword_al (by rw [eA8]; omega)]
    exact EnvH.static_setMem_stack (static_heap (static_heap hSt (by omega)) (by rw [eA8]; omega)) (by omega)
  · simp only [MachineState.code_setMem, MachineState.code_setHalfword, hcode]
  · rw [hlen1]; exact hct

set_option rv_sym.heap true in
/-- **The collect's loop** (labels 358 to 386, head 360): every word read, pushed where nonzero (growing the
buffer by `do_reserve_and_handle`), to the sort loop's entry (label 398) with `Hd` for pass 0. -/
theorem loopX_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needR : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp)
    (hres : Rv64mc.ProofF.Alloc.Hyps.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hstk : env.stackLimit.toNat + needR ≤ sp.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {E : List Hole} {base : Word} {ws : List Word} {R0 : Reg → Word} (hb : BlkAt env sp E M0 base ws)
    {h₀ : LHeap}
    (hstop : ∀ fr st r' m', r' .x10 = 2 → run (opsC (pairsOf ws ws.length).length) h₀.list (fun _ => none) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ R M, LpInvX env h₀ sp M0 E base ws R0 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 770, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LpInvX env h₀ sp M0 E base ws R0 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 720, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LpInvX env h₀ sp M0 E base ws R0) fun k R M hI ih => ?_
  have hp := F.hp
  have hL := F.hL
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  have htop := F.top
  have hal16 := F.al
  have hstk' := F.stk
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  obtain ⟨h2, h9, h8, h19', h24, h26, h25, j, cap, h, hjk, h11, h18, h2023, h21, hs0, hs1, hs2, hlen0, hlc, hc4,
    hc2, hA, hArr, hF, hSt, hcode, hct⟩ := id hI
  have hfit := hb.fit
  have hbl := hb.len
  have e176 : (sp + 176#64).toNat = sp.toNat + 176 := toNat_add_ofNat (by omega)
  have e184 : (sp + 184#64).toNat = sp.toNat + 184 := toNat_add_ofNat (by omega)
  have e88 : (sp + 88#64).toNat = sp.toNat + 88 := toNat_add_ofNat (by omega)
  have e56 : (sp + 56#64).toNat = sp.toNat + 56 := toNat_add_ofNat (by omega)
  have hx11 : R .x11 = base + BitVec.ofNat 64 (8 * j) :=
    BitVec.eq_of_toNat_eq (by rw [h11, toNat_add_ofNat (by omega)])
  have hlj := pairsOf_length_le ws j
  have hcapv : memNat M (sp + 176#64).toNat = cap := by
    rw [memNat_word rfl, hs0, BitVec.toNat_ofNat]; omega
  have hptrv : memNat M ((sp + 176#64).toNat + 8) = (R .x10).toNat := by
    rw [memNat_word (a := sp + 184#64) (by omega), hs1]
  have hjlt : ¬ R .x11 = R .x25 → j < ws.length := fun hn => by
    by_contra hj
    exact hn (BitVec.eq_of_toNat_eq (by omega))
  have hwd : ∀ hj : j < ws.length, M.getMem (R .x11) = ws[j] := fun hj => by rw [hx11]; exact hb.get hF hj
  have hd := hres F.hae h (⟨(R .x10).toNat, alignSize (16 * cap)⟩ :: E)
  rv_introT hI
  rv_symT hp stop [720, 736, 770] with [hL] using [hd]
  all_goals try first
    | exact hA.2.2.2.2.2.2
    | exact .inl ⟨by omega, by omega⟩
    | (intro b hb
       simp only [Alloc.Hyps.oldBlocks, Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10,
         reduceCtorEq, ite_false, hcapv, hptrv, show cap ≠ 0 by omega, List.mem_singleton] at hb
       rw [hb]; exact List.mem_cons_self ..)
    | exact hw.after hcode
    | exact hSt
    | exact hA.1.2.2.1
    | exact ⟨1, rfl⟩
  all_goals try (rw [hx11]; exact hb.win j (hjlt (by assumption)))
  -- the exit
  · have hjL : j = ws.length := by have := congrArg BitVec.toNat hc; rw [h11, h25] at this; omega
    subst hjL
    exact hx _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, h25, ws.length, cap, h, by omega, h11, h18, h2023, h21, hs0, hs1, hs2,
      hlen0, hlc, hc4, hc2, hA, hArr, hF, hSt, hcode, hct⟩
  -- a zero word
  · have hj := hjlt hc_1
    have hz : ws[j] = 0#64 := by rw [← hwd hj]; exact hc
    have hsucc := pairsOf_succ (ws := ws) hj
    simp only [hz, ite_true, List.append_nil] at hsucc
    refine ih (k - 1) _ _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, h25, j + 1, cap, h, by omega,
      by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega), h11]; omega, rfl,
      by simp only [Tactic.rf]; rw [sub_dec, h2023, add_ofNat], by rw [hsucc]; exact h21, hs0, hs1, hs2, ?_, ?_, hc4,
      ?_, hA, by rw [hsucc]; exact hArr, hF, hSt, hcode, by rw [hsucc]; exact hct⟩ <;> rw [hsucc] <;> assumption
  -- the growth's stop: no overflow, so the model's step fails
  · intro fr st r' m' hS hacc
    obtain ⟨h2', hov⟩ := hS
    simp only [Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10, Tactic.rf_get_x11,
      Tactic.rf_get_x12, Tactic.rf_get_x13, reduceCtorEq, ite_false] at hov
    have hj := hjlt hc_1
    have e21 : (R .x21).toNat = (pairsOf ws j).length := by rw [h21, BitVec.toNat_ofNat]; omega
    have hcl : (pairsOf ws j).length = cap := by
      have := congrArg BitVec.toNat (hc.trans hs0); rw [e21, BitVec.toNat_ofNat] at this; omega
    have hnc : max (max (2 * cap) ((pairsOf ws j).length + 1)) 4 = 2 * cap := by omega
    rw [hcapv, hptrv, e21, show (1#64 : Word).toNat = 1 from rfl, show (16#64 : Word).toNat = 16 from rfl, hnc]
      at hov
    rcases hov with hov | hov
    · unfold Alloc.Hyps.GrowOvf at hov; omega
    · have hm := pairsOf_length_mono (ws := ws) (show j + 1 ≤ ws.length by omega) le_rfl
      have hnz : ws[j] ≠ 0#64 := by rw [← hwd hj]; exact hc_2
      rw [pairsOf_succ hj] at hm
      simp only [hnz, ite_false, List.length_append, List.length_singleton] at hm
      refine hstop fr st r' m' h2' (opsC_none_mono (by omega) (ctr_grow_none hct hcl hc4 hov)) hacc
  -- a nonzero word, the buffer full: the grow, then the push
  · simp only [Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10,
      reduceCtorEq, ite_false] at hret1_16 hret1_17
    have hj := hjlt hc_1
    have e21 : (R .x21).toNat = (pairsOf ws j).length := by rw [h21, BitVec.toNat_ofNat]; omega
    have hcl : (pairsOf ws j).length = cap := by
      have := congrArg BitVec.toNat (hc.trans hs0); rw [e21, BitVec.toNat_ofNat] at this; omega
    have hnc : max (max (2 * cap) ((pairsOf ws j).length + 1)) 4 = 2 * cap := by omega
    rw [hcapv, hptrv, e21, show (1#64 : Word).toNat = 1 from rfl, show (16#64 : Word).toNat = 16 from rfl, hnc]
      at hret1_17
    rcases hgs : Alloc.Hyps.growStep h cap (R .x10).toNat (2 * cap) 8 16 with _ | ⟨q, h'⟩
    · simp only [hgs] at hret1_17
    simp only [hgs] at hret1_17
    have hct' := ctr_grow hct hcl hc4 hgs
    obtain ⟨hn1, hq, hAM, hcp⟩ := hret1_17
    have hold : (⟨(R .x10).toNat, alignSize (16 * cap)⟩ : Hole) ∈
        (⟨(R .x10).toNat, alignSize (16 * cap)⟩ :: E : List Hole) := List.mem_cons_self ..
    obtain ⟨hgo, -, hnot⟩ := Alloc.Hyps.growStep_post (own := [⟨(R .x10).toNat, alignSize (16 * cap)⟩])
      (τ := h.list.hi) hA.1 le_rfl ⟨1, rfl⟩ (fun b hb => by rw [List.mem_singleton.1 hb]; exact hold)
      (fun b hb => by simpa [Alloc.Hyps.oldBlocks, show cap ≠ 0 by omega] using hb) hgs
    simp only [Alloc.Hyps.growLive, show cap ≠ 0 by omega, ite_false] at hgo
    have hne : (⟨q, alignSize (16 * (2 * cap))⟩ : Hole) ≠ ⟨(R .x10).toNat, alignSize (16 * cap)⟩ :=
      fun e => hnot (e ▸ hold)
    rw [List.erase_cons_tail (by simpa using hne), List.erase_cons_head] at hgo
    have e184 : (m1.getMem (sp + 184#64)).toNat = q := by
      rw [← memNat_word (a := sp + 184#64) (x := (sp + 176#64).toNat + 8) (by omega)]; exact hq
    have hs0' : m1.getMem (sp + 176#64) = BitVec.ofNat 64 (2 * cap) := by
      apply BitVec.eq_of_toNat_eq
      rw [← memNat_word (a := sp + 176#64) rfl, hn1, BitVec.toNat_ofNat]; omega
    have hcanM := hA.1.2.2.1
    have hbP := hcanM.block _ hold
    have hcan' := hgo.2.2.1
    have hbQ := hcan'.block _ (List.mem_cons_self ..)
    simp only [Hole.stop] at hbP hbQ
    have hbot := hA.1.1
    have htp := hA.1.2.1
    have hbot' := hgo.1
    have htp' := hgo.2.1
    have hxa' : 16 * cap ≤ alignSize (16 * cap) := by
      unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
    have t8 : (8 : Word).toNat = 8 := rfl
    have hGW : ∀ a : Word, (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨ a = sp + 176#64 ∨
        a = sp + 176#64 + 8 ∨ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
        (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ E, ¬ b.Mem a.toNat) → Wr env sp E a := by
      rintro a (h3 | h3 | h3 | h3 | h3)
      · exact Or.inl h3
      · exact Or.inr (Or.inl ⟨by rw [h3]; omega, by rw [h3]; omega⟩)
      · have e8 : a.toNat = sp.toNat + 184 := by rw [h3, BitVec.toNat_add, e176, t8]; omega
        exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h3))
    have hFm : FrameW (Wr env sp E) M0 m1 := FrameW.trans hF hret1_14 fun a hw' => by
      simp only [Alloc.Hyps.GrowW, HeapW, MayWriteH, updReg_apply, Tactic.rf_get_x2, Tactic.rf_get_x10,
        reduceCtorEq, ite_false] at hw'
      refine hGW a ?_
      rcases hw' with h3 | (h3 | h3) | h3 | ⟨h3, h4, hp'⟩
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h4, fun b hb hbm => hp' ⟨b, List.mem_cons_of_mem _ hb, ?_, hbm⟩⟩)))
        simp only [Alloc.Hyps.oldBlocks, Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10,
          reduceCtorEq, ite_false, hcapv, hptrv, show cap ≠ 0 by omega, List.mem_singleton]
        intro e
        have hd' := (List.pairwise_cons.1 (List.pairwise_append.1 hcanM.disj).2.1).1 b hb
        rw [e] at hd'; simp only [Disj, Hole.stop, show (16#64 : Word).toNat = 16 from rfl] at hd'; omega
    have e192 : (sp + 192#64).toNat = sp.toNat + 192 := toNat_add_ofNat (by omega)
    have h192 : m1.getMem (sp + 192#64) = M.getMem (sp + 192#64) := hret1_14 _ fun hw' => by
      simp only [Alloc.Hyps.GrowW, HeapW, MayWriteH, updReg_apply, Tactic.rf_get_x2, Tactic.rf_get_x10,
        reduceCtorEq, ite_false] at hw'
      rcases hw' with h3 | (h3 | h3) | h3 | ⟨-, h3, -⟩
      · rw [e192] at h3; omega
      · have := congrArg BitVec.toNat h3; rw [e192, e176] at this; omega
      · have := congrArg BitVec.toNat h3; rw [e192, BitVec.toNat_add, e176, t8] at this; omega
      · rw [e192] at h3; omega
      · rw [e192] at h3; omega
    have hqN : m1.getMem (sp + 184#64) = BitVec.ofNat 64 q := by
      apply BitVec.eq_of_toNat_eq; rw [e184, BitVec.toNat_ofNat]; omega
    have hlen0' := hlen0
    refine pushX_ok F hw (j := j) (cap := 2 * cap) (h := h') (fun R' M' hL' => ih _ R' M' (by omega) hL') _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, h25, hj, by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega), h11]; omega,
        by simp only [Tactic.rf]; rw [sub_dec, h2023, add_ofNat], h21, hwd hj, by rw [← hwd hj]; exact hc_2,
        hs0', rfl, by rw [h192, hs2]; rfl, hlen0, by omega, by omega, by omega, ?_, ?_, hFm, hret1_15,
        by rw [hret1_18, hcode], by simp only [Tactic.rf_get_x10]; rw [e184]; exact hct'⟩
    · show AllocAt env.alloc m1 h' (⟨(m1.getMem (sp + 184#64)).toNat, alignSize (16 * (2 * cap))⟩ :: E)
      rw [e184]; exact ⟨hgo, hAM⟩
    show ArrayAt 16 PairAt m1 (m1.getMem (sp + 184#64)) (pairsOf ws j)
    rw [hqN]
    refine arrayAt_copy (P := R .x10) (by have := hbP.2.1; omega) (by rw [BitVec.toNat_ofNat]; omega) (by omega)
      (by rw [BitVec.toNat_ofNat]; omega) hArr fun k hk => ?_
    have := hcp k (by omega)
    rw [add_ofNat, show R .x10 + BitVec.ofNat 64 k = BitVec.ofNat 64 ((R .x10).toNat + k) by
      rw [← add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
    exact this
  -- a nonzero word, room in the buffer: the push
  · have hj := hjlt hc_1
    have e21 : (R .x21).toNat = (pairsOf ws j).length := by rw [h21, BitVec.toNat_ofNat]; omega
    have hcl : (pairsOf ws j).length ≠ cap := fun e => hc (by rw [hs0, h21, e])
    refine pushX_ok F hw (j := j) (cap := cap) (h := h) (fun R' M' hL' => ih _ R' M' (by omega) hL') _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, h25, hj, by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega), h11]; omega,
        by simp only [Tactic.rf]; rw [sub_dec, h2023, add_ofNat], h21, hwd hj, by rw [← hwd hj]; exact hc_2,
        hs0, hs1, hs2, hlen0, by omega, hc4, hc2, hA, hArr, hF, hSt, hcode, ctr_nogrow hct hcl⟩


theorem ctr_first {h h' : LHeap} {q : Nat} (hg : galloc h 64 8 = some (q, h')) : CTr h 1 4 q h' := by
  obtain ⟨pk, hr⟩ := run_first hg
  exact ⟨rfl, _, pk, hr, Function.update_self .., fun k hk => by rw [Function.update_of_ne hk]⟩

set_option rv_sym.heap true in
/-- **The first push** (labels 345 to 359): `Vec::with_capacity(4)` (`__rust_alloc(64, 8)`), the first pair stored,
the header in the result slots, to the loop's head. -/
theorem firstX_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needA : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp)
    (hra : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx needA)
    (hstkA : env.stackLimit.toNat + needA ≤ sp.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {E : List Hole} {base : Word} {ws : List Word} {R0 : Reg → Word} {h : LHeap}
    (hA : AllocAt env.alloc M0 h E) (hSt0 : env.Static M0)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → run (opsC (pairsOf ws ws.length).length) h.list (fun _ => none) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ k R M, LpInvX env h sp M0 E base ws R0 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 720, ret, top⟩ :: rest, R, M⟩) :
    ∀ R, Found base ws R0 R → R0 .x2 = sp → R0 .x9 = BitVec.ofNat 64 env.alloc.heap →
      (R0 .x25).toNat = base.toNat + 8 * ws.length →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 690, ret, top⟩ :: rest, R, M0⟩ := by
  intro R hI r2 r9 r25
  have hp := F.hp
  have hL := F.hL
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  have htop := F.top
  have hal16 := F.al
  have hstk := F.stk
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  have I := img_of F.hae
  have hheap := I.heap
  have hstat := I.stat
  have ha := hra F.hae h E
  obtain ⟨⟨k2, k9, k19, k24, k25, k26⟩, f, hf, h8, hwf, h18, h20, hz⟩ := id hI
  have hR : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = ws[f] ∧ R .x20 = BitVec.ofNat 64 f :=
    ⟨k2.trans r2, k9.trans r9, h8, h20⟩
  have t64 : (64#64 : Word).toNat = 64 := rfl
  have t8' : (8#64 : Word).toNat = 8 := rfl
  have e176 : (sp + 176#64).toNat = sp.toNat + 176 := toNat_add_ofNat (by omega)
  have e184 : (sp + 184#64).toNat = sp.toNat + 184 := toNat_add_ofNat (by omega)
  have e192 : (sp + 192#64).toNat = sp.toNat + 192 := toNat_add_ofNat (by omega)
  have h1m : 1 ≤ (pairsOf ws ws.length).length := by
    have := pairsOf_length_mono (ws := ws) (show f + 1 ≤ ws.length by omega) le_rfl
    rw [pairsOf_succ hf, pairsOf_zeros f hz] at this; simpa [hwf] using this
  have hstop' : ∀ fr st r' m', Alloc.Hyps.RustAllocStop h (updReg (Tactic.rf (R .x0) (R .x1) (R .x2) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) 64#64 8#64 (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17)
      (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29)
      (R .x30) (R .x31)) .x1 0#64) M0 r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩ :=
    fun fr st r' m' hS ha => hstop fr st r' m' hS.1 (opsC_none_mono h1m (run_first_none hS.2)) ha
  rcases hg : galloc h 64 8 with _ | ⟨q, h'⟩
  · rv_introT hR
    rv_symT hp stop [720] with [hL] using [ha]
    all_goals try first
      | exact hSt0
      | exact hA.1.2.2.1
      | exact hA.2.2.2.2.2.2
      | exact ⟨1, rfl⟩
    all_goals (exfalso; simp only [t64, t8', hg] at hret1_16)
  obtain ⟨hgo, -, hnot⟩ := ghost_alloc_fresh (own := []) hA.1 le_rfl ⟨1, rfl⟩ (by exact hg)
  have ha64 : alignSize 64 = 64 := by decide
  rw [ha64] at hgo hnot
  have hcq := hgo.2.2.1
  have hbQ := hcq.block _ (List.mem_cons_self ..)
  simp only [Hole.stop] at hbQ
  have hb' := hgo.1
  have ht' := hgo.2.1
  have hQin : InHeap env q 64 := ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd hbQ.2.1⟩
  rv_introT hR
  rv_symT hp stop [720] with [hL] using [ha]
  all_goals try first
    | exact hSt0
    | exact hA.1.2.2.1
    | exact hA.2.2.2.2.2.2
    | exact ⟨1, rfl⟩
  all_goals simp only [t64, t8', hg] at hret1_16
  all_goals try first
    | exact win_blk hw hQin (o := 0) (by rw [hret1_16.1, Nat.add_zero]) (by omega)
    | (rw [hret1_16.1]; omega)
    | exact noCode_blk hw (by simp only [MachineState.code_setMem, MachineState.code_setHalfword, *]) hQin
        (o := 0) (by rw [hret1_16.1, Nat.add_zero]) (by omega) (by omega)
    | exact win_blk hw hQin (o := 8) (by rw [toNat_add_ofNat (by rw [hret1_16.1]; omega), hret1_16.1])
        (by omega)
    | (rw [toNat_add_ofNat (by rw [hret1_16.1]; omega), hret1_16.1]; omega)
    | exact noCode_blk hw (by simp only [MachineState.code_setMem, MachineState.code_setHalfword, *]) hQin
        (o := 8) (by rw [toNat_add_ofNat (by rw [hret1_16.1]; omega), hret1_16.1]) (by omega) (by omega)
    | exact (hw.after (by simp only [MachineState.code_setMem, MachineState.code_setHalfword, *])).noCodeAt
        (hw.stackObj (by omega) (by omega)) (by omega)
  obtain ⟨hq, hAM⟩ := hret1_16
  rv_symT hp stop [720] with [hL]
  have hps : pairsOf ws (f + 1) = [(ws[f], BitVec.ofNat 16 f)] := by
    rw [pairsOf_succ hf, pairsOf_zeros f hz]; simp [hwf]
  have eq8 : (r1 .x10 + 8#64).toNat = q + 8 := by rw [toNat_add_ofNat (by rw [hq]; omega), hq]
  have hFS : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + 64) ∨ a = sp + 176#64 ∨ a = sp + 184#64 ∨
      a = sp + 192#64) m1 (((((m1.setMem (r1 .x10) ws[f]).setHalfword (r1 .x10 + 8#64)
        (BitVec.truncate 16 (BitVec.ofNat 64 f))).setMem (sp + 176#64) 4#64).setMem (sp + 184#64) (r1 .x10)).setMem
        (sp + 192#64) 1#64) := by
    rw [setHalfword_al (by rw [eq8]; omega)]
    exact (((((FrameW.refl _ _).setMem (Or.inl ⟨by omega, by omega⟩)).setMem
      (Or.inl ⟨by rw [eq8]; omega, by rw [eq8]; omega⟩)).setMem (Or.inr (Or.inl rfl))).setMem
      (Or.inr (Or.inr (Or.inl rfl)))).setMem (Or.inr (Or.inr (Or.inr rfl)))
  have hstk3 : ∀ a : Word, (a = sp + 176#64 ∨ a = sp + 184#64 ∨ a = sp + 192#64) →
      sp.toNat + 176 ≤ a.toNat ∧ a.toNat < sp.toNat + 200 := by
    rintro a (rfl | rfl | rfl) <;> omega
  have hapq := fun z (hz' : (⟨q, 64⟩ : Hole).Mem z) => canon_apart hcq hz'
  refine hx (ws.length - (f + 1)) _ _ ⟨rfl, rfl, rfl, k19, k24, k26, by rw [k25]; exact r25, f + 1, 4, h',
    by omega, by simp only [Tactic.rf]; exact h18, rfl, by simp only [Tactic.rf]; rw [BitVec.sub_zero, add_ofNat],
    by rw [hps]; rfl, ?_, ?_, MachineState.getMem_setMem_eq, by rw [hps]; simp, by rw [hps]; simp, le_refl _,
    by rw [hps]; simp, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]; rfl
  · show AllocAt env.alloc _ h' (⟨(r1 .x10).toNat, alignSize (16 * 4)⟩ :: E)
    rw [hq, show alignSize (16 * 4) = 64 by decide]
    refine allocAt_keep' ⟨hgo, hAM⟩ hFS fun a ha => ⟨fun h3 => ?_, fun g hg' hgm => ?_⟩
    · rcases ha with ⟨h4, h5⟩ | ha
      · omega
      · have := hstk3 a ha; omega
    · rcases ha with ⟨h4, h5⟩ | ha
      · exact (hapq a.toNat ⟨h4, by simp only [Hole.stop]; omega⟩).1 g hg' hgm
      · have := hstk3 a ha; have h6 := hcq.hole g hg'
        simp only [Hole.Mem, Hole.stop] at hgm h6; omega
  · show ArrayAt 16 PairAt _ (r1 .x10) (pairsOf ws (f + 1))
    rw [hps]
    have h3 := arr_push (M := m1) (N := r1 .x10) (A := r1 .x10) (Sa := sp + 176#64) (w := 4#64)
      (it := ws[f]) (h := BitVec.truncate 16 (BitVec.ofNat 64 f)) (l := []) (x := (ws[f], BitVec.ofNat 16 f))
      (fun k hk => absurd hk (by simp)) (by rw [hq]; omega) (by rw [hq]; simp; omega) (by simp) rfl
      (trunc_ofNat f) (by rw [hq]; simp only [List.length_nil]; omega)
    exact arrayAt_keep (by rw [hq]; omega) (by rw [hq]; simp; omega) h3 fun z h4 h5 => by
      simp only [List.length_singleton] at h5
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hq] at h4 h5; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hq] at h4 h5; omega))]
  · refine FrameW.trans (FrameW.trans (FrameW.refl _ _) hret1_14 fun a hw' => ?_) hFS fun a ha => ?_
    · simp only [HeapW, MayWriteH, updReg_apply, Tactic.rf_get_x2, reduceCtorEq, ite_false] at hw'
      rcases hw' with h3 | h3 | h3 | ⟨h3, h4, hp'⟩
      · exact Or.inl h3
      · exact h3.elim
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨h3, h4, fun b hb hbm => hp' ⟨b, hb, by simp, hbm⟩⟩))
    · rcases ha with ⟨h4, h5⟩ | ha
      · refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
        exact (hapq a.toNat ⟨h4, by simp only [Hole.stop]; omega⟩).2 b hb hbm
      · have := hstk3 a ha; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · rw [setHalfword_al (by rw [eq8]; omega)]
    exact EnvH.static_setMem_stack (EnvH.static_setMem_stack (EnvH.static_setMem_stack
      (static_heap (static_heap hret1_15 (by rw [hq]; omega)) (by rw [eq8]; omega)) (by omega)) (by omega))
      (by omega)
  · simp only [MachineState.code_setMem, MachineState.code_setHalfword, hret1_17]
  · simp only [Tactic.rf_get_x10]; rw [hps, hq]; exact ctr_first hg


set_option rv_sym.heap true in
/-- **The collect's exit** (labels 385 to 393): the header read back, `L` and the words left stored in the frame,
to the sort loop's entry (label 398) with `HdC`. -/
theorem tailX_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0) {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole}
    {h₀ : LHeap} {R0 : Reg → Word} (hi : ib < (chunksW 16384 ws).length) (hI0 : InputAt env sp E M0 base ws)
    (hFr : Fr sp res ws bp M0) (hLS : LoopSlots sp base ws ib M0) (h19 : R0 .x19 = 2056#64)
    (h24 : R0 .x24 = BitVec.ofNat 64 (ws.length - 16384 * ib)) (h26 : R0 .x26 = BitVec.ofNat 64 (blk ws ib).length)
    (hx : ∀ c h R M, HdC env sp res base bp ws ib E h₀ M0 c h R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LpInvX env h₀ sp M0 E (baseAt base ib) (blk ws ib) R0 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 770, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  have htop := F.top
  have hal16 := F.al
  have hstk' := F.stk
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  obtain ⟨h2, h9, h8, h19', h24', h26', h25, j, cap, h, hjk, h11, h18, h2023, h21, hs0, hs1, hs2, hlen0, hlc, hc4,
    hc2, hA, hArr, hF, hSt, hcode, hct⟩ := id hI
  obtain ⟨hL0, hL1, hL2⟩ := blk_pos hi
  have hlj := pairsOf_length_le (blk ws ib) j
  have hfit := hI0.fit
  have e88 : (sp + 88#64).toNat = sp.toNat + 88 := toNat_add_ofNat (by omega)
  have e56 : (sp + 56#64).toNat = sp.toNat + 56 := toNat_add_ofNat (by omega)
  have hsl' : env.stackLimit.toNat ≤ sp.toNat := by omega
  rv_introT hI
  rv_symT hp stop [796] with [hL]
  all_goals try first
    | exact (hw.after (by simp only [MachineState.code_setMem, *])).noCodeAt
        (hw.stackObj (by omega) (by omega)) (by omega)
  have hjL : j = (blk ws ib).length := by omega
  subst hjL
  set M' := (M.setMem (sp + 88#64) (R0 .x26)).setMem (sp + 56#64) (R0 .x24 - R0 .x26) with hM'
  have hFS : FrameW (fun a => a = sp + 88#64 ∨ a = sp + 56#64) M M' :=
    ((FrameW.refl _ _).setMem (Or.inl rfl)).setMem (Or.inr rfl)
  have hst : ∀ a : Word, (a = sp + 88#64 ∨ a = sp + 56#64) → sp.toNat + 56 ≤ a.toNat ∧ a.toNat < sp.toNat + 96 := by
    rintro a (rfl | rfl)
    · rw [e88]; omega
    · rw [e56]; omega
  have hcanM := hA.1.2.2.1
  have hbP := hcanM.block _ (List.mem_cons_self ..)
  simp only [Hole.stop] at hbP
  have htp := hA.1.2.1
  have hxa : 16 * cap ≤ alignSize (16 * cap) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hA' : AllocAt env.alloc M' h (⟨(R .x10).toNat, alignSize (16 * cap)⟩ :: E) :=
    allocAt_keep' hA hFS fun a ha => ⟨fun h3 => by have := hst a ha; omega, fun g hg hgm => by
      have h5 := hst a ha; have h6 := hcanM.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm h6; omega⟩
  have hFW : FrameW (WrN env sp E) M0 M' :=
    (hF.mono fun a h => wr_wrN hsl' h).trans hFS fun a ha => by
      have := hst a ha; exact .inl ⟨by omega, by omega⟩
  have hkl : ∀ o, o < 0x80 → o ≠ 0x58 → o ≠ 0x38 →
      M'.getMem (sp + BitVec.ofNat 64 o) = M0.getMem (sp + BitVec.ofNat 64 o) := by
    intro o ho h1 h2'
    have e : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := toNat_add_ofNat (by omega)
    rw [hFS _ (by rintro (h3 | h3) <;> have := congrArg BitVec.toNat h3 <;> rw [e] at this <;>
      [rw [e88] at this; rw [e56] at this] <;> omega)]
    exact hF _ fun hw' => by rcases hw' with h3 | h3 | h3 | h3 <;> rw [e] at h3 <;> omega
  have h58 : M'.getMem (sp + 88#64) = R0 .x26 := by
    rw [hM', MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e88, e56]; omega)),
      MachineState.getMem_setMem_eq]
  have h38 : M'.getMem (sp + 56#64) = R0 .x24 - R0 .x26 := MachineState.getMem_setMem_eq
  have hsub : R0 .x24 - R0 .x26 = BitVec.ofNat 64 (ws.length - 16384 * ib - (blk ws ib).length) := by
    rw [h24, h26, sub_ofNat' (by omega) (by omega)]
  have hslots : Slots sp res base bp ws ib M' := by
    obtain ⟨l40, l30, l50⟩ := hLS
    refine ⟨hFr.keep (by omega) (by omega) fun o ho => hkl o ?_ ?_ ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    · rw [hkl 0x40 (by norm_num) (by norm_num) (by norm_num)]; exact l40
    · rw [hkl 0x30 (by norm_num) (by norm_num) (by norm_num)]; exact l30
    · rw [hkl 0x50 (by norm_num) (by norm_num) (by norm_num)]; exact l50
    · exact h38.trans hsub
    · exact h58.trans h26
  refine hx cap h _ _ ⟨⟨rfl, rfl, rfl, by rw [h21]; rfl, h19, h21, rfl, hs0, ?_, ?_, hlen0, hlc, by omega, by omega,
    FrameW.refl _ _, ?_, rfl⟩, ?_, hslots, hI0.keep (fun b hb => hb) hFW, hFW, ?_⟩
  · show AllocAt env.alloc _ h (⟨(M.getMem (sp + 184#64)).toNat, _⟩ :: E)
    rw [hs1]; exact hA'
  · show ArrayAt 16 PairAt _ (M.getMem (sp + 184#64)) _
    rw [hs1]
    exact arrayAt_keep (Nat.mod_eq_zero_of_dvd hbP.2.1) (by omega) hArr fun z h3 h4 =>
      hFS z fun hz => by have := hst z hz; omega
  · exact EnvH.static_setMem_stack (EnvH.static_setMem_stack hSt (by omega)) (by omega)
  · show CTr h₀ _ cap (M.getMem (sp + 184#64)).toNat h
    rw [hs1]; exact hct
  · simp only [hM', MachineState.code_setMem, hcode]

set_option rv_sym.heap true in
/-- **Every word zero** (labels 387 to 393): `L` and the words left stored in the frame, nothing allocated, to the
idle passes' entry (label 398) with `HdZ` for pass 0. -/
theorem zeroX_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0) {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole}
    {h₀ : LHeap} {R0 : Reg → Word} (hi : ib < (chunksW 16384 ws).length) (hI0 : InputAt env sp E M0 base ws)
    (hFr : Fr sp res ws bp M0) (hLS : LoopSlots sp base ws ib M0) (hA : AllocAt env.alloc M0 h₀ E)
    (hSt : env.Static M0) (h2 : R0 .x2 = sp) (h9 : R0 .x9 = BitVec.ofNat 64 env.alloc.heap)
    (h19 : R0 .x19 = 2056#64) (h22 : R0 .x22 = 8#64)
    (h24 : R0 .x24 = BitVec.ofNat 64 (ws.length - 16384 * ib)) (h26 : R0 .x26 = BitVec.ofNat 64 (blk ws ib).length)
    (hz : ∀ R M, HdZ env sp res base bp ws ib E h₀ M0 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩) :
    ∀ R, AllZeroX (blk ws ib) R0 R → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 774, ret, top⟩ :: rest, R, M0⟩ := by
  intro R hI
  have hp := F.hp
  have hL := F.hL
  have htop := F.top
  have hal16 := F.al
  have hstk' := F.stk
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  have hlay := env.layout
  have hle := hw.heapEnd_le
  obtain ⟨⟨⟨k2, k9, k19, k24, k25, k26⟩, k21, k27, hall⟩, k22, k8⟩ := id hI
  obtain ⟨hL0, hL1, hL2⟩ := blk_pos hi
  have hfit := hI0.fit
  have e88 : (sp + 88#64).toNat = sp.toNat + 88 := toNat_add_ofNat (by omega)
  have e56 : (sp + 56#64).toNat = sp.toNat + 56 := toNat_add_ofNat (by omega)
  have hI' : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
      R .x19 = 2056#64 ∧ R .x21 = 0#64 ∧ R .x22 = 8#64 ∧ R .x24 = BitVec.ofNat 64 (ws.length - 16384 * ib) ∧
      R .x26 = BitVec.ofNat 64 (blk ws ib).length ∧ R .x27 = 0#64 :=
    ⟨k2.trans h2, k9.trans h9, by rw [k8, h9], k19.trans h19, k21, k22.trans h22, k24.trans h24, k26.trans h26, k27⟩
  rv_introT hI'
  rv_symT hp stop [796] with [hL]
  all_goals try first
    | exact (hw.after (by simp only [MachineState.code_setMem, *])).noCodeAt
        (hw.stackObj (by omega) (by omega)) (by omega)
  set M' := MachineState.setMem (M0.setMem (sp + 88#64) (BitVec.ofNat 64 (blk ws ib).length)) (sp + 56#64)
    (BitVec.ofNat 64 (ws.length - 16384 * ib) - BitVec.ofNat 64 (blk ws ib).length) with hM'
  have hFS : FrameW (fun a => a = sp + 88#64 ∨ a = sp + 56#64) M0 M' :=
    ((FrameW.refl _ _).setMem (Or.inl rfl)).setMem (Or.inr rfl)
  have hst : ∀ a : Word, (a = sp + 88#64 ∨ a = sp + 56#64) → sp.toNat + 56 ≤ a.toNat ∧ a.toNat < sp.toNat + 96 := by
    rintro a (rfl | rfl)
    · rw [e88]; omega
    · rw [e56]; omega
  have hFW : FrameW (WrN env sp E) M0 M' :=
    hFS.mono fun a ha => by have := hst a ha; exact .inl ⟨by omega, by omega⟩
  have hkl : ∀ o, o < 0x80 → o ≠ 0x58 → o ≠ 0x38 →
      M'.getMem (sp + BitVec.ofNat 64 o) = M0.getMem (sp + BitVec.ofNat 64 o) := by
    intro o ho h1 h2'
    have e : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := toNat_add_ofNat (by omega)
    exact hFS _ (by rintro (h3 | h3) <;> have := congrArg BitVec.toNat h3 <;> rw [e] at this <;>
      [rw [e88] at this; rw [e56] at this] <;> omega)
  have h58 : M'.getMem (sp + 88#64) = BitVec.ofNat 64 (blk ws ib).length := by
    rw [hM', MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e88, e56]; omega)),
      MachineState.getMem_setMem_eq]
  have h38 : M'.getMem (sp + 56#64) =
      BitVec.ofNat 64 (ws.length - 16384 * ib) - BitVec.ofNat 64 (blk ws ib).length := MachineState.getMem_setMem_eq
  have hsub : BitVec.ofNat 64 (ws.length - 16384 * ib) - BitVec.ofNat 64 (blk ws ib).length =
      BitVec.ofNat 64 (ws.length - 16384 * ib - (blk ws ib).length) := sub_ofNat' (by omega) (by omega)
  have hslots : Slots sp res base bp ws ib M' := by
    obtain ⟨l40, l30, l50⟩ := hLS
    refine ⟨hFr.keep (by omega) (by omega) fun o ho => hkl o ?_ ?_ ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    · rw [hkl 0x40 (by norm_num) (by norm_num) (by norm_num)]; exact l40
    · rw [hkl 0x30 (by norm_num) (by norm_num) (by norm_num)]; exact l30
    · rw [hkl 0x50 (by norm_num) (by norm_num) (by norm_num)]; exact l50
    · exact h38.trans hsub
    · exact h58
  have hcnt : (blk ws ib).countP (· != 0) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem ha
    have := hall g hg
    rw [List.getElem?_eq_getElem hg, Option.some.injEq] at this
    simp [this]
  have hA' : AllocAt env.alloc M' ⟨h₀.list, h₀.used⟩ E :=
    allocAt_keep hA hFS fun a ha => by have := hst a ha; constructor <;> omega
  obtain ⟨hsl2, hlo2⟩ := hslots
  refine hz _ _ ?_
  refine ⟨hcnt, by norm_num, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlo2, hsl2,
    hI0.keep (fun b hb => hb) hFW, h₀.list, h₀.list.hi, h₀.used, rfl, hA', hFW, ?_, ?_⟩
  · exact EnvH.static_setMem_stack (EnvH.static_setMem_stack hSt (by omega)) (by omega)
  · simp only [hM', MachineState.code_setMem]

set_option rv_sym.heap true in
/-- **`group_by_word`'s `Filter` collect** (labels 327 to 393), from a block's entry: the run reaches the sort loop's
entry (label 398) with `HdC` (the pilot's `Hd` for pass 0 on the block's pairs, the trace `opsC m` exact), or, every
word zero, the idle passes' entry with `HdZ` for pass 0; it stops (`a0 = 2`) only where `opsC m` is `none`. -/
theorem collectX_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}
    {needS needC needD needA needR : Nat} {sp : Word} (F : Fx env p i L needS needC needD sp)
    (hra : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx needA)
    (hres : Rv64mc.ProofF.Alloc.Hyps.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hstkA : env.stackLimit.toNat + needA ≤ sp.toNat) (hstkR : env.stackLimit.toNat + needR ≤ sp.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap}
    (hstop : ∀ fr st r' m', r' .x10 = 2 →
      run (opsC (wordPairs (blk ws ib)).length) h₀.list (fun _ => none) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ c h R M, HdC env sp res base bp ws ib E h₀ M0 c h R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩)
    (hz : ∀ R M, HdZ env sp res base bp ws ib E h₀ M0 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩) :
    ∀ R, BlkIn env sp res base bp ws ib E h₀ R M0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 654, ret, top⟩ :: rest, R, M0⟩ := by
  intro R hI
  have hp := F.hp
  have hL := F.hL
  have hsl : env.stackLimit.toNat ≤ sp.toNat := by have := F.stk; omega
  obtain ⟨hib, h2, h9, h8, h19, h21, h22, h23, h24, h11, h27, h25, hLS, hFr, hIn, hA, hSt⟩ := id hI
  have hb := blkAt_of_inputAt hIn hib hsl
  have hfit := hb.fit
  have hlen := hb.len
  obtain ⟨hL0, hL1, hL2⟩ := blk_pos hib
  have hfit' := hIn.fit
  have h24' : R .x24 ≠ 0#64 := by
    rw [h24]; intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp only [BitVec.toNat_zero] at this; omega
  have hstop' : ∀ fr st r' m', r' .x10 = 2 →
      run (opsC (pairsOf (blk ws ib) (blk ws ib).length).length) h₀.list (fun _ => none) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩ := fun fr st r' m' h2' hn ha =>
    hstop fr st r' m' h2' (by rw [← pairsOf_wordPairs]; exact hn) ha
  have hI' : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x19 = 2056#64 ∧ R .x21 = baseAt base ib ∧
      R .x22 = 8#64 ∧ R .x24 = BitVec.ofNat 64 (ws.length - 16384 * ib) ∧
      R .x11 = BitVec.ofNat 64 (blk ws ib).length ∧ R .x27 = BitVec.ofNat 64 (8 * (blk ws ib).length) :=
    ⟨h2, h9, h19, h21, h22, h24, h11, h27⟩
  rv_introT hI'
  rv_symT hp stop [664, 684] with [hL]
  · exact absurd hc (h24 ▸ h24')
  · refine scanX_ok hp hL hb (R0 := _) (fun R1 hf => ?_) (fun R1 hz' => ?_) ((blk ws ib).length - 1) _ M0
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, 0, by omega,
        by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)], rfl,
        by simp only [Tactic.rf]; congr 1; omega, fun g hg => absurd hg (by omega)⟩, rfl⟩
    · exact firstX_ok F hra hstkA hw hA hSt hstop'
        (loopX_ok F hres hstkR hw hb hstop' (tailX_ok F hw hib hIn hFr hLS rfl rfl rfl hx)) R1 hf rfl rfl h25
    · exact zeroX_ok F hw hib hIn hFr hLS hA hSt rfl rfl rfl rfl rfl rfl hz R1 hz'

end Rv64mc.ProofF.BytecodeNew.Grp

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.scanX_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.scanX_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.pushX_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.pushX_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.loopX_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.loopX_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.firstX_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.firstX_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.tailX_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.tailX_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.zeroX_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.zeroX_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.collectX_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.collectX_ok
