/-
  Rv64mcFaithful.ProofF.BytecodeNew.Collect

  **`group_by_word`'s `Filter` collect** in `Bytecode::new` (labels 327 to 393): the block's nonzero words with their
  positions, `(u64, u16)` pairs of 16 bytes, collected into a `Vec` (`SpecFromIterNested`: the first item, then
  `with_capacity(4)`, then a push per item, `do_reserve_and_handle` where the buffer is full), to the sort loop's
  entry (label 398) with `Hd` for pass 0.

  * `scan_ok` (labels 332 to 337): the search for the first nonzero word (`Found`), or every word zero (`AllZero`,
    label 387, nothing allocated: the `m = 0` path, left to the caller).
  * `first_ok` (labels 345 to 359): `__rust_alloc(64, 8)` (`Hyps.RustAllocSpecT`, exact: the model's `galloc`), the
    first pair stored, the header in the result slots.
  * `loop_ok` (head 360): each word read; a zero skipped, a nonzero one pushed (`push_ok`, label 368), growing the
    buffer first where it is full (`Hyps.DoReserveSpecT`, exact: the model's `growStep` to twice the capacity). At the
    end the header is read back and the run reaches label 398 with `Hd` on `pairsOf ws ws.length` (the Model's
    `groupByWordRust` pairs, `pairsOf_all`), the buffer `⟨ptr, alignSize (16 cap)⟩` in use besides `E`.
  * `collect_ok`: the three composed from the entry (`CEntry`).

  The block's words lie outside the region's write set (`BlkAt`); the stores of labels 389 and 391 into the
  function's frame are the collect's frame's addition (`Wc`). The heap's post is exact at each allocator call
  (`galloc`, `growStep`); the trace as a whole is `HeapPost`'s live set `ptr :: E`, not `blockMembersT`'s `pushOps`.
  The run stops (`a0 = 2`) only inside `__rust_alloc` or `do_reserve_and_handle`.

  ## Main definitions

  * `pairsOf`, `BlkAt`, `ScanInv`, `Found`, `AllZero`, `LpInv`, `PushSt`, `Wc`, `CEntry`

  ## Main results

  * `pairsOf_succ`, `pairsOf_zeros`, `arr_push`, `scan_ok`, `push_ok`, `loop_ok`, `first_ok`, `collect_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Sort

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Bytecode.StartsB (add_ofNat)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The pairs of the first `j` words: `group_by_word`'s `Filter` collect (`groupByWordRust`'s first line). -/
def pairsOf (ws : List Word) (j : Nat) : List (Word × BitVec 16) :=
  ((ws.take j).zipIdx.filter fun wp => wp.1 != 0).map fun wp => (wp.1, BitVec.ofNat 16 wp.2)

theorem pairsOf_succ {ws : List Word} {j : Nat} (hj : j < ws.length) :
    pairsOf ws (j + 1) = pairsOf ws j ++ if ws[j] = 0#64 then [] else [(ws[j], BitVec.ofNat 16 j)] := by
  unfold pairsOf
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.zipIdx_append,
    List.filter_append, List.map_append, List.length_take, Nat.min_eq_left (by omega)]
  by_cases h : ws[j] = 0#64 <;> simp [h]

theorem pairsOf_zero (ws : List Word) : pairsOf ws 0 = [] := by simp [pairsOf]

theorem pairsOf_all (ws : List Word) :
    pairsOf ws ws.length = (ws.zipIdx.filter fun wp => wp.1 != 0).map fun wp => (wp.1, BitVec.ofNat 16 wp.2) := by
  simp [pairsOf]

theorem pairsOf_length_le (ws : List Word) (j : Nat) : (pairsOf ws j).length ≤ j := by
  unfold pairsOf
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- **A block's words** `ws` at `base`, 8-aligned, in a window, outside the region's write set: the region reads
them from any memory its frame relates to the entry's. -/
structure BlkAt (env : EnvH) (sp : Word) (E : List Hole) (M0 : MachineState) (base : Word) (ws : List Word) :
    Prop where
  al : base.toNat % 8 = 0
  len : 0 < ws.length ∧ ws.length ≤ 16384
  fit : base.toNat + 8 * ws.length + 8 < 2 ^ 64
  win : ∀ k < ws.length, inWindow (base + BitVec.ofNat 64 (8 * k)) 8 = true
  val : ∀ k (hk : k < ws.length), M0.getMem (base + BitVec.ofNat 64 (8 * k)) = ws[k]
  prot : ∀ a : Word, base.toNat ≤ a.toNat → a.toNat < base.toNat + 8 * ws.length → ¬ Wr env sp E a

/-- A word of the block, in a memory the frame relates to the entry's. -/
theorem BlkAt.get {env : EnvH} {sp : Word} {E : List Hole} {M0 M : MachineState} {base : Word} {ws : List Word}
    (hb : BlkAt env sp E M0 base ws) (hF : FrameW (Wr env sp E) M0 M) {k : Nat} (hk : k < ws.length) :
    M.getMem (base + BitVec.ofNat 64 (8 * k)) = ws[k] := by
  have hfit := hb.fit
  have e : (base + BitVec.ofNat 64 (8 * k)).toNat = base.toNat + 8 * k := toNat_add_ofNat (by omega)
  rw [hF _ (hb.prot (base + BitVec.ofNat 64 (8 * k)) (by omega) (by omega))]
  exact hb.val k hk

/-- The scan for the first nonzero word's head (label 332): words below `f` zero. -/
def ScanInv (M0 : MachineState) (base : Word) (ws : List Word) (R0 : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = R0 .x2 ∧ R .x9 = R0 .x9 ∧ R .x19 = R0 .x19 ∧ R .x21 = R0 .x21 ∧ R .x24 = R0 .x24 ∧
    R .x25 = R0 .x25 ∧ R .x26 = R0 .x26 ∧ M = M0 ∧
    ∃ f, f + k + 1 = ws.length ∧ (R .x18).toNat = base.toNat + 8 * (f + 1) ∧ R .x20 = BitVec.ofNat 64 f ∧
      R .x10 = BitVec.ofNat 64 (8 * (k + 1)) ∧ ∀ g < f, ws[g]? = some 0#64

/-- The scan's exits' registers: those kept from its entry. -/
def ScanKeep (R0 R : Reg → Word) : Prop :=
  R .x2 = R0 .x2 ∧ R .x9 = R0 .x9 ∧ R .x19 = R0 .x19 ∧ R .x24 = R0 .x24 ∧ R .x25 = R0 .x25 ∧ R .x26 = R0 .x26

/-- The first nonzero word found (label 345): word `f`, the words below it zero. -/
def Found (base : Word) (ws : List Word) (R0 : Reg → Word) (R : Reg → Word) : Prop :=
  ScanKeep R0 R ∧ ∃ f, ∃ hf : f < ws.length, R .x8 = ws[f] ∧ ws[f] ≠ 0#64 ∧
    (R .x18).toNat = base.toNat + 8 * (f + 1) ∧ R .x20 = BitVec.ofNat 64 f ∧ ∀ g < f, ws[g]? = some 0#64

/-- Every word zero (label 387, no pair, nothing allocated). -/
def AllZero (ws : List Word) (R0 : Reg → Word) (R : Reg → Word) : Prop :=
  ScanKeep R0 R ∧ R .x21 = 0#64 ∧ R .x27 = 0#64 ∧ ∀ g < ws.length, ws[g]? = some 0#64

set_option rv_sym.heap true in
/-- **The scan for the first nonzero word** (labels 332 to 337). -/
theorem scan_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {sp : Word} {M0 : MachineState}
    {E : List Hole} {base : Word} {ws : List Word} {R0 : Reg → Word} (hb : BlkAt env sp E M0 base ws)
    (hfd : ∀ R, Found base ws R0 R → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 690, ret, top⟩ :: rest, R, M0⟩)
    (hzr : ∀ R, AllZero ws R0 R → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 774, ret, top⟩ :: rest, R, M0⟩) :
    ∀ k R M, ScanInv M0 base ws R0 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 664, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (ScanInv M0 base ws R0) fun k R M hI ih => ?_
  obtain ⟨-, -, -, -, -, -, -, rfl, f, hf, h18, h20, h10, hz⟩ := id hI
  have hfit := hb.fit
  have hfl : f < ws.length := by omega
  have e18 : (R .x18 + 18446744073709551608#64).toNat = (R .x18).toNat - 8 :=
    Rv64mc.Proof.Runtime.CloneT.toNat_add_neg rfl (by omega)
  have eA : R .x18 + 18446744073709551608#64 = base + BitVec.ofNat 64 (8 * f) :=
    BitVec.eq_of_toNat_eq (by rw [e18, toNat_add_ofNat (by omega)]; omega)
  have hwin := hb.win f hfl
  have hw := hb.val f hfl
  have e8 : (R .x18 + 18446744073709551608#64).toNat % 8 = 0 := by
    rw [e18]; have := hb.al; omega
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
    refine ih (k - 1) _ _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, f + 1, by omega,
      by simp only [Tactic.rf]; rw [e18', h18]; omega, e20,
      BitVec.eq_of_toNat_eq (by simp only [Tactic.rf]; rw [e10, BitVec.toNat_ofNat]; omega), fun g hg => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hg | rfl
    · exact hz g hg
    · rw [List.getElem?_eq_getElem hfl, ← hw, hc_1]
  · have hk0 : k = 0 := by
      have := congrArg BitVec.toNat hc
      rw [e10] at this; simpa using this
    refine hzr _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun g hg => ?_⟩
    rcases Nat.lt_or_ge g f with hg' | hg'
    · exact hz g hg'
    · have : g = f := by omega
      subst this
      rw [List.getElem?_eq_getElem hfl, ← hw, hc_1]

/-- **The collect's loop head** (label 360) with `k` words left: the first `j` words read, the vector's header in
the result slots (`cap` at `sp + 176`, the buffer at `sp + 184` and in `a0`, `len` at `sp + 192` and in `s5`), its
buffer holding `pairsOf ws j`, the allocator in memory with the buffer and `E` in use. -/
def LpInv (env : EnvH) (sp : Word) (M0 : MachineState) (E : List Hole) (base : Word) (ws : List Word)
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
      FrameW (Wr env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- **A push on the buffer**: element `l.length` set to `x`, the store into the length slot apart. -/
theorem arr_push {M : MachineState} {N A Sa it w : Word} {h : BitVec 16} {l : List (Word × BitVec 16)}
    {x : Word × BitVec 16} (hE : ArrayAt 16 PairAt M N l) (hN8 : N.toNat % 8 = 0)
    (hNn : N.toNat + 16 * (l.length + 1) < 2 ^ 64) (eA : A.toNat = N.toNat + 16 * l.length)
    (hit : it = x.1) (hh : h = x.2) (hSa : Sa.toNat + 8 ≤ N.toNat ∨ N.toNat + 16 * (l.length + 1) ≤ Sa.toNat) :
    ArrayAt 16 PairAt (((M.setMem A it).setHalfword (A + 8#64) h).setMem Sa w) N (l ++ [x]) := by
  have eA8 : (A + 8#64).toNat = N.toNat + 16 * l.length + 8 := by rw [toNat_add_ofNat (by omega), eA]
  rw [setHalfword_al (by rw [eA8]; omega)]
  intro c hc
  rw [List.length_append, List.length_singleton] at hc
  have ea : (N + BitVec.ofNat 64 (16 * c)).toNat = N.toNat + 16 * c := toNat_add_ofNat (by omega)
  have ea8 : (N + BitVec.ofNat 64 (16 * c) + 8#64).toNat = N.toNat + 16 * c + 8 := by
    rw [toNat_add_ofNat (by omega), ea]
  have a8 : (N + BitVec.ofNat 64 (16 * c) + 8#64).toNat % 8 = 0 := by rw [ea8]; omega
  by_cases e : c = l.length
  · subst e
    have hA : N + BitVec.ofNat 64 (16 * l.length) = A := BitVec.eq_of_toNat_eq (by rw [ea, eA])
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine ⟨?_, ?_⟩
    · rw [hA, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, hit]
    · rw [← hh, hA]
      rw [hA] at a8
      simp only [MachineState.getHalfword, Rv64mc.Proof.Bytecode.CountingSortPairsB.align_self a8,
        Rv64mc.Proof.Bytecode.CountingSortPairsB.byteOffset_zero a8]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      exact Rv64mc.Proof.Bytecode.CountingSortPairsB.extract_replace0 _ h
  · have hcl : c < l.length := by omega
    rw [List.getElem_append_left hcl]
    obtain ⟨h1, h2⟩ := hE c hcl
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact h1
    · rw [← h2]
      simp only [MachineState.getHalfword, Rv64mc.Proof.Bytecode.CountingSortPairsB.align_self a8]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

theorem sub_dec (a b : Word) : a - (b + 18446744073709551615#64) = a - b + 1#64 := by
  rw [show (18446744073709551615#64 : BitVec 64) = -1#64 by decide]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  simp

theorem dec_ofNat (j : Nat) : BitVec.ofNat 64 (j + 1) + 18446744073709551615#64 = BitVec.ofNat 64 j := by
  rw [← add_ofNat j 1, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide,
    BitVec.add_zero]

theorem trunc_ofNat (j : Nat) : BitVec.truncate 16 (BitVec.ofNat 64 j) = BitVec.ofNat 16 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)

/-- **A push's state** (label 368): word `j` nonzero in `s6`, the buffer with room for it. -/
def PushSt (env : EnvH) (sp : Word) (M0 : MachineState) (E : List Hole) (base : Word) (ws : List Word)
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
      FrameW (Wr env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

set_option rv_sym.heap true in
/-- **A push** (labels 368 to 376, then 358 to 359): the pair stored at the buffer's end, the length raised. -/
theorem push_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {E : List Hole} {base : Word} {ws : List Word} {R0 : Reg → Word}
    {j cap : Nat} {h : LHeap}
    (hk : ∀ R M, LpInv env sp M0 E base ws R0 (ws.length - (j + 1)) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 720, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PushSt env sp M0 E base ws R0 j cap h R M →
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
    hArr, hF, hSt, hcode⟩ := id hI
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
    ?_, ?_, ?_, by omega, by omega, hc4, by omega, ?_, ?_, ?_, ?_, ?_⟩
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

/-- The collect's frame: the region's, and the two words of the function's frame its exit stores. -/
def Wc (env : EnvH) (sp : Word) (E : List Hole) (a : Word) : Prop :=
  Wr env sp E a ∨ a = sp + 88#64 ∨ a = sp + 56#64

set_option rv_sym.heap true in
/-- **The collect's loop** (labels 358 to 386, head 360): every word read, pushed where nonzero (growing the
buffer by `do_reserve_and_handle`), to the sort loop's entry (label 398) with `Hd` for pass 0. -/
theorem loop_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needR : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp)
    (hres : Rv64mc.ProofF.Alloc.Hyps.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hstk : env.stackLimit.toNat + needR ≤ sp.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {E : List Hole} {base : Word} {ws : List Word} {R0 : Reg → Word} (hb : BlkAt env sp E M0 base ws)
    (h19 : R0 .x19 = 2056#64)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ c h R M, Hd env sp M E (pairsOf ws ws.length) 0 c h R M → FrameW (Wc env sp E) M0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LpInv env sp M0 E base ws R0 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 720, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LpInv env sp M0 E base ws R0) fun k R M hI ih => ?_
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
    hc2, hA, hArr, hF, hSt, hcode⟩ := id hI
  have hfit := hb.fit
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
  rv_symT hp stop [720, 736, 796] with [hL] using [hd]
  all_goals try first
    | exact hA.2.2.2.2.2.2
    | exact .inl ⟨by omega, by omega⟩
    | (intro b hb
       simp only [Alloc.Hyps.oldBlocks, Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10,
         reduceCtorEq, ite_false, hcapv, hptrv, show cap ≠ 0 by omega, List.mem_singleton] at hb
       rw [hb]; exact List.mem_cons_self ..)
    | exact (hw.after (by simp only [MachineState.code_setMem, *])).noCodeAt
        (hw.stackObj (by omega) (by omega)) (by omega)
    | exact hw.after hcode
    | exact hSt
    | exact hA.1.2.2.1
    | exact ⟨1, rfl⟩
  all_goals try (rw [hx11]; exact hb.win j (hjlt (by assumption)))
  -- the exit
  · have hjL : j = ws.length := by have := congrArg BitVec.toNat hc; rw [h11, h25] at this; omega
    subst hjL
    have hFS : FrameW (fun a => a = sp + 88#64 ∨ a = sp + 56#64) M
        ((M.setMem (sp + 88#64) (R0 .x26)).setMem (sp + 56#64) (R0 .x24 - R0 .x26)) :=
      ((FrameW.refl _ _).setMem (Or.inl rfl)).setMem (Or.inr rfl)
    have hcanM := hA.1.2.2.1
    have hbP := hcanM.block _ (List.mem_cons_self ..)
    simp only [Hole.stop] at hbP
    have hxa : 16 * cap ≤ alignSize (16 * cap) := by
      unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
    have hst : ∀ a : Word, (a = sp + 88#64 ∨ a = sp + 56#64) → sp.toNat + 56 ≤ a.toNat ∧ a.toNat < sp.toNat + 96 := by
      rintro a (rfl | rfl)
      · rw [e88]; omega
      · rw [e56]; omega
    have htp := hA.1.2.1
    have hA' : AllocAt env.alloc ((M.setMem (sp + 88#64) (R0 .x26)).setMem (sp + 56#64) (R0 .x24 - R0 .x26)) h
        (⟨(R .x10).toNat, alignSize (16 * cap)⟩ :: E) :=
      allocAt_keep' hA hFS fun a ha => ⟨fun h3 => by have := hst a ha; omega, fun g hg hgm => by
        have h5 := hst a ha; have h6 := hcanM.hole g hg
        simp only [Hole.Mem, Hole.stop] at hgm h6; omega⟩
    refine hx cap h _ _ ⟨rfl, rfl, rfl, by simp only [Tactic.rf]; rw [h21], h19, h21, rfl, hs0, ?_, ?_, hlen0, hlc,
      by omega, by omega, FrameW.refl _ _, ?_, rfl⟩ ?_
    · show AllocAt env.alloc _ h (⟨(M.getMem (sp + 184#64)).toNat, _⟩ :: E)
      rw [hs1]; exact hA'
    · show ArrayAt 16 PairAt _ (M.getMem (sp + 184#64)) _
      rw [hs1]
      exact arrayAt_keep (Nat.mod_eq_zero_of_dvd hbP.2.1) (by have := hA.1.2.1; omega) hArr fun z h3 h4 =>
        hFS z fun hz => by have := hst z hz; omega
    · exact EnvH.static_setMem_stack (EnvH.static_setMem_stack hSt (by omega)) (by omega)
    · exact (hF.mono fun a h => Or.inl h).trans hFS fun a ha => Or.inr ha
  -- a zero word
  · have hj := hjlt hc_1
    have hz : ws[j] = 0#64 := by rw [← hwd hj]; exact hc
    have hsucc := pairsOf_succ (ws := ws) hj
    simp only [hz, ite_true, List.append_nil] at hsucc
    refine ih (k - 1) _ _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, h25, j + 1, cap, h, by omega,
      by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega), h11]; omega, rfl,
      by simp only [Tactic.rf]; rw [sub_dec, h2023, add_ofNat], by rw [hsucc]; exact h21, hs0, hs1, hs2, ?_, ?_, hc4,
      ?_, hA, by rw [hsucc]; exact hArr, hF, hSt, hcode⟩ <;> rw [hsucc] <;> assumption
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
    refine push_ok F hw (j := j) (cap := 2 * cap) (h := h') (fun R' M' hL' => ih _ R' M' (by omega) hL') _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, h25, hj, by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega), h11]; omega,
        by simp only [Tactic.rf]; rw [sub_dec, h2023, add_ofNat], h21, hwd hj, by rw [← hwd hj]; exact hc_2,
        hs0', rfl, by rw [h192, hs2]; rfl, hlen0, by omega, by omega, by omega, ?_, ?_, hFm, hret1_15,
        by rw [hret1_18, hcode]⟩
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
    refine push_ok F hw (j := j) (cap := cap) (h := h) (fun R' M' hL' => ih _ R' M' (by omega) hL') _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, h25, hj, by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega), h11]; omega,
        by simp only [Tactic.rf]; rw [sub_dec, h2023, add_ofNat], h21, hwd hj, by rw [← hwd hj]; exact hc_2,
        hs0, hs1, hs2, hlen0, by omega, hc4, hc2, hA, hArr, hF, hSt, hcode⟩

theorem pairsOf_zeros {ws : List Word} : ∀ f, (∀ g < f, ws[g]? = some 0#64) → pairsOf ws f = []
  | 0, _ => pairsOf_zero ws
  | f + 1, hz => by
    have hf : f < ws.length := by
      have := hz f (by omega); by_contra hn; rw [List.getElem?_eq_none (by omega)] at this; cases this
    rw [pairsOf_succ hf, pairsOf_zeros f fun g hg => hz g (by omega)]
    have := hz f (by omega)
    rw [List.getElem?_eq_getElem hf, Option.some.injEq] at this
    simp [this]

set_option rv_sym.heap true in
/-- **The first push** (labels 345 to 359): `Vec::with_capacity(4)` (`__rust_alloc(64, 8)`), the first pair stored,
the header in the result slots, to the loop's head. -/
theorem first_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needA : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp)
    (hra : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx needA)
    (hstkA : env.stackLimit.toNat + needA ≤ sp.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {E : List Hole} {base : Word} {ws : List Word} {R0 : Reg → Word} {h : LHeap}
    (hA : AllocAt env.alloc M0 h E) (hSt0 : env.Static M0)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ k R M, LpInv env sp M0 E base ws R0 k R M →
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
    ?_, ?_⟩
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

/-- **The collect's entry** (label 327): the block's words at `base` (in `s5`), their count `L` (in `a1`, `8 L` in
`s11`, the end in `s9`), the allocator's static in `s1`, `starts`' size in `s3`. -/
def CEntry (env : EnvH) (sp base : Word) (ws : List Word) (R : Reg → Word) : Prop :=
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x19 = 2056#64 ∧ R .x21 = base ∧ R .x24 ≠ 0#64 ∧
    R .x11 = BitVec.ofNat 64 ws.length ∧ R .x27 = BitVec.ofNat 64 (8 * ws.length) ∧
    (R .x25).toNat = base.toNat + 8 * ws.length

set_option rv_sym.heap true in
/-- **`group_by_word`'s `Filter` collect** (labels 327 to 393): from the entry, the run reaches the sort loop's entry
(label 398) with `Hd` for pass 0 on the pairs `pairsOf ws ws.length` (the Model's), or, every word zero, label
387 with nothing allocated; it stops (`a0 = 2`) only in `__rust_alloc` or `do_reserve_and_handle`. -/
theorem collect_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}
    {needS needC needD needA needR : Nat} {sp : Word} (F : Fx env p i L needS needC needD sp)
    (hra : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx needA)
    (hres : Rv64mc.ProofF.Alloc.Hyps.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hstkA : env.stackLimit.toNat + needA ≤ sp.toNat) (hstkR : env.stackLimit.toNat + needR ≤ sp.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {E : List Hole} {base : Word} {ws : List Word} (hb : BlkAt env sp E M0 base ws) {h : LHeap}
    (hA : AllocAt env.alloc M0 h E) (hSt0 : env.Static M0)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ c h R M, Hd env sp M E (pairsOf ws ws.length) 0 c h R M → FrameW (Wc env sp E) M0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩)
    (hzr : ∀ R0 R, AllZero ws R0 R → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 774, ret, top⟩ :: rest, R, M0⟩) :
    ∀ R, CEntry env sp base ws R → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 654, ret, top⟩ :: rest, R, M0⟩ := by
  intro R hI
  have hp := F.hp
  have hL := F.hL
  obtain ⟨h2, h9, h19, h21, h24, h11, h27, h25⟩ := id hI
  have hfit := hb.fit
  have hlen := hb.len
  rv_introT hI
  rv_symT hp stop [664, 684] with [hL]
  · exact absurd hc h24
  · refine scan_ok hp hL hb (R0 := _) (fun R1 hf => ?_) (hzr _) (ws.length - 1) _ M0
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, 0, by omega, by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)],
        rfl, by simp only [Tactic.rf]; congr 1; omega, fun g hg => absurd hg (by omega)⟩
    refine first_ok F hra hstkA hw hA hSt0 hstop ?_ R1 hf rfl rfl h25
    exact loop_ok F hres hstkR hw hb rfl hstop hx

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.scan_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.scan_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.push_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.push_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.loop_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.first_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.first_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.collect_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.collect_ok
