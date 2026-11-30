/-
  Rv64mc.Proof.Bytecode.GroupByWordW.Scan

  The two scans of `group_by_word`'s functional proof: `GroupByWordT.loopA` and `loopB` re-run with the pairs
  carried. Each step reads the current word through `blk_word` and extends the model's pairs by `scan_succ` (a zero
  word keeps them, a nonzero one appends its pair); the stored pairs (`ArrayAt 16 PairAt`) are kept by a store apart
  from them (`arr_setMem`), extended by a push (`arr_push`, `arr_one`) and moved by `do_reserve_and_handle`'s grow
  (`arr_moved`).

  ## Main results

  * `scan_step_zero`, `scan_step_nz`, `trunc_ofNat`, `arr_setMem`, `arr_push`, `arr_one`, `arr_moved`
  * `loopAF`, `loopBF`
-/

import Rv64mc.Proof.Bytecode.GroupByWordW.Base

namespace Rv64mc.Proof.Bytecode.GroupByWordW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.DoReserveT (DoReserveSpecT)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (slots_keep)
open Rv64mc.Proof.Bytecode.CountingSortPairsB (half_of_dword)
open Rv64mc.Proof.Bytecode.GroupByWordT
open Rv64mc.Proof.Bytecode.GroupByWordB (half_keep half_store)
open Rv64mc.Gen.Verifier.Bytecode.GroupByWord (Link tmpl)

/-! ## The model's step -/

theorem scan_step_zero {block : List Word} {j : Nat} (hj : j < block.length) (h0 : block[j] = 0) :
    scan block (j + 1) = scan block j := by
  simp only [scan_succ hj, h0, ↓reduceIte, List.append_nil]

theorem scan_step_nz {block : List Word} {j : Nat} (hj : j < block.length) (h0 : block[j] ≠ 0) :
    scan block (j + 1) = scan block j ++ [(block[j], BitVec.ofNat 16 j)] := by
  simp only [scan_succ hj, h0, ↓reduceIte]

/-- A position's `u16`. -/
theorem trunc_ofNat (j : Nat) : BitVec.truncate 16 (BitVec.ofNat 64 j) = BitVec.ofNat 16 j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)

/-! ## The pairs in memory -/

/-- The pairs kept by a doubleword's store apart from them. -/
theorem arr_setMem {M : MachineState} {P a v : Word} {l : List (Word × BitVec 16)} (h : ArrayAt 16 PairAt M P l)
    (hP8 : P.toNat % 8 = 0) (hP : P.toNat + 16 * l.length < 2 ^ 64)
    (ha : a.toNat + 8 ≤ P.toNat ∨ P.toNat + 16 * l.length ≤ a.toNat) :
    ArrayAt 16 PairAt (M.setMem a v) P l := fun c hc => by
  have ec : (P + BitVec.ofNat 64 (16 * c)).toNat = P.toNat + 16 * c := toNat_add_ofNat (by omega)
  have ec8 : (P + BitVec.ofNat 64 (16 * c) + 8#64).toNat = P.toNat + 16 * c + 8 := by
    rw [toNat_add_ofNat (by omega), ec]
  obtain ⟨h1, h2⟩ := h c hc
  refine ⟨?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]; exact h1
  · rw [half_keep (by omega) (ne_of_toNat (by omega))]; exact h2

/-- **A pair pushed** at index `l.length` (at `A`): its word's and its position's stores. -/
theorem arr_push {M : MachineState} {P A w : Word} {h : BitVec 16} {l : List (Word × BitVec 16)}
    {x : Word × BitVec 16} (hE : ArrayAt 16 PairAt M P l) (hP8 : P.toNat % 8 = 0)
    (hA : A.toNat = P.toNat + 16 * l.length) (hP : P.toNat + 16 * l.length + 16 < 2 ^ 64) (hw : w = x.1)
    (hh : h = x.2) :
    ArrayAt 16 PairAt ((M.setMem A w).setMem (A + 8#64) (replaceHalfword ((M.setMem A w).getMem (A + 8#64)) 0 h))
      P (l ++ [x]) := by
  intro c hc
  rw [List.length_append, List.length_singleton] at hc
  have ec : (P + BitVec.ofNat 64 (16 * c)).toNat = P.toNat + 16 * c := toNat_add_ofNat (by omega)
  have ec8 : (P + BitVec.ofNat 64 (16 * c) + 8#64).toNat = P.toNat + 16 * c + 8 := by
    rw [toNat_add_ofNat (by omega), ec]
  have eA8 : (A + 8#64).toNat = P.toNat + 16 * l.length + 8 := by rw [toNat_add_ofNat (by omega), hA]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc' | rfl
  · rw [List.getElem_append_left hc']
    obtain ⟨h1, h2⟩ := hE c hc'
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
      exact h1
    · rw [half_keep (by omega) (ne_of_toNat (by omega)), half_keep (by omega) (ne_of_toNat (by omega))]
      exact h2
  · have hx : (l ++ [x])[l.length]'(by simp) = x := by simp
    have e0 : P + BitVec.ofNat 64 (16 * l.length) = A := BitVec.eq_of_toNat_eq (by rw [ec, hA])
    rw [hx, e0]
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, hw]
    · rw [half_store (by omega), hh]

/-- The first pair, stored at `P`. -/
theorem arr_one {M : MachineState} {P w : Word} {h : BitVec 16} {x : Word × BitVec 16} (hP8 : P.toNat % 8 = 0)
    (hP : P.toNat + 16 < 2 ^ 64) (hw : w = x.1) (hh : h = x.2) :
    ArrayAt 16 PairAt ((M.setMem P w).setMem (P + 8#64) (replaceHalfword ((M.setMem P w).getMem (P + 8#64)) 0 h))
      P [x] :=
  arr_push (l := []) (fun _ hc => absurd hc (Nat.not_lt_zero _)) hP8 (by simp) (by simpa using hP) hw hh

/-- **The pairs moved by a grow** of their buffer from `P` (capacity `C`) to `P'`, whose first `16 C` bytes are
    `P`'s. -/
theorem arr_moved {M X : MachineState} {P P' : Word} {l : List (Word × BitVec 16)} {C : Nat}
    (h : ArrayAt 16 PairAt M P l) (hnC : l.length ≤ C)
    (hb : ∀ k, k < C * 16 → X.getByte (P' + BitVec.ofNat 64 k) = M.getByte (P + BitVec.ofNat 64 k))
    (hP8 : P.toNat % 8 = 0) (hP'8 : P'.toNat % 8 = 0) (hP : P.toNat + C * 16 < 2 ^ 64)
    (hP' : P'.toNat + C * 16 < 2 ^ 64) : ArrayAt 16 PairAt X P' l := fun c hc => by
  have e1 : P' + BitVec.ofNat 64 (16 * c) + 8#64 = P' + BitVec.ofNat 64 (16 * c + 8) := by
    rw [BitVec.add_assoc, StartsB.add_ofNat]
  have e2 : P + BitVec.ofNat 64 (16 * c) + 8#64 = P + BitVec.ofNat 64 (16 * c + 8) := by
    rw [BitVec.add_assoc, StartsB.add_ofNat]
  have hw0 := word_moved (N := C * 16) (o := 16 * c) hb hP8 hP'8 hP hP' (by omega) (by omega)
  have hw8 := word_moved (N := C * 16) (o := 16 * c + 8) hb hP8 hP'8 hP hP' (by omega) (by omega)
  obtain ⟨h1, h2⟩ := h c hc
  refine ⟨by rw [hw0]; exact h1, ?_⟩
  rw [e2] at h2
  rw [e1, half_of_dword (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega) hw8]
  exact h2

/-! ## The scans -/

set_option rv_sym.heap true in
/-- **The first scan** with the pairs: from its head (instruction 34) to the first nonzero word's store, then
    `loopBF`, or, with none, to the sorts (instruction 132). -/
theorem loopAF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need) (hnH : 112 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {block : List Word}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hB : Blk env m regs)
    (hx2 : top.toNat ≤ (regs .x10).toNat) (hbuf : BufT env m (regs .x12) (regs .x11) 8)
    (hN : (regs .x12).toNat = block.length) (hWs : WordsAt m (regs .x11) block)
    (h132 : ∀ R M, Inv132F env m top ret regs block R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩)
    (h74 : ∀ k R M, LInvBF env m top ret regs block k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvAF env m top ret regs block k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩ := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  refine Total.loop (I := rvIsa) (LInvAF env m top ret regs block) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨hIA, hx20, hscan⟩ := hI
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, -, -, hx12, hx11, hge11⟩ := id hIA
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  rcases k with _ | k
  · obtain ⟨hC, h18, -, h12, -⟩ := hIA
    have hI0 : Common env m top ret regs R M ∧ R .x18 = 8#64 ∧ R .x12 = 0#64 := ⟨hC, h18, h12⟩
    rw [Nat.sub_zero] at hscan
    clear hx20 hWs
    rv_introT hI0
    rv_symT hp stop [34, 62, 132, 74] with [hL] using [hal', hhe]
    refine h132 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, hsl, hF, hSt, hcode⟩, rfl, .inl rfl⟩, ?_, ?_⟩
    · rw [hscan]; rfl
    · rw [hscan]; exact fun c hc => absurd hc (Nat.not_lt_zero _)
  have hk0 : (regs .x12).toNat ≠ 0 := by omega
  obtain ⟨hb1, hb2, hb3⟩ := hB.resolve_left hk0
  have hj : (regs .x12).toNat - (k + 1) < block.length := by omega
  have hw : M.getMem (R .x11) = block[(regs .x12).toNat - (k + 1)] := by
    have e : R .x11 = regs .x11 + BitVec.ofNat 64 (8 * ((regs .x12).toNat - (k + 1))) :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
    rw [e]; exact blk_word hF hnx (by omega) hx2 hbuf hN hWs hj
  have ek : (regs .x12).toNat - k = (regs .x12).toNat - (k + 1) + 1 := by omega
  have hz : M.getMem (R .x11) = 0#64 → scan block ((regs .x12).toNat - k) = [] := fun h0 => by
    rw [ek, scan_step_zero hj (by rw [← hw]; exact h0), hscan]
  have hnz : M.getMem (R .x11) ≠ 0#64 →
      scan block ((regs .x12).toNat - k) = [(M.getMem (R .x11), BitVec.ofNat 16 ((regs .x12).toNat - (k + 1)))] :=
    fun h0 => by rw [ek, scan_step_nz hj (by rw [← hw]; exact h0), hscan, hw]; rfl
  clear hw hscan hWs ek hj
  have hI := And.intro hIA hx20
  rv_introT hI
  rv_symT hp stop [34, 62, 132, 74] with [hL] using [hal', hhe]
  · exact absurd hc (by rw [← BitVec.toNat_inj]; simp only [BitVec.toNat_ofNat]; omega)
  · -- a zero word: back to the head
    refine ih k _ _ (by omega)
      ⟨⟨⟨rfl, rfl, rfl, rfl, hsl, hF, hSt, hcode⟩, rfl, rfl, ?_, ?_, ?_⟩, ?_, hz hc⟩
    all_goals simp only [Tactic.rf]
    · exact pred8 (by omega)
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · -- the first nonzero word: the pairs' first store
    have e64 : (64#64 : Word).toNat = 64 := rfl
    have e8 : (r1 .x10 + 8#64).toNat = (r1 .x10).toNat + 8 := toNat_add_ofNat (by omega)
    rw [setHalfword_aligned (by omega)]
    rv_symT hp stop [74] through [70] with [hL]
    have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
    have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
    have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
    have e4 : (4#64 : Word).toNat = 4 := rfl
    have e1 : (1#64 : Word).toNat = 1 := rfl
    have hn1 := hret1_14.2.1
    refine h74 k _ _ ⟨?_, ?_, ?_, ?_⟩
    · unfold LInvB Common PairsHdr
      rv_closeT
      exact ⟨_, rfl, rfl, rfl, by omega, by omega, by omega, by omega, by omega, hret1_17⟩
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf]; rw [hnz hc_2]; rfl
    · simp only [Tactic.rf]
      rw [hnz hc_2]
      refine arr_setMem (arr_setMem (arr_setMem (arr_one hret1_17 (by omega) rfl (trunc_ofNat _)) hret1_17 ?_ ?_)
        hret1_17 ?_ ?_) hret1_17 ?_ ?_
      all_goals simp only [List.length_cons, List.length_nil]
      all_goals omega

-- The pair's two paths (with room, after `do_reserve_and_handle`) and their stores exceed the default budget.
set_option maxHeartbeats 650000 in
set_option rv_sym.heap true in
/-- **The second scan** with the pairs: from its head (instruction 74) to the sorts (instruction 132). -/
theorem loopBF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hn : 112 ≤ need) (hnR : 112 + needR ≤ need)
    (hdr : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {block : List Word}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hB : Blk env m regs)
    (hx2 : top.toNat ≤ (regs .x10).toNat) (hbuf : BufT env m (regs .x12) (regs .x11) 8)
    (hN : (regs .x12).toNat = block.length) (hWs : WordsAt m (regs .x11) block)
    (h132 : ∀ R M, Inv132F env m top ret regs block R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvBF env m top ret regs block k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvBF env m top ret regs block) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨hcom, h18, h19', h21, hx11, hge11, C, hC0, hC8, hC16, hnC, hC, hC63, hP1, hP2, hP8⟩, hx20, hlen,
    hArr⟩ := hI
  obtain ⟨-, -, -, -, hsl, hF, hSt, hcode⟩ := id hcom
  have hI := And.intro hcom (And.intro h18 (And.intro h19' (And.intro h21 (And.intro hC0 (And.intro hC8 hC16)))))
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hsh : (R .x12 <<< 4).toNat = 16 * (R .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hcap : rvCapAt (top + 18446744073709551504#64) = top + 18446744073709551504#64 :=
    (Runtime.SavedT.hdr_at top _ M).1
  have hptr : rvPtrAt (top + 18446744073709551504#64) = top + 18446744073709551512#64 :=
    (Runtime.SavedT.hdr_at top _ M).2.1
  have e16 : (16#64 : Word).toNat = 16 := rfl
  have e1 : (1#64 : Word).toNat = 1 := rfl
  have hP1' : 0x10000000 ≤ (R .x10).toNat := by omega
  have h19 : (regs .x11 + regs .x12 <<< 3).toNat = (regs .x11).toNat + 8 * (regs .x12).toNat := by
    rcases hB with h0 | ⟨-, h2, -⟩ <;> rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] <;> omega
  rcases k with _ | k
  · -- no words left: the sorts
    rw [Nat.sub_zero] at hlen hArr
    clear hWs
    rv_introT hI
    rv_symT hp stop [74, 102, 132] through [92] with [hL] using [hdr]
    all_goals try (first
      | exact absurd (BitVec.eq_of_toNat_eq (by omega)) hc
      | exact absurd (BitVec.eq_of_toNat_eq (by omega)) hc_1)
    refine h132 _ _ ⟨?_, ?_, ?_⟩
    · unfold Inv132 Common
      rv_closeT
    · simp only [Tactic.rf]; exact hlen
    · simp only [Tactic.rf]; rw [hC8]; exact hArr
  have hk0 : (regs .x12).toNat ≠ 0 := by omega
  obtain ⟨hb1, hb2, hb3⟩ := hB.resolve_left hk0
  have hj : (regs .x12).toNat - (k + 1) < block.length := by omega
  have hw : M.getMem (R .x11) = block[(regs .x12).toNat - (k + 1)] := by
    have e : R .x11 = regs .x11 + BitVec.ofNat 64 (8 * ((regs .x12).toNat - (k + 1))) :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
    rw [e]; exact blk_word hF hnx (by omega) hx2 hbuf hN hWs hj
  have ek : (regs .x12).toNat - k = (regs .x12).toNat - (k + 1) + 1 := by omega
  have hz : M.getMem (R .x11) = 0#64 →
      scan block ((regs .x12).toNat - k) = scan block ((regs .x12).toNat - (k + 1)) :=
    fun h0 => by rw [ek, scan_step_zero hj (by rw [← hw]; exact h0)]
  have hnz : M.getMem (R .x11) ≠ 0#64 → scan block ((regs .x12).toNat - k) =
      scan block ((regs .x12).toNat - (k + 1)) ++
        [(M.getMem (R .x11), BitVec.ofNat 16 ((regs .x12).toNat - (k + 1)))] :=
    fun h0 => by rw [ek, scan_step_nz hj (by rw [← hw]; exact h0), hw]
  clear hw hWs ek hj
  rv_introT hI
  rv_symT hp stop [74, 102, 132] through [92] with [hL] using [hdr]
  all_goals simp only [hcap, hptr, e16, e1, Env.Live, Env.Fresh] at *
  · exact absurd (congrArg BitVec.toNat hc) (by rw [h19]; omega)
  · -- a zero word: back to the head
    refine ih k _ _ (by omega) ⟨?_, ?_, ?_, ?_⟩
    · unfold LInvB Common PairsHdr
      rv_closeT
      exact ⟨C, hC0, hC8, hC16, hnC, hC, hC63, hP1, hP2, hP8⟩
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [hx20, toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf]; rw [hz hc]; exact hlen
    · simp only [Tactic.rf]; rw [hz hc]; exact hArr
  · rw [hC0, hC8]; exact .inr (by omega)
  · rw [hC0]; omega
  · rw [hC0, hC8]; exact .inr ⟨by omega, by omega, hP8⟩
  · rw [hC0]; omega
  -- the pair's two stores' windows, after `do_reserve_and_handle` and with room
  all_goals try (
    have hn1 := hret1_14.2.1
    have hlt : (R .x12).toNat < (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := by omega
    have hw := pair_win (X := MachineState.getMem m1 (top + 18446744073709551512#64))
      (c := (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat) (by omega) (by omega) hW1 (by omega) hlt
    first | exact hw.2.1 | exact hw.2.2.1 | exact hw.2.2.2.2.1 | exact hw.2.2.2.2.2)
  all_goals try (
    have hlt : (R .x12).toNat < C.toNat :=
      Nat.lt_of_le_of_ne hnC fun h => hc (by rw [hC0]; exact BitVec.eq_of_toNat_eq h)
    have hw := pair_win (c := C.toNat) hP1' (by omega) hW1 hP8 hlt
    first | exact hw.2.1 | exact hw.2.2.1 | exact hw.2.2.2.2.1 | exact hw.2.2.2.2.2)
  · -- the pair stored after `do_reserve_and_handle`
    have hn1 := hret1_14.2.1
    have hlt : (R .x12).toNat < (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := by omega
    have hw := pair_win (X := MachineState.getMem m1 (top + 18446744073709551512#64))
      (c := (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat) (by omega) (by omega) hW1 (by omega) hlt
    have hgo : ∀ a, GrowOut (updReg (Tactic.rf (R .x0) L.s1.hi (top + 18446744073709551504#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (regs .x10) (R .x12) (top + 18446744073709551504#64) (R .x12) 1#64 8#64 16#64
        (R .x15) (R .x16) (R .x17) 8#64 (regs .x11 + regs .x12 <<< 3) (R .x20 + 1#64) (R .x11 + 8#64) (R .x20)
        (MachineState.getMem M (R .x11)) (R .x24) (R .x25) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30)
        (R .x31)) .x1 (L.base + 240#64)) M a →
        a.toNat = top.toNat - 112 ∨ a.toNat = top.toNat - 104 := fun a ha => by
      rcases growOut_hdr rfl ha with e | e <;> rw [e] <;> omega
    have hF1 : env.Frame top (SretVecOut regs m) m m1 :=
      hF.trans hret1_14 (by omega) fun a ha => Or.inl (by rcases hgo a ha with e | e <;> omega)
    have hX0 := hw.1
    have hX8 := hw.2.2.2.1
    obtain ⟨-, -, hQ8⟩ := hret1_21.resolve_left (by omega)
    have h18 := hret1_18
    rw [hC0, hC8] at h18
    have hm := arr_moved (X := m1) (P' := MachineState.getMem m1 (top + 18446744073709551512#64)) hArr
      (by rw [← hlen]; exact hnC) h18 hP8 hQ8 (by omega) (by omega)
    rw [setHalfword_aligned (by omega)]
    rv_symT hp stop [74] through [70] with [hL]
    refine ih k _ _ (by omega) ⟨?_, ?_, ?_, ?_⟩
    · unfold LInvB Common PairsHdr
      rv_closeT
      · refine slots_keep (by omega) (fun a h1 h2 => ?_) hsl
        repeat rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
        exact keep1_1 a (BitVec.le_def.2 (by omega)) fun hg => by rcases hgo a hg with e | e <;> omega
      · refine ⟨_, rfl, rfl, rfl, ?_, by omega, by omega, by omega, by omega, by omega⟩
        rw [toNat_add_ofNat (by omega)]; omega
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [hx20, toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf]
      rw [hnz hc_2, List.length_append, List.length_singleton, ← hlen, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [hnz hc_2]
      refine arr_setMem (arr_push hm hQ8 (by rw [← hlen]; exact hX0) (by rw [← hlen]; omega) rfl
        (by rw [hx20]; exact trunc_ofNat _)) hQ8 ?_ ?_
      all_goals rw [List.length_append, List.length_singleton, ← hlen]
      all_goals omega
  · -- the pair stored with room
    have hlt : (R .x12).toNat < C.toNat :=
      Nat.lt_of_le_of_ne hnC fun h => hc (by rw [hC0]; exact BitVec.eq_of_toNat_eq h)
    have hw := pair_win (c := C.toNat) hP1' (by omega) hW1 hP8 hlt
    have hX0 := hw.1
    rw [setHalfword_aligned (by rw [hw.2.2.2.1]; omega)]
    rv_symT hp stop [74] through [70] with [hL]
    refine ih k _ _ (by omega) ⟨?_, ?_, ?_, ?_⟩
    · unfold LInvB Common PairsHdr
      rv_closeT
      refine ⟨C, hC0, hC8, rfl, ?_, hC, hC63, hP1, hP2, hP8⟩
      rw [toNat_add_ofNat (by omega)]; omega
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [hx20, toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf]
      rw [hnz hc_2, List.length_append, List.length_singleton, ← hlen, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [hnz hc_2]
      refine arr_setMem (arr_push hArr hP8 (by rw [← hlen]; exact hX0) (by rw [← hlen]; omega) rfl
        (by rw [hx20]; exact trunc_ofNat _)) hP8 ?_ ?_
      all_goals rw [List.length_append, List.length_singleton, ← hlen]
      all_goals omega

end Rv64mc.Proof.Bytecode.GroupByWordW
