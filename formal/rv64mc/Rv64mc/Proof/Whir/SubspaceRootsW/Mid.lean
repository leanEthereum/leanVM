/-
  Rv64mc.Proof.Whir.SubspaceRootsW.Mid

  `subspace_roots` after the allocations with values. The fill loop (`fillW`) stores `1 << i` (`kShl i`'s word,
  `kShl_bits`) after the first `i - 1` words (`WBufW.push`, `fill_succ`), so the passes start from
  `Model.subspaceRootsRust`'s layer; `reserve(log_n)` of the layer has the room and moves nothing (`midW`), and
  `roots` stays `[1]` across it and across the stores into the layer (`heap_vals`).

  ## Main results

  * `heap_vals`, `fillW`, `midW`
-/

import Rv64mc.Proof.Whir.SubspaceRootsW.Inv

namespace Rv64mc.Proof.Whir.SubspaceRootsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Whir.SubspaceRootsT
open Rv64mc.Proof.Whir.VecWordT (shl3)
open Rv64mc.Proof.Whir.NovelBasisW (kWords_length kWords_append)
open Rv64mc.Gen.Verifier.Whir.SubspaceRoots (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A store into the layer** (`[p, p + 8 n)`, apart from `roots`): `roots` and `Sep` kept. -/
theorem heap_vals {env : Env} {m M : MachineState} {top p a v : Word} {rs : List K} {n : Nat}
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hB : RV env m top M) (hR : Rts top rs M) (hS : Sep top p n M)
    (hlo : p.toNat ≤ a.toNat) (hhi : a.toNat + 8 ≤ p.toNat + 8 * n) (hpe : p.toNat + 8 * n ≤ env.heapEnd.toNat) :
    Rts top rs (M.setMem a v) ∧ Sep top p n (M.setMem a v) := by
  have hlay := env.layout
  have hrv := rts_live hR hB
  unfold Sep at hS
  have rd : ∀ c : Word, ∀ q, c.toNat + q = 2 ^ 64 → q ≤ 192 → (M.setMem a v).getMem (top + c) = M.getMem (top + c) :=
    fun c q hc hq => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      have e : (top + c).toNat = top.toNat - q := by rw [BitVec.toNat_add]; omega
      omega))
  refine ⟨Rts.keep hR (rd 18446744073709551472#64 144 rfl (by omega)) (rd 18446744073709551480#64 136 rfl (by omega))
    (Keeps.setMem fun hb => by unfold InRange at hb; omega), Sep.keep (by unfold Sep; exact hS)
    (rd 18446744073709551464#64 152 rfl (by omega)) (rd 18446744073709551472#64 144 rfl (by omega))⟩

/-- **A store into the frame** off `roots`' header: `roots` and `Sep` kept. -/
theorem slot_vals {env : Env} {m M : MachineState} {top c v p : Word} {rs : List K} {n : Nat}
    (hB : RV env m top M) (hR : Rts top rs M) (hS : Sep top p n M) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hc : env.heapEnd.toNat ≤ (top + c).toNat) (h1 : c ≠ 18446744073709551464#64) (h2 : c ≠ 18446744073709551472#64)
    (h3 : c ≠ 18446744073709551480#64) :
    Rts top rs (M.setMem (top + c) v) ∧ Sep top p n (M.setMem (top + c) v) := by
  have hrv := rts_live hR hB
  refine ⟨Rts.keep hR (MachineState.getMem_setMem_ne (ne_off h2.symm))
    (MachineState.getMem_setMem_ne (ne_off h3.symm)) (Keeps.setMem fun hb => by unfold InRange at hb; omega),
    Sep.keep hS (MachineState.getMem_setMem_ne (ne_off h1.symm)) (MachineState.getMem_setMem_ne (ne_off h2.symm))⟩

/-- **Across `reserve` of the layer** (`m1`), writing at most the layer's header: `roots` and `Sep` kept. -/
theorem res_vals {env : Env} {m M m1 : MachineState} {top p : Word} {out : Word → Prop} {rs : List K} {n : Nat}
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hB : RV env m top M) (hR : Rts top rs M) (hS : Sep top p n M)
    (hf : env.Frame (top + 18446744073709551424#64) out M m1)
    (hout : ∀ a, out a → a = top + 18446744073709551488#64 ∨ a = top + 18446744073709551496#64)
    (hrd : ∀ c : Word, top.toNat - 192 ≤ (top + c).toNat → (top + c).toNat ≠ top.toNat - 128 →
      (top + c).toNat ≠ top.toNat - 120 → m1.getMem (top + c) = M.getMem (top + c)) :
    Rts top rs m1 ∧ Sep top p n m1 := by
  have hlay := env.layout
  have hrv := rts_live hR hB
  refine ⟨Rts.keep hR (hrd _ (by tn) (by tn) (by tn)) (hrd _ (by tn) (by tn) (by tn))
    (hf.keeps_live hnx (by unfold Env.Live; omega) fun b hb ho => ?_),
    Sep.keep hS (hrd _ (by tn) (by tn) (by tn)) (hrd _ (by tn) (by tn) (by tn))⟩
  unfold InRange at hb
  rcases hout b ho with rfl | rfl
  · have : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
    omega
  · have : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
    omega

/-- **The fill loop's store**: `1 << (x & 63)` (`x = i`) after the first `i - 1` words. -/
theorem fill_push {M : MachineState} {p a x : Word} {i : Nat} (hx : x.toNat = i) (hi : 1 ≤ i)
    (h : WordsAt M p (kWords ((List.range' 1 (i - 1)).map Model.kShl))) (ha : a.toNat = p.toNat + 8 * (i - 1))
    (hn : p.toNat + 8 * i < 2 ^ 64) :
    WordsAt (M.setMem a (1#64 <<< (x &&& 63#64).toNat)) p (kWords ((List.range' 1 i).map Model.kShl)) := by
  have hw := Runtime.WBufW.push h (1#64 <<< (x &&& 63#64).toNat) (b := a)
    (by rw [kWords_length, List.length_map, List.length_range']; exact ha)
    (by rw [kWords_length, List.length_map, List.length_range']; omega)
  rw [kShl_bits, hx] at hw
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hw
  rw [← fill_succ i']
  rw [kShl_bits, hx]
  exact hw

set_option rv_sym.heap true in
/-- **The fill loop with values**, from its head: `1 << i` stored at the cursor, then back to the head, or the last
    word `1 << log_n` stored and on to the passes' head, the layer `Model.subspaceRootsRust`'s. -/
theorem fillW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 192 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {lp : Word}
    (hout : ∀ R M, OInvW env ret top regs m lp (regs .x11).toNat R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, FInvW env ret top regs m lp j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (FInvW env ret top regs m lp) fun j R M hIW ih => ?_
  obtain ⟨hI, hR, hS, hWd⟩ := hIW
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h12, h12a, hj1, h11, h26, h480, h424, hn63, hLay, hM, hB⟩ := id hI
  obtain ⟨hl1, hl2, hl3, hl4⟩ := id hLay
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hs26 : (R .x26 <<< 3).toNat = 8 * (R .x26).toNat := shl3 (by omega)
  have hA26 : (lp + R .x26 <<< 3).toNat = lp.toNat + 8 * (R .x26).toNat := by
    rw [BitVec.toNat_add, hs26]; omega
  have hW1 := fill_push (a := R .x11) rfl h12a hWd (by omega) (by omega)
  have hV1 := heap_vals (a := R .x11) (v := 1#64 <<< (R .x12 &&& 63#64).toNat) hlim hB hR hS (by omega) (by omega)
    (by omega)
  have hX : True → _ := fun _ => And.intro hW1 hV1
  clear hW1 hV1 hR hS hWd
  rv_introT hI
  rv_symT hp stop [134, 184] with [hlim]
  all_goals
    obtain ⟨hM1, hB1, hn1, rd1⟩ := heap_ok hlim hM hB (a := R .x11) (by omega) (by omega)
      (1#64 <<< (R .x12 &&& 63#64).toNat)
    obtain ⟨hW1, hR1, hS1⟩ := hX trivial
  -- back to the head
  · have hj2 : 2 ≤ j := by
      refine Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega)]; omega
    refine ih (j - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, ?_, rfl, ?_, ?_, by omega, ?_, h26, ?_, ?_, hn63,
      hLay.mono (by rw [hn1]), hM1, hB1⟩, hR1, hS1, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [rd1 18446744073709551472#64 (by tn)]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega
    · rw [rd1 18446744073709551480#64 (by tn)]; exact h480
    · rw [rd1 18446744073709551424#64 (by tn)]; exact h424
    · rw [toNat_add_ofNat (by omega), Nat.add_sub_cancel]; exact hW1
  -- the last word `1 << log_n`: on to the passes' head
  · have hn12 := congrArg BitVec.toNat hc
    rw [toNat_add_ofNat (by omega)] at hn12
    obtain ⟨hM2, hB2, hn2, rd2⟩ := heap_ok hlim hM1 hB1 (a := lp + R .x26 <<< 3) (by rw [hA26]; omega)
      (by rw [hA26, hn1]; omega) (1#64 <<< (regs .x11 &&& 63#64).toNat)
    obtain ⟨hM3, hn3⟩ := hM2.slot (a := top + 18446744073709551432#64) (v := lp + 8#64) hlim (by tn) (by tn)
    have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
    have hB3 := hB2.keep (X := ((MachineState.setMem M (R .x11) (1#64 <<< (R .x12 &&& 63#64).toNat)).setMem
      (lp + R .x26 <<< 3) (1#64 <<< (regs .x11 &&& 63#64).toNat)).setMem (top + 18446744073709551432#64) (lp + 8#64))
      (by rw [hn3]) (by omega) fun a h1 h2 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
    have hW2 := fill_push (a := lp + R .x26 <<< 3) (x := regs .x11) (i := (regs .x11).toNat) rfl (by omega)
      (by rw [show (regs .x11).toNat - 1 = (R .x12).toNat by omega]; exact hW1) (by rw [hA26]; omega) (by omega)
    obtain ⟨hR2, hS2⟩ := heap_vals (a := lp + R .x26 <<< 3) (v := 1#64 <<< (regs .x11 &&& 63#64).toNat) hlim hB1
      hR1 hS1 (by rw [hA26]; omega) (by rw [hA26]; omega) (by omega)
    obtain ⟨hR3, hS3⟩ := slot_vals (v := lp + 8#64) hB2 hR2 hS2 hM2.1.2.1 (by rw [e432]; omega) (by decide)
      (by decide) (by decide)
    refine hout _ _ ⟨⟨rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, hn63,
      hLay.mono (by rw [hn3, hn2, hn1]), hM3, hB3⟩, [1], (List.range' 1 (regs .x11).toNat).map Model.kShl,
      hR3, hS3, words_store hW2 (.inr (by rw [e432, kWords_length, List.length_map, List.length_range']; omega)),
      by rw [List.length_map, List.length_range'], rfl⟩
    all_goals try simp only [Tactic.rf]
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rd2 18446744073709551472#64 (by tn),
        rd1 18446744073709551472#64 (by tn)]
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rd2 18446744073709551480#64 (by tn),
        rd1 18446744073709551480#64 (by tn), h480]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by rw [hs26]; omega), hs26]; omega
    · simp
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rd2 18446744073709551480#64 (by tn),
        rd1 18446744073709551480#64 (by tn), h480]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rd2 18446744073709551424#64 (by tn),
        rd1 18446744073709551424#64 (by tn), h424]

set_option hygiene false in
/-- One of `reserve`'s preconditions on the layer's header (`log_n` words at `p`, `Lay` unless none). -/
local macro "rpre" : tactic => `(tactic| (
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp, h488]
    first
      | exact hn63
      | rcases hLay with h0 | ⟨l1, l2, l3, l4⟩
        · exact .inl h0
        · first
            | exact .inr (by unfold Env.Live; omega)
            | exact .inr ⟨l2, by unfold Env.Live; omega, l4⟩))

set_option rv_sym.heap true in
/-- **After the allocations with values**: `reserve(log_n)` of the layer, then the fill loop, or for `log_n = 1` the
    passes' head, or for `log_n = 0` the exit with `roots = [1]`. -/
theorem midW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 192 + needR ≤ need) (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfin : ∀ R M, FinInvW env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 278, ret, top⟩ :: rest, R, M⟩)
    (hfill : ∀ lp j R M, FInvW env ret top regs m lp j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ lp R M, OInvW env ret top regs m lp (regs .x11).toNat R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInvW env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hR, hS⟩
  have hlay := env.layout
  obtain ⟨-, -, -, -, h424, h488, h504, h480, hn63, hLay, hM, hB⟩ := id hI
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  obtain ⟨bc, bp, bC, bP, bL⟩ := hdrL top M
  have hX : True → _ := fun _ => And.intro hR hS
  clear hR hS
  rv_introT hI
  rv_symT hp stop [134, 184, 278] with [hL, hlim] using [hres]
  -- `reserve(0)`'s precondition (the layer's header, empty)
  iterate 4 rpre
  -- `log_n = 0`: the exit
  · have h0 : (regs .x11).toNat = 0 := by have := congrArg BitVec.toNat hc; simpa using this
    obtain ⟨hM1, hB1, -, rd1⟩ := res_ok hlim hM hB hret1_14 (fun a ha => by
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
      exact ha) keep1_1 hret1_25 hret1_15
    obtain ⟨hR, hS⟩ := hX trivial
    obtain ⟨hR1, -⟩ := res_vals (p := 0#64) (n := 0) hlim hnM hB hR (.inr (by simp)) hret1_14 (fun a ha => by
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
      exact ha) rd1
    refine hfin _ _ ⟨⟨rfl, ?_, ?_, hM1, hB1⟩, [1], hR1, by rw [h0]; rfl⟩
    · rw [rd1 18446744073709551424#64 (by tn) (by tn) (by tn)]; exact h424
    · rw [rd1 18446744073709551480#64 (by tn) (by tn) (by tn), h480, h0]; rfl
  -- `reserve(log_n)`'s precondition
  iterate 4 rpre
  all_goals
    obtain ⟨hM2, hB2, hn2, rd2⟩ := res_ok hlim hM hB hret2_14 (fun a ha => by
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
      exact ha) keep2_1 hret2_25 hret2_15
    have hn0 : (regs .x11).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq (by simpa using h))
    obtain ⟨l1, l2, l3, l4⟩ := hLay.resolve_left hn0
    have h496 : m2.getMem (top + 18446744073709551496#64) = M.getMem (top + 18446744073709551496#64) := by
      have := (hret2_17 (by rw [bC, bL, h488, h504]; simp)).2
      rwa [(hdrL top m2).2.2.2.1, bP] at this
    have g504 : m2.getMem (top + 18446744073709551504#64) = 0#64 := by
      rw [rd2 18446744073709551504#64 (by tn) (by tn) (by tn)]; exact h504
    have hnm2 := hM2.1.2.1
    have hL2 : Lay env m (regs .x11).toNat (m2.getMem (top + 18446744073709551496#64)) m2 :=
      ⟨by rw [h496]; exact l1, by rw [h496]; exact l2, by rw [h496]; omega, by rw [h496]; exact l4⟩
    obtain ⟨hR, hS⟩ := hX trivial
    obtain ⟨hR2, hS2⟩ := res_vals hlim hnM hB hR (hS.resolve_left hn0) hret2_14 (fun a ha => by
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
      exact ha) rd2
    rw [← h496] at hS2
  -- `log_n = 1`: the last word `1 << 1` stored, on to the passes' head
  · rw [h496, g504, BitVec.zero_shiftLeft, BitVec.add_zero]; exact hW.heapObj l2 (by omega)
  · rw [h496, g504, BitVec.zero_shiftLeft, BitVec.add_zero]; exact l4
  · have h1 : (regs .x11).toNat = 1 := by have := congrArg BitVec.toNat hc; simpa using this
    have hlp : (m2.getMem (top + 18446744073709551496#64) + m2.getMem (top + 18446744073709551504#64) <<< 3) =
        m2.getMem (top + 18446744073709551496#64) := by rw [g504, BitVec.zero_shiftLeft, BitVec.add_zero]
    rw [hlp]
    obtain ⟨hM3, hB3, hn3, rd3⟩ := heap_ok hlim hM2 hB2 (a := m2.getMem (top + 18446744073709551496#64))
      (by rw [h496]; omega) (by rw [h496]; omega) (1#64 <<< (regs .x11 &&& 63#64).toNat)
    obtain ⟨hM4, hn4⟩ := hM3.slot (a := top + 18446744073709551432#64)
      (v := m2.getMem (top + 18446744073709551496#64) + 8#64) hlim (by tn) (by tn)
    have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
    have hB4 := hB3.keep (X := (m2.setMem (m2.getMem (top + 18446744073709551496#64))
      (1#64 <<< (regs .x11 &&& 63#64).toNat)).setMem (top + 18446744073709551432#64)
        (m2.getMem (top + 18446744073709551496#64) + 8#64)) (by rw [hn4]) (by omega) fun a h1 h2 =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
    have rd : ∀ c : Word, c ≠ 18446744073709551432#64 → ∀ q, c.toNat + q = 2 ^ 64 → q ≤ 192 → q ≠ 128 →
        q ≠ 120 → ((m2.setMem (m2.getMem (top + 18446744073709551496#64))
          (1#64 <<< (regs .x11 &&& 63#64).toNat)).setMem (top + 18446744073709551432#64)
            (m2.getMem (top + 18446744073709551496#64) + 8#64)).getMem (top + c) = M.getMem (top + c) :=
      fun c hc' q hq hq1 hq2 hq3 => by
        have e : (top + c).toNat = top.toNat - q := by rw [BitVec.toNat_add]; omega
        rw [MachineState.getMem_setMem_ne (ne_off hc'), rd3 c (by omega), rd2 c (by omega) (by omega) (by omega)]
    have hW3 := fill_push (M := m2) (p := m2.getMem (top + 18446744073709551496#64))
      (a := m2.getMem (top + 18446744073709551496#64)) (x := regs .x11) rfl
      (by omega) (by rw [h1]; exact Runtime.WBufW.nil (BitVec.isLt _)) (by rw [h1]; omega)
      (by rw [h496]; omega)
    obtain ⟨hR3, hS3⟩ := heap_vals (a := m2.getMem (top + 18446744073709551496#64))
      (v := 1#64 <<< (regs .x11 &&& 63#64).toNat) hlim hB2 hR2 hS2 (by omega) (by omega) (by rw [h496]; omega)
    obtain ⟨hR4, hS4⟩ := slot_vals (v := m2.getMem (top + 18446744073709551496#64) + 8#64) hB3 hR3 hS3
      hM3.1.2.1 (by rw [e432]; omega) (by decide) (by decide) (by decide)
    refine hout (m2.getMem (top + 18446744073709551496#64)) _ _ ⟨⟨rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, by omega, ?_,
      ?_, hn63, hL2.mono (by rw [hn4, hn3]), hM4, hB4⟩, [1], (List.range' 1 (regs .x11).toNat).map Model.kShl,
      hR4, hS4, words_store hW3 (.inr (by rw [e432, kWords_length, List.length_map, List.length_range', h496]; omega)),
      by rw [List.length_map, List.length_range'], rfl⟩
    all_goals try simp only [Tactic.rf]
    · rw [rd _ (by decide) 144 rfl (by omega) (by omega) (by omega)]
    · rw [rd _ (by decide) 136 rfl (by omega) (by omega) (by omega), h480]
    · rw [g504, h1]; rfl
    · rw [g504, h1]; rfl
    · rw [h1]; rfl
    · rw [rd _ (by decide) 136 rfl (by omega) (by omega) (by omega), h480, h1]; rfl
    · rw [MachineState.getMem_setMem_eq]
    · rw [rd _ (by decide) 192 rfl (by omega) (by omega) (by omega)]; exact h424
  -- `log_n ≥ 2`: the fill loop
  · have h1 : (regs .x11).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    refine hfill (m2.getMem (top + 18446744073709551496#64)) ((regs .x11).toNat - 1) _ _ ⟨⟨rfl, rfl, rfl, ?_, rfl, ?_,
      ?_, by omega, ?_, ?_, ?_, ?_, hn63, hL2, hM2, hB2⟩, hR2, hS2, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [rd2 18446744073709551472#64 (by tn) (by tn) (by tn)]
    · simp only [BitVec.toNat_ofNat]; omega
    · simp only [BitVec.toNat_ofNat]; omega
    · rw [g504, BitVec.zero_shiftLeft, BitVec.add_zero]; simp only [BitVec.toNat_ofNat]
    · rw [g504, BitVec.zero_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [rd2 18446744073709551480#64 (by tn) (by tn) (by tn)]; exact h480
    · rw [rd2 18446744073709551424#64 (by tn) (by tn) (by tn)]; exact h424
    · exact Runtime.WBufW.nil (BitVec.isLt _)

end Rv64mc.Proof.Whir.SubspaceRootsW
