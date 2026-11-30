/-
  Rv64mc.Proof.Layout.BuildLayoutF.Entry

  `build_layout` (function 45) from its entry to label 48, with the values: the checks the entry makes against the
  Model's guard (`Guard`). The bytecode's length is a power of two (`n - 1 < n ^ (n - 1)`, `pow_none`, `pow_some`)
  whose log the de Bruijn table gives (`debruijn`), `log_memory - 1 ≤ 29` (`lm_iff`), every row at most `2^30` (the
  rows loop, `rowsLoopF`, which keeps the log in `x13` and the rows checked so far). Every failed check returns `Err`
  with the guard false (`errPostF`, `retOkG`), so that the Model refuses too.

  ## Main definitions

  * `RowsOk`, `LRF`

  ## Main results

  * `heapKept`, `row_get`, `retOkG`, `errPostF`, `pow_none`, `pow_some`, `debruijn`, `lm_iff`, `rowsLoopF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.Inv
import Rv64mc.Proof.Bytecode.IsValidEncoding

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT
open Rv64mc.Proof.Layout.StateDerivedT (get_ne)
open Rv64mc.Spec.Transcript (HeapKept keepWords)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl d_c64_b1d69b10_words)

variable {env : Env}

/-! ## What the run keeps of the rows -/

/-- **The run keeps the heap below `NEXT` at the entry**: it writes only its stack, fresh heap and `sret`. -/
theorem heapKept {ret top : Word} {regs : Reg → Word} {m M : MachineState} (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hpre : PreT env regs m) (hM : Mem env ret top regs m M) :
    HeapKept env m M := by
  obtain ⟨⟨hs1, -⟩, -⟩ := hpre
  rw [h2] at hs1
  have hlay := env.layout
  have := hM.1.2.1
  have := hM.next_le
  refine HeapKept.of_frame hM.1 (by omega) fun b hb => ?_
  unfold OutT InRange at hb
  omega

/-- **Row `j`**, read in a memory the run reached. -/
theorem row_get {ret top : Word} {regs : Reg → Word} {m M : MachineState} {rows : List Word} (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hpre : PreT env regs m) (hM : Mem env ret top regs m M)
    (hw : WordsAt m (regs .x13) rows)
    (hl : env.Live m (regs .x13) (8 * rows.length)) {j : Nat} (hj : j < rows.length) :
    M.getMem (regs .x13 + BitVec.ofNat 64 (8 * j)) = rows[j] :=
  (keepWords (heapKept h2 hlim hpre hM) hw hl).2 j hj

/-! ## The return with `Err` -/

set_option rv_sym.heap true in
/-- **The return**, from label 87 (pc 174), for any postcondition the memory meets. -/
theorem retOkG {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env Post OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) :
    ∀ R M, R .x2 = top + 18446744073709551072#64 → Mem env ret top regs m M →
      (∀ r', Post regs m r' M) → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 hM hP
  have hS := fun _ : True => hM.sv
  rv_introT r2
  rv_symT hp with [_hL]
  all_goals first
    | exact hM.1
    | exact hM.2.2.1
    | exact hM.2.1
    | exact hP _
    | (obtain ⟨-, -, -, -, -, -, s21, s22, s23, s24, s25, s26, s27⟩ := hS trivial
       simp only [s21, s22, s23, s24, s25, s26, s27])

/-- **`Err` at `sret` where the guard fails**: `Mem` kept, and the functional postcondition, the Model refusing. -/
theorem errPostF {ret top : Word} {regs : Reg → Word} {m M : MachineState} {v : Word} {bc : BytecodeRust}
    {rows : List Word} (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (hpre : PreT env regs m) (hM : Mem env ret top regs m M) (hg : ¬ Guard bc.len (regs .x12) rows) :
    Mem env ret top regs m ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v) ∧
      ∀ r', PostF env bc rows regs m r'
        ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v) := by
  obtain ⟨hM', hP⟩ := err_mem (v := v) h2 hlim hpre hM
  refine ⟨hM', fun r' => ⟨hP r', ?_⟩⟩
  unfold Spec.Layout.BuildLayout.Post
  rw [buildLayoutRust_none hg]
  obtain ⟨⟨hs1, hs2⟩, -⟩ := hpre
  rw [h2] at hs1
  show MachineState.getMem _ (regs .x10 + BitVec.ofNat 64 0) = _
  rw [BitVec.add_zero, get_ne (by rw [toNat_add_ofNat (by omega)]; omega), MachineState.getMem_setMem_eq]
  rfl

/-! ## The bytecode length's log -/

/-- A word failing the code's power-of-two test (`n - 1 < n ^ (n - 1)`) has no `log2_strict`. -/
theorem pow_none {w : Word} (h : ¬ w + 18446744073709551615#64 < w ^^^ (w + 18446744073709551615#64)) :
    log2StrictRust w = none := by
  have hw : w = BitVec.ofNat 64 w.toNat := by simp
  rw [hw, Proof.Bytecode.IsValidEncoding.pow2_iff w.isLt] at h
  rw [log2StrictRust_eq, LeanVM.Protocol.Verifier.log2Strict, ite_eq_right_iff]
  intro hc
  exact absurd (Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.1 ⟨by omega, hc.2⟩) h

/-- A word passing it is `2^h`, its `log2_strict` `h`. -/
theorem pow_some {w : Word} (h : w + 18446744073709551615#64 < w ^^^ (w + 18446744073709551615#64)) :
    ∃ h, h < 64 ∧ w = BitVec.ofNat 64 (2 ^ h) ∧ log2StrictRust w = some h := by
  have hw : w = BitVec.ofNat 64 w.toNat := by simp
  rw [hw, Proof.Bytecode.IsValidEncoding.pow2_iff w.isLt] at h
  obtain ⟨k, hk⟩ := h
  have hlt : k < 64 := by
    have := w.isLt
    rw [hk] at this
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have e : w = BitVec.ofNat 64 (2 ^ k) := by rw [hw, hk]
  exact ⟨k, hlt, e, by rw [e]; exact log2StrictRust_two_pow hlt⟩

/-- The de Bruijn table's entry for `2^h` is `h`. -/
theorem debruijn_table (h : Nat) (hh : h < 64) :
    BitVec.zeroExtend 64 (extractByte (d_c64_b1d69b10_words.getD
      ((((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * 151050438420815295#64) >>> 58).toNat
        / 8) 0)
      ((((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * 151050438420815295#64) >>> 58).toNat
        % 8)) = BitVec.ofNat 64 h := by
  interval_cases h <;> decide

/-- **The log the code reads for `2^h`** from the de Bruijn table, 8-byte aligned in the static data. -/
theorem debruijn {d : DataRef} {M : MachineState} (hw : DataRef.Words env d d_c64_b1d69b10_words)
    (hs : env.Static M) (hB : (d.hi + d.lo).toNat % 8 = 0) (hBn : (d.hi + d.lo).toNat + 64 < 2 ^ 64) {h : Nat}
    (hh : h < 64) :
    BitVec.zeroExtend 64 (M.getByte (d.hi + d.lo +
      ((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * 151050438420815295#64) >>> 58)) =
      BitVec.ofNat 64 h := by
  generalize hI : ((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * 151050438420815295#64) >>> 58 = I
  have hT := debruijn_table h hh
  simp only [hI] at hT
  have hI64 : I.toNat < 64 := by
    rw [← hI, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * 151050438420815295#64)).isLt
    omega
  have e : d.hi + d.lo + I = (d.hi + d.lo + BitVec.ofNat 64 (8 * (I.toNat / 8))) + BitVec.ofNat 64 (I.toNat % 8) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      omega)
  have hk : I.toNat / 8 < d_c64_b1d69b10_words.length := by simp [d_c64_b1d69b10_words]; omega
  rw [e, Proof.Transcript.getByte_aligned (by rw [toNat_add_ofNat (by omega)]; omega) (by omega), hw.get hs _ hk,
    ← hT, List.getD_eq_getElem _ _ hk]

/-- `log_memory - 1 ≤ 29` is `1 ≤ log_memory ≤ 30`. -/
theorem lm_iff (x : Word) : x + 18446744073709551615#64 ≤ 29#64 ↔ 1#64 ≤ x ∧ x ≤ 30#64 := by
  have e : (x + 18446744073709551615#64).toNat = (x.toNat + 18446744073709551615) % 2 ^ 64 := by
    rw [BitVec.toNat_add]; rfl
  rw [BitVec.le_def, BitVec.le_def, BitVec.le_def, e, show (1#64 : Word).toNat = 1 from rfl,
    show (29#64 : Word).toNat = 29 from rfl, show (30#64 : Word).toNat = 30 from rfl]
  have := x.isLt
  rcases Nat.eq_zero_or_pos x.toNat with h | h
  · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by norm_num)]; omega
  · rw [show x.toNat + 18446744073709551615 = (x.toNat - 1) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- `log_bytecode = log - 4 < 31` is the guard's `4 ≤ log ≤ 34`. -/
theorem lb_iff {ll : Nat} (hl : ll < 64) :
    BitVec.ofNat 64 ll + 18446744073709551612#64 < 31#64 ↔ 4 ≤ ll ∧ ll ≤ 34 := by
  have e1 : (BitVec.ofNat 64 ll).toNat = ll := by rw [BitVec.toNat_ofNat]; omega
  have e : (BitVec.ofNat 64 ll + 18446744073709551612#64).toNat = (ll + 18446744073709551612) % 2 ^ 64 := by
    rw [BitVec.toNat_add, e1]; rfl
  rw [BitVec.lt_def, e, show (31#64 : Word).toNat = 31 from rfl]
  rcases Nat.lt_or_ge ll 4 with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show ll + 18446744073709551612 = (ll - 4) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## The rows loop -/

/-- The rows before `j` are at most `2^30`. -/
def RowsOk (rows : List Word) (j : Nat) : Prop := ∀ t (ht : t < rows.length), t < j → rows[t] ≤ 1073741824#64

/-- The rows' check of the guard, from all rows. -/
theorem rowsOk_all {rows : List Word} (h : RowsOk rows rows.length) :
    (rows.all fun r ↦ r ≤ 1#64 <<< 30) = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
  simpa using h t ht ht

/-- A row past `2^30` fails the guard. -/
theorem guard_row {len : Nat} {lm : Word} {rows : List Word} {t : Nat} (ht : t < rows.length)
    (h : ¬ rows[t] < 1073741825#64) : ¬ Guard len lm rows := by
  rintro ⟨-, -, -, -, h3, -, -⟩
  have := List.all_eq_true.1 h3 _ (List.getElem_mem ht)
  simp only [decide_eq_true_eq] at this
  rw [BitVec.le_def] at this
  rw [BitVec.lt_def] at h
  have e : (1#64 <<< 30 : Word).toNat = 1073741824 := rfl
  simp only [e] at this
  simp at h
  omega

/-- **The rows loop's head** (label 42) with `k` rows left: `LR`, the log in `x13`, the rows checked so far. -/
def LRF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (rows : List Word) (ll k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LR env top ret regs m k R M ∧ R .x13 = BitVec.ofNat 64 ll ∧ RowsOk rows ((regs .x14).toNat - k)

set_option rv_sym.heap true in
/-- **The rows loop**, from its head (pc 84) to label 48 (pc 96) with every row checked, or a row past `2^30`: the
    guard false and the return with `Err`. -/
theorem rowsLoopF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List Word} {ll : Nat}
    (hk : ∀ r' m', HoldsT.post env (PostF env bc rows) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hrl : regs .x14 = BitVec.ofNat 64 rows.length)
    (hrw : WordsAt m (regs .x13) rows) (hlv : env.Live m (regs .x13) (8 * rows.length))
    (h48 : ∀ R M, R .x2 = top + 18446744073709551072#64 → ER regs R → R .x13 = BitVec.ofNat 64 ll →
      Mem env ret top regs m M → (rows.all fun r ↦ r ≤ 1#64 <<< 30) = true →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LRF env top ret regs m rows ll k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LRF env top ret regs m rows ll) fun k R M hI ih => ?_
  obtain ⟨⟨r2, hE, hM, hkn, r16, r5, r17⟩, r13, hok⟩ := hI
  have hlay := env.layout
  have htl := hW.top_le
  have hrows := hpre.2.2.2.2
  have hs := hpre.1
  rw [h2] at hs
  unfold PlacementNextT.StackObj at hs
  have r10 := hE.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hn : (regs .x14).toNat = rows.length := by
    rw [hrl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hrw.1; omega)
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  replace hE : True → ER regs R := fun _ => hE
  replace hok : True → RowsOk rows ((regs .x14).toNat - k) := fun _ => hok
  rv_introT r2
  rv_symT hp stop [84, 96, 174] with [hL]
  · have hk0 : k = 0 := by
      have h0 : R .x16 = 0#64 := ‹_›
      rw [r16] at h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat] at this
      have : 8 * k < 2 ^ 64 := by have := hrw.1; omega
      simp at *; omega
    subst hk0
    refine h48 _ _ (by rw [Tactic.rf_get_x2]) (hE trivial) r13 (hM trivial) (rowsOk_all ?_)
    have := hok trivial; rwa [hn, Nat.sub_zero] at this
  all_goals
    have hk0 : k ≠ 0 := fun h0 => absurd (show R .x16 = 0#64 by rw [r16, h0]) (by assumption)
    have hn0 : (regs .x14).toNat ≠ 0 := by omega
    obtain ⟨hwr, har⟩ := hrows.resolve_left hn0
    have hlt := hwr.lt
    have e5 : (R .x5).toNat = (regs .x13).toNat + 8 * ((regs .x14).toNat - k) := by
      rw [r5, toNat_add_ofNat (by omega)]
    obtain ⟨w5, a5⟩ := hwr.dword hWM har e5 (by omega) (by omega)
    have hj : (regs .x14).toNat - k < rows.length := by omega
    have g5 : M.getMem (R .x5) = rows[(regs .x14).toNat - k] := by
      rw [r5]; exact row_get h2 hlim hpre (hM trivial) hrw hlv hj
  · exact w5
  · exact a5
  · refine ih (k - 1) _ _ (by omega) ⟨⟨by rw [Tactic.rf_get_x2], ?_, hM trivial, by omega, ?_, ?_, ?_⟩, r13, ?_⟩
    · obtain ⟨e10, e11, e12, e14, e20, e8, e9, e18, e19, e21, e22, e23, e24, e25, e26, e27⟩ := hE trivial
      exact ⟨e10, e11, e12, e14, e20, e8, e9, e18, e19, e21, e22, e23, e24, e25, e26, e27⟩
    · rw [Tactic.rf_get_x16, r16, show 8 * k = 8 * (k - 1) + 8 by omega, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc,
        show (8#64 + 18446744073709551608#64 : Word) = 0#64 from rfl, BitVec.add_zero]
    · rw [Tactic.rf_get_x5, r5, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
    · rw [Tactic.rf_get_x17]; exact r17
    · have hc : M.getMem (R .x5) < 1073741825#64 := by rwa [← r17]
      rw [g5] at hc
      intro t ht htj
      rcases Nat.lt_or_ge t ((regs .x14).toNat - k) with h | h
      · exact hok trivial t ht h
      · have e : t = (regs .x14).toNat - k := by omega
        subst e
        rw [BitVec.le_def]; rw [BitVec.lt_def] at hc; simp at hc ⊢; omega
  · have hc : ¬ M.getMem (R .x5) < 1073741825#64 := by rw [← r17]; exact BitVec.not_lt.2 ‹_›
    rw [g5] at hc
    obtain ⟨hM', hP⟩ := errPostF (v := 15#64) (bc := bc) h2 hlim hpre (hM trivial) (guard_row hj hc)
    rw [← r10] at hM' hP
    exact retOkG hp hL hk hW hlim h16 _ _ (by rw [Tactic.rf_get_x2]) hM' hP

end Rv64mc.Proof.Layout.BuildLayoutF
