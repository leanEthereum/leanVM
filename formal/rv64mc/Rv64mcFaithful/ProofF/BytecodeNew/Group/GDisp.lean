/-
  Rv64mcFaithful.ProofF.BytecodeNew.Group.GDisp

  **The grouping loop's dispatch** in `Bytecode::new` (labels 518 to 527): pair `t` read (its word and position),
  then compared with the last group's word: a first or new word goes to the new group's entry (label 537,
  `NewSt`), a repeated word to the push of its position (label 528, `RepSt`) or, where the last group's vector is
  full (`len == cap`, the model's `|pos| = posCap |pos|` by `CapsAt`), to its growth (label 558, `GrowSt`). The memory
  is unchanged; the model's `groupOp1` and `groupStep` are decided here.

  ## Main results

  * `gdisp_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Group.GDefs

namespace Rv64mc.ProofF.BytecodeNew.Grp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.Heap.BlockMembers
open Rv64mc.Model (groupStep groupByWordRust wordPairs chunksW)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Spec.Walk (HalvesAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

-- measured 389k (`#count_heartbeats`, `Elab.async false`): one executor run, four exits
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
/-- **The dispatch** (labels 518 to 527): a new group, a position pushed, or the last group's vector grown first. -/
theorem gdisp_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap} {N : Word} {t : Nat}
    (hnew : ∀ R M, NewSt env sp res base bp ws ib E h₀ M0 N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1074, ret, top⟩ :: rest, R, M⟩)
    (hgrow : ∀ R M, GrowSt env sp res base bp ws ib E h₀ M0 N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1116, ret, top⟩ :: rest, R, M⟩)
    (hrep : ∀ R M, RepSt env sp res base bp ws ib E h₀ M0 N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1056, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GSt env sp res base bp ws ib E h₀ M0 N t R M → t < (sortedPairs (blk ws ib)).length →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI ht
  have hp := F.hp
  have hL := F.hL
  obtain ⟨-, hm0, hm, q, pbs, ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25⟩, hG⟩ := id hI
  have hG' := hG
  obtain ⟨hFm, h80, h88, h90, hq8, hRA, hCA, l, e, pk, u, hrun, ek, emb, epb, hA⟩ := hG'
  have hcan := hA.1.2.2.1
  have hbot := hA.1.1
  have htp := hA.1.2.1
  have hle := hw.heapEnd_le
  have hNb := hcan.block _ (List.mem_cons_self ..)
  simp only [Hole.stop] at hNb
  dsimp only at hbot htp hNb
  have hpair := hFm.pairs t ht
  rw [← h24] at hpair
  obtain ⟨hw1, hh1⟩ := hpair
  have eN : (R .x24).toNat = N.toNat + 16 * t := by rw [h24]; exact toNat_add_ofNat (by omega)
  have eN8 : (R .x24 + 8#64).toNat = N.toNat + 16 * t + 8 := by rw [toNat_add_ofNat (by omega), eN]
  have hN8 := Nat.mod_eq_zero_of_dvd hNb.2.1
  have hn := (msOf_length (blk ws ib) t).trans (min_le_right _ _)
  have hfitq := hRA.2.1
  have w1 : inWindow (R .x24) 8 = true := hw.heap (by rw [eN]; omega) (by rw [eN]; omega)
  have w2 : inWindow (R .x24 + 8#64) 2 = true := hw.heap (by rw [eN8]; omega) (by rw [eN8]; omega)
  have a1 : (R .x24).toNat % 8 = 0 := by rw [eN]; omega
  have a2 : (R .x24 + 8#64).toNat % 2 = 0 := by rw [eN8]; omega
  set n := (msOf (blk ws ib) t).length with hn_def
  have hn0 : R .x21 ≠ 0#64 → 0 < n := fun h => by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact absurd (by rw [h21, h0]) h
    · exact h0
  have es : (R .x25 + R .x21 <<< 5).toNat = q.toNat + 32 * n := by
    rw [h25, h21, BitVec.toNat_add, shl5_toNat (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have eA : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 32 → R .x21 ≠ 0#64 →
      (R .x25 + R .x21 <<< 5 + c).toNat = q.toNat + 32 * (n - 1) + (32 - k) := fun c k hc hk h0 => by
    have := hn0 h0
    rw [Rv64mc.Proof.Runtime.CloneT.toNat_add_neg hc (by rw [es]; omega), es]; omega
  have hqb : R .x21 ≠ 0#64 → q.toNat % 8 = 0 ∧ env.alloc.bottom ≤ q.toNat ∧ q.toNat + 32 * n ≤ env.alloc.top :=
    fun h0 => by
      have hne : msOf (blk ws ib) t ≠ [] := fun e => by have := hn0 h0; rw [hn_def, e] at this; simp at this
      have hmb : mbOf (msOf (blk ws ib) t) q = some ⟨q.toNat, alignSize (32 * memCap n)⟩ := by
        simp only [mbOf, membersBuf, hne, ite_false, List.head?_cons]
        rfl
      rw [hmb] at hA
      have hb := hA.1.2.2.1.block ⟨q.toNat, alignSize (32 * memCap n)⟩ (by simp)
      simp only [Hole.stop] at hb
      have h1 := memCap_ge n
      have h2 : 32 * memCap n ≤ alignSize (32 * memCap n) := by
        unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
      exact ⟨Nat.mod_eq_zero_of_dvd hb.2.1, by omega, by omega⟩
  have wA : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 8 ≤ k → k ≤ 32 → R .x21 ≠ 0#64 →
      inWindow (R .x25 + R .x21 <<< 5 + c) 8 = true := fun c k hc h8 hk h0 => by
    have := hn0 h0
    have := hqb h0
    exact hw.heap (by rw [eA c k hc hk h0]; omega) (by rw [eA c k hc hk h0]; omega)
  have aA : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k % 8 = 0 → k ≤ 32 → R .x21 ≠ 0#64 →
      (R .x25 + R .x21 <<< 5 + c).toNat % 8 = 0 := fun c k hc h8 hk h0 => by
    have := hqb h0
    rw [eA c k hc hk h0]; omega
  have hmem : R .x21 ≠ 0#64 → ∃ ms₀ last pbs₀ b', msOf (blk ws ib) t = ms₀ ++ [last] ∧
      pbs = pbs₀ ++ [b'] ∧ ResultAt M q ms₀ pbs₀ ∧ CapsAt M q ms₀ ∧ ms₀.length + 1 = n ∧
      M.getMem (R .x25 + R .x21 <<< 5 + 18446744073709551584#64) = last.1 ∧
      M.getMem (R .x25 + R .x21 <<< 5 + 18446744073709551592#64) = BitVec.ofNat 64 (posCap last.2.length) ∧
      M.getMem (R .x25 + R .x21 <<< 5 + 18446744073709551608#64) = BitVec.ofNat 64 last.2.length ∧
      M.getMem (q + BitVec.ofNat 64 (32 * ms₀.length) + 16#64) = BitVec.ofNat 64 b'.addr ∧
      last.2.length ≤ posCap last.2.length ∧ b'.size = alignSize (2 * posCap last.2.length) ∧
      HalvesAt M (BitVec.ofNat 64 b'.addr) last.2 ∧ last.2 ≠ [] ∧ last.2.length ≤ 16384 ∧
      R .x25 + R .x21 <<< 5 + 18446744073709551584#64 = q + BitVec.ofNat 64 (32 * ms₀.length) ∧
      R .x25 + R .x21 <<< 5 + 18446744073709551592#64 = q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64 ∧
      R .x25 + R .x21 <<< 5 + 18446744073709551608#64 = q + BitVec.ofNat 64 (32 * ms₀.length) + 24#64 := fun h0 => by
    have hpos := hn0 h0
    have hne : msOf (blk ws ib) t ≠ [] := fun e => by rw [hn_def, e] at hpos; simp at hpos
    obtain ⟨ms₀, last, hms⟩ : ∃ ms₀ last, msOf (blk ws ib) t = ms₀ ++ [last] := by
      rcases List.eq_nil_or_concat (msOf (blk ws ib) t) with h | ⟨L', b', hb⟩
      · exact absurd h hne
      · exact ⟨L', b', by rw [hb, List.concat_eq_append]⟩
    have hl : ms₀.length + 1 = n := by rw [hn_def, hms]; simp
    rw [hms] at hRA hCA
    obtain ⟨pbs₀, b', rfl, hR0, hmb⟩ := resultAt_split hRA
    obtain ⟨h0', c, h8, h16, h24', hlc, hsz, hh⟩ := hmb
    have hc8 := hCA ms₀.length (by simp)
    rw [List.getElem_append_right (by omega)] at hc8
    simp only [Nat.sub_self, List.getElem_cons_zero] at hc8
    have hb'mem : b' ∈ (⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ :: (mbOf (msOf (blk ws ib) t) q).toList ++
        (pbs₀ ++ [b']) ++ E) := by simp
    have hbb := hA.1.2.2.1.block b' hb'mem
    simp only [Hole.stop] at hbb
    have hcs : 2 * c ≤ alignSize (2 * c) := by
      unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
    have hpl := posCap_le last.2.length
    have hll : last.2.length ≤ 16384 := by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun g : Word × List (BitVec 16) => g.2.length)
        (show last ∈ msOf (blk ws ib) t by rw [hms]; simp))
      have h2 := Rv64mc.Model.pairsOf_foldl_groupStep ((sortedPairs (blk ws ib)).take t) []
      have h3 : ((msOf (blk ws ib) t).map fun g => g.2.length).sum =
          (Rv64mc.Model.pairsOf (msOf (blk ws ib) t)).length := by
        generalize msOf (blk ws ib) t = ms
        induction ms with
        | nil => rfl
        | cons g ms ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          show _ = (g.2.map _ ++ Rv64mc.Model.pairsOf ms).length
          simp
      unfold msOf at h3 this
      rw [h3, h2] at this
      simp [Rv64mc.Model.pairsOf] at this
      omega
    have hceq : c = posCap last.2.length := by
      have := hc8.symm.trans h8
      have := congrArg BitVec.toNat this
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    subst hceq
    have eq0 : R .x25 + R .x21 <<< 5 + 18446744073709551584#64 = q + BitVec.ofNat 64 (32 * ms₀.length) :=
      BitVec.eq_of_toNat_eq (by rw [eA _ 32 rfl (by norm_num) h0, toNat_add_ofNat (by omega)]; omega)
    have eq8 : R .x25 + R .x21 <<< 5 + 18446744073709551592#64 = q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64 :=
      BitVec.eq_of_toNat_eq (by
        rw [eA _ 24 rfl (by norm_num) h0, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega),
          toNat_add_ofNat (by omega)]; omega)
    have eq24 : R .x25 + R .x21 <<< 5 + 18446744073709551608#64 =
        q + BitVec.ofNat 64 (32 * ms₀.length) + 24#64 :=
      BitVec.eq_of_toNat_eq (by
        rw [eA _ 8 rfl (by norm_num) h0, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega),
          toNat_add_ofNat (by omega)]; omega)
    exact ⟨ms₀, last, pbs₀, b', hms, rfl, hR0, capsAt_init hCA, hl, by rw [eq0, h0'], by rw [eq8, hc8],
      by rw [eq24, h24'], h16, hlc, hsz, hh, msOf_ne _ _ last (by rw [hms]; simp), hll, eq0, eq8, eq24⟩
  have e27 : R .x21 <<< 5 = BitVec.ofNat 64 (32 * n) :=
    BitVec.eq_of_toNat_eq (by rw [h21, shl5_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  rv_introT hI
  rv_symT hp stop [1074, 1056, 1116] with [hL]
  · exact w1
  · exact w2
  · -- a first group
    have hn00 : n = 0 := by
      have := congrArg BitVec.toNat ((h21.symm.trans hc))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    have hms : msOf (blk ws ib) t = [] := List.length_eq_zero_iff.mp hn00
    refine hnew _ _ ⟨ht, hm, ?_, ?_, hw1, ?_, ?_, q, pbs, ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25⟩, hG⟩
    · rw [hms]; rfl
    · rw [msOf_succ ht, hms]; rfl
    · show BitVec.zeroExtend 64 (M.getHalfword (R .x24 + 8#64)) = _; rw [hh1]
    · show R .x21 <<< 5 = _; rw [e27, ← hn_def]
  · exact wA _ 32 rfl (by norm_num) (by norm_num) (by assumption)
  · exact aA _ 32 rfl (by norm_num) (by norm_num) (by assumption)
  · -- a new word
    obtain ⟨ms₀, last, pbs₀, b', hms, -, -, -, -, hl, -, -, -, -, -, -, -, -, -, -, -⟩ := hmem hc_1
    have hlw : last.1 ≠ (sortedPairs (blk ws ib))[t].1 := fun e => hc (by rw [hl, e, ← hw1])
    refine hnew _ _ ⟨ht, hm, ?_, ?_, hw1, ?_, ?_, q, pbs, ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25⟩, hG⟩
    · rw [hms]; simp [groupOp1, hlw]
    · rw [msOf_succ ht, hms]; simp [groupStep, hlw]
    · show BitVec.zeroExtend 64 (M.getHalfword (R .x24 + 8#64)) = _; rw [hh1]
    · show R .x21 <<< 5 = _; rw [e27, ← hn_def]
  · exact wA _ 24 rfl (by norm_num) (by norm_num) (by assumption)
  · exact aA _ 24 rfl (by norm_num) (by norm_num) (by assumption)
  · exact wA _ 8 rfl (by norm_num) (by norm_num) (by assumption)
  · exact aA _ 8 rfl (by norm_num) (by norm_num) (by assumption)
  · -- the last group's vector full
    obtain ⟨ms₀, last, pbs₀, b', hms, -, -, -, hl1, hlw, hlc, hll, -, -, -, -, hne, h16k, -, -, -⟩ := hmem hc_1
    have hw' : last.1 = (sortedPairs (blk ws ib))[t].1 := by rw [← hlw, hc_2, hw1]
    have hlen : last.2.length = posCap last.2.length := by
      have hpc := posCap_le last.2.length
      have := congrArg BitVec.toNat (hll.symm.trans (hc.trans hlc))
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    refine hgrow _ _ ⟨ht, hm, ms₀, last.2, by rw [hms, ← hw'], hlen, ?_, ?_, ?_, q, pbs,
      ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25⟩, hG⟩
    · show R .x25 + R .x21 <<< 5 = R .x25 + BitVec.ofNat 64 (32 * n); rw [e27]
    · exact hll
    · show BitVec.zeroExtend 64 (M.getHalfword (R .x24 + 8#64)) = _; rw [hh1]
  · -- a position pushed with room
    obtain ⟨ms₀, last, pbs₀, b', hms, hpbs, hR0, hC0, hl1, hlw, hlc, hll, h16, hle', hsz, hh, hne, h16k, eq0, eq8,
      eq24⟩ := hmem hc_1
    have hw' : last.1 = (sortedPairs (blk ws ib))[t].1 := by rw [← hlw, hc_2, hw1]
    have hpc := posCap_le last.2.length
    have hlen : last.2.length ≠ posCap last.2.length := fun e => hc (by rw [hll, hlc, ← e])
    have hl1' : 1 ≤ last.2.length := List.length_pos_iff.mpr hne
    have hop : groupOp1 (msOf (blk ws ib) t) (sortedPairs (blk ws ib))[t] = [] := by
      rw [hms]; simp [groupOp1, hw', hlen]
    obtain ⟨-, -, -, -, -, -, -, hHp⟩ := hG
    refine hrep _ _ ⟨ht, hm, ms₀, last.2, by rw [hms, ← hw'], hFm, q, pbs₀, b', posCap last.2.length,
      ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25⟩, ?_, hll, ?_, h80, h88, h90, hR0, hC0, ?_, ?_, ?_, ?_,
      by omega, ?_, hsz, hh, by rw [← hl1] at hfitq; rw [hms]; simpa using hfitq, ?_⟩
    · show R .x25 + R .x21 <<< 5 = q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length)
      rw [e27, h25]
    · show BitVec.zeroExtend 64 (M.getHalfword (R .x24 + 8#64)) = _; rw [hh1]
    · rw [← eq0, hlw, hw']
    · rw [← eq8, hlc]
    · exact h16
    · rw [← eq24, hll]
    · rw [posCap_succ hl1', ite_eq_right_iff.mpr (fun h => absurd h hlen)]
    · rw [gOps_succ ht, hop, List.append_nil, ← hpbs]; exact hHp

end Rv64mc.ProofF.BytecodeNew.Grp

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.gdisp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.gdisp_ok
