/-
  Rv64mcFaithful.ProofF.Whir.SampleQueries.Push

  `sample_queries`' push (labels 111 to 123, 137 to 139): the masked chunk stored at `P + 8 k`, the length raised
  (`push_mem`), then the inner loop goes round (label 105, `II` at `k + 1`), or the outer loop does (label 78, `OI` at
  `k + 1`), or the result is complete (label 140, `FinS`); the Model's `queryChunks` and outer loop step alike
  (`SampleQueriesP.qc_step`, `qc_stop`, `loop_stop`).

  ## Main results

  * `push_mem`, `push`
-/

import Rv64mcFaithful.ProofF.Whir.SampleQueries.Chunk
import Rv64mcFaithful.ProofF.BytecodeNew.Head

namespace Rv64mc.ProofF.Whir.SampleQueries

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.ProofF.BytecodeNew (canon_apart)
open Rv64mc.GenF.Verifier.Whir.SampleQueries (Link tmpl)

/-- **One position pushed**: `v` stored at `P + 8 k` (inside the result's block, `k < count`) and the length `k + 1`
stored in the frame keep what the loops carry, with `v` appended to the result. -/
theorem push_mem {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m M : MachineState} {s : Model.SpongeRust} {P v : Word} {k : Nat} {r : List Word}
    (E : Ent env p i L needD t live τ Q ret top rest regs m) (hK : Kp env live top ret regs m M)
    (hHb : Hb env live τ regs m P M) (hL : Loc top regs P k M) (hR : Res P r M) (hS : SpongeAt M (spg regs) s)
    (hr : r.length = k) (hk : k < (regs .x13).toNat) (hlt : (regs .x13).toNat < 2 ^ 60) :
    let M' := (M.setMem (P + BitVec.ofNat 64 (8 * k)) v).setMem (top + 18446744073709551480#64)
      (BitVec.ofNat 64 k + 1#64)
    Kp env live top ret regs m M' ∧ Hb env live τ regs m P M' ∧ Loc top regs P (k + 1) M' ∧ Res P (r ++ [v]) M' ∧
      SpongeAt M' (spg regs) s := by
  intro M'
  have hw := E.win
  have hstk := E.stk
  have hsp := E.sp
  have wf := hw.winFacts
  unfold WinFacts at wf
  obtain ⟨h', hA, hfresh, hstop⟩ := hHb
  have hc0 := hA.1.2.2.1
  have hb := hc0.block _ (List.mem_cons_self ..)
  have hbot := hA.1.1
  have htp := hA.1.2.1
  simp only [Hole.stop] at hb
  have hla : 8 * (regs .x13).toNat ≤ alignSize (8 * (regs .x13).toNat) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have ea : (P + BitVec.ofNat 64 (8 * k)).toNat = P.toNat + 8 * k := toNat_add_ofNat (by omega)
  have hin : (⟨P.toNat, alignSize (8 * (regs .x13).toNat)⟩ : Hole).Mem (P.toNat + 8 * k) := by
    simp only [Hole.Mem, Hole.stop]; omega
  have hap := canon_apart hc0 hin
  have hF : FrameW (fun x => x = P + BitVec.ofNat 64 (8 * k)) M (M.setMem (P + BitVec.ofNat 64 (8 * k)) v) :=
    (FrameW.refl _ _).setMem rfl
  obtain ⟨hsv, hfr, hst, hcd⟩ := hK
  have far : ∀ y : Word, top.toNat - 176 ≤ y.toNat → (M.setMem (P + BitVec.ofNat 64 (8 * k)) v).getMem y = M.getMem y :=
    fun y h1 => hF y fun h => by subst h; omega
  have e : ∀ c q : Nat, c + q = 2 ^ 64 → q ≤ 176 → 0 < q → (top + BitVec.ofNat 64 c).toNat = top.toNat - q :=
    fun c q h1 h2 h3 => by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have kf : ∀ c q : Nat, c + q = 2 ^ 64 → q ≤ 176 → 0 < q →
      (M.setMem (P + BitVec.ofNat 64 (8 * k)) v).getMem (top + BitVec.ofNat 64 c) =
        M.getMem (top + BitVec.ofNat 64 c) :=
    fun c q h1 h2 h3 => by have := e c q h1 h2 h3; exact far _ (by omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hsv
  have K1 : Kp env live top ret regs m (M.setMem (P + BitVec.ofNat 64 (8 * k)) v) :=
    ⟨⟨(kf _ 8 rfl (by omega) (by omega)).trans s1, (kf _ 16 rfl (by omega) (by omega)).trans s2,
      (kf _ 24 rfl (by omega) (by omega)).trans s3, (kf _ 32 rfl (by omega) (by omega)).trans s4,
      (kf _ 40 rfl (by omega) (by omega)).trans s5, (kf _ 48 rfl (by omega) (by omega)).trans s6,
      (kf _ 56 rfl (by omega) (by omega)).trans s7, (kf _ 64 rfl (by omega) (by omega)).trans s8,
      (kf _ 72 rfl (by omega) (by omega)).trans s9, (kf _ 80 rfl (by omega) (by omega)).trans s10,
      (kf _ 88 rfl (by omega) (by omega)).trans s11, (kf _ 96 rfl (by omega) (by omega)).trans s12,
      (kf _ 104 rfl (by omega) (by omega)).trans s13⟩,
      hfr.trans hF fun x hx => by subst hx; exact HeapW.free (by omega) (by omega) (by rw [ea]; exact hap.2),
      EnvH.static_setMem hst (.inl (by omega)), by simp only [MachineState.code_setMem, hcd]⟩
  have A1 := allocAt_keep' hA hF fun x hx => by subst hx; exact ⟨by omega, by rw [ea]; exact hap.1⟩
  have S1 := sponge_keep hS hF (fun x h1 h2 h => by
      subst h
      rcases sponge_in E (x := P + BitVec.ofNat 64 (8 * k)) (by rw [spg_eq] at h1; exact h1)
          (by rw [spg_eq] at h2; exact h2) with h | ⟨b, hb', hm⟩
      · omega
      · rw [ea] at hm; exact hap.2 b hb' hm)
    (by obtain ⟨-, -, -, hS0, -, hd, -⟩ := E.pre; have := sponge_where hS0 (hsp ▸ hd)
        rcases this with h | h <;> omega)
  have q136 := e _ 136 rfl (by omega) (by omega)
  obtain ⟨K2, A2, S2⟩ := store_local (a := top + 18446744073709551480#64) (v := BitVec.ofNat 64 k + 1#64) E K1 A1 S1
    (by omega) (by omega)
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := hL
  refine ⟨K2, ⟨h', A2, hfresh, hstop⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun j hj => ?_, S2⟩
  · have := e _ 176 rfl (by omega) (by omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), kf _ 176 rfl (by omega) (by omega), l0]
  · have := e _ 168 rfl (by omega) (by omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), kf _ 168 rfl (by omega) (by omega), l1]
  · have := e _ 160 rfl (by omega) (by omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), kf _ 160 rfl (by omega) (by omega), l2]
  · have := e _ 152 rfl (by omega) (by omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), kf _ 152 rfl (by omega) (by omega), l3]
  · have := e _ 144 rfl (by omega) (by omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), kf _ 144 rfl (by omega) (by omega), l4]
  · rw [MachineState.getMem_setMem_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp
  · simp only [List.length_append, List.length_singleton] at hj
    have ej : (P + BitVec.ofNat 64 (8 * j)).toNat = P.toNat + 8 * j := toNat_add_ofNat (by omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), List.getElem_append_left (by omega)]
      exact hR j (by omega)
    · obtain rfl : j = k := by omega
      rw [MachineState.getMem_setMem_eq, List.getElem_append_right (by omega)]
      simp [hr]

theorem res_congr {P : Word} {l l' : List Word} {M : MachineState} (h : Res P l M) (e : l = l') : Res P l' M :=
  e ▸ h

/-- The ground's tag word is the sponge's: two memories holding the same sponge agree on it. -/
theorem tag_eq {M M' : MachineState} {a : Word} {s : Model.SpongeRust} (h : SpongeAt M a s) (h' : SpongeAt M' a s) :
    M'.getMem a = M.getMem a := by
  cases hg : s.ground with
  | none => rw [tag_none h hg, tag_none h' hg]
  | some c => rw [(tag_some h hg).1, (tag_some h' hg).1]

theorem ofNat_succ (k : Nat) : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])

theorem ofNat_addw (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])

set_option rv_sym.heap true in
/-- **The push** (labels 111 to 123, 137 to 139), from label 111 to either loop's head or the exit. -/
theorem push {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (E : Ent env p i L needD t live τ Q ret top rest regs m) {P : Word} {d k : Nat}
    (h210 : ∀ R M, II env t live τ top ret regs m P d (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩)
    (h156 : ∀ R M, OI env t live τ top ret regs m P d (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 156, ret, top⟩ :: rest, R, M⟩)
    (h280 : ∀ R M, FinS env t live τ top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 280, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IJ env t live τ top ret regs m P d k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  obtain ⟨h2, h8, h19, h20, h23, h27, h9, h21, h14, hK, hHb, hlog, hlt, hk, hLoc, c0, c1, sh, r, tc,
    F, G, h25, h18, h26, h22, hch, hr, hsh, hG, hF, hRes, hSp, hrun⟩ := hI
  have hK' := hK
  obtain ⟨-, -, hst, hcd⟩ := hK'
  have wf := hw.winFacts
  unfold WinFacts at wf
  have hHb' := hHb
  obtain ⟨h', hA, hfresh, hstop⟩ := hHb'
  have hb := hA.1.2.2.1.block _ (List.mem_cons_self ..)
  have hbot := hA.1.1
  have htp := hA.1.2.1
  simp only [Hole.stop] at hb
  have hla : 8 * (regs .x13).toNat ≤ alignSize (8 * (regs .x13).toNat) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have ea : (P + BitVec.ofNat 64 (8 * k)).toNat = P.toNat + 8 * k := toNat_add_ofNat (by omega)
  have hPw : inWindow (P + BitVec.ofNat 64 (8 * k)) 8 = true := inWindow_iff.2 (.inl (by omega))
  have hd64 : d < 64 := by
    have := eq_two_pow (by rw [← Model.log2StrictRust_eq]; exact hlog)
    have hl := (regs .x12).isLt
    by_contra hc
    have : 2 ^ 64 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have c168 : ∀ v, (M.setMem (P + BitVec.ofNat 64 (8 * k)) v).getMem (top + 18446744073709551448#64) = regs .x13 :=
    fun v => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        rw [ea, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      exact hLoc.2.1
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h20 (And.intro h23 (And.intro h27 (And.intro h9
    (And.intro h21 (And.intro h14 (And.intro h25 (And.intro h18 (And.intro h26 h22)))))))))))
  rv_introT hR
  rv_symTH hp stop [156, 210, 280] with [hL]
  all_goals try first
    | exact hPw
    | (rw [ea]; omega)
    | exact WindowsH.noCodeAt_of_code hw hcd hPw (by decide)
  all_goals obtain ⟨K', H', L', R', S'⟩ :=
              push_mem (v := regs .x12 + 18446744073709551615#64 &&& R .x24) E hK hHb hLoc hRes hSp hr hk hlt
  all_goals replace R' := res_congr R' (show _ = r ++ [((word c0 c1 >>> (sh % 128)).setWidth 64 &&& (regs .x12 - 1#64))]
    by rw [hch])
  all_goals obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  all_goals rw [Rv64mc.Proof.Whir.SampleQueriesP.qc_step ⟨hsh, by omega⟩] at hrun
  all_goals have hrl : (r ++ [((word c0 c1 >>> (sh % 128)).setWidth 64 &&& (regs .x12 - 1#64))]).length =
              k + 1 := by simp [hr]
  all_goals have hS'' := tag_eq hSp S'
  · -- the inner loop ends, the outer goes round
    rw [ofNat_addw] at hc_1
    rw [c168, ofNat_succ] at hc
    simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at hc_1 hc
    rw [Rv64mc.Proof.Whir.SampleQueriesP.qc_stop (by omega)] at hrun
    refine h156 _ _ ⟨rfl, rfl, rfl, rfl, rfl, ofNat_succ k, by rw [Tactic.rf_get_x14, hS''], K', H', hlog, hlt,
      by omega, L', r ++ [((word c0 c1 >>> (sh % 128)).setWidth 64 &&& (regs .x12 - 1#64))], tc, F, hrl, by omega,
      R', S', hrun⟩
  · -- the inner loop ends, the result complete
    rw [ofNat_addw] at hc_1
    rw [c168, ofNat_succ] at hc
    simp only [BitVec.le_def, BitVec.toNat_ofNat] at hc_1 hc
    rw [Rv64mc.Proof.Whir.SampleQueriesP.qc_stop (by omega),
      Rv64mc.Proof.Whir.SampleQueriesP.loop_stop (by rw [hrl]; omega)] at hrun
    obtain ⟨h'', A', hfr', hst'⟩ := H'
    exact h280 _ _ ⟨rfl, K', P, r ++ [((word c0 c1 >>> (sh % 128)).setWidth 64 &&& (regs .x12 - 1#64))], tc,
      [⟨P.toNat, _⟩], h'', hrun, by rw [hrl]; exact L', R', S', by omega, by omega,
      .inr ⟨by omega, _, rfl, rfl, rfl⟩, A', by simpa using ⟨hfr', hst'⟩⟩
  · -- the inner loop goes round
    rw [ofNat_addw] at hc_1
    simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hc_1
    have hne : k + 1 ≠ (regs .x13).toNat := fun e => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega))
    refine h210 _ _ ⟨rfl, rfl, rfl, rfl, rfl, ofNat_succ k, rfl, ?_, by rw [Tactic.rf_get_x14, hS''], K', H', hlog, hlt,
      by omega, L', c0, c1, sh + d, r ++ [((word c0 c1 >>> (sh % 128)).setWidth 64 &&& (regs .x12 - 1#64))], tc, F,
      G', rfl, rfl, rfl, rfl, ofNat_addw _ _, hrl, by omega, by omega,
      by omega, R', S', hrun⟩
    rw [Tactic.rf_get_x21, ofNat_addw]; congr 1
  · -- the result complete
    have heq : k + 1 = (regs .x13).toNat := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; simp at this; omega
    rw [Rv64mc.Proof.Whir.SampleQueriesP.qc_stop (by rw [hrl]; omega),
      Rv64mc.Proof.Whir.SampleQueriesP.loop_stop (by rw [hrl]; omega)] at hrun
    obtain ⟨h'', A', hfr', hst'⟩ := H'
    exact h280 _ _ ⟨rfl, K', P, r ++ [((word c0 c1 >>> (sh % 128)).setWidth 64 &&& (regs .x12 - 1#64))], tc,
      [⟨P.toNat, _⟩], h'', hrun, by rw [hrl]; exact L', R', S', by omega, by omega,
      .inr ⟨by omega, _, rfl, rfl, rfl⟩, A', by simpa using ⟨hfr', hst'⟩⟩

end Rv64mc.ProofF.Whir.SampleQueries
