module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.MergeQs

/-!
# `drift::sort`'s physical merge: its start

`cp_step`: from `cp`, both runs sorted and the right one not empty. The left run empty, the merge is
done. The scratch too short for the shorter run cannot happen: the shorter run has at most half of
`v`'s words, the scratch at least `len - len / 2`. Else `memcpy` copies the shorter run into the
scratch (`mc`, `PMc`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)
open ScratchSort (Hv BornApart)

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_mc : FrameCut mc := ⟨rfl, fun q hq => by simpa [mc, mcut] using hq⟩

/-- **The facts at `mc`**: both runs sorted and not empty, the shorter one's words (ghost 56 their
count) in the scratch, the right run's start (57), `c` (68). -/
def PMc [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ g 68 = c ∧ Mrg m0 sizes xs eager g d.dmem fun W X Y =>
    X.Pairwise (KeyLe sizes) ∧ Y.Pairwise (KeyLe sizes) ∧ 0 < X.length ∧ 0 < Y.length ∧ StartAt m0 g W ∧
    (g 56).toNat = min X.length Y.length ∧ g 57 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + X.length)) ∧
    UsizesAt d.dmem (reg m0 .rdx) (if Y.length < X.length then Y else X)

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **From `cp`**: the shorter run copied into the scratch (`mc`), or, the left run empty, the merge
done. -/
theorem cp_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    (hcpy : MemcpySpec (S - 816)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mc (Pq rt σ S m0 mc (PMc m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        KeepM g g') ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        ToMh g g') ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) ∨
      Stp st) st := by
  have hb := pre_base hpre
  have hend := hb.v_end
  obtain ⟨-, -, hn, -, -, -, hhalf, -⟩ := id hpre
  obtain ⟨-, -, -, -, hclo, hmg, h49, hM⟩ := hA.p
  have e17 := ScratchSort.base17 hA
  have hr0 : (cp.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← e17]; rfl
  obtain ⟨W, X, Y, N, R, rs, ds, hv, hperm, hW, hhd, hst, hds, hN, hNR, hN49, h23, h50, h52, h53, h54, hX, hY,
    hY0, h55⟩ := id hM
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have hrcx : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  set E := cp.envAt k g st.data with hE
  have eshort : (shortS.eval E).toNat = min X.length Y.length := by
    show (if CmpOp.apply .ult .W64 (g 53) (g 52) = true then g 53 else g 52).toNat = _
    rw [ult_toNat, h52, h53]
    by_cases h : Y.length < X.length
    · simp only [h, decide_true, ↓reduceIte]
      rw [h53, Nat.min_eq_right h.le]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [h52, Nat.min_eq_left (by omega)]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s20, s21, s22, -⟩ := wMerge_stack
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCp
    ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inl ⟨gOf (σMerged (.lit 1)) E, ?_, gOf_none (by decide)⟩))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨gOf (σMerged (.var 50)) E, ?_, ⟨gOf_none (by decide), rfl⟩⟩)),
      fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  rotate_left 2
  · -- the scratch too short for the shorter run: refuted
    have hc2 : CmpOp.apply .ult .W64 (g 2) (shortS.eval E) = true := hc.2.1
    rw [ult_toNat, eshort, hrcx, decide_eq_true_eq] at hc2
    exfalso
    omega
  · have hc2 : CmpOp.apply .ult .W64 (g 2) (shortS.eval E) = true := hc.2.1
    rw [ult_toNat, eshort, hrcx, decide_eq_true_eq] at hc2
    exfalso
    omega
  · -- the shorter run's `memcpy` into the scratch
    have hc1 : CmpOp.apply .ult .W64 (g 2) (shortS.eval E) = false := hc.1
    have hc2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 52) (g 52)) (BitVec.ofNat 64 0) = false := hc.2.1
    rw [ult_toNat, eshort, hrcx, decide_eq_false_iff_not] at hc1
    rw [and_self_eq0, decide_eq_false_iff_not] at hc2
    obtain ⟨hrsp, hrdi, hrsi, hrdx⟩ := wCp_call
    have hk := ScratchSort.keeps_at hb hS hA frameCut_cp
    have g68 : gOf σMc E 68 = c := load_c hpre rfl hclo.2.1 hk
    have hap : Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) :=
      List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..)
    have hnws := hb.s_region.1.1
    unfold NoWrap at hnws
    have hv1 := ScratchSort.v_leaf hb hS hA frameCut_cp rfl hm (ScratchSort.ww_of_callOk2 okCpMc).1
      (by simp only [List.length_append]; omega) hv
    have hst1 := stackAt_leaf hm hr0 s22 hst hds
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := mc) (g := gOf σMc E) rfl (by decide) rfl e17 hclo
    have e57 : gOf σMc E 57 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + X.length)) :=
      (addr_eval (E := E) (a := .var 55) (i := .var 52) h55 (ofNat_of_toNat h52)).trans
        (by rw [off_add, Nat.mul_add])
    -- The copy of `ys`, the words `P.length` to `P.length + ys.length` of `v`.
    have go : ∀ {P ys Q : List Nat}, W ++ X ++ Y = P ++ ys ++ Q → ys.length = min X.length Y.length →
        (if Y.length < X.length then Y else X) = ys →
        reg s.data .rsi = reg m0 .rdi + BitVec.ofNat 64 (8 * P.length) →
        Eventually (step1 Host.exe) (fun st2 =>
          (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mc (Pq rt σ S m0 mc (PMc m0 sizes xs eager c)) g' st2 (rtRel σ.own) ∧
            KeepM g g') ∨
          (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g' st2 (rtRel σ.own) ∧
            ToMh g g') ∨
          (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st2 (rtRel σ.own) ∧
            g' 23 = g 23) ∨
          Stp st2) s := by
      intro P ys Q hPQ hys hsel hrsi'
      have hl := congrArg List.length hPQ
      simp only [List.length_append] at hl
      have e : W ++ X ++ Y ++ N ++ R = P ++ ys ++ (Q ++ N ++ R) := by
        rw [hPQ]; simp only [List.append_assoc]
      rw [e] at hv1
      have hW8 : (reg m0 .rdi + BitVec.ofNat 64 (8 * P.length)).toNat = (reg m0 .rdi).toNat + 8 * P.length :=
        toNat_add_ofNat _ _ (by omega)
      have hsW : ScratchSort.Within (reg m0 .rdi + BitVec.ofNat 64 (8 * P.length), 8 * ys.length)
          (reg m0 .rdi, 8 * xs.length) := by
        unfold ScratchSort.Within; simp only; rw [hW8]; omega
      have htW : ScratchSort.Within (reg m0 .rdx, 8 * ys.length) (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) := by
        unfold ScratchSort.Within; simp only; omega
      have hst' : Apart (reg m0 .rdx) (8 * ys.length) (reg m0 .rdi + BitVec.ofNat 64 (8 * P.length))
          (8 * ys.length) := by
        have := ScratchSort.Within.apart hsW htW hap
        unfold Apart at this ⊢
        simp only at this
        omega
      refine Eventually.mono (ScratchSort.memcpy_at (Q' := fun g' d => PMc m0 sizes xs eager c g' d ∧ KeepM g g')
        hb hS hcpy hA frameCut_cp frameCut_mc (by decide) rfl hm hrsp
        hpc rfl okCpMc (fun r _ _ _ hr => by cases hr) (fun a h => by cases h with | intro q hq => cases hq.1)
        (.inr (.inl hsW)) (.inr htW) hst'
        (by show s.data.regs.get64 .rdi = _; rw [hm.regs .rdi _ hrdi]; exact hA.fixed.regs .rdx) hrsi'
        (by
          show s.data.regs.get64 .rdx = _
          rw [hm.regs .rdx _ hrdx]
          show BinOp.apply .mul .W64 (shortS.eval E) (BitVec.ofNat 64 8) = _
          rw [ofNat_of_toNat eshort, ← hys]
          simp only [BinOp.apply, low_W64, ext_W64, Sort4.ofNat_mul8])
        (UsizesAt.split (UsizesAt.split hv1).1).2 hreg hba
        (fun d2 hk2 q hq => by
          have hq' : q ∈ clos ++ cAl := hq
          rcases List.mem_append.mp hq' with hq | hq
          · exact clos_al hpre (B := mc) (g := gOf σMc E) rfl hclo hk2 (hA.fixed.regs .r9) q hq
          · simp only [cAl, List.mem_singleton] at hq
            subst hq
            show gOf σMc E 68 = _
            rw [ScratchSort.base_of (B := mc) (r := 3) (j := 20) (n := 16) rfl,
              show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, g68]
            exact hclo.2.2.symm)
        fun d2 hys2 hvs hfr _ => ?_) fun _ h => h.elim (fun ⟨g', h⟩ => .inl ⟨g',
            at2_and h⟩) fun h => .inr (.inr (.inr h))
      rw [← e] at hv1
      refine ⟨⟨hclo, hmg, h49, g68, W, X, Y, N, R, rs, ds, ?_, hperm, hW, hhd,
        stackAt_frame hst1 hds (by have := hb.stack.1; omega) hfr, hds, hN, hNR, hN49, h23, h50, h52, h53, h54,
        hX, hY, by omega, hY0, h55, eshort, e57, by rw [hsel]; exact hys2⟩, gOf_none (by decide), gOf_none (by decide)⟩
      refine StackOffsets.UsizesAt.of_eq hv1 fun i hi => hvs _ (.inl ?_) fun h => ?_
      · simp only [List.length_append] at hi
        rw [inRange_iff (by omega), hn, toNat_add_ofNat _ _ (by omega)]
        omega
      · simp only [List.length_append] at hi
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
        unfold Apart at hap
        omega
    by_cases hlt : Y.length < X.length
    · refine go (P := W ++ X) (ys := Y) (Q := []) (by simp) (by omega) (by simp [hlt]) ?_
      show s.data.regs.get64 .rsi = _
      rw [hm.regs .rsi _ hrsi]
      show (if (!(CmpOp.apply .ult .W64 (g 52) (g 53)) && !(CmpOp.apply .eq .W64 (g 52) (g 53))) = true
        then (add64 (.var 55) (.bin .mul .W64 (.var 52) (.lit 8))).eval E else g 55) = _
      rw [gt_iff, h52, h53]
      simp only [hlt, decide_true, ↓reduceIte]
      exact e57.trans (by rw [List.length_append])
    · refine go (P := W) (ys := X) (Q := Y) (by simp) (by omega) (by simp [hlt]) ?_
      show s.data.regs.get64 .rsi = _
      rw [hm.regs .rsi _ hrsi]
      show (if (!(CmpOp.apply .ult .W64 (g 52) (g 53)) && !(CmpOp.apply .eq .W64 (g 52) (g 53))) = true
        then (add64 (.var 55) (.bin .mul .W64 (.var 52) (.lit 8))).eval E else g 55) = _
      rw [gt_iff, h52, h53]
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact h55
  all_goals
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 52) (g 52)) (BitVec.ofNat 64 0) = true := hc.2.1
    have h1 : (CmpOp.apply .ult .W64 (g 50) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (g 50) (BitVec.ofNat 64 1)) = _ := hc.1
    rw [and_self_eq0, decide_eq_true_eq] at h0
    rw [ult_toNat, eq_toNat, BitVec.toNat_ofNat] at h1
    have hD : Done m0 sizes xs eager g st.data.dmem := hM.done fun _ X Y ⟨_, hY, _⟩ h52 _ => by
      rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0), List.nil_append]
      exact hY
  · exact done_ps hpre hS hA frameCut_cp rfl hr0 hclo hmg h49 hD hm hpc okCpPs s20 (by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega)
  · exact done_mh hpre hS hA frameCut_cp rfl hr0 hclo hmg h49 hD hm hpc okCpMh s21 (by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1; omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
