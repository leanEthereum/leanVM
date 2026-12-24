module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.FoldLadder.Inner

/-!
# `fold_ladder`'s coordinates (x86-64)

From `L3` (30) at coordinate `j` of `point` (`AtL3`), the buffer holding `cur` of length `L`
(R14), `wL3` halves the length; for a nonzero half the pass (`inner_run`), and in either case `wL2`
(26) moves to the next coordinate, or to `L7` (102) past the last (`outer_run`). The invariant
`foldLadder cur L (point.drop j) = v` (the model's value) holds at every `L3`; at `L7` the buffer's
first entry is `v`.
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Field.MultilinearFoldLadder
open ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Mle.FillDbl (eAt_of_agree addr_ofNat_add)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll keepsAll)

@[expose] public section

/-- At `L3` (30), coordinate `j` of `point` next, at `rdx0 + 24 j`; the length `L` in R14. -/
structure AtL3 [Host] (k : Nat) (F buf pend rdx0 : BitVec 64) (len : Nat) (m1 : MachineData)
    (point : List E) (j L : Nat) (cur : ProverAsm.Mle.Buf E) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 30)
  base : Base F buf pend len m1 st.data
  rax : reg st.data .rax = rdx0 + BitVec.ofNat 64 (24 * j)
  r14 : reg st.data .r14 = BitVec.ofNat 64 L
  hj : j < point.length
  hL : L ≤ len
  buf : BufAt st.data.dmem buf len cur

end

public section

theorem shr1_ofNat [Kraken.Labels] {c : Nat} (h : c < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (c / 2) := by
  simp only [BinOp.apply, low_W64, ext_W64, FillDbl.shiftCount_ofNat (show 1 < 64 by omega)]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 c >>> 1).toNat = _
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Width.bits]
  omega

/-- Two offsets of a region that does not wrap around, the first below its end, differ. -/
theorem ptr_ne {x : BitVec 64} {j l : Nat} (hnw : NoWrap x (24 * l)) (hlt : j + 1 < l) :
    x + BitVec.ofNat 64 (24 * (j + 1)) ≠ x + BitVec.ofNat 64 (24 * l) := by
  intro he
  unfold NoWrap at hnw
  have h : BitVec.ofNat 64 (24 * (j + 1)) = BitVec.ofNat 64 (24 * l) := by
    have := congrArg (· - x) he
    simpa [BitVec.add_comm x, BitVec.add_sub_cancel] using this
  have e1 : 24 * (j + 1) < 2 ^ 64 := by omega
  have e2 : 24 * l < 2 ^ 64 := by omega
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt e1, Nat.mod_eq_of_lt e2] at this
  omega

variable [Host] {k : Nat} {F buf pend rdx0 : BitVec 64} {len : Nat} {m1 : MachineData}
  {point : List E} {v : E}

/-- **The coordinates**: from `L3` at coordinate `j` with `foldLadder cur L (point.drop j) = v`, to
`L7` with the buffer's first entry `v`. -/
theorem outer_run (hp : Placed code k) (hbm : Mapped m1.dmem buf (24 * len))
    (hbnw : NoWrap buf (24 * len)) (hpt : EsAt m1.dmem rdx0 point)
    (hptnw : NoWrap rdx0 (24 * point.length)) (hptb : Apart rdx0 (24 * point.length) buf (24 * len))
    (hpend : pend = rdx0 + BitVec.ofNat 64 (24 * point.length)) {R : MachineState → Prop}
    (cont : ∀ st (c : ProverAsm.Mle.Buf E), st.pc = Host.addrOf (k + 102) →
      Base F buf pend len m1 st.data → BufAt st.data.dmem buf len c → c 0 = v →
      Eventually (step1 Host.exe) R st) :
    ∀ n j L (cur : ProverAsm.Mle.Buf E) (st : MachineState), point.length - j = n →
      ProverAsm.Mle.foldLadder cur L (point.drop j) = v →
      AtL3 k F buf pend rdx0 len m1 point j L cur st → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro j L cur st h _ A; have := A.hj; omega
  | succ n ih =>
  intro j L cur st hn hv A
  obtain ⟨hpc, B, hax, h14, hj, hL, hbuf⟩ := A
  set d := st.data with hd
  have hptnw' := hptnw
  have hbnw' := hbnw
  unfold NoWrap at hptnw' hbnw'
  unfold Apart at hptb
  -- The coordinate `p`.
  set p := point[j] with hpdef
  have hdrop : point.drop j = p :: point.drop (j + 1) := List.drop_eq_getElem_cons hj
  rw [hdrop] at hv
  set C := rdx0 + BitVec.ofNat 64 (24 * j) with hC
  have hCt : C.toNat = rdx0.toNat + 24 * j := toNat_add_of (by omega)
  have hpd : EAt d.dmem (C + BitVec.ofNat 64 0) p := by
    rw [BitVec.add_zero]
    refine eAt_of_agree (hpt j hj) fun t ht ↦ B.same _ fun h ↦ ?_
    rw [addr_ofNat_add, Runtime.inRange_iff (by omega), toNat_add_of (by omega)] at h
    omega
  have hCm : Mapped d.dmem C 24 := fun t ht ↦ by
    have := hpd
    rw [BitVec.add_zero] at this
    rcases (by omega : t < 8 ∨ (8 ≤ t ∧ t < 16) ∨ 16 ≤ t) with h | h | h
    · exact this.1.1 t h
    · have := this.2.1.1 (t - 8) (by omega)
      rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_ofNat_add,
        show 8 + (t - 8) = t by omega] at this
    · have := this.2.2.1 (t - 16) (by omega)
      rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_ofNat_add,
        show 16 + (t - 16) = t by omega] at this
  let env : Env := { Env.ofMachine d [(C, 24)] (fun _ ↦ 0) 0 with roRegions := [0] }
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hCm, by show C.toNat + 24 ≤ 2 ^ 64; omega⟩, trivial⟩
    fun q q' _ _ _ _ _ hne h1 h2 ↦ by
      have := (List.getElem?_eq_some_iff.mp h1).1
      have := (List.getElem?_eq_some_iff.mp h2).1
      simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
      omega
  have hm : Match env l3S d := by
    have h0 := match_ofMachine_ro (m := d) (regions := [(C, 24)]) (vars := fun _ ↦ 0) (ret := 0)
      (ro := [0]) (sregions := [24]) (known := []) (labels := []) (bounds := [])
      (aliases := [(.reg .rax, 0, 0)]) ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    · exact match_withAtoms (fun _ ↦ rfl) _ h0
    · show reg d .rax = C + BitVec.ofInt 64 0
      rw [hax, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hL64 : L < 2 ^ 64 := by have := hbnw'; omega
  have hhalf : halfS.eval env = BitVec.ofNat 64 (L / 2) := by
    show BinOp.apply .shr .W64 (reg d .r14) (BitVec.ofNat 64 1) = _
    rw [h14, shr1_ofNat hL64]
  have htest : (SBool.cmp .eq .W64 halfS (.lit 0)).eval env = decide (L / 2 = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
    rw [hhalf]
    by_cases h : L / 2 = 0
    · simp [h, Sym.eval]
    · simp only [h, decide_false, beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [Sym.eval, BitVec.toNat_ofNat] at this
      omega
  -- From `L2` (26): the next coordinate, or `L7`.
  have l2 : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 26) → Base F buf pend len m1 st2.data →
      reg st2.data .rax = C → reg st2.data .r14 = BitVec.ofNat 64 (L / 2) →
      BufAt st2.data.dmem buf len (ProverAsm.Mle.ladderPass p (L / 2) cur) →
      Eventually (step1 Host.exe) R st2 := by
    intro st2 hpc2 B2 hax2 h142 hbuf2
    let env2 : Env := Env.ofMachine st2.data [] (fun _ ↦ 0) 0
    have hwf2 : env2.WFRo := Env.wf_of_ro trivial fun _ _ _ _ _ _ _ _ h1 _ ↦ by simp [env2, Env.ofMachine] at h1
    have hm2 : Match env2 l2S st2.data := by
      have h0 := match_ofMachine (m := st2.data) (regions := []) (vars := fun _ ↦ 0) (ret := 0)
        (sregions := []) (known := []) (labels := []) (bounds := []) (aliases := []) trivial trivial
        trivial trivial trivial
      exact match_withAtoms (fun _ ↦ rfl) _ h0
    obtain ⟨hmem3, hax3, hkeep3, hv03⟩ := l2Step
    have hraxv : (Sym.bin .add .W64 (.lit 24) (.reg .rax)).eval env2 =
        rdx0 + BitVec.ofNat 64 (24 * (j + 1)) := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show BitVec.ofNat 64 24 + reg st2.data .rax = _
      rw [hax2, hC, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    have hcond : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.reg .rax)) (.reg .rdi)).eval env2 =
        decide (j + 1 = point.length) := by
      simp only [SBool.eval, CmpOp.apply, low_W64]
      rw [hraxv]
      show (_ == reg st2.data .rdi) = _
      rw [B2.rdi, hpend]
      by_cases h : j + 1 = point.length
      · rw [h, beq_self_eq_true]
        exact (decide_eq_true rfl).symm
      · rw [decide_eq_false h, beq_eq_false_iff_ne]
        intro he
        exact ptr_ne hptnw (by omega) he
    have step : ∀ st3 : MachineState, Match env2 wL2.S0 st3.data →
        Base F buf pend len m1 st3.data ∧ reg st3.data .rax = rdx0 + BitVec.ofNat 64 (24 * (j + 1)) ∧
        reg st3.data .r14 = BitVec.ofNat 64 (L / 2) ∧
        BufAt st3.data.dmem buf len (ProverAsm.Mle.ladderPass p (L / 2) cur) := by
      intro st3 hm3
      have hk : ∀ r ∈ [Reg64.rsp, .rsi, .rdi, .r9, .r10, .r11, .r14], reg st3.data r = reg st2.data r :=
        fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep3 hr
      have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hwf2 hmem3
      refine ⟨⟨(hk .rsp (by simp)).trans B2.rsp, (hk .rsi (by simp)).trans B2.rsi,
        (hk .rdi (by simp)).trans B2.rdi, (hk .r9 (by simp)).trans B2.r9,
        by rw [hk .r10 (by simp)]; exact B2.r10, by rw [hk .r11 (by simp)]; exact B2.r11,
        (xmm_of_atoms (fun _ ↦ rfl) hm3 hv03).trans B2.x0, hm3.df.trans B2.df,
        by rw [hd3]; exact B2.kept, by rw [hd3]; exact B2.same⟩,
        (hm3.regs _ _ hax3).trans hraxv, (hk .r14 (by simp)).trans h142, by rw [hd3]; exact hbuf2⟩
    refine walk_then hp wL2 hwf2 ⟨trivial, trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 h ↦ ?_, fun st3 h ↦ ?_, trivial⟩
    · -- Past the last coordinate: `L7`.
      obtain ⟨hm3, hc3, hpc3⟩ := h
      have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.reg .rax)) (.reg .rdi)).eval env2 = true :=
        hc3.1
      rw [hcond] at hc
      have he : j + 1 = point.length := of_decide_eq_true hc
      obtain ⟨B3, -, -, hbuf3⟩ := step st3 hm3
      refine cont st3 _ hpc3 B3 hbuf3 ?_
      rw [← hv, List.drop_eq_nil_of_le (by omega)]
      rfl
    · obtain ⟨hm3, hc3, hpc3⟩ := h
      have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.reg .rax)) (.reg .rdi)).eval env2 = false :=
        hc3.1
      rw [hcond] at hc
      have hne : j + 1 ≠ point.length := of_decide_eq_false hc
      obtain ⟨B3, hax3', h143, hbuf3⟩ := step st3 hm3
      exact ih (j + 1) (L / 2) _ st3 (by omega) hv
        ⟨hpc3, B3, hax3', h143, by omega, by omega, hbuf3⟩
  have hk : ∀ (S' : SState) (st1 : MachineState), Match env S' st1.data →
      keepsAll S' [.rax, .rsp, .rsi, .rdi, .r9, .r10, .r11] = true →
      ∀ r ∈ [Reg64.rax, .rsp, .rsi, .rdi, .r9, .r10, .r11], reg st1.data r = reg d r :=
    fun S' st1 hm1 hkeep r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep hr
  refine walk_then hp wL3 hwf ⟨trivial, trivial, trivial⟩ hpc hm ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · -- A zero half: no pass.
    obtain ⟨hm1, hc1, hpc1⟩ := h
    have hc : (SBool.cmp .eq .W64 halfS (.lit 0)).eval env = true := hc1.1
    rw [htest] at hc
    have h0 : L / 2 = 0 := of_decide_eq_true hc
    obtain ⟨hmem1, h141, hkeep1, hv01⟩ := l3Skip
    have hd1 : st1.data.dmem = d.dmem := hm1.dmem_eq_ro hwf hmem1
    have hk1 := hk _ st1 hm1 hkeep1
    refine l2 st1 hpc1 ⟨(hk1 .rsp (by simp)).trans B.rsp, (hk1 .rsi (by simp)).trans B.rsi,
      (hk1 .rdi (by simp)).trans B.rdi, (hk1 .r9 (by simp)).trans B.r9,
      by rw [hk1 .r10 (by simp)]; exact B.r10, by rw [hk1 .r11 (by simp)]; exact B.r11,
      (xmm_of_atoms (fun _ ↦ rfl) hm1 hv01).trans B.x0, hm1.df.trans B.df,
      by rw [hd1]; exact B.kept, by rw [hd1]; exact B.same⟩
      ((hk1 .rax (by simp)).trans hax) ((hm1.regs _ _ h141).trans hhalf) ?_
    rw [hd1]
    intro x hx
    rw [ladderPass_eq, h0]
    exact hbuf x hx
  · -- The pass.
    obtain ⟨hm1, hc1, hpc1⟩ := h
    have hc : (SBool.cmp .eq .W64 halfS (.lit 0)).eval env = false := hc1.1
    rw [htest] at hc
    have h0 : L / 2 ≠ 0 := of_decide_eq_false hc
    obtain ⟨hmem1, h141, hcx1, h121, h151, hkeep1, hv01, hv11, hv21, hv31⟩ := l3Loop
    have hd1 : st1.data.dmem = d.dmem := hm1.dmem_eq_ro hwf hmem1
    have hk1 := hk _ st1 hm1 hkeep1
    obtain ⟨hw0, hw1, hw2⟩ := eAt_loads (env := env) (r := 0) (o := 0) hpd
    simp only [Nat.zero_add] at hw0 hw1 hw2
    have hl : ∀ o, (Sym.load 0 o 8).eval env = env.load 0 o 8 := fun _ ↦ rfl
    refine inner_run (ax := C) (cur := cur) (half := L / 2) hp (fun t ht ↦ ?_) hbnw
      (fun st2 hpc2 B2 hax2 h142 hbuf2 ↦ l2 st2 hpc2 B2 hax2 h142 hbuf2) (L / 2) 0 st1 (by omega)
      ⟨hpc1, ⟨(hk1 .rsp (by simp)).trans B.rsp, (hk1 .rsi (by simp)).trans B.rsi,
        (hk1 .rdi (by simp)).trans B.rdi, (hk1 .r9 (by simp)).trans B.r9,
        by rw [hk1 .r10 (by simp)]; exact B.r10, by rw [hk1 .r11 (by simp)]; exact B.r11,
        (xmm_of_atoms (fun _ ↦ rfl) hm1 hv01).trans B.x0, hm1.df.trans B.df,
        by rw [hd1]; exact B.kept, by rw [hd1]; exact B.same⟩,
        (hk1 .rax (by simp)).trans hax, (hm1.regs _ _ h141).trans hhalf, ?_, ?_, ?_, ?_, ?_, ?_,
        by omega, by omega, ?_⟩
    · exact hbm t ht
    · refine (hm1.regs _ _ h151).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hhalf, ← BitVec.ofNat_add]
      congr 1
      ring
    · refine (hm1.regs _ _ hcx1).trans ?_
      rfl
    · refine (hm1.regs _ _ h121).trans ?_
      rfl
    · rw [xmm_of_vreg hm1 hv11, hl, hl, hw0, hw1]
    · rw [xmm_of_vreg hm1 hv21, hl, xr_eval, hl, hl, hw0, hw1, hw2, BitVec.xor_comm]
    · rw [xmm_of_vreg hm1 hv31, xr_eval, xr_eval, hl, hl, hl, hw0, hw1, hw2, BitVec.xor_comm,
        BitVec.xor_comm (ProverAsm.Mle.F192.ofE p).c2]
    · rw [hd1]
      intro x hx
      simpa only [Nat.not_lt_zero, ite_false] using hbuf x hx

end

end ProverX64V3Clmul.Mle.FoldLadder
