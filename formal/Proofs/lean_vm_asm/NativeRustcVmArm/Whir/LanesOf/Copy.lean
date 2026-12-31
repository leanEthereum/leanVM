module

public import NativeRustcVmArm.Whir.LanesOf.Ret

/-! Level zero's loops: four words a turn, the scalar tail, then the zero fill. -/

namespace NativeRustcVmArm.Whir.LanesOf

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmArm.Vm.LanesOf

@[expose] public def QdEnd (m0 st : MachineData) : Prop :=
  Body m0 (l0 m0) (4 * qOf m0) st ∧ st.regs.X2.toNat = lenOf m0 ∧ st.regs.X8.toNat = 4 * qOf m0

public section

variable [Host] {k : Nat}

/-- Embed four scalar words. -/
theorem qd_step (hp : Placed code k) {m0 : MachineData} (hpre : LanesOfPre m0) {j : Nat}
    {st : MachineData} (hL : QdLoop m0 j st) :
    Eventually (step1 Host.exe)
      (fun s ↦ (QdEnd m0 s.data ∧ s.pc = Host.addrOf (k + b10Offset)) ∨
        (QdLoop m0 (j + 1) s.data ∧ s.pc = Host.addrOf (k + b9Offset)))
      ⟨st, Host.addrOf (k + b9Offset)⟩ := by
  have hb := hL.body
  have hj := hL.hj
  have hn := pre_len hpre
  unfold qOf at hj
  have hnw : NativeRustcVm.NoWrap (outOf m0) 1536 := (pre_parts hpre).2.1.1.2
  have hwf : (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * (4 * j)), 32),
      (outOf m0 + BitVec.ofNat 64 (24 * (4 * j)), 96)]).WF :=
    wf_two hpre hb.fr (by omega) (by omega) (by omega) (by omega)
  have hm : Match (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * (4 * j)), 32),
      (outOf m0 + BitVec.ofNat 64 (24 * (4 * j)), 96)]) quadS st :=
    match_ofMachine
      ⟨rfl, fun h ↦ absurd h (by decide), rfl, fun h ↦ absurd h (by decide), trivial⟩ rfl
      ⟨by
        show st.regs.X9.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * (4 * j)) + BitVec.ofNat 64 16
        rw [hL.x9, addr_add, show 8 * (4 * j) + 16 = 32 * j + 16 by omega],
       by
        show st.regs.X10.toBitVec = outOf m0 + BitVec.ofNat 64 (24 * (4 * j)) + BitVec.ofNat 64 48
        rw [hL.x10, addr_add, show 24 * (4 * j) + 48 = 96 * j + 48 by omega], trivial⟩
      trivial trivial trivial
  refine exec_then (inf hp b9_in_code (by simp [b9])) run_b9 hwf hm fun s hm' hpc ↦ ?_
  have hk := after_eq run_b9 ▸ b9_keeps
  have hfr := hb.fr.of_lanes hpre hm hm' hwf rfl hk.1 (c := 4 * j) rfl le_rfl hk.2 (by omega)
  have hsame := same_region hm' hwf (r := 1) rfl hk.2
  have w0 := Match.ewAt_write hm' (r := 1) (o := 0) rfl (by decide) (v0 := .load 0 0 8)
    (v1 := .lit 0) (v2 := .lit 0) (by decide) (by decide) (by decide)
  have w1 := Match.ewAt_write hm' (r := 1) (o := 24) rfl (by decide) (v0 := .load 0 8 8)
    (v1 := .lit 0) (v2 := .lit 0) (by decide) (by decide) (by decide)
  have w2 := Match.ewAt_write hm' (r := 1) (o := 48) rfl (by decide) (v0 := .load 0 16 8)
    (v1 := .lit 0) (v2 := .lit 0) (by decide) (by decide) (by decide)
  have w3 := Match.ewAt_write hm' (r := 1) (o := 72) rfl (by decide) (v0 := .load 0 24 8)
    (v1 := .lit 0) (v2 := .lit 0) (by decide) (by decide) (by decide)
  have hz : ∀ env : Env, UInt64.ofBitVec ((Sym.lit 0).eval env) = 0 := fun _ ↦ rfl
  rw [load_eval hpre hb.fr (t := 0) rfl (by omega), addr_add, hz, l0_word (by omega),
    show 24 * (4 * j) + 0 = 24 * (4 * j + 0) by omega] at w0
  rw [load_eval hpre hb.fr (t := 1) rfl (by omega), addr_add, hz, l0_word (by omega),
    show 24 * (4 * j) + 24 = 24 * (4 * j + 1) by omega] at w1
  rw [load_eval hpre hb.fr (t := 2) rfl (by omega), addr_add, hz, l0_word (by omega),
    show 24 * (4 * j) + 48 = 24 * (4 * j + 2) by omega] at w2
  rw [load_eval hpre hb.fr (t := 3) rfl (by omega), addr_add, hz, l0_word (by omega),
    show 24 * (4 * j) + 72 = 24 * (4 * j + 3) by omega] at w3
  have hl : Lanes m0 (l0 m0) (4 * j + 4) s.data :=
    hb.lanes.extend (w := 4) hnw (by omega) hsame fun t ht ↦
      match t, ht with
      | 0, _ => w0
      | 1, _ => w1
      | 2, _ => w2
      | 3, _ => w3
  have hb' : Body m0 (l0 m0) (4 * j + 4) s.data :=
    ⟨hfr, hl, (reg_kept hm' (r := .X1) rfl).trans hb.x1, (reg_kept hm' (r := .X3) rfl).trans hb.x3,
      (reg_kept hm' (r := .X30) rfl).trans hb.x30⟩
  have h11 : (st.regs.getXReg .X11).toBitVec.toNat = 4 * qOf m0 - 4 * j := hL.x11
  have x2 : s.data.regs.X2.toNat = lenOf m0 := by
    rw [show s.data.regs.X2 = st.regs.X2 from reg_kept hm' (r := .X2) rfl]; exact hL.x2
  have x8 : s.data.regs.X8.toNat = 4 * qOf m0 := by
    rw [show s.data.regs.X8 = st.regs.X8 from reg_kept hm' (r := .X8) rfl]; exact hL.x8
  have hc : ((SBool.cmp .eq .W64 (.reg .X11) (.lit 4)).not.eval
      (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * (4 * j)), 32),
        (outOf m0 + BitVec.ofNat 64 (24 * (4 * j)), 96)])) = decide (j + 1 ≠ qOf m0) := by
    sym_simp
    rw [Env.ofMachine_regs, bv_beq_toNat, h11, toNat_ofNat_lt (by decide)]
    by_cases h : j + 1 = qOf m0
    · simp [h]; omega
    · simp [h]; unfold qOf at h ⊢; omega
  by_cases hlast : j + 1 = qOf m0
  · have hpc' := pc_fall hpc (by rw [hc]; simp [hlast])
    refine .done _ (.inl ⟨⟨by rw [← hlast]; exact hb', x2, x8⟩, ?_⟩)
    rw [hpc', Nat.add_assoc, b9_next]
  · have hpc' := pc_taken hpc (by rw [hc]; simp [hlast])
    rw [hp.label (j := b9Offset) label_8_at] at hpc'
    refine .done _ (.inr ⟨⟨by rw [show 4 * (j + 1) = 4 * j + 4 by omega]; exact hb', x2, x8, ?_,
      ?_, ?_, by unfold qOf at hlast ⊢; omega⟩, hpc'⟩)
    · have h := hm'.regs .X11 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs] at h
      refine toNat_of_eq h ?_
      rw [toNat_sub_ofNat (by rw [h11]; unfold qOf; omega), h11]
      omega
    · have h : (s.data.regs.getXReg .X9).toBitVec =
          rowOf m0 + BitVec.ofNat 64 (8 * (4 * j)) + BitVec.ofInt 64 48 := hm'.regs .X9 _ rfl
      rw [show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, addr_add,
        show 8 * (4 * j) + 48 = 32 * (j + 1) + 16 by omega] at h
      exact h
    · have h : (s.data.regs.getXReg .X10).toBitVec =
          outOf m0 + BitVec.ofNat 64 (24 * (4 * j)) + BitVec.ofInt 64 144 := hm'.regs .X10 _ rfl
      rw [show BitVec.ofInt 64 144 = BitVec.ofNat 64 144 from rfl, addr_add,
        show 24 * (4 * j) + 144 = 96 * (j + 1) + 48 by omega] at h
      exact h

/-- Embed one scalar word. -/
theorem tl_step (hp : Placed code k) {m0 : MachineData} (hpre : LanesOfPre m0) {i : Nat}
    {st : MachineData} (hL : TlLoop m0 i st) :
    Eventually (step1 Host.exe)
      (fun s ↦ ((Body m0 (l0 m0) (lenOf m0) s.data ∧ s.data.regs.X2.toNat = lenOf m0) ∧
          s.pc = Host.addrOf (k + b13Offset)) ∨
        (TlLoop m0 (i + 1) s.data ∧ s.pc = Host.addrOf (k + b12Offset)))
      ⟨st, Host.addrOf (k + b12Offset)⟩ := by
  have hb := hL.body
  have hi := hL.hi
  have hn := pre_len hpre
  have hnw : NativeRustcVm.NoWrap (outOf m0) 1536 := (pre_parts hpre).2.1.1.2
  have hwf : (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * i), 8),
      (outOf m0 + BitVec.ofNat 64 (24 * i), 24)]).WF :=
    wf_two hpre hb.fr (by omega) (by omega) (by omega) (by omega)
  have hm : Match (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * i), 8),
      (outOf m0 + BitVec.ofNat 64 (24 * i), 24)]) tailS st :=
    match_ofMachine
      ⟨rfl, fun h ↦ absurd h (by decide), rfl, fun h ↦ absurd h (by decide), trivial⟩ rfl
      ⟨by
        show st.regs.X9.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 0
        rw [NativeRustcVm.addr_add_zero]; exact hL.x9,
       by
        show st.regs.X10.toBitVec = outOf m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16
        rw [hL.x10, addr_add], trivial⟩
      trivial trivial trivial
  refine exec_then (inf hp b12_in_code (by simp [b12])) run_b12 hwf hm fun s hm' hpc ↦ ?_
  have hk := after_eq run_b12 ▸ b12_keeps
  have hfr := hb.fr.of_lanes hpre hm hm' hwf rfl hk.1 (c := i) rfl le_rfl hk.2 (by omega)
  have hsame := same_region hm' hwf (r := 1) rfl hk.2
  have w := Match.ewAt_write hm' (r := 1) (o := 0) rfl (by decide) (v0 := .load 0 0 8)
    (v1 := .lit 0) (v2 := .lit 0) (by decide) (by decide) (by decide)
  have hz : ∀ env : Env, UInt64.ofBitVec ((Sym.lit 0).eval env) = 0 := fun _ ↦ rfl
  rw [load_eval hpre hb.fr (t := 0) rfl (by omega), NativeRustcVm.addr_add_zero, hz,
    l0_word (by omega), show 24 * i = 24 * (i + 0) by omega] at w
  have hl : Lanes m0 (l0 m0) (i + 1) s.data :=
    hb.lanes.extend (w := 1) hnw (by omega) hsame fun t ht ↦ match t, ht with | 0, _ => w
  have hbody : Body m0 (l0 m0) (i + 1) s.data :=
    ⟨hfr, hl, (reg_kept hm' (r := .X1) rfl).trans hb.x1, (reg_kept hm' (r := .X3) rfl).trans hb.x3,
      (reg_kept hm' (r := .X30) rfl).trans hb.x30⟩
  have x2 : s.data.regs.X2.toNat = lenOf m0 := by
    rw [show s.data.regs.X2 = st.regs.X2 from reg_kept hm' (r := .X2) rfl]; exact hL.x2
  have h8 : (st.regs.getXReg .X8).toBitVec.toNat = lenOf m0 - i := hL.x8
  have hc : ((SBool.cmp .eq .W64 (.reg .X8) (.lit 1)).not.eval
      (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * i), 8),
        (outOf m0 + BitVec.ofNat 64 (24 * i), 24)])) = decide (i + 1 ≠ lenOf m0) := by
    sym_simp
    rw [Env.ofMachine_regs, bv_beq_toNat, h8, toNat_ofNat_lt (by decide)]
    by_cases h : i + 1 = lenOf m0
    · simp [h]; omega
    · simp [h]; omega
  by_cases hlast : i + 1 = lenOf m0
  · have hpc' := pc_fall hpc (by rw [hc]; simp [hlast])
    refine .done _ (.inl ⟨⟨hlast ▸ hbody, x2⟩, ?_⟩)
    rw [hpc', Nat.add_assoc, b12_next]
  · have hpc' := pc_taken hpc (by rw [hc]; simp [hlast])
    rw [hp.label (j := b12Offset) label_11_at] at hpc'
    refine .done _ (.inr ⟨⟨hbody, x2, ?_, ?_, ?_, by omega⟩, hpc'⟩)
    · have h := hm'.regs .X8 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs] at h
      refine toNat_of_eq h ?_
      rw [toNat_sub_ofNat (by rw [h8]; omega), h8]
      omega
    · have h : (s.data.regs.getXReg .X9).toBitVec =
          rowOf m0 + BitVec.ofNat 64 (8 * i) + BitVec.ofInt 64 8 := hm'.regs .X9 _ rfl
      rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr_add,
        show 8 * i + 8 = 8 * (i + 1) by omega] at h
      exact h
    · have h : (s.data.regs.getXReg .X10).toBitVec =
          outOf m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 40 := hm'.regs .X10 _ rfl
      rw [show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl, addr_add,
        show 24 * i + 40 = 24 * (i + 1) + 16 by omega] at h
      exact h

/-- Zero one lane past the row. -/
theorem zr_step (hp : Placed code k) {m0 : MachineData} (hpre : LanesOfPre m0) {i : Nat}
    {st : MachineData} (hL : ZrLoop m0 i st) :
    Eventually (step1 Host.exe)
      (fun s ↦ ((Body m0 (l0 m0) 64 s.data ∧ s.data.regs.X0.toNat = 64) ∧
          s.pc = Host.addrOf (k + b17Offset)) ∨
        (ZrLoop m0 (i + 1) s.data ∧ s.pc = Host.addrOf (k + b16Offset)))
      ⟨st, Host.addrOf (k + b16Offset)⟩ := by
  have hb := hL.body
  have hi := hL.hi
  have hnw : NativeRustcVm.NoWrap (outOf m0) 1536 := (pre_parts hpre).2.1.1.2
  have ho := hb.fr.readable (Readable.sub (pre_parts hpre).2.1.1 (o := 24 * i) (n := 24)
    (by rw [lanesBytes_eq]; omega))
  have hwf : (Env.ofMachine st [(outOf m0 + BitVec.ofNat 64 (24 * i), 24)]).WF :=
    Env.wf_of ⟨⟨ho.1, ho.2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have h3 : st.regs.X3.toBitVec = outOf m0 := congrArg UInt64.toBitVec hb.x3
  have hm : Match (Env.ofMachine st [(outOf m0 + BitVec.ofNat 64 (24 * i), 24)]) zeroS st :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by decide), trivial⟩ rfl trivial trivial trivial
      ⟨by
        simp only [zeroAddr, Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs]
        show st.regs.X3.toBitVec + st.regs.X8.toBitVec = outOf m0 + BitVec.ofNat 64 (24 * i) + 0#64
        rw [h3, hL.x8, BitVec.add_zero], trivial⟩
  refine exec_then (inf hp b16_in_code (by simp [b16])) run_b16 hwf hm fun s hm' hpc ↦ ?_
  have hk := after_eq run_b16 ▸ b16_keeps
  have hfr := hb.fr.of_lanes hpre hm hm' hwf rfl hk.1 (c := i) rfl le_rfl hk.2 (by omega)
  have hsame := same_region hm' hwf (r := 0) rfl hk.2
  have w := Match.ewAt_write hm' (r := 0) (o := 0) rfl (by decide) (v0 := .lit 0)
    (v1 := .lit 0) (v2 := .lit 0) (by decide) (by decide) (by decide)
  have hz : ∀ env : Env, UInt64.ofBitVec ((Sym.lit 0).eval env) = 0 := fun _ ↦ rfl
  rw [NativeRustcVm.addr_add_zero, hz, ← l0_zero hL.lo, show 24 * i = 24 * (i + 0) by omega] at w
  have hl : Lanes m0 (l0 m0) (i + 1) s.data :=
    hb.lanes.extend (w := 1) hnw (by omega) hsame fun t ht ↦ match t, ht with | 0, _ => w
  have hbody : Body m0 (l0 m0) (i + 1) s.data :=
    ⟨hfr, hl, (reg_kept hm' (r := .X1) rfl).trans hb.x1, (reg_kept hm' (r := .X3) rfl).trans hb.x3,
      (reg_kept hm' (r := .X30) rfl).trans hb.x30⟩
  have x0 : s.data.regs.X0.toNat = 64 := by
    rw [show s.data.regs.X0 = st.regs.X0 from reg_kept hm' (r := .X0) rfl]; exact hL.x0
  have x8 : s.data.regs.X8.toBitVec = BitVec.ofNat 64 (24 * (i + 1)) := by
    have h := hm'.regs .X8 _ rfl
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs] at h
    change s.data.regs.X8.toBitVec = st.regs.X8.toBitVec + BitVec.ofNat 64 24 at h
    rw [h, hL.x8, ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
  have key : ∀ n < 64, (BitVec.ofNat 64 (24 * n) + BitVec.ofNat 64 24 == BitVec.ofNat 64 1536) =
      decide (n + 1 = 64) := by decide +kernel
  have hc : ((SBool.cmp .eq .W64 (.bin .add .W64 (.reg .X8) (.lit 24)) (.lit 1536)).not.eval
      (Env.ofMachine st [(outOf m0 + BitVec.ofNat 64 (24 * i), 24)])) = decide (i + 1 ≠ 64) := by
    sym_simp
    rw [Env.ofMachine_regs]
    change (!(st.regs.X8.toBitVec + BitVec.ofNat 64 24 == BitVec.ofNat 64 1536)) = _
    rw [hL.x8, key i hi, decide_not]
  by_cases hlast : i + 1 = 64
  · have hpc' := pc_fall hpc (by rw [hc]; simp [hlast])
    refine .done _ (.inl ⟨⟨hlast ▸ hbody, x0⟩, ?_⟩)
    rw [hpc', Nat.add_assoc, b16_next]
  · have hpc' := pc_taken hpc (by rw [hc]; simp [hlast])
    rw [hp.label (j := b16Offset) label_15_at] at hpc'
    exact .done _ (.inr ⟨⟨hbody, x0, x8, by have := hL.lo; omega, by omega⟩, hpc'⟩)

end

end NativeRustcVmArm.Whir.LanesOf
