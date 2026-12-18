module

public import NativeRustcVmArm.Bus.BytecodeShare.Copy

namespace NativeRustcVmArm.Bus.BytecodeShare

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.BytecodeShare
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVmArm.Bus.Gkr

public section

variable [Host] {a : NativeRustcVm.Region} {m0 m : MachineData} {s0 : TState} {k : Nat}

abbrev src (m0 : MachineData) (j : Nat) := m0.regs.X3.toBitVec + BitVec.ofNat 64 (24 * j)
abbrev dst (m0 : MachineData) (j : Nat) := m0.regs.X5.toBitVec + BitVec.ofNat 64 (24 * j)

structure Head (m0 m : MachineData) (j : Nat) (st : MachineData) : Prop where
  copied : Cp m0 m j st
  lt : j < m0.regs.X4.toNat
  count : (st.regs.getXReg .X21).toNat = m0.regs.X4.toNat - j
  source : (st.regs.getXReg .X22).toBitVec = src m0 j
  target : (st.regs.getXReg .X20).toBitVec = dst m0 j

/-- The exact one-element input and output windows are disjoint. -/
private theorem stepGeometry (h : BytecodeSharePre a s0 m0) {j : Nat} {st : MachineData}
    (H : Head m0 m j st) :
    (Env.ofMachine st [(base m0 672, 672), (src m0 j, 24), (dst m0 j, 24)]).WF := by
  obtain ⟨hS, -, -, -, -, -, hbl, -, hp, -⟩ := pre_parts h
  have A := addr_of h
  have hj := H.lt
  obtain ⟨hs, hns, hs'⟩ := sub_range (d := st.dmem) (o := 24 * j) (n := 24)
    (fun i hi ↦ H.copied.fr.kept _ (hbl.1.1 i hi)) A.bnw (by omega)
  obtain ⟨hd, hnd, hd'⟩ := sub_range (d := st.dmem) (o := 24 * j) (n := 24)
    (fun i hi ↦ H.copied.fr.kept _ (hp.1 i hi)) A.pnw (by rw [ptBytes_eq]; have := A.len; omega)
  have es := hs' (by omega)
  have ed := hd' (by rw [ptBytes_eq]; have := A.len; omega)
  refine wf_frame3 hS N_ge H.copied.fr.kept hs hns hd hnd ?_ ?_ ?_
  · have hb := A.bst
    unfold Apart at hb ⊢
    rw [es]; omega
  · have hp := A.pst
    rw [ptBytes_eq] at hp
    unfold Apart at hp ⊢
    rw [ed]; have := A.len; omega
  · have hp := A.pb
    rw [ptBytes_eq] at hp
    unfold Apart at hp ⊢
    rw [es, ed]; have := A.len; omega

omit [Host] in
private theorem inDst (A : Addr m0) {j i : Nat} (hj : j < m0.regs.X4.toNat) (hi : i < 24) :
    InRange m0.regs.X5.toBitVec ptBytes (dst m0 j + BitVec.ofNat 64 i) := by
  rw [NativeRustcVm.addr_add_add, ptBytes_eq]
  exact NativeRustcVm.inRange_add (by have := A.len; omega) (by decide)

/-- One iteration of the copy, with its precise remaining length. -/
theorem copyStep (hp : Placed code k) (h : BytecodeSharePre a s0 m0) {j : Nat} {st : MachineData}
    (H : Head m0 m j st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + b17Offset) ∧ Cp m0 m m0.regs.X4.toNat st'.data) ∨
      (st'.pc = Host.addrOf (k + b16Offset) ∧ Head m0 m (j + 1) st'.data))
      ⟨st, Host.addrOf (k + b16Offset)⟩ := by
  have hS := (pre_parts h).1
  have A := addr_of h
  have hj := H.lt
  have hlen := A.len
  have hwf := stepGeometry h H
  have hm := match_frame3 (n1 := 24) (n2 := 24) (c1 := 0) (c2 := 0) hS N_ge rfl H.copied.fr.sp
    (r1 := .X22) (r2 := .X20) (x1 := src m0 j) (x2 := dst m0 j)
    (by rw [H.source, NativeRustcVm.addr_add_zero]) (by rw [H.target, NativeRustcVm.addr_add_zero])
  refine exec_then (b16_in_code.trans hp.1 (by simp [b16])) run_b16 hwf hm fun st' hm' hc ↦ ?_
  have hW : ∀ w ∈ (Bus.after b16 frCopy).mem, w.r = 2 ∧ w.off + w.n ≤ 24 := by
    rw [Bus.after_eq run_b16]; decide
  rw [Bus.after_eq run_b16] at hW
  have hfr : Fr m0 672 bytecodeShareStack slots keep (outsP m0) st'.data :=
    Fr.ofBlockW H.copied.fr hm hm' hwf rfl rfl (fun _ hr ↦ absurd hr List.not_mem_nil) rfl
      N_ge hS.2.1 slots_le fun w hw ↦ by
        obtain ⟨hr, hle⟩ := hW w hw
        refine .inr ⟨by omega, fun b sz hb ↦ ?_⟩
        change [(base m0 672, 672), (src m0 j, 24), (dst m0 j, 24)][w.r]? = _ at hb
        rw [hr] at hb
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨hle, fun i hi ↦ .inr (inDst A hj hi)⟩
  have hs : SameOutside st.dmem st'.data.dmem (InRange (dst m0 j) 24) := by
    exact NativeRustcVm.SameOutside.mono (hm'.sameOutside hwf) fun _ hq ↦
      Written.inRange (r := 2) rfl (hwf.noWrap 2 _ _ rfl) hW hq
  have cm := copy_words hm' (rd := 2) (rr := 1) (od := 0) (os := 0) (nw := 3) rfl rfl (by decide)
    (by rw [NativeRustcVm.addr_add_zero]; exact hwf.mapped 1 _ _ rfl) (by decide)
  have old := Bus.Fr.bytes_eq H.copied.fr hS A.bnw A.bst (b_not_outsP h)
  have hcpy : ∀ i < 24 * (j + 1), st'.data.dmem.get? (m0.regs.X5.toBitVec + BitVec.ofNat 64 i) =
      m0.dmem.get? (m0.regs.X3.toBitVec + BitVec.ofNat 64 i) := by
    intro i hi
    by_cases hil : i < 24 * j
    · rw [hs _ ?_, H.copied.cpy _ hil]
      have hn := hwf.noWrap 2 (dst m0 j) 24 rfl
      rw [Sym.inRange_iff hn, toNat_in A.pnw (by rw [ptBytes_eq]; omega),
        toNat_in A.pnw (by rw [ptBytes_eq]; omega)]
      omega
    · have hq := cm (i - 24 * j) (by omega)
      simp only [Nat.zero_add, src, dst, NativeRustcVm.addr_add_add] at hq
      rw [show 24 * j + (i - 24 * j) = i by omega] at hq
      rw [hq, old _ (by omega)]
  have HC : Cp m0 m (j + 1) st'.data := ⟨hfr,
    (Bus.mov_reg hm' rfl).trans H.copied.x19,
    by rw [Bus.mov_reg hm' rfl, H.copied.x25],
    (Bus.mov_reg hm' rfl).trans H.copied.x8,
    by rw [Bus.mov_reg hm' rfl, H.copied.x9], hcpy,
    fun q hq ↦ by
      rw [hs q (fun hhi ↦ hq (by
        obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hhi; exact inDst A hj hi)),
        H.copied.same q hq],
    kept_trans H.copied.kept (hm'.kept hwf)⟩
  have cb : ((SBool.cmp .eq .W64 (.reg .X21) (.lit 1)).not).eval
      (Env.ofMachine st [(base m0 672, 672), (src m0 j, 24), (dst m0 j, 24)]) =
      decide (j + 1 ≠ m0.regs.X4.toNat) := by
    simp only [SBool.eval, CmpOp.apply, Sym.low_W64, Sym.eval, Env.ofMachine_regs]
    have he : (st.regs.getXReg .X21).toBitVec = 1#64 ↔ j + 1 = m0.regs.X4.toNat := by
      rw [← BitVec.toNat_inj, UInt64.toNat_toBitVec, H.count]; simp; omega
    by_cases e : j + 1 = m0.regs.X4.toNat
    · simp [e, he.mpr e]
    · have hne : (st.regs.getXReg .X21).toBitVec ≠ 1#64 := fun h ↦ e (he.mp h)
      simp [e, hne]
  simp only [PcOk, cb] at hc
  by_cases e : j + 1 = m0.regs.X4.toNat
  · simp [e] at hc
    exact .done _ (.inl ⟨hc, e ▸ HC⟩)
  · simp [e] at hc
    refine .done _ (.inr ⟨hc.trans (hp.label label_8_at), HC, by omega, ?_, ?_, ?_⟩)
    · have hx := hm'.regs .X21 (.bin .sub .W64 (.reg .X21) (.lit 1)) rfl
      have hx' : st'.data.regs.getXReg .X21 = st.regs.getXReg .X21 - 1 :=
        UInt64.toBitVec_inj.mp (by simpa [Sym.eval, BinOp.apply, Env.ofMachine_regs, UInt64.toBitVec_sub] using hx)
      have hpos : (1 : UInt64) ≤ st.regs.getXReg .X21 := by
        change 1 ≤ (st.regs.getXReg .X21).toNat
        rw [H.count]; omega
      rw [hx', UInt64.toNat_sub_of_le _ _ hpos, H.count]
      change m0.regs.X4.toNat - j - 1 = _
      omega
    · have hx := hm'.regs .X22 (.ptr 1 24) rfl
      rw [hx]
      change src m0 j + BitVec.ofNat 64 24 = src m0 (j + 1)
      rw [NativeRustcVm.addr_add_add]; rfl
    · have hx := hm'.regs .X20 (.ptr 2 24) rfl
      rw [hx]
      change dst m0 j + BitVec.ofNat 64 24 = dst m0 (j + 1)
      rw [NativeRustcVm.addr_add_add]; rfl

/-- The copy terminates after exactly the original slice length. -/
theorem copy (hp : Placed code k) (h : BytecodeSharePre a s0 m0)
    {sh v : EW} {sp : Array EW} {s3 : TState} (H : Checked a s0 m0 sh v sp s3 m) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨m, Host.addrOf (k + b15Offset)⟩ := by
  obtain ⟨hf, hr, e25, hsh, hv, hsp, ht, hsz, hres⟩ := H
  have reach {j : Nat} {st : MachineData} (H : Head m0 m j st) :
      Eventually (step1 Host.exe) (Goal a s0 m0) ⟨st, Host.addrOf (k + b16Offset)⟩ := by
    let I (n : Nat) (st : MachineState) := ∃ j, st.pc = Host.addrOf (k + b16Offset) ∧
      Head m0 m j st.data ∧ n = m0.regs.X4.toNat - j
    refine Sym.loop I ?_ (n := m0.regs.X4.toNat - j) ⟨j, rfl, H, rfl⟩
    intro n st hn
    obtain ⟨j, hpc, hh, hn⟩ := hn
    refine Eventually.bind (at_pc hpc (copyStep hp h hh)) fun st' hh' ↦ ?_
    rcases hh' with ⟨hp', hf'⟩ | ⟨hp', hh'⟩
    · exact Eventually.mono (at_pc hp' (finish hp h hf' hsp hsh hv hsz ht hres)) (fun _ hq ↦ .inl hq)
    · exact .done _ (.inr ⟨m0.regs.X4.toNat - (j + 1), by have := hh.lt; omega, j + 1, hp', hh', rfl⟩)
  refine Fr.runBlock (pre_parts h).1 N_ge rfl hf (b15_in_code.trans hp.1 (by simp [b15]))
    run_b15 rfl rfl (by decide) (by decide) fun st hf' hd hm pc ↦ ?_
  have x8 : st.data.regs.getXReg .X8 = m0.regs.X4 + 4 := by
    apply UInt64.toBitVec_inj.mp
    have e := hm.regs .X8 _ rfl
    simpa [Sym.eval, BinOp.apply, Env.ofMachine_regs, hr.x21] using e
  have x9 : (st.data.regs.getXReg .X9).toBitVec = tailAddr m0 := by
    have e := hm.regs .X9 _ rfl
    simpa [Sym.eval, BinOp.apply, Env.ofMachine_regs, hr.x21, hr.x20, tailAddr,
      BitVec.ofNat_mul, BitVec.mul_comm, BitVec.add_comm] using e
  have cp0 : Cp m0 m 0 st.data := ⟨Bus.Fr.mono hf' outsT_P,
    (Bus.mov_reg hm rfl).trans hr.x19, by rw [Bus.mov_reg hm rfl, e25], x8, x9,
    fun _ hi ↦ False.elim (by omega), fun _ _ ↦ by rw [hd], by rw [hd]; exact fun _ h ↦ h⟩
  have cb : (SBool.cmp .eq .W64 (.reg .X21) (.lit 0)).eval (Env.ofMachine m [(base m0 672, 672)]) =
      decide (m0.regs.X4.toNat = 0) := by
    simp only [SBool.eval, CmpOp.apply, Sym.low_W64, Sym.eval, Env.ofMachine_regs, hr.x21]
    have he : m0.regs.X4.toBitVec = 0#64 ↔ m0.regs.X4.toNat = 0 := by
      rw [← BitVec.toNat_inj, UInt64.toNat_toBitVec]; rfl
    by_cases h : m0.regs.X4.toNat = 0
    · simp [h, he.mpr h]
    · have hn : m0.regs.X4.toBitVec ≠ 0#64 := fun hx ↦ h (he.mp hx)
      simp [h, hn]
  simp only [PcOk, cb] at pc
  by_cases e : m0.regs.X4.toNat = 0
  · simp [e] at pc
    exact at_pc (pc.trans (hp.label label_9_at)) (finish hp h (e.symm ▸ cp0) hsp hsh hv hsz ht hres)
  · simp [e] at pc
    refine at_pc pc (reach ⟨cp0, Nat.pos_of_ne_zero e, ?_, ?_, ?_⟩)
    · rw [Bus.mov_reg hm rfl, hr.x21, Nat.sub_zero]
    · rw [Bus.mov_reg hm rfl, hr.x22]; simp [src]
    · rw [Bus.mov_reg hm rfl, hr.x20]; simp [dst]

end
end NativeRustcVmArm.Bus.BytecodeShare
