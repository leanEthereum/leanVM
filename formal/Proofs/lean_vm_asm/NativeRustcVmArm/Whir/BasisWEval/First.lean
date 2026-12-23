module

public import NativeRustcVmArm.Whir.BasisWEval.Ring

/-! Multiply the ring term by the first scale and initialize the column-claim traversal. -/

namespace NativeRustcVmArm.Whir.BasisWEval

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Whir
open NativeRustcVmArm.Vm.BasisWEval NativeRustcVm.Layout
open NativeRustcVm (EWAt WordAt addr_add_add)
open NativeRustcVm.Transcript (OptEWAt off)

public section

variable {m : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

/-- Read the basis header together with a named input's length word. -/
theorem basis_env [Labels] (h : In m ba b v) {sl : List (Nat × XReg)} {st : MachineData}
    (hf : Fr m 320 basisWEvalStack sl [] (fun _ ↦ False) st) (hx22 : st.regs.X22 = m.regs.X1)
    {a : BitVec 64} {o : Nat} (ha : WhirIn m a 8 basisWEvalStack)
    (hap : Apart m.regs.X1.toBitVec 56 a 8)
    (hword : WordAt st.dmem (m.regs.X1.toBitVec + BitVec.ofNat 64 o) (UInt64.ofBitVec a)) :
    let env := Env.ofMachine st [(base m 320, 320), (m.regs.X1.toBitVec, 56), (a, 8)]
    env.WF ∧ Match env (basisRead o) st := by
  let env := Env.ofMachine st [(base m 320, 320), (m.regs.X1.toBitVec, 56), (a, 8)]
  refine ⟨Env.wf_of ⟨frame_of h hf, mapped_of hf h.basis, mapped_of hf ha, trivial⟩ ?_, ?_⟩
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_pair.mpr hap⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (frame_apart h h.basis).symm
    · exact (frame_apart h ha).symm
  · refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.stackOk stack_le.2.2.2.2.2 rfl, rfl,
       fun h ↦ absurd h (by native_decide), rfl, fun h ↦ absurd h (by native_decide), trivial⟩
       (by rw [hf.sp]; simp [Sym.eval]) ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show st.regs.X22.toBitVec = m.regs.X1.toBitVec + 0#64
      rw [hx22, BitVec.add_zero]
    · show env.load 1 o 8 = a + 0#64
      rw [BitVec.add_zero]; exact Ring.load_word hword

/-- Multiplication by the machine's column-claim stride. -/
private theorem bytes904 (n : Nat) :
    (n.toUInt64.toBitVec * 904#64) = BitVec.ofNat 64 (904 * n) := by
  change BitVec.ofNat 64 n * BitVec.ofNat 64 904 = _
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

variable [Host] {k : Nat}

private theorem start_columns (hp : Placed code k) (h : In m ba b v)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b7Offset)) (hk : Keep m ba s.data)
    (hs : s.data.regs.X24.toBitVec = ba.scales + BitVec.ofNat 64 (24 * min 1 ba.count))
    (he : s.data.regs.X28.toBitVec = ba.scales + BitVec.ofNat 64 (24 * ba.count))
    (hw : EWAt s.data.dmem (addr m 48) (sAt b.scales 0 * ringW v (xpt m)))
    {G : MachineState → Prop}
    (loop : ∀ s : MachineState, s.pc = Host.addrOf (k + b10Offset) → Loop m ba b v 0 s.data →
      Eventually (step1 Host.exe) G s)
    (finish : ∀ s : MachineState, s.pc = Host.addrOf (k + b21Offset) → End m ba b v s.data →
      Eventually (step1 Host.exe) G s) : Eventually (step1 Host.exe) G s := by
  let a := ba.claims
  let env := Env.ofMachine s.data [(base m 320, 320), (m.regs.X1.toBitVec, 56), (a, 8)]
  have hap : Apart m.regs.X1.toBitVec 56 a 8 :=
    NativeRustcVm.Apart.mono h.aparts.2.1 (by rfl) (by change _ + 56 ≤ _ + 56; exact Nat.le_refl _) (by rfl)
      (Nat.add_le_add_left (by decide : 8 ≤ claimsBytes) _)
  have hcnt := (h.claimsAt hk.fr).len
  have hwc : WordAt s.data.dmem (m.regs.X1.toBitVec + BitVec.ofNat 64 40) (UInt64.ofBitVec a) :=
    h.word hk.fr 5 (by native_decide)
  obtain ⟨hwf, hm⟩ := basis_env h hk.fr hk.x22 (WhirIn.mono h.claimsIn (by native_decide)) hap hwc
  have hl : env.load 2 0 8 = v.cs.size.toUInt64.toBitVec :=
    Ring.load_word (by change WordAt s.data.dmem (a + 0#64) _; rwa [BitVec.add_zero])
  have hptr : env.load 1 40 8 = a := Ring.load_word (env := env) (r := 1) (off := 40) hwc
  have htest : v.cs.size.toUInt64.toBitVec.ult 161#64 = true :=
    count_ult h.claims.len_le (by decide : claimCap + 1 < 2 ^ 64)
  obtain ⟨h0, -, -⟩ := KeccakGkr.load_ew (env := env) (r := 0) (o := 48) hw
  refine exec_at (inf hp b7_in_code (by native_decide)) run_b7 hwf hpc hm fun s' ms pc ↦ ?_
  have hf' : Fr1 m s'.data := Fr.ofBlock hk.fr hm ms hwf rfl rfl rfl (fun _ h ↦ False.elim (List.not_mem_nil h))
  have hd := ms.dmem_eq hwf rfl
  have hkeep' : Keep m ba s'.data := ⟨hf',
    (reg_of ms (r := .X21) (v := .reg .X21) rfl rfl).trans hk.x21,
    reg_of ms (r := .X22) (v := .ptr 1 0) rfl (by change _ + 0#64 = _; simp),
    (reg_of ms (r := .X23) (v := .reg .X23) rfl rfl).trans hk.x23⟩
  have hx25 : s'.data.regs.X25 = (sAt b.scales 0 * ringW v (xpt m)).c0 := reg_of ms (r := .X25) rfl h0
  have h24 : s'.data.regs.X24.toBitVec = _ := (ms.regs .X24 (.reg .X24) rfl).trans hs
  have h28 : s'.data.regs.X28.toBitVec = _ := (ms.regs .X28 (.reg .X28) rfl).trans he
  have hlen : s'.data.regs.X29.toBitVec = BitVec.ofNat 64 (904 * v.cs.size) := by
    refine (ms.regs .X29 _ rfl).trans ?_
    change (Sym.ite (.cmp .ult .W64 (.load 2 0 8) (.lit 161))
      (.bin .mul .W64 (.load 2 0 8) (.lit 904)) (.lit 0)).eval env = _
    sym_simp
    rw [hl, htest]; exact bytes904 v.cs.size
  have hx8 : s'.data.regs.X8.toBitVec = a + 8#64 := by
    refine (ms.regs .X8 _ rfl).trans ?_
    change (Sym.ite (.cmp .ult .W64 (.load 2 0 8) (.lit 161))
      (.bin .add .W64 (.load 1 40 8) (.lit 8)) (.lit 8)).eval env = _
    sym_simp
    rw [hl, htest, hptr]
    rfl
  have hlenb : 904 * v.cs.size < 2 ^ 64 := by have := h.claims.len_le; change v.cs.size ≤ 160 at this; omega
  have fB : (SBool.cmp .eq .W64 (.ite (.cmp .ult .W64 (.load 2 0 8) (.lit 161))
      (.bin .mul .W64 (.load 2 0 8) (.lit 904)) (.lit 0)) (.lit 0)).eval env = decide (v.cs.size = 0) := by
    sym_simp
    rw [hl, htest]
    change (v.cs.size.toUInt64.toBitVec * 904#64 == 0#64) = _
    rw [bytes904 v.cs.size, bv_beq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenb]
    by_cases hz : v.cs.size = 0 <;> simp [hz]
  change s'.pc = (if _ = true then Labels.label label_15 else _) at pc
  rw [fB] at pc
  obtain ⟨hwf', hm'⟩ := frame_env h hf'
  let env' := Env.ofMachine s'.data [(base m 320, 320)]
  have hw' : EWAt s'.data.dmem (addr m 48) (sAt b.scales 0 * ringW v (xpt m)) := by rwa [hd]
  obtain ⟨-, h1, h2⟩ := KeccakGkr.load_ew (env := env') (r := 0) (o := 48) hw'
  have halt (t : MachineData) (x25 : t.regs.X25 = (sAt b.scales 0 * ringW v (xpt m)).c0)
      (x26 : t.regs.X26 = (sAt b.scales 0 * ringW v (xpt m)).c1)
      (x27 : t.regs.X27 = (sAt b.scales 0 * ringW v (xpt m)).c2)
      (x24 : t.regs.X24.toBitVec = s'.data.regs.X24.toBitVec)
      (x28 : t.regs.X28.toBitVec = s'.data.regs.X28.toBitVec) : Acc ba b (ws v (xpt m) 0) t := by
    rw [ws_zero]
    exact ⟨by rwa [dot_single], by rwa [dot_single], by rwa [dot_single], x24.trans h24, x28.trans h28⟩
  by_cases hz : v.cs.size = 0
  · have pc20 : s'.pc = Host.addrOf (k + b20Offset) :=
      (by simpa only [hz, decide_true, ↓reduceIte] using pc : s'.pc = Labels.label label_15).trans
        (hp.label label_15_at)
    refine exec_at (inf hp b20_in_code (by native_decide)) run_b20 hwf' pc20 hm' fun t mt pt ↦ ?_
    have ft := Fr.ofBlock hf' hm' mt hwf' rfl rfl rfl (fun _ h ↦ False.elim (List.not_mem_nil h))
    exact finish t pt ⟨⟨ft, (reg_of mt (r := .X21) rfl rfl).trans hkeep'.x21,
      (reg_of mt (r := .X22) rfl rfl).trans hkeep'.x22, (reg_of mt (r := .X23) rfl rfl).trans hkeep'.x23⟩,
      by
        rw [hz]
        exact halt t.data ((reg_of mt (r := .X25) rfl rfl).trans hx25) (reg_of mt (r := .X26) rfl h1)
          (reg_of mt (r := .X27) rfl h2) (mt.regs .X24 _ rfl) (mt.regs .X28 _ rfl)⟩
  · have pc8 : s'.pc = Host.addrOf (k + b8Offset) := by
      simpa only [decide_eq_false hz, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b7_next] using pc
    refine exec_at (inf hp b8_in_code (by native_decide)) run_b8 hwf' pc8 hm' fun t mt pt ↦ ?_
    have ft := Fr.ofBlock hf' hm' mt hwf' rfl rfl rfl (fun _ h ↦ False.elim (List.not_mem_nil h))
    refine loop t (pt.trans (hp.label label_7_at)) ⟨⟨ft,
      (reg_of mt (r := .X21) rfl rfl).trans hkeep'.x21,
      (reg_of mt (r := .X22) rfl rfl).trans hkeep'.x22, (reg_of mt (r := .X23) rfl rfl).trans hkeep'.x23⟩,
      halt t.data ((reg_of mt (r := .X25) rfl rfl).trans hx25) (reg_of mt (r := .X26) rfl h1)
        (reg_of mt (r := .X27) rfl h2) (mt.regs .X24 _ rfl) (mt.regs .X28 _ rfl), by omega, ?_, ?_,
      mt.regs .X19 _ rfl⟩
    · rw [← UInt64.toNat_toBitVec, show t.data.regs.X29 = t.data.regs.getXReg .X29 from rfl, mt.regs .X29 _ rfl]
      change s'.data.regs.X29.toBitVec.toNat = _
      rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenb, Nat.sub_zero]
    · refine (mt.regs .X20 _ rfl).trans ?_
      sym_simp
      change s'.data.regs.X8.toBitVec + 16#64 = _
      rw [hx8, BitVec.add_assoc]; rfl

/-- Multiply the ring contribution and start the column loop, or proceed directly to OOD. -/
theorem first (hp : Placed code k) (h : In m ba b v)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {s0 s : MachineState} (ha : AtRing m ba b v s0.data)
    (hpc : s.pc = Host.addrOf (k + b5Offset))
    (hw : OptEWAt s.data.dmem (addr m 72) (some (ringW v (xpt m)))) (hf : Fr0 m s.data)
    (hsc : EWAt s.data.dmem (addr m 152) (sAt b.scales 0))
    (hc : ∀ r, calleeSaved r = true → s.data.regs.getXReg r = s0.data.regs.getXReg r)
    {G : MachineState → Prop}
    (loop : ∀ s : MachineState, s.pc = Host.addrOf (k + b10Offset) → Loop m ba b v 0 s.data →
      Eventually (step1 Host.exe) G s)
    (finish : ∀ s : MachineState, s.pc = Host.addrOf (k + b21Offset) → End m ba b v s.data →
      Eventually (step1 Host.exe) G s) : Eventually (step1 Host.exe) G s := by
  obtain ⟨hwf, hm⟩ := frame_env h hf
  let env := Env.ofMachine s.data [(base m 320, 320)]
  have ht := Ring.load_word (env := env) (r := 0) (off := 72) hw.1
  refine exec_at (inf hp b5_in_code (by native_decide)) run_b5 hwf hpc hm fun s1 hm1 pc1 ↦ ?_
  simp only [PcOk] at pc1
  sym_simp at pc1
  rw [ht] at pc1
  have pc6 : s1.pc = Host.addrOf (k + b6Offset) := pc1
  have hf1 : Fr0 m s1.data := Fr.ofBlock hf hm hm1 hwf rfl rfl rfl (fun _ h ↦ False.elim (List.not_mem_nil h))
  have hd := hm1.dmem_eq hwf rfl
  obtain ⟨hwf1, mm⟩ := frame_env h hf1
  let env1 := Env.ofMachine s1.data [(base m 320, 320)]
  obtain ⟨h0, h1, h2⟩ := KeccakGkr.load_ew (env := env1) (r := 0) (o := 80)
    (by change EWAt s1.data.dmem (addr m 80) (ringW v (xpt m)); rw [hd];
        change EWAt s.data.dmem (addr m 80) _; simpa only [off, addr, addr_add_add] using hw.2)
  have keep1 (r : XReg) (h8 : r ≠ .X8) (hs : calleeSaved r = true) :
      s1.data.regs.getXReg r = s0.data.regs.getXReg r :=
    (reg_of hm1 (v := .reg r) (by cases r <;> first | rfl | contradiction) rfl).trans (hc r hs)
  refine body hp b6_in_code (by native_decide) run_b6 pc6 h hf1 (by native_decide) hwf1 mm rfl
    (lo := 8) (n := 40) (by native_decide) (by native_decide) (by native_decide) fun s2 hf2 ms pc2 hs2 ↦ ?_
  have ho : WordAt s2.data.dmem (addr m 8) m.regs.X0 := by
    have hw := Match.wordAt_write ms (r := 0) (o := 8) rfl (by native_decide) (v := .reg .X25) (by native_decide)
    change WordAt s2.data.dmem (addr m 8) s1.data.regs.X25 at hw
    exact (show s1.data.regs.X25 = m.regs.X0 from (keep1 .X25 (by native_decide) rfl).trans ha.x25) ▸ hw
  have fr2 : Fr1 m s2.data := Fr.addSlot hf2 (o := 8) (r := .X0) ho
  have scale : EWAt s2.data.dmem (addr m 152) (sAt b.scales 0) :=
    scratch_keep (le_trans stack_le.2.2.2.2.2 h.hN) (by native_decide) (by native_decide) (by native_decide) (by rwa [hd]) hs2
  have value : EWAt s2.data.dmem (addr m 24) (ringW v (xpt m)) := by
    have h := KeccakGkr.Match.ewAt_write ms (r := 0) (o := 24) rfl (by native_decide)
      (v0 := .load 0 80 8) (v1 := .load 0 88 8) (v2 := .load 0 96 8) (by native_decide) (by native_decide) (by native_decide)
    change EWAt s2.data.dmem (addr m 24) ⟨UInt64.ofBitVec (env1.load 0 80 8),
      UInt64.ofBitVec (env1.load 0 88 8), UInt64.ofBitVec (env1.load 0 96 8)⟩ at h
    rw [h0, h1, h2, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at h
    generalize ringW v (xpt m) = a at h ⊢; cases a; exact h
  have hx28 : s2.data.regs.X28.toBitVec = ba.scales + BitVec.ofNat 64 (24 * ba.count) := by
    refine (ms.regs .X28 _ rfl).trans ?_
    sym_simp
    change s1.data.regs.X20.toBitVec * 24#64 + s1.data.regs.X19.toBitVec = _
    rw [show s1.data.regs.X20 = ba.count.toUInt64 from (keep1 .X20 (by native_decide) rfl).trans ha.x20,
      show s1.data.regs.X19.toBitVec = ba.scales from (congrArg UInt64.toBitVec (keep1 .X19 (by native_decide) rfl)).trans ha.x19]
    change BitVec.ofNat 64 ba.count * 24#64 + ba.scales = _
    rw [BitVec.ofNat_mul, BitVec.mul_comm, BitVec.add_comm]
  have hs (r : XReg) (h8 : r ≠ .X28) (hr : calleeSaved r = true) :
      s2.data.regs.getXReg r = s0.data.regs.getXReg r :=
    (reg_of ms (v := .reg r) (by cases r <;> simp [calleeSaved] at hr <;> first | rfl | contradiction) rfl).trans
      (keep1 r (by rintro rfl; simp [calleeSaved] at hr) hr)
  refine mul_call h hmul fr2 pc2 (o := 48) (l := 152) (r := 24) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (ms.regs .X0 _ rfl) (ms.regs .X1 _ rfl) (ms.regs .X2 _ rfl) scale value
    fun t ft ht hk _ ↦ ?_
  have hr (r : XReg) (h8 : r ≠ .X28) (hc : calleeSaved r = true) := (hk r hc).trans (hs r h8 hc)
  exact start_columns hp h rfl ⟨ft, (hr .X21 (by native_decide) rfl).trans ha.x21,
    (hr .X22 (by native_decide) rfl).trans ha.x22, (hr .X23 (by native_decide) rfl).trans ha.x23⟩
    ((congrArg UInt64.toBitVec (hr .X24 (by native_decide) rfl)).trans ha.x24)
    ((congrArg UInt64.toBitVec (hk .X28 rfl)).trans hx28) ht loop finish

end

end NativeRustcVmArm.Whir.BasisWEval
