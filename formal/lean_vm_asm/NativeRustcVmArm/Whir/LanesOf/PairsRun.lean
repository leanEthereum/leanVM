module

public import NativeRustcVmArm.Whir.LanesOf.Pairs

/-! Decode the complete triples and return their count. -/

namespace NativeRustcVmArm.Whir.LanesOf

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmArm.Vm.LanesOf

private def mul171 (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .add .W32 (BinOp.apply .mul .W32 x 171) 0

private def extractCount (x : BitVec 64) : BitVec 64 :=
  UnOp.apply (.ubfm 9 15) .W64 (mul171 x)

private def emptyTriples (x : BitVec 64) : Bool :=
  CmpOp.apply .eq .W32
    (BinOp.apply .and .W32
      (BinOp.apply .add .W32 (UnOp.apply (.ubfm 9 15) .W32 (mul171 x))
        (UnOp.apply (.shift .LSL 1) .W32 (UnOp.apply (.ubfm 9 31) .W32 (mul171 x))))
      255) 0

private theorem decode_count (x : BitVec 64) (hx : x.toNat < 65) :
    (extractCount x).toNat = x.toNat / 3 ∧ emptyTriples x = decide (x.toNat / 3 = 0) := by
  have checked : ∀ n < 65, (extractCount (BitVec.ofNat 64 n)).toNat = n / 3 ∧
      emptyTriples (BitVec.ofNat 64 n) = decide (n / 3 = 0) := by decide +kernel
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using checked x.toNat hx

public section

variable [Host] {k : Nat}

theorem triples (hp : Placed code k) {m0 st : MachineData} (hpre : LanesOfPre m0)
    (h0 : m0.regs.X0.toNat ≠ 0) (hb : Body m0 (tripleL m0) 0 st)
    (hx2 : st.regs.X2 = m0.regs.X2) :
    Eventually (step1 Host.exe) (Q m0) ⟨st, Host.addrOf (k + b1Offset)⟩ := by
  obtain ⟨hsz, hf⟩ := lanes_triple h0
  have hx : st.regs.X2.toBitVec.toNat = lenOf m0 := congrArg UInt64.toNat hx2
  have hd := decode_count st.regs.X2.toBitVec (hx ▸ pre_len hpre)
  rw [hx] at hd
  have hn : nOf m0 = lenOf m0 / 3 := rfl
  refine exec_then (inf hp b1_in_code (by simp [b1])) run_b1 (Env.wf_nil _) (match_nil _)
    fun s hm hpc ↦ ?_
  have hk := after_eq run_b1 ▸ b1_keeps
  have hb' := hb.of_regsS hm hk.1 hk.2 rfl rfl rfl
  have hlen : s.data.regs.X2.toNat = nOf m0 := by
    have he : s.data.regs.X2.toBitVec = extractCount st.regs.X2.toBitVec := hm.regs .X2 _ rfl
    exact toNat_of_eq he (hd.1.trans hn.symm)
  by_cases hz : nOf m0 = 0
  · have hpc' := pc_taken hpc (show emptyTriples st.regs.X2.toBitVec = true by
      rw [hd.2, ← hn, hz]; rfl)
    rw [hp.label (j := b13Offset) label_12_at] at hpc'
    exact goto hpc' (ret13 hp (hz ▸ hb') hlen hsz hf)
  have hpc' := pc_fall hpc (show emptyTriples st.regs.X2.toBitVec = false by
    rw [hd.2, ← hn]; exact decide_eq_false hz)
  refine goto hpc' ?_
  refine exec_then (inf hp b2_in_code (by simp [b2])) run_b2 (Env.wf_nil _) (match_nil _)
    fun t ht hpt ↦ ?_
  have hkb := after_eq run_b2 ▸ b2_keeps
  have hstart : CpLoop m0 0 t.data := by
    refine ⟨hb'.of_regsS ht hkb.1 hkb.2 rfl rfl rfl, ?_, ?_, ?_, ?_, by omega⟩
    · rw [show t.data.regs.X2 = s.data.regs.X2 from reg_kept ht (r := .X2) rfl]; exact hlen
    · have h := ht.regs .X8 _ rfl
      sym_simp at h
      change t.data.regs.X8.toBitVec = _ at h
      change t.data.regs.X8.toBitVec.toNat = _
      rw [h, Nat.sub_zero]
      simp only [Env.ofMachine_regs, bv_ult_toNat, bv_beq_toNat]
      change (if (!decide (s.data.regs.X2.toNat < 1) && !decide (s.data.regs.X2.toNat = 1)) = true
        then s.data.regs.X2.toBitVec else 1).toNat = _
      by_cases h1 : nOf m0 = 1
      · simp [hlen, h1]
      · have hn1 : ¬nOf m0 < 1 := by omega
        simp [hlen, h1, hn1]
    · have h := ht.regs .X9 _ rfl
      sym_simp at h
      change t.data.regs.X9.toBitVec = s.data.regs.X1.toBitVec + 16 at h
      rw [hb'.x1] at h
      exact h
    · have h := ht.regs .X10 _ rfl
      sym_simp at h
      change t.data.regs.X10.toBitVec = s.data.regs.X3.toBitVec + 16 at h
      rw [hb'.x3] at h
      exact h
  refine goto hpt ((run_loop (L := CpLoop m0) (nOf m0) (fun _ _ h ↦ h.hi)
    (fun _ _ h ↦ cp_step hp hpre h) hstart).bind fun u hu ↦ goto hu.2 ?_)
  refine exec_then (inf hp b4_in_code (by simp [b4])) run_b4 (Env.wf_nil _) (match_nil _)
    fun v hv hpv ↦ ?_
  have hk4 := after_eq run_b4 ▸ b4_keeps
  have hbody := hu.1.body.of_regsS hv hk4.1 hk4.2 rfl rfl rfl
  simp only [PcOk] at hpv
  rw [hp.label (j := b13Offset) label_12_at] at hpv
  exact goto hpv (ret13 hp hbody
    (by rw [show v.data.regs.X2 = u.data.regs.X2 from reg_kept hv (r := .X2) rfl]; exact hu.1.x2) hsz hf)

end

end NativeRustcVmArm.Whir.LanesOf
