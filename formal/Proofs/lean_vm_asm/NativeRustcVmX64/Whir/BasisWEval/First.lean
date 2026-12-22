module

public import NativeRustcVmX64.Whir.BasisWEval.Ring

/-! The first cubic product and the transition to the column loop or directly to the OOD claim. -/

namespace NativeRustcVmX64.Whir.BasisWEval

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Layout
open NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.BasisWEval
open NativeRustcVmX64.KeccakGkr (label_of_infix)
open NativeRustcVm.Transcript (off off_add off_zero)

@[expose] public section

/-- The state before or after processing claim `i`, with `j` claims in the accumulator. -/
structure Mid (m0 : MachineData) (ba : BasisAddrs) (b : BasisW) (v : Vals) (i j : Nat)
    (d : MachineData) : Prop where
  outer : Outer m0 ba 24 d
  acc : Acc m0 ba b (ws v (xpt m0) j) d
  ilt : i < v.cs.size
  r12 : reg d .r12 = BitVec.ofNat 64 (904 * (v.cs.size - i))
  r14 : reg d .r14 = off (cA ba i) 16
  rsi : reg d .rsi = off ba.layout 128
  rcx : reg d .rcx = sA ba ba.count

/-- After all column claims, at the OOD claim's scale test. -/
structure End (m0 : MachineData) (ba : BasisAddrs) (b : BasisW) (v : Vals) (d : MachineData) : Prop where
  outer : Outer m0 ba 24 d
  acc : Acc m0 ba b (ws v (xpt m0) v.cs.size) d
  rcx : reg d .rcx = sA ba ba.count

end

public section

/-- Three limbs per entry, with the LEA scale of eight bytes per limb. -/
theorem triple8 (x : BitVec 64) : (x + x * 2#64) * 8#64 = x * 24#64 := by
  calc
    (x + x * 2#64) * 8#64 = (x * 1#64 + x * 2#64) * 8#64 := by rw [BitVec.mul_one]
    _ = x * 24#64 := by rw [← BitVec.mul_add, BitVec.mul_assoc]; rfl

private theorem scaleEnd_eval [Labels] {env : Env} {c : Nat} {s : BitVec 64}
    (h15 : env.regs .r15 = c.toUInt64.toBitVec) (hbx : env.regs .rbx = s) :
    scaleEndS.eval env = off s (24 * c) := by
  simp only [scaleEndS, Sym.eval, BinOp.apply, low_W64, ext_W64, h15, hbx, triple8]
  change s + BitVec.ofNat 64 c * 24#64 = s + BitVec.ofNat 64 (24 * c)
  rw [BitVec.mul_comm (BitVec.ofNat 64 c), BitVec.ofNat_mul]

variable [Host] {k : Nat} {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

/-- The ring weight times its scale initializes the sum. -/
theorem first (hp : Placed code k) (h : In m0 ba b v)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b5Offset)) (ha : A5 m0 ba b v st.data)
    {R : MachineState → Prop}
    (hloop : ∀ st' : MachineState, st'.pc = Host.addrOf (k + b11Offset) → Mid m0 ba b v 0 0 st'.data →
      Eventually (step1 Host.exe) R st')
    (hend : ∀ st' : MachineState, st'.pc = Host.addrOf (k + b22Offset) → End m0 ba b v st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨tag, weight⟩ := optSome ha.out
  obtain ⟨hmid5, hmem5, hk5⟩ := ok_b5
  have hwf5 := h.wf0 ha.base.fr (ret := 0)
  refine at_pc hpc (h.block ha.base.fr hwf5 (inf hp b5_in_code (by simp [b5])) exit_b5 nofun
    (match_body ha.base.fr ⟨rfl, trivial⟩) hmid5 (h0_of_nil hmem5) fun st1 hm1 hpc1 hf1 ↦ ?_)
  simp only [PcOk, tag_false tag, Bool.false_eq_true, ite_false] at hpc1
  have base1 := ha.base.nil hf1 hwf5 hm1 hmem5
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf5 hmem5
  have hw1 : FE m0 st1.data 208 (ringW v (xpt m0)) := by unfold FE; rw [hd1]; exact weight
  have hs1 : FE m0 st1.data 128 (sAt b.scales 0) := by unfold FE; rw [hd1]; exact ha.scale
  have kr1 (r : Reg64) (hr : r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15]) := keeps_reg hm1 hk5 hr
  obtain ⟨hmid6, hws6, hmiss6, hdi, hsi, hdx, w64, w32, w240, w248, w256, hk6⟩ := ok_b6
  have wf6 := h.wf0 hf1 (ret := (Host.addrOf (k + b6Offset + b6.length)).toBitVec)
  refine at_pc (hpc1.trans (by rw [Nat.add_assoc, b5_next]))
    (h.block hf1 wf6 (inf hp b6_in_code (by simp [b6])) exit_b6 (fun _ _ ↦ rfl)
      (match_body hf1 ⟨rfl, trivial⟩) hmid6 (fun w hw ↦ (hws6 w hw).1) fun st2 hm2 hpc2 hf2 ↦ ?_)
  have b2 := base1.block hf2 wf6 hm2 hmid6 hmiss6 (by simp) (by simp) (by simp)
  obtain ⟨x0, x1, x2⟩ := hw1.words
  have wp := FE.wrote hm2 (by native_decide) w240 w248 w256 x0.load x1.load x2.load
  have sp := hs1.block wf6 hm2 hmid6 (by native_decide) hmiss6 (by simp) (by simp) (by simp)
  have e32 : FW m0 st2.data 32 (sA ba ba.count) := FW.wrote hm2 (by native_decide) w32
    (scaleEnd_eval ((kr1 .r15 (by simp)).trans ha.r15) ((kr1 .rbx (by simp)).trans ha.rbx))
  have e64 : FW m0 st2.data 64 (reg m0 .rdi) := FW.wrote hm2 (by native_decide) w64 ((kr1 .r12 (by simp)).trans ha.r12)
  refine h.mul_call hmul hpc2 hf2 (o := 80) (a := 128) (b' := 240) (by native_decide) (by native_decide) (by native_decide)
    ((reg_eval hm2 hdi).trans (eval_ptr0 80)) ((reg_eval hm2 hsi).trans (eval_ptr0 128))
    ((reg_eval hm2 hdx).trans (eval_ptr0 240)) sp wp fun m3 hf3 hp3 hk3 hsv3 ↦ ?_
  have b3' := b2.call hf3 hk3 (by native_decide) (.inl (by native_decide))
  have e32' := e32.call hk3 (by native_decide) (by native_decide) (.inl (by native_decide))
  have e64' := e64.call hk3 (by native_decide) (by native_decide) (.inl (by native_decide))
  have bp3 : reg m3 .rbp = sA ba (min 1 ba.count) :=
    (hsv3 .rbp rfl).trans ((keeps_reg hm2 hk6 (by simp)).trans ((kr1 .rbp (by simp)).trans ha.rbp))
  have r133 : reg m3 .r13 = reg m0 .rsi :=
    (hsv3 .r13 rfl).trans ((keeps_reg hm2 hk6 (by simp)).trans ((kr1 .r13 (by simp)).trans ha.r13))
  have hv : dot b.scales (ws v (xpt m0) 0) = (sAt b.scales 0).mul (ringW v (xpt m0)) := by
    rw [ws_zero, dot_single]
  rw [← hv] at hp3
  obtain ⟨s0, s1, s2⟩ := hp3.words
  rw [show k + b6Offset + b6.length = k + b7Offset by rw [Nat.add_assoc, b6_next]]
  let env7 := envB m0 m3 [(reg m0 .rsi, 56), (ba.claims, 8)] 0
  have hc8 : WhirIn m0 ba.claims 8 basisWEvalStack := WhirIn.mono' h.claimsIn (by native_decide)
  have hbc : NativeRustcVm.Apart (reg m0 .rsi) 56 ba.claims 8 :=
    NativeRustcVm.Apart.mono h.aparts.2.1 (Nat.le_refl _) (by unfold basisBytes; omega)
      (Nat.le_refl _) (by unfold claimsBytes; omega)
  have wf7 : env7.WF := h.wf2 hf3.frame.kept h.basis hc8 hbc
  have hcl := h.claimsAt hf3
  have hn : v.cs.size ≤ 160 := hcl.len_le
  have l40 : env7.load 1 40 8 = ba.claims := load_ofMachine (r := 1) rfl (h.word hf3 5 (by native_decide))
  have l20 : env7.load 2 0 8 = v.cs.size.toUInt64.toBitVec :=
    load_ofMachine (r := 2) (o := 0) rfl (by rw [off_zero]; exact hcl.len)
  have hm7 : Match env7 claimsS m3 :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hf3.frame.rsp_eval, known_ptr rfl r133, trivial⟩
      trivial trivial ⟨l40.trans (eval_ptr (i := 2) rfl).symm, trivial⟩
  obtain ⟨hmid7, hws7, hmiss7, c12, c14, _, kbp, w56, w232⟩ := ok_b7
  refine h.block hf3 wf7 (inf hp b7_in_code (by simp [b7])) exit_b7 nofun hm7 hmid7
    (fun w hw ↦ (hws7 w hw).1) fun st4 hm4 hc4 hf4 ↦ ?_
  have b4' := b3'.block hf4 wf7 hm4 hmid7 hmiss7 (by simp) (by simp) (by simp)
  have ho4 : Outer m0 ba 24 st4.data := ⟨b4', e32'.block wf7 hm4 hmid7 (by native_decide) (by native_decide),
    e64'.block wf7 hm4 hmid7 (by native_decide) (by native_decide), FW.wrote hm4 (by native_decide) w232 (eval_ptr rfl)⟩
  have w56' := FW.wrote hm4 (by native_decide) w56 s0.load
  have bp4 : reg st4.data .rbp = sA ba (min (ws v (xpt m0) 0).size ba.count) := by
    rw [ws_zero]; exact (keeps_reg hm4 kbp (by simp)).trans bp3
  have hn64 : v.cs.size < 2 ^ 64 := by omega
  have hb : CmpOp.apply .ult .W64 (v.cs.size.toUInt64.toBitVec) 161#64 = true := by
    simp only [CmpOp.apply, low_W64, ult_ofNat (by decide : 161 < 2 ^ 64), toNat_bv_toUInt64 hn64]
    exact decide_eq_true (by omega)
  have e12 : r127.eval env7 = BitVec.ofNat 64 (904 * v.cs.size) := by
    simp only [r127, Sym.eval, SBool.eval, hb, ite_true, BinOp.apply, low_W64, ext_W64, l20]
    change BitVec.ofNat 64 v.cs.size * 904#64 = _
    rw [BitVec.mul_comm (BitVec.ofNat 64 v.cs.size), BitVec.ofNat_mul]
  have e14 : r147.eval env7 = off ba.claims 8 := by
    simp only [r147, Sym.eval, SBool.eval, l20, hb, ite_true, BinOp.apply, low_W64, ext_W64, l40]
    exact BitVec.add_comm _ _
  have hec : c7.eval env7 = decide (v.cs.size = 0) := by
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (r127.eval env7) (r127.eval env7)) 0#64 = _
    rw [test64, e12]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 904 * v.cs.size < 2 ^ 64)]
    simp
  have wf4 := h.wf0 hf4 (ret := 0)
  have s1' := s1.block wf7 hm4 hmid7 (by native_decide) (by native_decide)
  have s2' := s2.block wf7 hm4 hmid7 (by native_decide) (by native_decide)
  by_cases hn0 : v.cs.size = 0
  · have bc : c7.eval (envB m0 m3 [(reg m0 .rsi, 56), (ba.claims, 8)] 0) = true := hec.trans (decide_eq_true hn0)
    simp only [PcOk, bc, ite_true] at hc4
    obtain ⟨hm, hmem, hbp, h15, h13, hcx⟩ := ok_b21
    refine at_pc (hc4.trans (label_of_infix hp b21_in_code rfl))
      (h.block hf4 wf4 (inf hp b21_in_code (by simp [b21])) exit_b21 nofun
        (match_body hf4 ⟨rfl, trivial⟩) hm (h0_of_nil hmem) fun st5 hm5 hc5 hf5 ↦ ?_)
    simp only [PcOk] at hc5
    refine hend st5 (hc5.trans (by rw [Nat.add_assoc, b21_next])) ⟨ho4.nil hf5 wf4 hm5 hmem, ?_,
      (reg_eval hm5 hcx).trans ho4.w32.load⟩
    rw [hn0]
    exact ⟨w56'.nil wf4 hm5 hmem, (reg_eval hm5 h15).trans s1'.load,
      (reg_eval hm5 h13).trans s2'.load, (keeps_reg hm5 hbp (by simp)).trans bp4⟩
  · have bc : c7.eval (envB m0 m3 [(reg m0 .rsi, 56), (ba.claims, 8)] 0) = false := hec.trans (decide_eq_false hn0)
    simp only [PcOk, bc, Bool.false_eq_true, ite_false] at hc4
    obtain ⟨hm, hmem, hkeep, h14, hsi, h15, h13, hcx⟩ := ok_b8
    refine at_pc (hc4.trans (by rw [Nat.add_assoc, b7_next]))
      (h.block hf4 wf4 (inf hp b8_in_code (by simp [b8])) exit_b8 nofun
        (match_body hf4 ⟨rfl, trivial⟩) hm (h0_of_nil hmem) fun st5 hm5 hc5 hf5 ↦ ?_)
    refine hloop st5 (hc5.trans (label_of_infix hp b11_in_code rfl))
      ⟨ho4.nil hf5 wf4 hm5 hmem, ⟨w56'.nil wf4 hm5 hmem,
        (reg_eval hm5 h15).trans s1'.load, (reg_eval hm5 h13).trans s2'.load,
        (keeps_reg hm5 hkeep (by simp)).trans bp4⟩, Nat.pos_of_ne_zero hn0,
        (keeps_reg hm5 hkeep (by simp)).trans ((reg_eval hm4 c12).trans e12), ?_, ?_,
        (reg_eval hm5 hcx).trans ho4.w32.load⟩
    · rw [reg_eval hm5 h14]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (envB m0 st4.data [] 0).regs .r14 = _ from (reg_eval hm4 c14).trans e14, BitVec.add_comm]
      rfl
    · rw [reg_eval hm5 hsi]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ho4.base.w72.load]

end

end NativeRustcVmX64.Whir.BasisWEval
