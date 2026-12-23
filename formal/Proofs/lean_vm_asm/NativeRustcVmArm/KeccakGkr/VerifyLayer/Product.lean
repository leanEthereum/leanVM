module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Projection
public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVm.Arrays.ReadLemmas

/-! Project the 47 cubic product coefficients against the instance weights. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.VerifyLayer
open NativeRustcVm (Region EWAt EWsAt WordAt WordsAt)
open NativeRustcVm.Transcript (TStateAt tstateBytes)
open NativeRustcVm.KeccakGkr (claimBytes)
open NativeRustcVmArm.Bus.Gkr (reg_of)

set_option linter.concreteInstances false

public section

/-- The product projection and the saved input arguments at block 16. -/
structure ProductOut (m0 : MachineData) (a : Region) (c : KeccakClaimW) (p : Array EW)
    (s₁ : TState) (m : MachineData) : Prop where
  frame : Body m0 m
  inputs : BeforeLocal m0 m0.dmem m.dmem
  ts : TStateAt m.dmem (tA m0) a s₁
  product : EWsAt m.dmem (loc m0 104) p.toList
  proj0 : m.regs.getXReg .X20 = (projectedOf c.mu p).c0
  proj1 : m.regs.getXReg .X21 = (projectedOf c.mu p).c1
  proj2 : m.regs.getXReg .X24 = (projectedOf c.mu p).c2
  muSize : (m.regs.getXReg .X26).toNat = c.mu.size
  t : WordAt m.dmem (loc m0 56) m0.regs.X0
  step : WordAt m.dmem (loc m0 64) m0.regs.X2
  scratch : WordAt m.dmem (loc m0 72) m0.regs.X4
  log : WordAt m.dmem (loc m0 80) (UInt64.ofNat (m0.regs.X1.toNat - 4))
  claim : WordAt m.dmem (loc m0 88) m0.regs.X3
  mu : WordAt m.dmem (loc m0 96) (UInt64.ofBitVec (cA m0 + 32#64))
  muHdr : WordAt m.dmem (loc m0 48) (UInt64.ofBitVec (cA m0 + 24#64))

end

private abbrev rv (m : MachineData) (r : XReg) := m.regs.getXReg r
private abbrev bv (m : MachineData) (r : XReg) := (rv m r).toBitVec
private abbrev nv (m : MachineData) (r : XReg) := (rv m r).toNat
private abbrev racc (m : MachineData) : EW := ⟨rv m .X20, rv m .X21, rv m .X24⟩
private abbrev masked (m : MachineData) : EW := ⟨rv m .X10, rv m .X11, rv m .X12⟩
private abbrev muA (m : MachineData) := cA m + 32#64

private abbrev spillValues (m : MachineData) : List UInt64 :=
  [UInt64.ofBitVec (cA m + 24#64), m.regs.X0, m.regs.X2, m.regs.X4,
   UInt64.ofNat (m.regs.X1.toNat - 4), m.regs.X3, UInt64.ofBitVec (muA m)]

private theorem limbs_eq {a b : EW} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) :
    a = b := by cases a; cases b; cases h0; cases h1; cases h2; rfl

private structure ProductMem (m0 : MachineData) (a : Region) (p : Array EW) (s₁ : TState)
    (m : MachineData) : Prop where
  frame : Body m0 m
  inputs : BeforeLocal m0 m0.dmem m.dmem
  ts : TStateAt m.dmem (tA m0) a s₁
  product : EWsAt m.dmem (loc m0 104) p.toList
  spills : WordsAt m.dmem (loc m0 48) (spillValues m0)

private structure ProductInv [Labels] (m0 : MachineData) (a : Region) (c : KeccakClaimW)
    (p : Array EW) (s₁ : TState) (j : Nat) (m : MachineData) : Prop where
  mem : ProductMem m0 a p s₁ m
  coeffByte : bv m .X8 = BitVec.ofNat 64 (24 * j)
  coeffIdx : nv m .X29 = j
  sum : racc m = xs (projTerm c.mu p) j
  start : bv m .X25 = loc m0 104
  count : nv m .X26 = c.mu.size
  muTail : bv m .X28 = muA m0 + 16#64
  rm : bv m .X23 = projectAddr
  one : bv m .X22 = 1#64
  stride : bv m .X19 = 24#64

private abbrev cursorRegs : List XReg :=
  [.X8, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X28, .X29]

private theorem ProductMem.ro {m0 m m' : MachineData} {a : Region} {p : Array EW} {s₁ : TState}
    (h : ProductMem m0 a p s₁ m) (hf : Body m0 m') (hd : m'.dmem = m.dmem) :
    ProductMem m0 a p s₁ m' := ⟨hf, hd.symm ▸ h.inputs, hd.symm ▸ h.ts, hd.symm ▸ h.product, hd.symm ▸ h.spills⟩

private theorem body_ro {m0 m m' : MachineData} (hb : Body m0 m)
    (hsp : m'.regs.SP = m.regs.SP) (hd : m'.dmem = m.dmem) : Body m0 m' :=
  ⟨by rw [hsp]; exact hb.sp, fun _ h ↦ False.elim (List.not_mem_nil h), hd.symm ▸ hb.slots,
    hd.symm ▸ hb.same, hd.symm ▸ hb.kept⟩

private theorem Keep.get {m m' : MachineData} (h : Bus.KeepRegs cursorRegs m m') (r : XReg)
    (hr : r ∈ cursorRegs := by simp [cursorRegs]) : rv m' r = rv m r := h r hr

private theorem keep_sum {m m' : MachineData} (h : Bus.KeepRegs cursorRegs m m') : racc m' = racc m := by
  simp only [racc, Keep.get h .X20, Keep.get h .X21, Keep.get h .X24]

private theorem mem_word {d : DataMem} {b : BitVec 64} {xs : List UInt64}
    (h : WordsAt d b xs) (i : Nat) (hi : i < xs.length) :
    WordAt d (b + BitVec.ofNat 64 (8 * i)) xs[i] := NativeRustcVm.WordsAt.getElem h hi

private theorem reg_bv_of_nat {m : MachineData} {r : XReg} {n : Nat} (h : nv m r = n) :
    bv m r = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, UInt64.toNat_toBitVec, Nat.mod_eq_of_lt (rv m r).toNat_lt]

private theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  simp only [CmpOp.apply, Sym.low_W64]
  by_cases h : x = y
  · subst h; simp
  · have hh : x.toNat ≠ y.toNat := fun e ↦ h (BitVec.eq_of_toNat_eq e)
    simp [h, hh]

private theorem and_even (n : Nat) (h : n ≤ 16) :
    BitVec.ofNat 64 n &&& 30#64 = BitVec.ofNat 64 (2 * (n / 2)) :=
  (show ∀ n : Fin 17, BitVec.ofNat 64 n.val &&& 30#64 = BitVec.ofNat 64 (2 * (n.val / 2)) by
    native_decide) ⟨n, by omega⟩

private theorem mask_pow (j : Nat) (hj : j < 47) :
    (BinOp.apply .lslv .W64 1#64 (BitVec.ofNat 64 j)).toNat = 2 ^ j := by
  simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 64 by omega)]
  rw [show 1 % 2 ^ 64 = 1 by native_decide, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by native_decide) (by omega))]

section
variable [Host] {k : Nat} {m0 : MachineData} {a : Region} {c : KeccakClaimW} {s s₁ : TState} {p : Array EW}

private theorem length_ok (h : VerifyLayerPre a s c m0) : c.mu.size ≤ 16 := by
  have hh := (pre_claim h).2.1.1
  rwa [Array.length_toList] at hh

private theorem keep_claim_bytes (h : VerifyLayerPre a s c m0) {m : MachineData}
    (hb : BeforeLocal m0 m0.dmem m.dmem) {o : Nat} {bs : List UInt8}
    (hn : o + bs.length ≤ claimBytes) (hw : NativeRustcVm.BytesAt m0.dmem (cA m0 + BitVec.ofNat 64 o) bs) :
    NativeRustcVm.BytesAt m.dmem (cA m0 + BitVec.ofNat 64 o) bs := by
  have ho := ws_ok h (w := ⟨cA m0, claimBytes⟩) (by simp)
  have hap := ws_stack h (w := ⟨cA m0, claimBytes⟩) (by simp)
  have ht := ws_ok h (w := ⟨tA m0, tstateBytes⟩) (by simp)
  have hct : Apart (cA m0) claimBytes (tA m0) tstateBytes := by
    have hd := (pre_areas h).2.1
    rw [stackRegion, NativeRustcVm.disjoint_cons_iff] at hd
    exact ((NativeRustcVm.disjoint_cons_iff.mp hd.2).1 ⟨cA m0, claimBytes⟩ (by simp)).symm
  refine NativeRustcVm.BytesAt.of_sameOutside hw hb (fun i hi hr ↦ ?_)
  have hi' : InRange (cA m0) claimBytes (cA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    rw [NativeRustcVm.addr_add_add]
    exact NativeRustcVm.inRange_add (by omega) (by native_decide)
  exact hr.elim (NativeRustcVm.Apart.not_inRange hap ho.2 (Bus.stack_noWrap h.1) hi')
    (NativeRustcVm.Apart.not_inRange hct ho.2 ht.2 hi')

private theorem mask_word (h : VerifyLayerPre a s c m0) {m : MachineData}
    (hb : Body m0 m) {i : Nat} (hi : i < 16) :
    WordAt m.dmem (projectAddr + BitVec.ofNat 64 (8 * i)) (rmfeProjectW.getD i 0) := by
  have hM : ProjectAt m := keep_ro h hb (r := projectRegion) (by simp)
    (by rw [NativeRustcVm.length_wordsBytes, Array.length_toList, rmfeProjectW_size]; exact le_rfl) h.2.2.1
  have hi' : i < rmfeProjectW.toList.length := by simpa [rmfeProjectW_size] using hi
  have hh := mem_word hM i hi'
  simpa only [getD_toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] using hh

private theorem mu_word (h : VerifyLayerPre a s c m0) {m : MachineData}
    (hb : BeforeLocal m0 m0.dmem m.dmem) {i : Nat} (hi : i < c.mu.size) :
    EWAt m.dmem (muA m0 + BitVec.ofNat 64 (24 * i)) (c.mu.getD i 0) := by
  have hi' : i < c.mu.toList.length := by simpa using hi
  have hv := (pre_claim h).2.1.getElem hi'
  change EWAt m0.dmem (cA m0 + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 + 24 * i)) c.mu.toList[i] at hv
  rw [NativeRustcVm.addr_add_add, show 24 + (8 + 24 * i) = 32 + 24 * i by omega] at hv
  rw [NativeRustcVm.addr_add_add, getD_toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact keep_claim_bytes h hb (by rw [NativeRustcVm.length_ewBytes]; unfold claimBytes; have := length_ok h; omega) hv

private theorem mask_wf (h : VerifyLayerPre a s c m0) {m : MachineData}
    (hb : Body m0 m) {i l : Nat} (hl : 0 < l) (hi : i + l ≤ 16) :
    (Env.ofMachine m [(projectAddr + BitVec.ofNat 64 (8 * i), 8 * l),
      (muA m0 + BitVec.ofNat 64 (24 * i), 24 * l)]).WF := by
  have hp := ro_ok h (r := projectRegion) (by simp)
  have hc := ws_ok h (w := ⟨cA m0, claimBytes⟩) (by simp)
  have hap : Apart (cA m0) 1144 projectAddr 128 :=
    ws_ro h (w := ⟨cA m0, claimBytes⟩) (r := projectRegion) (by simp) (by simp)
  have hw : 32 + 24 * i + 24 * l ≤ 1144 := by omega
  rw [NativeRustcVm.addr_add_add]
  refine Env.wf_of ⟨
    ⟨NativeRustcVm.Mapped.sub (fun j hj ↦ hb.kept _ (hp.1 j hj)) (by change 8 * i + 8 * l ≤ 128; omega),
      NativeRustcVm.NoWrap.sub hp.2 (by change 8 * i + 8 * l ≤ 128; omega)⟩,
    ⟨NativeRustcVm.Mapped.sub (fun j hj ↦ hb.kept _ (hc.1 j hj)) hw,
      NativeRustcVm.NoWrap.sub hc.2 hw⟩, trivial⟩ ?_
  refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
  simp only [List.mem_singleton, forall_eq]
  exact (by
      have hpW : projectAddr.toNat + 128 ≤ 2 ^ 64 := hp.2
      have hcW : (cA m0).toNat + claimBytes ≤ 2 ^ 64 := hc.2
      have hn : claimBytes = 1144 := rfl
      have hr := NativeRustcVm.toNat_add_ofNat (a := projectAddr) (i := 8 * i) (by omega)
      have hm := NativeRustcVm.toNat_add_ofNat (a := cA m0) (i := 32 + 24 * i) (by omega)
      change Apart (projectAddr + BitVec.ofNat 64 (8 * i)) (8 * l)
        (cA m0 + BitVec.ofNat 64 (32 + 24 * i)) (24 * l)
      exact NativeRustcVm.Apart.mono hap.symm (by rw [hr]; omega) (by rw [hr]; omega)
        (by rw [hm]; omega) (by rw [hm]; omega))

private abbrev cursorRegs9 := XReg.X9 :: cursorRegs

private theorem run_ro (h : VerifyLayerPre a s c m0) {st : MachineState} (hf : Body m0 st.data)
    {ds : List Directive} {q : Nat} {S : SState} {x : Exit} {R : MachineState → Prop}
    (hds : ds.IsInfixAt Host.prog q) (he : exec ds frS = some (S, x)) (hpc : st.pc = Host.addrOf q)
    (hsp : S.sp = frS.sp) (hw : S.mem = [])
    (cont : ∀ st', Body m0 st'.data → st'.data.dmem = st.data.dmem →
      Match (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]) S st'.data →
      PcOk (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]) x (Host.addrOf (q + ds.length)) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  block h hf hds he hpc hsp (by rw [hw]; simp)
    (fun m hf' hm hp ↦ cont m hf' (hm.dmem_eq (wf_fr h hf) hw) hm hp)

private theorem bv_reg_lit {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    {r : XReg} {n : Nat} (hm : Match (Env.ofMachine m rs) S m') (h : S.reg r = some (.lit n)) :
    rv m' r = UInt64.ofNat n := UInt64.toBitVec_inj.mp (hm.regs r _ h)

private theorem bv_branch (m : MachineData) (rs : List (BitVec 64 × Nat)) (r : XReg) (n : Nat) :
    (SBool.cmp .eq .W64 (.reg r) (.lit n)).eval (Env.ofMachine m rs) =
      decide (nv m r = n % 2 ^ 64) := by
  simp only [SBool.eval, Sym.eval, eq64, Env.ofMachine_regs, UInt64.toNat_toBitVec, BitVec.toNat_ofNat]

omit [Host] in
private theorem keep9_subset {m m' : MachineData}
    (h : Bus.KeepRegs cursorRegs9 m m') : Bus.KeepRegs cursorRegs m m' :=
  fun r hr ↦ h r (List.mem_cons_of_mem _ hr)

omit [Host] in
private theorem keep_mask {m m' : MachineData} (h : Bus.KeepRegs [.X10, .X11, .X12] m m') :
    masked m' = masked m := by
  simp only [masked, rv, h .X10 (by simp), h .X11 (by simp), h .X12 (by simp)]

omit [Host] in
private theorem odd_mul (i : Nat) (hi : i ≤ 16) :
    BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 i))
      (UnOp.apply .trunc .W32 24#64) = BitVec.ofNat 64 (24 * i) :=
  (show ∀ i : Fin 17, BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 i.val))
      (UnOp.apply .trunc .W32 24#64) = BitVec.ofNat 64 (24 * i.val) by native_decide) ⟨i, by omega⟩

omit [Host] in
private theorem odd_shift (i : Nat) (hi : i ≤ 16) :
    UnOp.apply (.shift .LSL 3) .W64 (BitVec.ofNat 64 i) = BitVec.ofNat 64 (8 * i) :=
  (show ∀ i : Fin 17, UnOp.apply (.shift .LSL 3) .W64 (BitVec.ofNat 64 i.val) =
      BitVec.ofNat 64 (8 * i.val) by native_decide) ⟨i, by omega⟩

private theorem odd_match {m : MachineData} {mb wb : BitVec 64}
    (hr : bv m .X14 = mb) (hw : bv m .X13 = wb + 16#64) :
    Match (Env.ofMachine m [(mb, 8), (wb, 24)]) oddS m := by
  refine match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl ⟨?_, ?_, trivial⟩ trivial trivial trivial
  · change bv m .X14 = mb + 0#64
    rwa [BitVec.add_zero]
  · exact hw

/-- Starting with the combined pair accumulator, consume the single remaining item. -/
private theorem odd_run (hp : Placed code k) (h : VerifyLayerPre a s c m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b13Offset)) (hf : Body m0 st.data)
    (hin : BeforeLocal m0 m0.dmem st.data.dmem) {j i : Nat} (hj : j < 47) (hi : i + 1 = c.mu.size)
    (hmj : nv st.data .X9 = 2 ^ j) (hn : nv st.data .X26 = c.mu.size)
    (hc : bv st.data .X15 = BitVec.ofNat 64 i) (hs : bv st.data .X19 = 24#64)
    (hr : bv st.data .X23 = projectAddr) (hv : bv st.data .X28 = muA m0 + 16#64)
    (ht : masked st.data = xs (muSel c.mu j) i) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b5Offset) → Body m0 st'.data →
      st'.data.dmem = st.data.dmem → Bus.KeepRegs cursorRegs st.data st'.data →
      masked st'.data = maskedOf c.mu j → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hsize := length_ok h
  have hi' : i ≤ 16 := by omega
  refine run_ro h hf (blk hp b13_in_code (by simp [b13])) e13 hpc rfl rfl
    fun st1 hf1 hd1 hm1 hp1 ↦ ?_
  have keep1 : Bus.KeepRegs cursorRegs9 st.data st1.data := Bus.KeepRegs.of_block hm1 rfl
  have hl : rv st1.data .X15 = 1 := by
    apply UInt64.toBitVec_inj.mp
    have hreg := hm1.regs .X15 (.bin .sub .W64 (.reg .X26) (.reg .X15)) rfl
    simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, Sym.low_W64, Sym.ext_W64,
      hc, reg_bv_of_nat hn, ← hi, BitVec.ofNat_add] at hreg
    change bv st1.data .X15 = 1#64
    rwa [BitVec.add_comm (BitVec.ofNat 64 i), BitVec.add_sub_cancel] at hreg
  have mb : bv st1.data .X14 = projectAddr + BitVec.ofNat 64 (8 * i) := by
    have hm := hm1.regs .X14 _ rfl
    simpa only [Sym.eval, Env.ofMachine_regs, hc, hr, odd_shift i hi', BinOp.apply, Sym.low_W64, Sym.ext_W64] using hm
  have wb : bv st1.data .X13 = muA m0 + BitVec.ofNat 64 (24 * i) + 16#64 := by
    have hm := hm1.regs .X13 _ rfl
    simp only [Sym.eval, Env.ofMachine_regs, hc, hs, hv, odd_mul i hi'] at hm
    simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64] at hm
    change bv st1.data .X13 = _ at hm
    rw [hm]
    ac_rfl
  have hmj1 : nv st1.data .X9 = 2 ^ j :=
    (congrArg UInt64.toNat (keep1 .X9 (by simp))).trans hmj
  have hb14 : st1.pc = Host.addrOf (k + b14Offset) := by
    simpa only [PcOk, Nat.add_assoc, b13_next] using hp1
  have hwf := mask_wf h hf1 (i := i) (l := 1) (by native_decide) (by omega)
  have hkeep1 : Bus.KeepRegs [.X10, .X11, .X12] st.data st1.data := Bus.KeepRegs.of_block hm1 rfl
  refine mask_odd hp hb14 hwf (odd_match mb wb) (mask_word h hf1 (by omega))
    (mu_word h (hd1.symm ▸ hin) (by omega)) (u := masked st1.data) rfl rfl rfl hj hmj1 hl
    fun st2 hp2 hd2 hsp2 a0 a1 a2 keep2 ↦ ?_
  have hf2 := body_ro hf1 hsp2 hd2
  have k2 : Bus.KeepRegs cursorRegs st1.data st2.data := by
    intro r hk
    apply keep2 r
    simp only [cursorRegs, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
    tauto
  have hm2 : masked st2.data = maskedOf c.mu j := by
    simp only [masked, rv, a0, a1, a2]
    change masked st1.data + muSel c.mu j i = maskedOf c.mu j
    rw [keep_mask hkeep1, ht, masked_eq c.mu j hsize, ← hi, xs_succ]
  refine run_ro h hf2 (blk hp b15_in_code (by simp [b15])) e15 hp2 rfl rfl
    fun st3 hf3 hd3 hm3 hp3 ↦ ?_
  have k3 : Bus.KeepRegs cursorRegs st2.data st3.data := Bus.KeepRegs.of_block hm3 rfl
  have km3 : Bus.KeepRegs [.X10, .X11, .X12] st2.data st3.data := Bus.KeepRegs.of_block hm3 rfl
  exact cont st3 (hp3.trans (hp.label (j := b5Offset) label_3_at)) hf3 (hd3.trans (hd2.trans hd1))
    ((keep9_subset keep1).trans (k2.trans k3)) ((keep_mask km3).trans hm2)

private theorem pair_run (hp : Placed code k) (h : VerifyLayerPre a s c m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b10Offset)) {j : Nat} (hj : j < 47)
    (hi : ProductInv m0 a c p s₁ j st.data) (hn : 2 ≤ c.mu.size)
    (hmj : nv st.data .X9 = 2 ^ j) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b5Offset) → Body m0 st'.data →
      st'.data.dmem = st.data.dmem → Bus.KeepRegs cursorRegs st.data st'.data →
      masked st'.data = maskedOf c.mu j → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hsize := length_ok h
  let e := 2 * (c.mu.size / 2)
  have he : e ≤ c.mu.size := by dsimp [e]; omega
  have he' : e < 2 ^ 64 := by omega
  refine run_ro h hi.mem.frame (blk hp b10_in_code (by simp [b10])) e10 hpc rfl rfl
    fun st1 hf1 hd1 hm1 hp1 ↦ ?_
  have hmu : WordAt st.data.dmem (loc m0 96) (UInt64.ofBitVec (muA m0)) := by
    have hw := mem_word hi.mem.spills 6 (by change 6 < 7; native_decide)
    rwa [NativeRustcVm.addr_add_add] at hw
  have ld : (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]).load 0 96 8 = muA m0 := by
    rw [load_word hmu, UInt64.toBitVec_ofBitVec]
  have w1 : bv st1.data .X16 = muA m0 + BitVec.ofNat 64 (24 * 0 + 24) := by
    have hw := hm1.regs .X16 (.bin .add .W64 (.load 0 96 8) (.lit 24)) rfl
    simpa only [Sym.eval, ld, BinOp.apply, Sym.low_W64, Sym.ext_W64] using hw
  have r1 : bv st1.data .X17 = projectAddr + BitVec.ofNat 64 (8 * 0 + 8) := by
    have hw := hm1.regs .X17 _ rfl
    simpa only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, projectAddr,
      rodataAddr, itemLabel, Vm.Symbols.rodata4Label] using hw
  have n1 : nv st1.data .X18 = 2 * (c.mu.size / 2 - 1 + 1) := by
    have hw := hm1.regs .X18 (.bin .and .W64 (.reg .X26) (.lit 30)) rfl
    have hn' : 2 * (c.mu.size / 2 - 1 + 1) = e := by dsimp [e]; omega
    rw [hn']
    have hz : nv st1.data .X18 = e % 2 ^ 64 := by
      simpa only [Sym.eval, Env.ofMachine_regs, reg_bv_of_nat hi.count, BinOp.apply, Sym.low_W64,
        Sym.ext_W64, and_even c.mu.size hsize, BitVec.toNat_ofNat, UInt64.toNat_toBitVec] using congrArg BitVec.toNat hw
    rwa [Nat.mod_eq_of_lt he'] at hz
  have keep1 : Bus.KeepRegs cursorRegs9 st.data st1.data := Bus.KeepRegs.of_block hm1 rfl
  have ha : MaskAcc st1.data 0 0 :=
    ⟨bv_reg_lit hm1 rfl, bv_reg_lit hm1 rfl, bv_reg_lit hm1 rfl,
      bv_reg_lit hm1 rfl, bv_reg_lit hm1 rfl, bv_reg_lit hm1 rfl⟩
  have pinput : PairInput st1.data projectAddr (muA m0) c.mu e :=
    ⟨fun i hp ↦ mask_wf h hf1 (i := i) (l := 2) (by native_decide) (by omega), fun i hp ↦ mask_word h hf1 (by omega),
      fun i hp ↦ mu_word h (hd1.symm ▸ hi.mem.inputs) (by omega)⟩
  have hb11 : st1.pc = Host.addrOf (k + b11Offset) := by
    simpa only [PcOk, Nat.add_assoc, b10_next] using hp1
  refine mask_pairs hp hj (c.mu.size / 2 - 1) (i := 0) (by dsimp [e]; omega) hb11 pinput r1 w1 n1
    ((congrArg UInt64.toNat (keep1 .X9 (by simp))).trans hmj) ha (by rfl)
    fun st2 u v hp2 hd2 hsp2 ha2 sum2 keep2 ↦ ?_
  have hf2 := body_ro hf1 hsp2 hd2
  have k2 : Bus.KeepRegs cursorRegs9 st1.data st2.data := by
    intro r hk
    apply keep2 r
    simp only [cursorRegs9, cursorRegs, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
    tauto
  have n2 : nv st2.data .X26 = c.mu.size :=
    (congrArg UInt64.toNat (Keep.get (keep9_subset (keep1.trans k2)) .X26)).trans hi.count
  refine run_ro h hf2 (blk hp b12_in_code (by simp [b12])) e12 hp2 rfl rfl
    fun st3 hf3 hd3 hm3 hp3 ↦ ?_
  have k3 : Bus.KeepRegs cursorRegs9 st2.data st3.data := Bus.KeepRegs.of_block hm3 rfl
  have keep := keep1.trans (k2.trans k3)
  have z3 : masked st3.data = xs (muSel c.mu j) e := by
    have z0 := hm3.regs .X10 (.bin .eor .W64 (.reg .X15) (.reg .X10)) rfl
    have z1 := hm3.regs .X11 (.bin .eor .W64 (.reg .X12) (.reg .X11)) rfl
    have z2 := hm3.regs .X12 (.bin .eor .W64 (.reg .X14) (.reg .X13)) rfl
    simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, Sym.low_W64, Sym.ext_W64,
      ha2.even0, ha2.even1, ha2.even2, ha2.odd0, ha2.odd1, ha2.odd2,
      ← UInt64.toBitVec_xor, UInt64.xor_comm v.c0 u.c0, UInt64.xor_comm v.c1 u.c1,
      UInt64.xor_comm v.c2 u.c2] at z0 z1 z2
    calc
      masked st3.data = u + v := limbs_eq (UInt64.toBitVec_inj.mp z0)
        (UInt64.toBitVec_inj.mp z1) (UInt64.toBitVec_inj.mp z2)
      _ = xs (muSel c.mu j) e := sum2
  have n3 : bv st3.data .X15 = BitVec.ofNat 64 e := by
    have hy := hm3.regs .X15 (.bin .and .W64 (.reg .X26) (.lit 30)) rfl
    simpa only [Sym.eval, Env.ofMachine_regs, BinOp.apply, Sym.low_W64, Sym.ext_W64,
      reg_bv_of_nat n2, and_even c.mu.size hsize] using hy
  have hc : (SBool.cmp .eq .W64 (.reg .X26) (.bin .and .W64 (.reg .X26) (.lit 30))).eval
      (Env.ofMachine st2.data [(base m0 frameBytes, frameBytes)]) = decide (c.mu.size = e) := by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, BinOp.apply, Sym.low_W64, Sym.ext_W64,
      reg_bv_of_nat n2, and_even c.mu.size hsize, eq64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 2 * (c.mu.size / 2) < 2 ^ 64 from he'),
      Nat.mod_eq_of_lt (show c.mu.size < 2 ^ 64 by omega)]
    rfl
  have hd := hd3.trans (hd2.trans hd1)
  by_cases heq : c.mu.size = e
  · refine cont st3 (((branch_at hp3).1 (by rw [hc, decide_eq_true heq])).trans
      (hp.label (j := b5Offset) label_3_at)) hf3 hd (keep9_subset keep) ?_
    rwa [masked_eq c.mu j hsize, heq]
  · have hb13 : st3.pc = Host.addrOf (k + b13Offset) := by
      simpa only [Nat.add_assoc, b12_next] using (branch_at hp3).2 (by rw [hc, decide_eq_false heq])
    have ho : e + 1 = c.mu.size := by dsimp [e] at *; omega
    refine odd_run hp h hb13 hf3 (hd.symm ▸ hi.mem.inputs) hj ho
      ((congrArg UInt64.toNat (keep .X9 (by simp))).trans hmj)
      ((congrArg UInt64.toNat (Keep.get (keep9_subset keep) .X26)).trans hi.count) n3
      ((congrArg UInt64.toBitVec (Keep.get (keep9_subset keep) .X19)).trans hi.stride)
      ((congrArg UInt64.toBitVec (Keep.get (keep9_subset keep) .X23)).trans hi.rm)
      ((congrArg UInt64.toBitVec (Keep.get (keep9_subset keep) .X28)).trans hi.muTail) z3
      (fun st4 hp4 hf4 hd4 hk4 hz4 ↦ cont st4 hp4 hf4 (hd4.trans hd) ((keep9_subset keep).trans hk4) hz4)

private theorem ProductInv.ro {m m' : MachineData} {j : Nat}
    (h : ProductInv m0 a c p s₁ j m) (hf : Body m0 m') (hd : m'.dmem = m.dmem)
    (hk : Bus.KeepRegs cursorRegs m m') : ProductInv m0 a c p s₁ j m' :=
  ⟨h.mem.ro hf hd, (congrArg UInt64.toBitVec (Keep.get hk .X8)).trans h.coeffByte,
    (congrArg UInt64.toNat (Keep.get hk .X29)).trans h.coeffIdx, (keep_sum hk).trans h.sum,
    (congrArg UInt64.toBitVec (Keep.get hk .X25)).trans h.start,
    (congrArg UInt64.toNat (Keep.get hk .X26)).trans h.count,
    (congrArg UInt64.toBitVec (Keep.get hk .X28)).trans h.muTail,
    (congrArg UInt64.toBitVec (Keep.get hk .X23)).trans h.rm,
    (congrArg UInt64.toBitVec (Keep.get hk .X22)).trans h.one,
    (congrArg UInt64.toBitVec (Keep.get hk .X19)).trans h.stride⟩

private theorem mask_run (hp : Placed code k) (h : VerifyLayerPre a s c m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b7Offset)) {j : Nat} (hj : j < 47)
    (hi : ProductInv m0 a c p s₁ j st.data) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b5Offset) → Body m0 st'.data →
      st'.data.dmem = st.data.dmem → Bus.KeepRegs cursorRegs st.data st'.data →
      masked st'.data = maskedOf c.mu j → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hl := length_ok h
  refine run_ro h hi.mem.frame (blk hp b7_in_code (by simp [b7])) e7 hpc rfl rfl
    fun st1 hf1 hd1 hm1 hp1 ↦ ?_
  have k1 : Bus.KeepRegs cursorRegs st.data st1.data := Bus.KeepRegs.of_block hm1 rfl
  have hc1 := bv_branch st.data [(base m0 frameBytes, frameBytes)] .X26 0
  by_cases hn : c.mu.size = 0
  · have hb4 := ((branch_at hp1).1 (by rw [hc1, hi.count, hn]; native_decide)).trans
      (hp.label (j := b4Offset) label_2_at)
    refine run_ro h hf1 (blk hp b4_in_code (by simp [b4])) e4 hb4 rfl rfl
      fun st2 hf2 hd2 hm2 hp2 ↦ ?_
    have k2 : Bus.KeepRegs cursorRegs st1.data st2.data := Bus.KeepRegs.of_block hm2 rfl
    have hz : masked st2.data = 0 :=
      limbs_eq (bv_reg_lit hm2 (r := .X10) (n := 0) rfl)
        (bv_reg_lit hm2 (r := .X11) (n := 0) rfl) (bv_reg_lit hm2 (r := .X12) (n := 0) rfl)
    have hb5 : st2.pc = Host.addrOf (k + b5Offset) := by simpa only [PcOk, Nat.add_assoc, b4_next] using hp2
    exact cont st2 hb5 hf2 (hd2.trans hd1) (k1.trans k2)
      (by rw [hz, masked_eq c.mu j hl, hn]; rfl)
  have hb8 : st1.pc = Host.addrOf (k + b8Offset) := by
    simpa only [Nat.add_assoc, b7_next] using (branch_at hp1).2 (by rw [hc1, hi.count]; simpa using hn)
  have hi1 := hi.ro hf1 hd1 k1
  refine run_ro h hf1 (blk hp b8_in_code (by simp [b8])) e8 hb8 rfl rfl
    fun st2 hf2 hd2 hm2 hp2 ↦ ?_
  have k2 : Bus.KeepRegs cursorRegs st1.data st2.data := Bus.KeepRegs.of_block hm2 rfl
  have hi2 := hi1.ro hf2 hd2 k2
  have hbit : nv st2.data .X9 = 2 ^ j := by
    have hb := hm2.regs .X9 (.bin .lslv .W64 (.reg .X22) (.reg .X29)) rfl
    simp only [Sym.eval, Env.ofMachine_regs, hi1.one, reg_bv_of_nat hi1.coeffIdx] at hb
    exact (congrArg BitVec.toNat hb).trans (mask_pow j hj)
  have hc2 := bv_branch st1.data [(base m0 frameBytes, frameBytes)] .X26 1
  by_cases hone : c.mu.size = 1
  · have hb9 : st2.pc = Host.addrOf (k + b9Offset) := by
      simpa only [Nat.add_assoc, b8_next] using (branch_at hp2).2
        (by rw [show (SBool.not _).eval _ = !_ from rfl, hc2, hi1.count, hone]; native_decide)
    refine run_ro h hf2 (blk hp b9_in_code (by simp [b9])) e9 hb9 rfl rfl
      fun st3 hf3 hd3 hm3 hp3 ↦ ?_
    have k3 : Bus.KeepRegs cursorRegs9 st2.data st3.data := Bus.KeepRegs.of_block hm3 rfl
    have hi3 := hi2.ro hf3 hd3 (keep9_subset k3)
    have hmask : masked st3.data = xs (muSel c.mu j) 0 :=
      limbs_eq (bv_reg_lit hm3 (r := .X10) (n := 0) rfl)
        (bv_reg_lit hm3 (r := .X11) (n := 0) rfl) (bv_reg_lit hm3 (r := .X12) (n := 0) rfl)
    refine odd_run hp h (hp3.trans (hp.label (j := b13Offset) label_10_at)) hf3 hi3.mem.inputs hj
      (by omega : 0 + 1 = c.mu.size) ((congrArg UInt64.toNat (k3 .X9 (by simp))).trans hbit)
      hi3.count (hm3.regs .X15 (.lit 0) rfl) hi3.stride hi3.rm hi3.muTail hmask
      (fun st4 hp4 hf4 hd4 hk4 hz ↦
        cont st4 hp4 hf4 (hd4.trans (hd3.trans (hd2.trans hd1))) (k1.trans (k2.trans ((keep9_subset k3).trans hk4))) hz)
  · have hb10 := ((branch_at hp2).1 (by
      rw [show (SBool.not _).eval _ = !_ from rfl, hc2, hi1.count]
      simpa using hone)).trans
      (hp.label (j := b10Offset) label_7_at)
    exact pair_run hp h hb10 hj hi2 (by omega) hbit
      (fun st3 hp3 hf3 hd3 hk3 hz ↦ cont st3 hp3 hf3 (hd3.trans (hd2.trans hd1)) (k1.trans (k2.trans hk3)) hz)

private theorem block_ts (h : VerifyLayerPre a s c m0) {m m' : MachineData} {S : SState}
    {rs : List (BitVec 64 × Nat)}
    (hm : Match (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)) S m')
    (hwf : (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)).WF)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes)
    (ht : TStateAt m.dmem (tA m0) a s₁) : TStateAt m'.dmem (tA m0) a s₁ :=
  ht.frame (hm.kept hwf) (fun _ hw' ↦ Bus.Gkr.frame_not_tstate (ctx h)
    (Bus.Written.inRange (r := 0) rfl (ctx h).noWrap_fr hw hw')) (hm.sameOutside hwf)

private theorem ProductMem.store {m m' : MachineData} {S : SState}
    (h : VerifyLayerPre a s c m0) (hm : ProductMem m0 a p s₁ m) (hsize : p.size = 47)
    (hf : Body m0 m') (hx : Match (Env.ofMachine m [(base m0 frameBytes, frameBytes)]) S m')
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ 1744 ≤ w.off ∧ w.off + w.n ≤ 1768) :
    ProductMem m0 a p s₁ m' := by
  have hw' : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes := fun w h ↦
    ⟨(hw w h).1, (hw w h).2.2.trans (by native_decide)⟩
  have wf := wf_fr h hm.frame
  have hP := local_same_block h hm.frame hx (o := 104) (n := 1128) (p := 1744) (l := 24)
    (by native_decide) (.inl (by native_decide)) hw
  have hS := local_same_block h hm.frame hx (o := 48) (n := 56) (p := 1744) (l := 24)
    (by native_decide) (.inl (by native_decide)) hw
  exact ⟨hf, hm.inputs.trans (before_block h hx wf hw'), block_ts h hx wf hw' hm.ts,
    NativeRustcVm.Layout.BytesAt.of_same hm.product hP (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsize]),
    NativeRustcVm.Layout.BytesAt.of_same hm.spills hS (by rw [NativeRustcVm.length_wordsBytes]; exact le_rfl)⟩

private theorem ProductMem.mul {m m' : MachineData} (h : VerifyLayerPre a s c m0)
    (hm : ProductMem m0 a p s₁ m) (hsize : p.size = 47) (hf : Body m0 m') (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦
      InRange (stackBelow m ewMulStack) ewMulStack q ∨ InRange (loc m0 2824) 24 q)) :
    ProductMem m0 a p s₁ m' := by
  have hN : frameBytes + ewMulStack ≤ verifyLayerStack := by native_decide
  have hs' : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m ewMulStack) ewMulStack q ∨
      InRange (loc m0 2824) 24 q ∨ InRange (tA m0) tstateBytes q) :=
    NativeRustcVm.SameOutside.mono hs (fun _ hr ↦ hr.elim Or.inl (fun hp ↦ Or.inr (Or.inl hp)))
  have hP := local_same h hm.frame hN (o := 104) (n := 1128) (p := 2824) (l := 24)
    (by native_decide) (by native_decide) (.inl (by native_decide)) hs'
  have hS := local_same h hm.frame hN (o := 48) (n := 56) (p := 2824) (l := 24)
    (by native_decide) (by native_decide) (.inl (by native_decide)) hs'
  exact ⟨hf, hm.inputs.trans (before_call h hm.frame hN (by native_decide) hs'),
    keep_ts_local h hm.frame hN (by native_decide) hk hs hm.ts,
    NativeRustcVm.Layout.BytesAt.of_same hm.product hP (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsize]),
    NativeRustcVm.Layout.BytesAt.of_same hm.spills hS (by rw [NativeRustcVm.length_wordsBytes]; exact le_rfl)⟩

private abbrev productStable : List XReg := [.X19, .X22, .X23, .X25, .X26, .X28]
private abbrev productAcc : List XReg := [.X20, .X21, .X24]

private theorem product_step (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsize : p.size = 47) {st : MachineState} {j : Nat} (hj : j < 47)
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hi : ProductInv m0 a c p s₁ j st.data)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + if j + 1 = 47 then b16Offset else b7Offset) →
      ProductInv m0 a c p s₁ (j + 1) st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine mask_run hp h hpc hj hi fun st1 hp1 hf1 hd1 hk1 hz1 ↦ ?_
  have hi1 := hi.ro hf1 hd1 hk1
  refine block h hf1 (blk hp b5_in_code (by simp [b5])) e5 hp1 rfl (by native_decide)
    fun st2 hf2 hm2 hp2 ↦ ?_
  have mem2 := hi1.mem.store h hsize hf2 hm2 (by native_decide)
  have hx0 : bv st2.data .X0 = loc m0 2824 := hm2.regs .X0 (.ptr 0 2824) rfl
  have hx1 : bv st2.data .X1 = loc m0 1744 := hm2.regs .X1 (.ptr 0 1744) rfl
  have hx2 : bv st2.data .X2 = loc m0 (104 + 24 * j) := by
    have hw := hm2.regs .X2 (.bin .add .W64 (.reg .X25) (.reg .X8)) rfl
    simpa only [Sym.eval, Env.ofMachine_regs, hi1.start, hi1.coeffByte, BinOp.apply, Sym.low_W64,
      Sym.ext_W64, NativeRustcVm.addr_add_add] using hw
  have h27 : bv st2.data .X27 = BitVec.ofNat 64 (24 * (j + 1)) := by
    have hw := hm2.regs .X27 (.bin .add .W64 (.reg .X8) (.lit 24)) rfl
    simpa only [Sym.eval, Env.ofMachine_regs, hi1.coeffByte, BinOp.apply, Sym.low_W64, Sym.ext_W64,
      ← BitVec.ofNat_add, Nat.mul_succ] using hw
  have h29 : bv st2.data .X29 = BitVec.ofNat 64 (j + 1) := by
    have hw := hm2.regs .X29 (.bin .add .W64 (.reg .X29) (.lit 1)) rfl
    simpa only [Sym.eval, Env.ofMachine_regs, reg_bv_of_nat hi1.coeffIdx, BinOp.apply,
      Sym.low_W64, Sym.ext_W64, BitVec.ofNat_add] using hw
  have hP : EWAt st2.data.dmem (bv st2.data .X2) (p.getD j 0) := by
    have hj' : j < p.toList.length := by simpa [hsize] using hj
    have hw := NativeRustcVm.ewsAt_getElem mem2.product hj'
    rw [hx2, getD_toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    rwa [NativeRustcVm.addr_add_add] at hw
  have hM : EWAt st2.data.dmem (bv st2.data .X1) (maskedOf c.mu j) := by
    rw [hx1, ← hz1]
    exact KeccakGkr.Match.ewAt_write3 hm2 (o := 1744) (pre := []) (ws := [])
      rfl (by simp) rfl (by native_decide)
  have hN : frameBytes + ewMulStack ≤ verifyLayerStack := by native_decide
  have hA := (ctx h).outOk (hf2.at_ h) hN (show 1744 + 24 ≤ frameBytes by native_decide)
  have hB := (ctx h).outOk (hf2.at_ h) hN (show (104 + 24 * j) + 24 ≤ frameBytes by unfold frameBytes; omega)
  have hp6 : st2.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel ∧
      retOf st2.data = Host.addrOf (k + b6Offset) := by simpa only [PcOk, Nat.add_assoc, b5_next] using hp2
  refine mul_call h hf2 hmul (o := 2824) (by native_decide) hp6 hx0 hM hP
    (by change NoWrap (bv st2.data .X1) 24; rw [hx1]; exact hA.2.1)
    (by change OffStack st2.data (bv st2.data .X1) 24 ewMulStack; rw [hx1]; exact hA.2.2.2.2.1)
    (by change NoWrap (bv st2.data .X2) 24; rw [hx2]; exact hB.2.1)
    (by change OffStack st2.data (bv st2.data .X2) 24 ewMulStack; rw [hx2]; exact hB.2.2.2.2.1)
    fun m3 hf3 hv3 hg3 hk3 hs3 ↦ ?_
  have mem3 := mem2.mul h hsize hf3 hk3 hs3
  refine run_ro h hf3 (blk hp b6_in_code (by simp [b6])) e6 rfl rfl rfl
    fun st4 hf4 hd4 hm4 hp4 ↦ ?_
  have k2 : Bus.KeepRegs (productStable ++ productAcc) st1.data st2.data := Bus.KeepRegs.of_block hm2 rfl
  have k3 : Bus.KeepRegs (productStable ++ productAcc) st2.data m3 := Bus.KeepRegs.of_call hg3 rfl
  have k23 := k2.trans k3
  have k4 : Bus.KeepRegs (productStable ++ [.X29]) m3 st4.data := Bus.KeepRegs.of_block hm4 rfl
  have h27' : bv m3 .X27 = BitVec.ofNat 64 (24 * (j + 1)) :=
    (congrArg UInt64.toBitVec (hg3 .X27 rfl)).trans h27
  have h29' : nv st4.data .X29 = j + 1 := by
    have hw := congrArg UInt64.toBitVec ((k4 .X29 (by simp [productStable])).trans (hg3 .X29 rfl))
    change bv st4.data .X29 = bv st2.data .X29 at hw
    rw [h29] at hw
    simpa only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j + 1 < 2 ^ 64 by omega)]
      using congrArg BitVec.toNat hw
  have h8 : bv st4.data .X8 = BitVec.ofNat 64 (24 * (j + 1)) :=
    (hm4.regs .X8 (.reg .X27) rfl).trans h27'
  have hsum : racc st4.data = xs (projTerm c.mu p) (j + 1) := by
    let env := Env.ofMachine m3 [(base m0 frameBytes, frameBytes)]
    have hl := KeccakGkr.load_ew (env := env) (r := 0) (o := 2824) hv3
    have z0 := hm4.regs .X20 (.bin .eor .W64 (.load 0 2824 8) (.reg .X20)) rfl
    have z1 := hm4.regs .X21 (.bin .eor .W64 (.load 0 2832 8) (.reg .X21)) rfl
    have z2 := hm4.regs .X24 (.bin .eor .W64 (.load 0 2840 8) (.reg .X24)) rfl
    have h0 := hl.1
    have h1 := hl.2.1
    have h2 := hl.2.2
    simp only [env] at h0 h1 h2
    simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, Sym.low_W64, Sym.ext_W64,
      h0, h1, h2, k23 .X20 (by simp [productStable, productAcc]), k23 .X21 (by simp [productStable, productAcc]),
      k23 .X24 (by simp [productStable, productAcc]), ← UInt64.toBitVec_xor] at z0 z1 z2
    have hz : racc st4.data = projTerm c.mu p j + racc st1.data :=
      limbs_eq (UInt64.toBitVec_inj.mp z0) (UInt64.toBitVec_inj.mp z1) (UInt64.toBitVec_inj.mp z2)
    rw [hz, ew_add_comm', hi1.sum, xs_succ]
  have kr : Bus.KeepRegs productStable st1.data st4.data := fun r hr ↦
    (k4 r (List.mem_append_left _ hr)).trans (k23 r (List.mem_append_left _ hr))
  have hi4 : ProductInv m0 a c p s₁ (j + 1) st4.data :=
    ⟨mem3.ro hf4 hd4, h8, h29', hsum,
      (congrArg UInt64.toBitVec (kr .X25 (by simp [productStable]))).trans hi1.start,
      (congrArg UInt64.toNat (kr .X26 (by simp [productStable]))).trans hi1.count,
      (congrArg UInt64.toBitVec (kr .X28 (by simp [productStable]))).trans hi1.muTail,
      (congrArg UInt64.toBitVec (kr .X23 (by simp [productStable]))).trans hi1.rm,
      (congrArg UInt64.toBitVec (kr .X22 (by simp [productStable]))).trans hi1.one,
      (congrArg UInt64.toBitVec (kr .X19 (by simp [productStable]))).trans hi1.stride⟩
  have hc := bv_branch m3 [(base m0 frameBytes, frameBytes)] .X27 1128
  have hn : nv m3 .X27 = 24 * (j + 1) := by
    simpa only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 24 * (j + 1) < 2 ^ 64 by omega)]
      using congrArg BitVec.toNat h27'
  refine cont st4 ?_ hi4
  by_cases hlast : j + 1 = 47
  · rw [ite_eq_left hlast]
    exact ((branch_at hp4).1 (by rw [hc, hn, hlast]; native_decide)).trans (hp.label (j := b16Offset) label_12_at)
  · rw [ite_eq_right hlast]
    have hne : 24 * (j + 1) ≠ 1128 := by omega
    simpa only [Nat.add_assoc, b6_next] using (branch_at hp4).2 (by rw [hc, hn]; exact decide_eq_false hne)

private theorem product_loop (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsize : p.size = 47) {R : MachineState → Prop}
    (cont : ∀ st, st.pc = Host.addrOf (k + b16Offset) → ProductInv m0 a c p s₁ 47 st.data →
      Eventually (step1 Host.exe) R st) :
    ∀ n j (st : MachineState), j + n = 47 → j < 47 → st.pc = Host.addrOf (k + b7Offset) →
      ProductInv m0 a c p s₁ j st.data → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro j st hrem hj; omega
  | succ n ih =>
    intro j st hrem hj hp' hi
    refine product_step hp h hmul hsize hj hp' hi fun st' hp'' hi' ↦ ?_
    by_cases hlast : j + 1 = 47
    · rw [ite_eq_left hlast] at hp''
      exact cont st' hp'' (hlast ▸ hi')
    · rw [ite_eq_right hlast] at hp''
      exact ih (j + 1) st' (by omega) (by omega) hp'' hi'

/-- Run the exact projection from the successful transcript read to block 16. -/
public theorem product_run (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hi : AtProduct m0 a p s₁ st.data) (hread : (readScalars 47).run s = some (p, s₁))
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b16Offset) →
      ProductOut m0 a c p s₁ st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hsize : p.size = 47 := NativeRustcVm.Sumcheck.readScalars_size hread
  let env := Env.ofMachine st.data [(base m0 frameBytes, frameBytes), (cA m0, claimBytes)]
  have hwf : env.WF := Bus.wf_frame2 h.1 bounds_frame hi.frame.kept
    (ws_ok h (w := ⟨cA m0, claimBytes⟩) (by simp))
    (ws_stack h (w := ⟨cA m0, claimBytes⟩) (by simp))
  have hmatch : Match env claim19S st.data := by
    have hh : Match (Env.ofMachine st.data [(base m0 frameBytes, frameBytes), (bv st.data .X19, claimBytes)])
        claim19S st.data := Bus.match_frame2 h.1 bounds_frame (by native_decide) hi.frame.sp
    rw [show bv st.data .X19 = cA m0 from congrArg UInt64.toBitVec hi.claim] at hh
    exact hh
  have hmu : WordAt st.data.dmem (cA m0 + 24#64) (UInt64.ofNat c.mu.size) := by
    have hw := (pre_claim h).2.1.2.1
    rw [Array.length_toList] at hw
    exact keep_claim_bytes h hi.inputs (by rw [NativeRustcVm.length_wordBytes]; exact (by decide : 24 + 8 ≤ claimBytes)) hw
  have ld : env.load 1 24 8 = (UInt64.ofNat c.mu.size).toBitVec := load_word hmu
  have hlen := length_ok h
  let test := SBool.cmp .ult .W64 (.load 1 24 8) (.lit 17)
  have ht : test.eval env = true := by
    simp only [test, SBool.eval, Sym.eval, ld, CmpOp.apply, Sym.low_W64, BitVec.ult_eq_decide]
    change decide (c.mu.size % 2 ^ 64 < 17) = true
    exact decide_eq_true (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hlog : bv st.data .X23 - 4#64 = (UInt64.ofNat (m0.regs.X1.toNat - 4)).toBitVec := by
    have hge : 4 ≤ m0.regs.X1.toNat := (pre_seg h).2.2
    apply BitVec.eq_of_toNat_eq
    rw [show bv st.data .X23 = m0.regs.X1.toBitVec from congrArg UInt64.toBitVec hi.logSteps,
      NativeRustcVm.toNat_sub_ofNat (by simpa only [UInt64.toNat_toBitVec] using hge),
      UInt64.toNat_toBitVec]
    change m0.regs.X1.toNat - 4 = (m0.regs.X1.toNat - 4) % 2 ^ 64
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) m0.regs.X1.toNat_lt)).symm
  refine exec_at (blk hp b3_in_code (by simp [b3])) e3 hwf hpc hmatch fun st1 hm1 hp1 ↦ ?_
  have hf1 : Body m0 st1.data := Bus.Fr.block hi.frame h.1.2.1 bounds_frame hm1 hwf rfl
    (by native_decide) (fun _ h ↦ False.elim (List.not_mem_nil h)) slots_hi
  have hs1 := before_block h hm1 hwf (by native_decide)
  have ts1 := block_ts h hm1 hwf (by native_decide) hi.ts
  have prod1 : EWsAt st1.data.dmem (loc m0 104) p.toList :=
    Bus.Gkr.keep_block hm1 hwf (sizes := [frameBytes, claimBytes]) rfl (r := 0)
      rfl (o := 104) (L := 1128) (by native_decide) (by native_decide)
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsize]) hi.product
  have ptr (i : Nat) : (Sym.ptr 1 (i : Int)).eval env = cA m0 + BitVec.ofNat 64 i := by
    change cA m0 + BitVec.ofInt 64 (i : Int) = _
    rw [BitVec.ofInt_natCast]
  have ptr32 := ptr 32
  have ptr24 : (Sym.ptr 1 24).eval env = cA m0 + 24#64 := ptr 24
  have ptr0 : (Sym.ptr 1 0).eval env = cA m0 := by
    change cA m0 + 0#64 = _
    rw [BitVec.add_zero]
  have pick : (Sym.ite test (.ptr 1 32) (.lit 8)).eval env = muA m0 := by
    simp only [Sym.eval, ht, ↓reduceIte]
    exact ptr32
  have sw48 := Bus.wordAt_write hm1 (r := 0) (o := 48) (v := .ptr 1 24) rfl (by native_decide) (by native_decide)
  have sw56 := Bus.wordAt_write hm1 (r := 0) (o := 56) (v := .reg .X21) rfl (by native_decide) (by native_decide)
  have sw64 := Bus.wordAt_write hm1 (r := 0) (o := 64) (v := .reg .X22) rfl (by native_decide) (by native_decide)
  have sw72 := Bus.wordAt_write hm1 (r := 0) (o := 72) (v := .reg .X20) rfl (by native_decide) (by native_decide)
  have sw80 := Bus.wordAt_write hm1 (r := 0) (o := 80) (v := .bin .sub .W64 (.reg .X23) (.lit 4))
    rfl (by native_decide) (by native_decide)
  have sw88 := Bus.wordAt_write hm1 (r := 0) (o := 88) (v := .ptr 1 0) rfl (by native_decide) (by native_decide)
  have sw96 := Bus.wordAt_write hm1 (r := 0) (o := 96) (v := .ite test (.ptr 1 32) (.lit 8))
    rfl (by native_decide) (by native_decide)
  have spills : WordsAt st1.data.dmem (loc m0 48) (spillValues m0) := by
    rw [NativeRustcVm.wordsAt_iff]
    intro i hi'
    have hil : i < 7 := hi'
    rw [NativeRustcVm.addr_add_add]
    have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change WordAt st1.data.dmem (loc m0 48) (UInt64.ofBitVec (cA m0 + 24#64))
      rw [← ptr24]; exact sw48
    · change WordAt st1.data.dmem (loc m0 56) m0.regs.X0
      change WordAt st1.data.dmem (loc m0 56) (st.data.regs.getXReg .X21) at sw56
      rwa [hi.t] at sw56
    · change WordAt st1.data.dmem (loc m0 64) m0.regs.X2
      change WordAt st1.data.dmem (loc m0 64) (st.data.regs.getXReg .X22) at sw64
      rwa [hi.step] at sw64
    · change WordAt st1.data.dmem (loc m0 72) m0.regs.X4
      change WordAt st1.data.dmem (loc m0 72) (st.data.regs.getXReg .X20) at sw72
      rwa [hi.scratch] at sw72
    · change WordAt st1.data.dmem (loc m0 80) (UInt64.ofNat (m0.regs.X1.toNat - 4))
      simp only [Sym.eval, env, Env.ofMachine_regs, BinOp.apply, Sym.low_W64, Sym.ext_W64] at sw80
      change WordAt st1.data.dmem (loc m0 80) (UInt64.ofBitVec (bv st.data .X23 - 4#64)) at sw80
      rwa [hlog, UInt64.ofBitVec_toBitVec] at sw80
    · change WordAt st1.data.dmem (loc m0 88) m0.regs.X3
      rw [show m0.regs.X3 = UInt64.ofBitVec ((Sym.ptr 1 0).eval env) by rw [ptr0]]
      exact sw88
    · change WordAt st1.data.dmem (loc m0 96) (UInt64.ofBitVec (muA m0))
      rw [← pick]; exact sw96
  have hn : nv st1.data .X26 = c.mu.size := by
    have hh := hm1.regs .X26 (.ite test (.load 1 24 8) (.lit 0)) rfl
    simp only [Sym.eval, ht, ↓reduceIte, ld] at hh
    have hh' : nv st1.data .X26 = c.mu.size % 2 ^ 64 := congrArg BitVec.toNat hh
    rwa [Nat.mod_eq_of_lt (by omega)] at hh'
  have hmuTail : bv st1.data .X28 = muA m0 + 16#64 := by
    have hh := hm1.regs .X28 (.ite test (.ptr 1 48) (.bin .add .W64 (.lit 8) (.lit 16))) rfl
    simp only [Sym.eval, ht, ↓reduceIte] at hh
    change bv st1.data .X28 = cA m0 + 48#64 at hh
    exact hh.trans (BitVec.add_assoc (cA m0) 32#64 16#64).symm
  have hp7 : st1.pc = Host.addrOf (k + b7Offset) := hp1.trans (hp.label (j := b7Offset) label_4_at)
  have hsum : racc st1.data = xs (projTerm c.mu p) 0 :=
    limbs_eq (bv_reg_lit hm1 (r := .X20) (n := 0) rfl) (bv_reg_lit hm1 (r := .X21) (n := 0) rfl)
      (bv_reg_lit hm1 (r := .X24) (n := 0) rfl)
  have hinv : ProductInv m0 a c p s₁ 0 st1.data :=
    ⟨⟨hf1, BeforeLocal.trans hi.inputs hs1, ts1, prod1, spills⟩, hm1.regs .X8 (.lit 0) rfl,
      congrArg BitVec.toNat (hm1.regs .X29 (.lit 0) rfl), hsum, (hm1.regs .X25 (.reg .X25) rfl).trans hi.start,
      hn, hmuTail, hm1.regs .X23 (.label _) rfl, hm1.regs .X22 (.lit 1) rfl, hm1.regs .X19 (.lit 24) rfl⟩
  refine product_loop hp h hmul hsize (fun st2 hp2 h2 ↦ ?_) 47 0 st1 rfl (by native_decide) hp7 hinv
  have hProj : racc st2.data = projectedOf c.mu p := h2.sum.trans (projected_eq c.mu p).symm
  have getw (i : Fin 7) := mem_word h2.mem.spills i.val i.isLt
  have word0 := getw 0
  have word1 := getw 1
  have word2 := getw 2
  have word3 := getw 3
  have word4 := getw 4
  have word5 := getw 5
  have word6 := getw 6
  rw [NativeRustcVm.addr_add_add] at word0 word1 word2 word3 word4 word5 word6
  exact cont st2 hp2 ⟨h2.mem.frame, h2.mem.inputs, h2.mem.ts, h2.mem.product,
    congrArg EW.c0 hProj, congrArg EW.c1 hProj, congrArg EW.c2 hProj, h2.count,
    word1, word2, word3, word4, word5, word6, word0⟩

end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
