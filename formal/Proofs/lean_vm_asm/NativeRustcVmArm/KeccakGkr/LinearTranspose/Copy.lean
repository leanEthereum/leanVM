module

public import NativeRustcVmArm.KeccakGkr.LinearTranspose.Defs

/-! The `ρ`-rotated lane copy: one cubic element per iteration. -/
namespace NativeRustcVmArm.KeccakGkr.LinearTranspose

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Sumcheck
open NativeRustcVmArm.Vm.LinearTranspose LeanVM.Parameters
open NativeRustcVm (Region addr_add_add)
open NativeRustcVm.KeccakGkr (weightsBytes gW)

@[expose] public section

structure LaneRegs [Kraken.Labels] (m0 st : MachineData) (l : Nat) : Prop where
  ctx : Ctx m0 st
  lt : l < 25
  x23 : st.regs.X23.toBitVec = BitVec.ofNat 64 l
  x24 : st.regs.X24.toBitVec = rhoAddr
  x25 : st.regs.X25.toBitVec = 1536#64
  x26 : st.regs.X26.toBitVec = 24#64
  x27 : st.regs.X27.toBitVec = gA m0 + BitVec.ofNat 64 (1536 * l)

structure Copy [Kraken.Labels] (m0 : MachineData) (ws : Array EW) (l z : Nat) (st : MachineData) : Prop where
  regs : LaneRegs m0 st l
  z_lt : z < 64
  x8 : st.regs.X8.toBitVec = wA m0 + BitVec.ofNat 64 (1536 * keccakPi l)
  x9 : st.regs.X9.toBitVec = BitVec.ofNat 64 (keccakRhoW.getD l 0 + z)
  x10 : st.regs.X10.toBitVec = BitVec.ofNat 64 (24 * z)
  g : ElemsAt st.dmem (gA m0) (gF ws) (64 * l + z)

structure Head [Kraken.Labels] (m0 : MachineData) (ws : Array EW) (l : Nat) (st : MachineData) : Prop where
  regs : LaneRegs m0 st l
  g : ElemsAt st.dmem (gA m0) (gF ws) (64 * l)

structure AfterLane [Kraken.Labels] (m0 : MachineData) (ws : Array EW) (l : Nat) (st : MachineData) : Prop where
  regs : LaneRegs m0 st l
  g : ElemsAt st.dmem (gA m0) (gF ws) (64 * l + 64)

structure GDone (m0 : MachineData) (ws : Array EW) (st : MachineData) : Prop where
  ctx : Ctx m0 st
  g : ElemsAt st.dmem (gA m0) (gF ws) 1600

end

public section

variable [Kraken.Labels] {m0 st st' : MachineData}

theorem LaneRegs.keep {l : Nat} (h : LaneRegs m0 st l) (hb : Body m0 st')
    (e : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27],
      st'.regs.getXReg r = st.regs.getXReg r) : LaneRegs m0 st' l := by
  refine ⟨ctx_keep h.ctx hb (fun r hr ↦ e r (List.mem_append_left _ hr)), h.lt, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg UInt64.toBitVec (e .X23 (by simp))).trans h.x23
  · exact (congrArg UInt64.toBitVec (e .X24 (by simp))).trans h.x24
  · exact (congrArg UInt64.toBitVec (e .X25 (by simp))).trans h.x25
  · exact (congrArg UInt64.toBitVec (e .X26 (by simp))).trans h.x26
  · exact (congrArg UInt64.toBitVec (e .X27 (by simp))).trans h.x27

theorem wrappedAddr_eval (env : Env) (idx base : XReg) : (wrappedAddr idx base).eval env =
    env.regs base + BitVec.ofNat 64 (24 * ((env.regs idx).toNat % 64)) := by
  have hlt : ((env.regs idx) &&& 63#64).toNat < 2 ^ 32 := by rw [and63_nat]; omega
  have htr : UnOp.apply .trunc .W32 ((env.regs idx) &&& 63#64) = (env.regs idx) &&& 63#64 := by
    apply BitVec.eq_of_toNat_eq
    change (((env.regs idx &&& 63#64).take 32).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth]
    change (env.regs idx &&& 63#64).toNat % 2 ^ 32 % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
  rw [wrappedAddr, show truncTo .W32 (and63 idx) = .un .trunc .W32 (and63 idx) from rfl]
  simp only [and63, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [htr, natBV (and63_nat (env.regs idx)), show 24#64 = BitVec.ofNat 64 24 from rfl,
    ← BitVec.ofNat_mul, Nat.mul_comm, BitVec.add_comm]

end

public section

variable [Host] {ws : Array EW} {m0 : MachineData} {k : Nat}

theorem copy_step (hp : Placed code k) (hpre : LinearTransposePre ws m0) {l z : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b3Offset)) (h : Copy m0 ws l z s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + b3Offset) ∧ Copy m0 ws l (z + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b4Offset) ∧ AfterLane m0 ws l s'.data)) s := by
  have hz := h.z_lt
  have hl := h.regs.lt
  have hpi := pi_lt hl
  let n := 64 * l + z
  let q := (keccakRhoW.getD l 0 + z) % 64
  have hq : q < 64 := Nat.mod_lt _ (by decide)
  have hn : n < 1600 := by omega
  let a := wA m0 + BitVec.ofNat 64 (24 * (64 * keccakPi l + q))
  let b := gA m0 + BitVec.ofNat 64 (24 * n)
  let env := Env.ofMachine s.data [(a, 24), (b, 24)]
  have hw := wok hpre
  have hg := gok hpre
  have hla : 24 * (64 * keccakPi l + q) + 24 ≤ 38400 := by omega
  have hlb : 24 * n + 24 ≤ 38400 := by omega
  have ha := slice_ok hw h.regs.ctx.body hla
  have hb := slice_ok hg h.regs.ctx.body hlb
  have hap : Apart (wA m0) 38400 (gA m0) 38400 :=
    (Areas.apart_rs (pre_areas hpre) (w := ⟨gA m0, weightsBytes⟩) (r := ⟨wA m0, weightsBytes⟩)
      (by simp [wsR]) (by simp [rsR])).symm
  have hwf : env.WF := Env.wf_of ⟨ha, hb, trivial⟩
    (List.pairwise_pair.mpr (Apart.sub hap hw.2 hg.2 hla hlb (by show 0 < 24; decide) (by show 0 < 24; decide)))
  have hm : Match env copyS s.data := by
    refine match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl ⟨h.regs.x26, trivial⟩ trivial trivial
      ⟨?_, ?_, trivial⟩
    · change (wrappedAddr .X9 .X8).eval env = a + 0#64
      rw [wrappedAddr_eval]
      change s.data.regs.X8.toBitVec + BitVec.ofNat 64 (24 * (s.data.regs.X9.toBitVec.toNat % 64)) = a + 0#64
      have hr := rho_lt hl
      rw [h.x8, h.x9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show keccakRhoW.getD l 0 + z < 2 ^ 64 by omega),
        BitVec.add_zero, addr_add_add]
      congr 2
      change 1536 * keccakPi l + 24 * q = 24 * (64 * keccakPi l + q)
      omega
    · change BinOp.apply .add .W64 s.data.regs.X27.toBitVec s.data.regs.X10.toBitVec = b + 0#64
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_zero, h.regs.x27, h.x10, addr_add_add]
      congr 2
      omega
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) e3 hwf hpc hm fun s' hm' hc ↦ ?_
  obtain ⟨hbody, hsame⟩ := writeElement hpre h.regs.ctx.body hm hm' hwf rfl
    (r := ⟨gA m0, weightsBytes⟩) (by simp [wsR]) hlb (i := 1) rfl (by decide +kernel) (by decide +kernel)
  have hreg := h.regs.keep hbody (KeccakGkr.Match.regs_keep hm hm' _ (by decide +kernel))
  have hx := load_ew (env := env) (r := 0) (o := 0) (by
    rw [NativeRustcVm.addr_add_zero]; exact w_at hpre h.regs.ctx.body (by omega : 64 * keccakPi l + q < 1600))
  have hel : NativeRustcVm.EWAt s'.data.dmem b (gF ws n) := by
    have he := KeccakGkr.Match.ewAt_write hm' (r := 1) (o := 0) (b := b) rfl (by decide)
      (fun i hi ↦ by interval_cases i <;> rfl) (fun i hi ↦ by interval_cases i <;> rfl)
      (fun i hi ↦ by interval_cases i <;> rfl)
    rw [NativeRustcVm.addr_add_zero] at he
    sym_simp at he
    rw [hx.1, hx.2.1, hx.2.2] at he
    rw [show n = 64 * l + z from rfl, g_index ws hz, gW, Nat.add_comm z]
    change NativeRustcVm.EWAt s'.data.dmem b (ws.getD (64 * keccakPi l + q) 0)
    exact he
  have hmem : ElemsAt s'.data.dmem (gA m0) (gF ws) (n + 1) :=
    grow h.g (NativeRustcVm.NoWrap.mono hg.2 (by omega)) hsame hel
  have h9 := hm'.regs .X9 _ rfl
  have h10 := hm'.regs .X10 _ rfl
  simp only [PcOk] at hc
  sym_simp at h9 h10 hc
  have e9 : env.regs .X9 = BitVec.ofNat 64 (keccakRhoW.getD l 0 + z) := h.x9
  have e10 : env.regs .X10 = BitVec.ofNat 64 (24 * z) := h.x10
  have e10' : BitVec.ofNat 64 (24 * z) + 24#64 = BitVec.ofNat 64 (24 * (z + 1)) := by
    rw [show 24#64 = BitVec.ofNat 64 24 from rfl, BitVec.ofNat_add_ofNat, Nat.mul_add, Nat.mul_one]
  rw [e10, e10'] at hc h10
  by_cases hlast : z = 63
  · subst z
    simp only [show (BitVec.ofNat 64 (24 * (63 + 1)) == 1536#64) = true from rfl, Bool.not_true,
      Bool.false_eq_true, ite_false, b3_length, b3Length] at hc
    exact .done _ (.inr ⟨hc, hreg, hmem⟩)
  · have hc' : (BitVec.ofNat 64 (24 * (z + 1)) == 1536#64) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      have e := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      change 24 * (z + 1) = 1536 at e
      omega
    simp only [hc', Bool.not_false, ite_true] at hc
    have e8 := KeccakGkr.Match.regs_keep hm hm' [.X8] (by decide +kernel) .X8 (by simp)
    rw [e9, show 1#64 = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat, Nat.add_assoc] at h9
    exact .done _ (.inl ⟨hc.trans (hp.label label_2_at), hreg, by omega,
      (congrArg UInt64.toBitVec e8).trans h.x8, h9, h10, hmem⟩)

end

end NativeRustcVmArm.KeccakGkr.LinearTranspose
