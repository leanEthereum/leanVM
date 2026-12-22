module

public import NativeRustcVmArm.KeccakGkr.LinearTranspose.ColMem
public import NativeRustcVmArm.KeccakGkr.LinearTranspose.Copy

/-! Each output iteration reads `g`, the next column, and the previous column
rotated by one, and writes their XOR. The X19 register remains the column base;
X20–X22 are scratch after the output setup and are restored by the epilogue. -/
namespace NativeRustcVmArm.KeccakGkr.LinearTranspose

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Sumcheck NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.LinearTranspose
open NativeRustcVm (Region addr_add_add)
open NativeRustcVm.KeccakGkr (weightsBytes outW)

@[expose] public section

def nextCol (l : Nat) : Nat := (l % 5 + 1) % 5
def prevCol (l : Nat) : Nat := (l % 5 + 4) % 5

def atEW (a : BitVec 64) (i : Nat) : BitVec 64 := a + BitVec.ofNat 64 (24 * i)

def aG (m0 : MachineData) (l z : Nat) := atEW (gA m0) (64 * l + z)
def aN (m0 : MachineData) (l z : Nat) := atEW (cA m0) (64 * nextCol l + z)
def aP (m0 : MachineData) (l z : Nat) := atEW (cA m0) (64 * prevCol l + (z + 1) % 64)
def aO (m0 : MachineData) (l z : Nat) := atEW (oA m0) (64 * l + z)
def prevBase (m0 : MachineData) (l : Nat) := atEW (cA m0) (64 * prevCol l)

structure OutRegs (m0 s : MachineData) (l : Nat) : Prop where
  body : Body m0 s
  lt : l < 25
  x8 : s.regs.X8.toBitVec = BitVec.ofNat 64 l
  x9 : s.regs.X9.toBitVec = cA m0 + 16#64
  x10 : s.regs.X10.toBitVec = aG m0 l 0 + 16#64
  x11 : s.regs.X11.toBitVec = aO m0 l 0 + 16#64
  x12 : s.regs.X12.toBitVec = 14757395258967641293#64
  x13 : s.regs.X13.toBitVec = 1536#64
  x14 : s.regs.X14.toBitVec = -1536#64
  x15 : s.regs.X15.toBitVec = 6144#64
  x16 : s.regs.X16.toBitVec = 24#64
  x19 : s.regs.X19.toBitVec = cA m0

structure OutMem (m0 : MachineData) (ws : Array EW) (n : Nat) (s : MachineData) : Prop where
  g : ElemsAt s.dmem (gA m0) (gF ws) 1600
  c : ElemsAt s.dmem (cA m0) (cF ws) 320
  o : ElemsAt s.dmem (oA m0) (oF ws) n

structure Out (m0 : MachineData) (ws : Array EW) (l z : Nat) (s : MachineData) : Prop where
  regs : OutRegs m0 s l
  mem : OutMem m0 ws (64 * l + z) s
  lt : z < 64
  x0 : s.regs.X0.toBitVec = aO m0 l z + 16#64
  x1 : s.regs.X1.toBitVec = aG m0 l z + 16#64
  x2 : s.regs.X2.toBitVec = BitVec.ofNat 64 (z + 1)
  x17 : s.regs.X17.toBitVec = aN m0 l z + 16#64
  x18 : s.regs.X18.toBitVec = prevBase m0 l

end

public section

variable [Labels] {m0 s s' : MachineData}

omit [Labels] in
theorem OutRegs.keep {l : Nat} (h : OutRegs m0 s l) (hb : Body m0 s')
    (e : ∀ r ∈ [XReg.X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15, .X16, .X19],
      s'.regs.getXReg r = s.regs.getXReg r) : OutRegs m0 s' l := by
  refine ⟨hb, h.lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg UInt64.toBitVec (e .X8 (by simp))).trans h.x8
  · exact (congrArg UInt64.toBitVec (e .X9 (by simp))).trans h.x9
  · exact (congrArg UInt64.toBitVec (e .X10 (by simp))).trans h.x10
  · exact (congrArg UInt64.toBitVec (e .X11 (by simp))).trans h.x11
  · exact (congrArg UInt64.toBitVec (e .X12 (by simp))).trans h.x12
  · exact (congrArg UInt64.toBitVec (e .X13 (by simp))).trans h.x13
  · exact (congrArg UInt64.toBitVec (e .X14 (by simp))).trans h.x14
  · exact (congrArg UInt64.toBitVec (e .X15 (by simp))).trans h.x15
  · exact (congrArg UInt64.toBitVec (e .X16 (by simp))).trans h.x16
  · exact (congrArg UInt64.toBitVec (e .X19 (by simp))).trans h.x19

omit [Labels] in
theorem OutMem.keep {ws : Array EW} {n : Nat} (h : OutMem m0 ws n s) (hd : s'.dmem = s.dmem) :
    OutMem m0 ws n s' := ⟨by rw [hd]; exact h.g, by rw [hd]; exact h.c, by rw [hd]; exact h.o⟩

omit [Labels] in
theorem atEW_succ (a : BitVec 64) (n : Nat) : atEW a n + 24#64 = atEW a (n + 1) := by
  rw [atEW, atEW, show 24#64 = BitVec.ofNat 64 24 from rfl, addr_add_add]
  congr 2

omit [Labels] in
private theorem xor3 (a b c : EW) :
    let x (p : EW → UInt64) := UInt64.ofBitVec (((p b).toBitVec ^^^ (p a).toBitVec) ^^^ (p c).toBitVec)
    (⟨x EW.c0, x EW.c1, x EW.c2⟩ : EW) = a + b + c := by
  change EW.mk _ _ _ = EW.mk ((a.c0 ^^^ b.c0) ^^^ c.c0) ((a.c1 ^^^ b.c1) ^^^ c.c1) ((a.c2 ^^^ b.c2) ^^^ c.c2)
  congr 1 <;> apply UInt64.toBitVec_inj.mp <;> simp only [UInt64.toBitVec_xor] <;> ac_rfl

theorem go_apart {ws : Array EW} (hpre : LinearTransposePre ws m0) : Apart (gA m0) 38400 (oA m0) 38400 :=
  Areas.apart_ws (pre_areas hpre) (i := 0) (j := 2) (by simp [wsR]) (by simp [wsR]) (by native_decide)

theorem co_apart {ws : Array EW} (hpre : LinearTransposePre ws m0) : Apart (cA m0) 7680 (oA m0) 38400 :=
  Areas.apart_ws (pre_areas hpre) (i := 1) (j := 2) (by simp [wsR]) (by simp [wsR]) (by native_decide)

private theorem out_wf {ws : Array EW} (hpre : LinearTransposePre ws m0) (hb : Body m0 s) {l z : Nat}
    (hl : l < 25) (hz : z < 64) : (Env.ofMachine s [(aG m0 l z, 24), (aN m0 l z, 24),
      (aP m0 l z, 24), (aO m0 l z, 24)]).WF := by
  have hg := gok hpre; have hc := cok hpre; have ho := ook hpre
  have hN : 24 * (64 * nextCol l + z) + 24 ≤ 7680 := by unfold nextCol; omega
  have hP : 24 * (64 * prevCol l + (z + 1) % 64) + 24 ≤ 7680 := by unfold prevCol; omega
  have hG : 24 * (64 * l + z) + 24 ≤ 38400 := by omega
  have hgc := gc_apart hpre
  have hgo := go_apart hpre
  have hco := co_apart hpre
  have h24 : 0 < 24 := by native_decide
  have hnp : Apart (aN m0 l z) 24 (aP m0 l z) 24 := by
    apply NativeRustcVm.apart_of_le hc.2 hN hP
    unfold nextCol prevCol
    omega
  exact Env.wf_of ⟨slice_ok hg hb hG, slice_ok hc hb hN, slice_ok hc hb hP, slice_ok ho hb hG, trivial⟩
    (List.pairwise_cons.mpr ⟨fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact Apart.sub hgc hg.2 hc.2 hG hN h24 h24
      · exact Apart.sub hgc hg.2 hc.2 hG hP h24 h24
      · exact Apart.sub hgo hg.2 ho.2 hG hG h24 h24,
      List.pairwise_cons.mpr ⟨fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hnp
        · exact Apart.sub hco hc.2 ho.2 hN hG h24 h24,
        List.pairwise_pair.mpr (Apart.sub hco hc.2 ho.2 hP hG h24 h24)⟩⟩)

end

public section

variable [Host] {m0 : MachineData} {ws : Array EW} {k : Nat}

theorem out_step (hp : Placed code k) (hpre : LinearTransposePre ws m0) {l z : Nat} {s : MachineState}
    (hc : s.pc = Host.addrOf (k + b17Offset)) (h : Out m0 ws l z s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + b17Offset) ∧ Out m0 ws l (z + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b18Offset) ∧ OutRegs m0 s'.data l ∧ OutMem m0 ws (64 * l + 64) s'.data)) s := by
  have hl := h.regs.lt
  have hz := h.lt
  let env := Env.ofMachine s.data [(aG m0 l z, 24), (aN m0 l z, 24), (aP m0 l z, 24), (aO m0 l z, 24)]
  have hwf : env.WF := out_wf hpre h.regs.body hl hz
  have hm : Match env outS s.data := by
    refine match_ofMachine ⟨rfl, nofun, rfl, nofun, rfl, nofun, rfl, nofun, trivial⟩ rfl
      ⟨h.x1, h.x17, h.x0, h.regs.x16, trivial⟩ trivial trivial ⟨?_, trivial⟩
    change (wrappedAddr .X2 .X18).eval env = aP m0 l z + 0#64
    rw [wrappedAddr_eval]
    change s.data.regs.X18.toBitVec + BitVec.ofNat 64 (24 * (s.data.regs.X2.toBitVec.toNat % 64)) = _
    rw [h.x18, h.x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z + 1 < 2 ^ 64 by omega),
      BitVec.add_zero, prevBase, aP, atEW, atEW, addr_add_add]
    congr 2; omega
  refine exec_at (b17_in_code.trans hp.1 (by simp [b17])) e17 hwf hc hm fun s' hm' hc' ↦ ?_
  have hn : 24 * (64 * l + z) + 24 ≤ 38400 := by omega
  obtain ⟨hb, hsame⟩ := writeElement hpre h.regs.body hm hm' hwf rfl (r := ⟨oA m0, weightsBytes⟩)
    (by simp [wsR]) hn (i := 3) rfl (by native_decide) (by native_decide)
  have hr := h.regs.keep hb (KeccakGkr.Match.regs_keep hm hm' _ (by native_decide))
  have hN : nextCol l < 5 := Nat.mod_lt _ (by native_decide)
  have hP : prevCol l < 5 := Nat.mod_lt _ (by native_decide)
  have hZ : (z + 1) % 64 < 64 := Nat.mod_lt _ (by native_decide)
  have hg := load_ew (env := env) (r := 0) (o := 0) (by
    rw [NativeRustcVm.addr_add_zero]
    exact h.mem.g (64 * l + z) (by omega))
  have hcN := load_ew (env := env) (r := 1) (o := 0) (by
    rw [NativeRustcVm.addr_add_zero]
    exact h.mem.c (64 * nextCol l + z) (by omega))
  have hcP := load_ew (env := env) (r := 2) (o := 0) (by
    rw [NativeRustcVm.addr_add_zero]
    exact h.mem.c (64 * prevCol l + (z + 1) % 64) (by omega))
  have hval : NativeRustcVm.EWAt s'.data.dmem (aO m0 l z) (oF ws (64 * l + z)) := by
    have he := KeccakGkr.Match.ewAt_write3 hm' (pre := []) (r := 3) (o := 0) rfl (by simp) rfl (by native_decide)
    sym_simp at he
    rw [NativeRustcVm.addr_add_zero, hg.1, hg.2.1, hg.2.2, hcN.1, hcN.2.1, hcN.2.2,
      hcP.1, hcP.2.1, hcP.2.2, xor3] at he
    rw [o_index ws hz, outW]
    simpa only [g_index ws hz, c_index ws hz, c_index ws hZ, nextCol, prevCol] using he
  have hmem : OutMem m0 ws (64 * l + (z + 1)) s'.data :=
    ⟨keep_apart h.mem.g hsame (go_apart hpre) (gok hpre).2 (ook hpre).2 hn,
      keep_apart h.mem.c hsame (co_apart hpre) (cok hpre).2 (ook hpre).2 hn,
      grow h.mem.o (NativeRustcVm.NoWrap.mono (ook hpre).2 (by omega)) hsame hval⟩
  simp only [PcOk] at hc'
  sym_simp at hc'
  have he2 : env.regs .X2 = BitVec.ofNat 64 (z + 1) := h.x2
  have e2 : BitVec.ofNat 64 (z + 1) + 1#64 = BitVec.ofNat 64 (z + 1 + 1) := by
    rw [show 1#64 = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
  by_cases hlast : z = 63
  · subst z
    simp only [he2, show (BitVec.ofNat 64 (63 + 1) + 1#64 == 65#64) = true from rfl,
      Bool.not_true, Bool.false_eq_true, ite_false, b17_length, b17Length] at hc'
    exact .done _ (.inr ⟨hc', hr, hmem⟩)
  · have hnot : (BitVec.ofNat 64 (z + 1 + 1) == 65#64) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      have e := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      change z + 1 + 1 = 65 at e
      omega
    simp only [he2, e2, hnot, Bool.not_false, ite_true] at hc'
    refine .done _ (.inl ⟨hc'.trans (hp.label label_16_at), hr, hmem, by omega, ?_, ?_, ?_, ?_, ?_⟩)
    · have r0 := hm'.regs .X0 (.ptr 3 40) rfl
      exact r0.trans (by
        change aO m0 l z + 40#64 = _
        unfold aO
        rw [← Nat.add_assoc, ← atEW_succ]; bv_omega)
    · have r1 := hm'.regs .X1 (.ptr 0 40) rfl
      exact r1.trans (by
        change aG m0 l z + 40#64 = _
        unfold aG
        rw [← Nat.add_assoc, ← atEW_succ]; bv_omega)
    · exact (hm'.regs .X2 _ rfl).trans (by sym_simp; rw [he2, e2])
    · have r17 := hm'.regs .X17 (.ptr 1 40) rfl
      exact r17.trans (by
        change aN m0 l z + 40#64 = _
        unfold aN
        rw [← Nat.add_assoc, ← atEW_succ]; bv_omega)
    · exact (hm'.regs .X18 (.reg .X18) rfl).trans h.x18

end

end NativeRustcVmArm.KeccakGkr.LinearTranspose
