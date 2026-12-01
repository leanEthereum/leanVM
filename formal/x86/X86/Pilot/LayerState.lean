module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.State_81c6c04b
public meta import X86.Code.F.State_81c6c04b
public meta import X86.Sym

/-!
# Pilot: `keccak_gkr::Layer::state`, a segment's block of a layer

`state(&self, segment, g)` (`crates/stable_prover/keccak_gkr/src/layer.rs`): the witness's block for round
`(step + 1) * segments - segment` (`step` in RDX) and block `min(g, written)`, as a slice from the block's row at
`12800 * (round - 1)` words; three bounds checks trap. The contract states the binary's computation; the walk stops
before the element read, which owns a region only once its index is checked.
-/

namespace X86.Pilot.LayerState

open X86.Sym X86.Code.F.State_81c6c04b

@[expose] public section

def S0 : SState := init [56, 8] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 0)]

/-- The element's address, `RCX + 8 RSI`. -/
def elemS : Sym := .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rsi) (.lit 8))

def S18 : SState := (init [24, 8] [(.rsp, .ptr 1 0)]).withAlias elemS 0 0

sym_walk lA := run code jumps [18] 0 S0
sym_walk lB := run code jumps [] 18 S18

/-- The checks' and the result's terms. -/
def heldS : Sym := .bin .shr .W64 (.bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.load 0 24 1))) (.lit 9)
def idxS : Sym := .ite (SBool.cmp .ult .W64 (.reg .rcx) (.load 0 48 8)) (.reg .rcx) (.load 0 48 8)
def rndS : Sym := .bin .sub .W64 (.bin .mul .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.load 0 32 8)) (.reg .rsi)
def offS : Sym := .bin .add .W64 (.lit 18446744073709538816) (.reg .rax)

theorem lA_ok : (lA.S2.reg .rax == some (.bin .mul .W64 rndS (.lit 12800)) && lA.S2.reg .rcx == some (.load 0 8 8) &&
    lA.S2.reg .rsi == some (.bin .add .W64 idxS (.bin .mul .W64 idxS (.lit 2))) && lA.S2.reg .rsp == some (.ptr 1 0) &&
    csOk lA.S2 && lA.S2.mem == []) = true := by decide +kernel

theorem lB_ok : (lB.S2.reg .rax == some (.bin .add .W64 (.load 0 8 8) (.bin .shl .W64 offS (.lit 3))) &&
    lB.S2.reg .rdx == some (.bin .sub .W64 (.load 0 16 8) offS) && lB.S2.reg .rsp == some (.ptr 1 8) &&
    csOk lB.S2 && lB.S2.mem == []) = true := by decide +kernel

/-- `self`'s fields and the arguments. -/
def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def gOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
def logOf (m : MachineData) : Nat := ((m.dmem.get? (selfOf m + BitVec.ofNat 64 24)).getD 0).toNat
/-- The blocks held: `(1 << log) >> 9`, the shift count taken mod 64 as the binary does. -/
def heldOf (m : MachineData) : Nat := 2 ^ (logOf m % 64) / 2 ^ 9
def writtenOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 48)
def vlenOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 16)
def vptrOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 8)
def segsOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 32)
/-- The block: `g`, or the last written. -/
def idxOf (m : MachineData) : BitVec 64 := if (gOf m).toNat < (writtenOf m).toNat then gOf m else writtenOf m
def rndOf (m : MachineData) : BitVec 64 := (m.regs.get64 .rdx + 1) * segsOf m - m.regs.get64 .rsi
/-- The block's first word, `12800 * (round - 1)`, wrapping. -/
def offOf (m : MachineData) : BitVec 64 := 18446744073709538816#64 + rndOf m * 12800#64
def elemOf (m : MachineData) : BitVec 64 := vptrOf m + (idxOf m + idxOf m * 2) * 8#64
def ilenOf (m : MachineData) : BitVec 64 := word m.dmem (elemOf m + BitVec.ofNat 64 16)
def iptrOf (m : MachineData) : BitVec 64 := word m.dmem (elemOf m + BitVec.ofNat 64 8)

/-- The precondition: no check traps; `self`, the block's vector and the return address data memory, apart. -/
structure Pre (m : MachineData) : Prop where
  hg : (gOf m).toNat < heldOf m
  hi : (idxOf m).toNat < (vlenOf m).toNat
  ho : (offOf m).toNat ≤ (ilenOf m).toNat
  hr : ¬(ilenOf m - offOf m).toNat ≤ 12799
  sMap : Mapped m.dmem (selfOf m) 56
  sNw : NoWrap (selfOf m) 56
  eMap : Mapped m.dmem (elemOf m) 24
  eNw : NoWrap (elemOf m) 24
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  sk : Apart (selfOf m) 56 (rspOf m) 8
  ek : Apart (elemOf m) 24 (rspOf m) 8

/-- The postcondition: the slice from the block's first word to the vector's end; memory and the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = iptrOf m + offOf m <<< 3 ∧ m'.regs.get64 .rdx = ilenOf m - offOf m ∧ m'.dmem = m.dmem ∧
    Saved m m'

section
variable [XHostV]

theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  let E := Env.ofMachine m [(selfOf m, 56), (rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (by simp [E, hpre.sk])
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hL : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hpre.sMap ho
  have hb : (Sym.load 0 24 1).eval E = BitVec.ofNat 64 (logOf m) := by
    show BitVec.ofInt 64 (Int.ofBytes ((List.range 1).map fun i =>
      (m.dmem.get? (E.base 0 + BitVec.ofNat 64 (24 + i))).getD 0)) = _
    rw [Env.base_eq (b := selfOf m) (n := 56) rfl]
    simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      Int.zero_mul, Int.zero_add, Nat.add_zero, BitVec.ofInt_natCast]
    rfl
  have hheld : (heldS.eval E).toNat = heldOf m := by
    show (BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply (.zext .W8) .W32
      ((Sym.load 0 24 1).eval E))) (BitVec.ofNat 64 9)).toNat = _
    rw [hb]
    have hlog : logOf m < 256 := UInt8.toNat_lt _
    have hs : shiftCount .W64 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (logOf m))) = logOf m % 64 := by
      simp only [shiftCount, shiftMask, UnOp.apply, low, ext, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, Width.bits]
      rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    simp only [BinOp.apply, low_W64, ext_W64, hs, show shiftCount .W64 (BitVec.ofNat 64 9) = 9 from rfl]
    rw [show ∀ x : BitVec 64, x.ushiftRight 9 = x >>> 9 from fun _ => rfl, BitVec.toNat_ushiftRight,
      BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (BitVec.ofNat 64 1).toNat = 1 from rfl,
      Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))]
    rfl
  have hidx : idxS.eval E = idxOf m := by
    show (if (SBool.cmp .ult .W64 (.reg .rcx) (.load 0 48 8)).eval E then m.regs.get64 .rcx
      else (Sym.load 0 48 8).eval E) = _
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq]
    rw [show (Sym.reg .rcx).eval E = m.regs.get64 .rcx from rfl, hL 48 (by decide)]
    rfl
  have hok := lA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hax, hcx⟩, hsi⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_then hp lA hwf (by walk_ret) rfl hm ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · have h1 : (SBool.not (SBool.cmp .ult .W64 (.reg .rcx) heldS)).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    rw [hheld] at h1
    exact absurd hpre.hg h1
  · have h1 : (SBool.not (SBool.cmp .ult .W64 idxS (.load 0 16 8))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    rw [hidx, hL 16 (by decide)] at h1
    exact absurd hpre.hi h1
  · have hd1 : st1.data.dmem = m.dmem := Match.dmem_eq hm1 hwf hmem
    have hrnd : rndS.eval E = rndOf m := by
      show BinOp.apply .sub .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (m.regs.get64 .rdx) (BitVec.ofNat 64 1))
        ((Sym.load 0 32 8).eval E)) (m.regs.get64 .rsi) = _
      rw [hL 32 (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have hrax : st1.data.regs.get64 .rax = rndOf m * 12800#64 := by
      rw [hm1.regs .rax _ hax]
      show BinOp.apply .mul .W64 (rndS.eval E) (BitVec.ofNat 64 12800) = _
      rw [hrnd]
      simp only [BinOp.apply, low_W64, ext_W64]
    have hrcx : st1.data.regs.get64 .rcx = vptrOf m := (hm1.regs .rcx _ hcx).trans (hL 8 (by decide))
    have hrsi : st1.data.regs.get64 .rsi = idxOf m + idxOf m * 2 := by
      rw [hm1.regs .rsi _ hsi]
      show BinOp.apply .add .W64 (idxS.eval E) (BinOp.apply .mul .W64 (idxS.eval E) (BitVec.ofNat 64 2)) = _
      rw [hidx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have hsp1 : rspOf st1.data = rspOf m := (hm1.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have mapE : ∀ {a : BitVec 64} {n : Nat}, Mapped m.dmem a n → Mapped st1.data.dmem a n := fun h => by rw [hd1]; exact h
    let E1 := Env.ofMachine st1.data [(elemOf m, 24), (rspOf m, 8)] (fun _ => 0) 0
    have hwf1 : E1.WF := Env.wf_of ⟨⟨mapE hpre.eMap, hpre.eNw⟩, ⟨mapE hpre.kMap, hpre.kNw⟩, trivial⟩
      (by simp [E1, hpre.ek])
    have hm' : Match E1 S18 st1.data := by
      have h0 : Match E1 (init [24, 8] [(.rsp, .ptr 1 0)]) st1.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp1.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
          trivial trivial trivial
      refine h0.withAlias ?_
      show BinOp.apply .add .W64 (st1.data.regs.get64 .rcx) (BinOp.apply .mul .W64 (st1.data.regs.get64 .rsi)
        (BitVec.ofNat 64 8)) = E1.base 0 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := elemOf m) (n := 24) rfl, hrcx, hrsi]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    have hL1 : ∀ o, o + 8 ≤ 24 → (Sym.load 0 o 8).eval E1 = word m.dmem (elemOf m + BitVec.ofNat 64 o) := fun o ho => by
      rw [show (Sym.load 0 o 8).eval E1 = E1.load 0 o 8 from rfl, load_eq (r := 0) rfl (mapE hpre.eMap) ho, hd1]
    have hoff : offS.eval E1 = offOf m := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709538816) (st1.data.regs.get64 .rax) = _
      rw [hrax]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    simp only [Stop.Ok] at hpc1
    have hok := lB_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hax2, hdx2⟩, hsp2⟩, hcs2⟩, hmem2⟩ := hok
    refine walk_then hp lB hwf1 (by walk_ret) hpc1 hm' ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
      fun st' ⟨hm2, _, hpc2⟩ => .done _ ?_, trivial⟩
    · have h1 : (SBool.cmp .ult .W64 (.load 0 16 8) offS).eval E1 = true := hc.1
      simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h1
      rw [hL1 16 (by decide), hoff] at h1
      exact absurd hpre.ho (Nat.not_le.mpr h1)
    · have h1 : ((SBool.cmp .ult .W64 (.bin .sub .W64 (.load 0 16 8) offS) (.lit 12799)).or
          (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 0 16 8) offS) (.lit 12799))).eval E1 = true := hc.1
      simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      rw [show (Sym.bin .sub .W64 (.load 0 16 8) offS).eval E1 = ilenOf m - offOf m by
        show BinOp.apply .sub .W64 ((Sym.load 0 16 8).eval E1) (offS.eval E1) = _
        rw [hL1 16 (by decide), hoff]
        simp only [BinOp.apply, low_W64, ext_W64]
        rfl, show (Sym.lit 12799).eval E1 = BitVec.ofNat 64 12799 from rfl] at h1
      refine absurd ?_ hpre.hr
      rcases h1 with h1 | h1
      · rw [show (BitVec.ofNat 64 12799).toNat = 12799 from rfl] at h1
        omega
      · rw [h1]
        decide
    · have hd2 : st'.data.dmem = m.dmem := (Match.dmem_eq hm2 hwf1 hmem2).trans hd1
      have hret : word st1.data.dmem (rspOf m) = word m.dmem (rspOf m) := by rw [hd1]
      obtain ⟨hpcR, hspR⟩ := hm2.ret_frame (r := 1) (sz := 8) rfl (mapE hpre.kMap) (by decide) hret hsp2 hpc2
      refine ⟨hpcR, hspR, ?_, ?_, hd2, fun r hr => (hm2.calleeSaved hcs2 r hr).trans (hm1.calleeSaved hcs r hr),
        hd2 ▸ Kept.refl _, hm2.df.trans hm1.df⟩
      · rw [hm2.regs .rax _ hax2]
        show BinOp.apply .add .W64 ((Sym.load 0 8 8).eval E1) (BinOp.apply .shl .W64 (offS.eval E1) (BitVec.ofNat 64 3)) = _
        rw [hL1 8 (by decide), hoff]
        simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
        rfl
      · rw [hm2.regs .rdx _ hdx2]
        show BinOp.apply .sub .W64 ((Sym.load 0 16 8).eval E1) (offS.eval E1) = _
        rw [hL1 16 (by decide), hoff]
        simp only [BinOp.apply, low_W64, ext_W64]
        rfl

end

end

end X86.Pilot.LayerState
