module

public import X86.Pilot.LayerState
public import X86.Cfg.SpecWKit

/-!
# `keccak_gkr::Layer::state`, writing nothing

The pilot's walks over `wstep (Wt m)`, `Wt` empty: neither walk writes (`allWithin` on each).
-/

namespace X86.Pilot.LayerState

open X86.Sym X86.Code.F.State_81c6c04b

@[expose] public section

theorem lA_nil : allWithin (run code jumps [18] 0 S0) [] = true := by decide +kernel
theorem lB_nil : allWithin (run code jumps [] 18 S18) [] = true := by decide +kernel

section
variable [XHostV]

/-- `Layer::state` writes nothing. -/
abbrev Wt (_ : MachineData) : BitVec 64 → Prop := fun _ => False

/-- **The contract**, every step writing nothing. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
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
  refine walk_thenW hp lA hwf (by walk_ret)
    (allWithin_cov lA lA_nil nofun) rfl hm ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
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
    have mapE : ∀ {a : BitVec 64} {n : Nat}, Mapped m.dmem a n → Mapped st1.data.dmem a n := fun h => by rw [hd1]; exact
      h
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
    refine walk_thenW hp lB hwf1 (by walk_ret)
      (allWithin_cov lB lB_nil nofun) hpc1 hm' ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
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
        show BinOp.apply .add .W64 ((Sym.load 0 8 8).eval E1) (BinOp.apply .shl .W64 (offS.eval E1) (BitVec.ofNat 64 3))
          = _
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
