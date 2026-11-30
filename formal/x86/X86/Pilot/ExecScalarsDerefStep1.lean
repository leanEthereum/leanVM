module

public import X86.Pilot.ExecScalarsDerefDefs
public import X86.Pilot.ExecScalarsDerefWalks
public import X86.Pilot.ExecScalarsXorStep1
public import X86.Pilot.ExecScalarsBackDefs

/-!
# `cpu::execute::execute_scalars`: the `DEREF` arm to the pointer's read

`wD1` from the arm: the mode's byte at frame word 16, the cell's bound check refuted by the model's success, then
`Mem::read(a1)` by `ReadSpec` (`d1`, to the cut `DA` at 451). `DerefAddrOk`: from `DA` to the mode's dispatch
(`derefAddr`'s calls); `derefPre`: `DerefPreOk` from it and `d1`.
-/

namespace X86.Pilot.ExecScalarsDerefStep1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsSetStep1
open X86.Pilot.ExecScalarsXorStep1 X86.Pilot.ExecScalarsDerefDefs X86.Pilot.ExecScalarsBack
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

section
variable {S : Sem} (GR : GRep S)

/-- **After the pointer's read** (451): the word `p` in RAX:RDX, the `Mem` at `m1`, `a1` in R15, the record's word at
8 in R12 (`o2` its low half), `o3` at frame word 8, the mode at 16. -/
structure DA (k : Nat) (m : MachineData) (s : StW S.G) (a1 o3 md : Nat) (m1 : MemW) (p : W2) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 451)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (m1, s.g, s.adv) (trCounted s)
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  w48 : word st.data.dmem (at' (Fr m) 48) = BitVec.ofNat 64 (s.tr.bc s.pc)
  w60 : u32 st.data.dmem (at' (Fr m) 60) = s.pc + 1
  sv : Saved2 m s st.data.dmem
  ok : OkW s
  pc1 : s.pc + 1 < 2 ^ 32
  rax : reg st.data .rax = p.1
  rdx : reg st.data .rdx = p.2
  rbp : reg st.data .rbp = BitVec.ofNat 64 s.fp
  rbx : reg st.data .rbx = BitVec.ofNat 64 s.pc
  r12 : reg st.data .r12 = word m.dmem (at' (opA m s.pc) 8)
  r15 : reg st.data .r15 = BitVec.ofNat 64 a1
  a28 : a1 < maxCells
  o32 : o3 < 2 ^ 32
  md8 : md < 256
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 o3
  w16 : word st.data.dmem (at' (Fr m) 16) = BitVec.ofNat 64 md
  jt : JtOk m
  lt : s.pc < (ctx m).nops

/-- **From the pointer's read to the mode's dispatch**: `derefAddr`'s `log_below`, maybe `g_pow` and a second
`log_below`. -/
def DerefAddrOk (k : Nat) : Prop :=
  ∀ m s st a1 o2 o3 md m1 p a2 g1, DA GR k m s a1 o3 md m1 p st → o2 = u32 m.dmem (at' (opA m s.pc) 8) →
    p.2 = 0 → derefAddr S s.g p.1 o2 p = .ok (a2, g1) → Eventually stepX (DM GR k m s a1 a2 o3 md m1 g1) st

end

theorem d1 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hrd : ReadSpec) {m : MachineData}
    {s : StW S.G} {st : MachineState} {a b c md : Nat} (hop : (ctx m).op s.pc = .deref a b c md)
    (hA : ArmAt GR k m s st) (ha : s.fp + a < maxCells) (hfit : UFit st.data.dmem (Fr m)) :
    Eventually stepX (DA GR k m s (s.fp + a) c md (s.mem.read (s.fp + a)).2 (s.mem.read (s.fp + a)).1) st := by
  have bd := hA.bd
  have hs := bd.stk
  obtain ⟨-, ea, -, ec, emd⟩ := opOf_deref (d := m.dmem) (a := opA m s.pc) hop
  have hpc : st.pc = Host.addrOf (k + 441) := by rw [hA.pc, hop]; rfl
  have hfp := hA.ok.fp
  have ha' : s.fp + a < 268435456 := ha
  have hrec := (bd.prog.recs s.pc hA.lt).1
  have h8 : Mapped m.dmem (at' (opA m s.pc) 8) 8 := fun i hi => by
    have := hrec (8 + i) (by omega)
    unfold at'
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h1 : Mapped m.dmem (at' (opA m s.pc) 1) 1 := fun i hi => by
    have := hrec (1 + i) (by omega)
    unfold at'
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h12 : Mapped m.dmem (at' (opA m s.pc) 12) 4 := fun i hi => by
    have := hrec (12 + i) (by omega)
    unfold at'
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmd : md < 256 := by rw [emd]; exact wordN1_lt h1
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 a := hA.rax.trans (by rw [ea])
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 s.fp := hA.rbp
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 451)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wD1 hwf hpc hm [hrax, hrbp] [ha', hfp] as st1 hm1 hc1 hpc1
  ok_split wD1_f1 with g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hA.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hcA : cA.eval E = BitVec.ofNat 64 (s.fp + a) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rbp) = _
    rw [hrax, hrbp, add_ofNat]
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 :=
    (reg_of hm1 g6).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (s.fp + a) := by
    rw [reg_of hm1 g7]
    show UnOp.apply .trunc .W32 (cA.eval E) = _
    rw [hcA, trunc_ofNat (by omega)]
  have hsi : (st1.data.regs.get64 .rsi).toNat = s.fp + a := by
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show s.fp + a < 2 ^ 64 by omega_only [ha'])
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = s.mem := dF.1
  have hfit1 : UFit st1.data.dmem (Fr m) :=
    ufit_congr (walk_agree hs hf1 (by decide) (by decide)) (walk_agree hs hf1 (by decide) (by decide)) hfit
  have hPre : ReadPre st1.data := by
    refine ⟨by rw [reg, hrdi]; exact hMC, by rw [reg, hsi]; omega, ?_⟩
    rw [reg, hrdi]
    exact hfit1
  refine call_leaf hpc1 hrd hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hrax2, hrdx2, he, hcs, hdf2⟩ := hq
  simp only [reg] at hrax2 hrdx2 he
  rw [hrdi, hsi, hmem] at hrax2 hrdx2 he
  rw [win_eq hs hrsp1] at he
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := ret_body bF dF he (fun _ h => .inr h) hdf2 hrsp2
  have both : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') →
      offL [(0, 0, 8), (0, 24, 32), (0, 56, 64)] o' n' = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o') n' := fun o' n' h0 h1 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi => winM_fr hs h0 hi)
  have cw : ∀ o', o' + 8 ≤ 272 → word st2.data.dmem (at' (Fr m) o') = word st1.data.dmem (at' (Fr m) o') :=
    fun o' h0 => (fr_call bF he (o := o') (n := 8) (by omega) (.inl h0)
      fun i hi => winM_fr hs (by omega) hi).wd (by decide)
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g9 q hq))
  have hp60 : s.pc + 1 < 2 ^ 32 := by
    rw [← hA.w60]
    exact wordN4_lt ((fr_map hs).1.of_kept bd.cf.kept |>.shift (o := 60) (n' := 4) (by decide))
  refine ⟨hpc2, b2, d2, ?_, ?_, ?_, ⟨?_, ?_⟩, hA.ok, hp60, hrax2, hrdx2, ?_, ?_, ?_, ?_, ha, ?_, hmd, ?_, ?_, hA.jt,
    hA.lt⟩
  · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
    exact hA.r14
  · rw [cw 48 (by decide), ← f8_at hs 48, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide),
      g4]
    exact hA.r11
  · unfold u32
    rw [(both 60 4 (by decide) (.inl (by decide)) (by decide)).wdN (by decide)]
    exact hA.w60
  · exact ((both 424 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans hA.sv.1
  · exact ((both 504 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans hA.sv.2
  · rw [reg, hcs .rbp rfl, hkp .rbp (by simp)]
    exact hA.rbp
  · rw [reg, hcs .rbx rfl, hkp .rbx (by simp)]
    exact hA.rbx
  · rw [reg, hcs .r12 rfl, hkp .r12 (by simp)]
    exact hA.r12
  · rw [reg, hcs .r15 rfl, reg_of hm1 g8]
    exact hcA
  · rw [ec]
    exact u32_lt h12
  · rw [(both 8 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide), hA.w8, shr_word h8, at_at, ec]
  · rw [cw 16 (by decide), ← f8_at hs 16, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide),
      g5]
    show st.data.regs.get64 .r13 = _
    have h13 : st.data.regs.get64 .r13 = wordN m.dmem (at' (opA m s.pc) 1) 1 := hA.r13
    rw [h13, emd, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`DerefPreOk`** from the read and `DerefAddrOk`. -/
theorem derefPre {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hrd : ReadSpec)
    (hadd : DerefAddrOk GR k) : DerefPreOk GR k := by
  intro m s st a b c md a2 g1 hop hA ha hu1 hk1 hd
  obtain ⟨-, -, eb, -, -⟩ := opOf_deref (d := m.dmem) (a := opA m s.pc) hop
  exact (d1 GR hp hrd hop hA ha (ufit_of hA.dec.1 hu1)).bind fun _ e1 => hadd m s _ _ b _ _ _ _ a2 g1 e1 eb hk1 hd

end

end X86.Pilot.ExecScalarsDerefStep1
