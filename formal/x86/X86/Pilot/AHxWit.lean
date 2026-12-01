module

public import X86.Pilot.AHxWitWalks
public import X86.Pilot.AHxInv
public import X86.Pilot.PWitCongr

/-!
# `cpu::execute::apply_hint`, arm 6 (`WitnessStack`)

`RHint::WitnessStack { ref name, base, len }` (`base`, `len` the `u32`s at `h + 4`, `h + 8`; `name` the `&str` at
`h + 24`, `h + 32`): `put_witness(m, advice, name, run_at(fp, base, len)?, len)` as a tail call. Past `MAX_CELLS`
(`fp + base + len > 2^28`) a box holding `Fault::OutOfMemory`; else `put_witness`'s postcondition at the machine
`tm m` holding its arguments (`PWit`). The arm's precondition `BP`: the hint, `put_witness`'s stack (`MemAt
PWit.N`), its precondition at `tm m` when the run fits.
-/

namespace X86.Pilot.AHxWit

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PBits X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages

@[expose] public section

/-- `put_witness`. -/
def pwL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7execute11put_witness"

def bsOf (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 4) 4
def lnOf (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 8) 4
def fpOf (m : MachineData) : Nat := (reg m .rsi).toNat % 2 ^ 32
/-- The run's first cell `fp + base`. -/
def cOf (m : MachineData) : Nat := (bsOf m).toNat + fpOf m

/-- The machine at `put_witness`'s entry: its arguments in the registers. -/
def tm (m : MachineData) : MachineData :=
  { m with regs := (((((m.regs.set64 .rdi (reg m .rdx)).set64 .rsi (reg m .r8)).set64 .rdx
    (word m.dmem (reg m .rdi + BitVec.ofNat 64 24))).set64 .rcx (word m.dmem (reg m .rdi + BitVec.ofNat 64 32))).set64
    .r8 (BitVec.ofNat 64 (cOf m))).set64 .r9 (lnOf m) }

section
variable [AllocModel]

/-- The arm's own precondition: see the module doc. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 40
  hNw : NoWrap (reg m .rdi) 40
  fh : Apart (R 208 m) 216 (reg m .rdi) 40
  mem : MemAt PWit.N m (reg m .rdx)
  pre : cOf m + (lnOf m).toNat ≤ 2 ^ 28 → PWit.Pre (tm m)

/-- The postcondition: see the module doc. -/
def Q (m m' : MachineData) : Prop :=
  (2 ^ 28 < cOf m + (lnOf m).toNat → AHxInv.BoxW m m' (reg m' .rax) 6) ∧
    (cOf m + (lnOf m).toNat ≤ 2 ^ 28 → ∀ i, PWit.Found (tm m) i → ∀ mw, PWit.R0 (tm m) i = some mw →
      reg m' .rax = 0 ∧ MemEff m.dmem m'.dmem (reg m .rdx) (PWit.X (tm m) i) mw ∧
        word m'.dmem (PWit.slot (tm m) i) = PWit.cnt (tm m) i + 1#64) ∧
    Regs m m'

end

theorem gt_of {X : Nat} (hX : X < 2 ^ 64)
    (h : (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 268435456)) &&
      !(CmpOp.apply .eq .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 268435456))) = true) : 2 ^ 28 < X := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Width.bits, Nat.reducePow] at h
  omega

theorem le_of {X : Nat} (hX : X < 2 ^ 64)
    (h : (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 268435456)) &&
      !(CmpOp.apply .eq .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 268435456))) = false) : X ≤ 2 ^ 28 := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
    beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Width.bits, Nat.reducePow] at h
  omega

section
variable [AllocModel] {m : MachineData}

/-- The frame's pushes lie in a window of `n ≥ 208` bytes below RSP. -/
theorem push_win {n : Nat} (hs : Stk n m) (hn : 208 ≤ n) {q : BitVec 64}
    (hq : InRange (R 208 m + BitVec.ofNat 64 160) 48 q) : WinN n m q := by
  have hsp := hs.sp
  have hw := hs.wNw
  unfold NoWrap at hw
  have e1 : (R 208 m).toNat = (rspOf m).toNat - 208 := toNat_below (by omega_only [hsp, hn])
  have e2 : (R 208 m + BitVec.ofNat 64 160).toNat = (rspOf m).toNat - 48 := by
    rw [toNat_add_ofNat _ _ (by omega_only [e1, hsp, hn]), e1]; omega_only [hsp, hn]
  have e3 : (W n m).toNat = (rspOf m).toNat - (stack + n) := toNat_below hsp
  unfold WinN
  rw [X86.Sym.inRange_iff hw]
  rw [X86.Sym.inRange_iff (by rw [e2]; omega_only [hsp, hn, hw, e3])] at hq
  omega_only [hq, e2, e3, hsp, hn]

end

variable [AllocModel] [XHostV]

/-- **Arm 6**: `WitnessStack` pops its stream's entry into the frame run. -/
theorem body {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    (hpw : Spec (Labels.label pwL) PWit.Pre PWit.Post) : BodyOk k 6 BP Q := by
  intro m hpre hb st hA
  have hs := hpre.stk
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have hk0 := hA.cf.kept
  have hBm : Mapped st.data.dmem (R 208 m) 216 := hBm0.of_kept hk0
  have hHm : Mapped st.data.dmem (reg m .rdi) 40 := hb.hMap.of_kept hk0
  have aFH := hb.fh
  have hHn := hb.hNw
  unfold NoWrap at hHn
  have hget : ∀ i < 40, st.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) =
      m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) := fun i hi => hA.frame _ (by
    have e : (R 208 m + BitVec.ofNat 64 160).toNat = (R 208 m).toNat + 160 := toNat_add_ofNat _ _ (by omega)
    exact not_inRange_of_apart (LogBelow.apart_in (apart_symm aFH) (by omega) (by omega)) hb.hNw
      (by unfold NoWrap; rw [e]; omega) hi)
  unfold Apart at aFH
  let E := Env.ofMachine st.data [(R 208 m, 216), (reg m .rdi, 40)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨hHm, hb.hNw⟩] [aFH]
  have hm : Match E S506 st.data := by match_with using [S506] [hA.rsp, hA.r13] []
  have hlN : ∀ o w, o + w ≤ 40 → E.load 1 o w = wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) w := fun o w h => by
    rw [load_eqN rfl hHm h]
    unfold wordN
    rw [loadInt_congr (d' := st.data.dmem) (d := m.dmem)
      (fun i hi => by rw [← add_ofNat_add]; exact hget _ (by omega))]
  have hl8 : ∀ o, o + 8 ≤ 40 → E.load 1 o 8 = word m.dmem (reg m .rdi + BitVec.ofNat 64 o) := fun o h => by
    rw [load_eq rfl hHm h]
    exact word_congr fun i hi => by rw [← add_ofNat_add]; exact hget _ (by omega)
  have hb32 : (bsOf m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 4) (n' := 4) (by decide))
  have hl32 : (lnOf m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
  have hf32 : fpOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h14 : E.regs .r14 = UnOp.apply .trunc .W32 (reg m .rsi) := hA.r14
  have hbsv : E.load 1 4 4 = bsOf m := hlN 4 4 (by decide)
  have hlnv : E.load 1 8 4 = lnOf m := hlN 8 4 (by decide)
  have hfp : UnOp.apply .trunc .W32 (E.regs .r14) = BitVec.ofNat 64 (fpOf m) := by
    rw [h14, Store.trunc32, Store.trunc32, BitVec.toNat_ofNat]
    unfold fpOf
    congr 1
    omega
  have hc8 : (Sym.bin .add .W64 (.load 1 4 4) (.un .trunc .W32 (.reg .r14))).eval E = BitVec.ofNat 64 (cOf m) := by
    simp only [Sym.eval, hfp, hbsv]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    unfold cOf
    omega
  have hend : (Sym.bin .add .W64 (.bin .add .W64 (.load 1 4 4) (.un .trunc .W32 (.reg .r14))) (.load 1 8 4)).eval E =
      BitVec.ofNat 64 (cOf m + (lnOf m).toNat) := by
    simp only [Sym.eval] at hc8 ⊢
    rw [hc8, hlnv]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    unfold cOf
    omega
  ok_split w506_ok with sp0 mem0 rg0 di1 si1 dx1 cx1 r81 r91 sp1 pop1 mem1 rg1
  have hM' : MemAt (cStk - 8) m (reg m .rdx) :=
    hb.mem.sub (hb.mem.refl (X := fun _ => False)) rfl (BitVec.sub_zero _).symm
    (by show 0 + (cStk - 8) ≤ cStk + 120; unfold cStk; omega) (by decide)
  obtain ⟨hpops, hkeep⟩ := exit_regs hA.cf
  have hcl : cOf m < 2 ^ 33 := by unfold cOf; omega
  walk_open hp w506 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hgt : 2 ^ 28 < cOf m + (lnOf m).toNat := by
      have hx := hc1.1
      simp only [SBool.eval] at hx
      rw [hend] at hx
      exact gt_of (by omega) hx
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp1 : rspOf st1.data = R 208 m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8)
    have hcf1 : CallFrame m (R 208 m) (ApplyHint.ws m) st1.data :=
      ⟨by rw [hd1]; exact hA.cf.words, hm1.df.trans hA.cf.df, by rw [hd1]; exact hA.cf.kept⟩
    have hk1 : Kept m.dmem st1.data.dmem := by rw [hd1]; exact hA.cf.kept
    have hf1 : SameOutside m.dmem st1.data.dmem (Win m) := by
      rw [hd1]
      exact hA.frame.mono fun q h => by
        rw [← winN_call]; exact push_win hM'.stk (by unfold cStk; omega) h
    exact (oom hp hfault hs hpc1 hsp1 hcf1).mono fun st' ⟨hpc', hsp', ho⟩ => ⟨hpc', hsp',
      fun _ => AHxInv.oomW hM' hk1 hf1 ho, fun h => absurd h (Nat.not_le.mpr hgt),
      ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2⟩
  · have hle : cOf m + (lnOf m).toNat ≤ 2 ^ 28 := by
      have hx := hc1.1
      simp only [SBool.eval] at hx
      rw [hend] at hx
      exact le_of (by omega) hx
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem1
    have hsp1 : rspOf st1.data = rspOf m := (hm1.regs .rsp _ sp1).trans ((eval_ptr rfl 208).trans (r_add 208 m))
    have ha : PWit.SameArgs (tm m) st1.data := ⟨(reg_of hm1 di1).trans hA.rbp, (reg_of hm1 si1).trans hA.r12,
      (reg_of hm1 dx1).trans (hl8 24 (by decide)), (reg_of hm1 cx1).trans (hl8 32 (by decide)),
      (reg_of hm1 r81).trans hc8, (reg_of hm1 r91).trans hlnv, hsp1, hm1.df.trans hA.cf.df⟩
    have hf : SameOutside (tm m).dmem st1.data.dmem (WinN PWit.N (tm m)) := by
      show SameOutside m.dmem st1.data.dmem (WinN PWit.N m)
      rw [hd1]
      exact hA.frame.mono fun q h => push_win hb.mem.stk (by unfold PWit.N cStk; omega) h
    have hk : Kept (tm m).dmem st1.data.dmem := by show Kept m.dmem _; rw [hd1]; exact hA.cf.kept
    have hpre' := hb.pre hle
    have hP := PWit.pre_congr ha hf hk hpre'
    have hra : word st1.data.dmem (rspOf st1.data) = word m.dmem (rspOf m) := by
      have e := hA.cf.word_at (o := 208) (v := word m.dmem (rspOf m)) (by simp [ApplyHint.ws])
      rw [r_add 208 m] at e
      rw [hd1, hsp1]
      exact e
    have hcs := exit_saved hm1 rfl hBm pop1 hpops hkeep
    refine (AHx.tail_spec hpw hpc1 hP).mono fun s ⟨h1, h2, h3⟩ => ⟨?_, by rw [h2, hsp1],
      fun h => absurd hle (Nat.not_le.mpr h), fun _ => PWit.post_congr ha hf hk hpre' h3,
      fun r hr => (h3.2.1 r hr).trans (hcs r hr), h3.2.2.trans (hm1.df.trans hA.cf.df)⟩
    rw [h1]
    show Int64.ofBitVec (word st1.data.dmem (rspOf st1.data)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hra]

end

end X86.Pilot.AHxWit
