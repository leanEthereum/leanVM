module

public import ProverX64V3Clmul.Pool.MleEvalPar.Call
public meta import ProverX64V3Clmul.Pool.MleEvalPar.TrampExec

/-!
# The trampoline's loop over the claim's rows (x86-64)

`accAt`: the slot's value after rows `start` to `i`. `LoopAt`: the machine at the loop's head
(`L7`, `b10`) before row `i`, the accumulator in XMM0's two lanes and R13; `EpiAt`: at the epilogue
(`L9`, `b13`) with every row folded in. `loop_step`: `b10` calls the row evaluation (`eval_call`),
`b11` folds its value in and branches back, or past the last row `b12` reloads the slot's address.
`loop_run`: by induction on the rows left, from `L7` to the epilogue.
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure1
open ProverAsm.Runtime

@[expose] public section

/-- The slot's value after rows `start` to `i`: its value at the claim's start XOR rows `start` to
`i`'s values. -/
def accAt (y : MleLayout) (m : MachineData) (c : Claim) (i : Nat) : BitVec 192 :=
  slotVal m.dmem (y.slot c.worker) ^^^ xorFold (mleEv y m.dmem) c.start i

/-- At the loop's head (`L7`) before row `i`. -/
structure LoopAt [Host] (k S : Nat) (y : MleLayout) (c : Claim) (m : MachineData) (dT : DataMem)
    (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b10Offset)
  sp : rspOf st.data = fb m + 16#64
  bx : reg st.data .rbx = BitVec.ofNat 64 c.stop
  dx : reg st.data .rdx = BitVec.ofNat 64 i
  r14 : reg st.data .r14 = y.mc
  r15 : reg st.data .r15 = fb m + 32#64
  bp : reg st.data .rbp = 1#64
  sl : WordAt st.data.dmem (fb m + 64#64) 8 (y.slot c.worker).toNat
  x0 : Sym.lane64 (st.data.zmms.get512 .mm0) 0 = (accAt y m c i).extractLsb' 0 64
  x1 : Sym.lane64 (st.data.zmms.get512 .mm0) 1 = (accAt y m c i).extractLsb' 64 64
  r13 : reg st.data .r13 = (accAt y m c i).extractLsb' 128 64
  mid : Mid S y c.worker m dT st.data.dmem
  df : st.data.df = false
  hi : i < c.stop

/-- At the epilogue (`L9`), every row done. -/
structure EpiAt [Host] (k S : Nat) (y : MleLayout) (c : Claim) (m : MachineData) (dT : DataMem)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b13Offset)
  sp : rspOf st.data = fb m + 16#64
  r12 : reg st.data .r12 = y.slot c.worker
  bp : reg st.data .rbp = 1#64
  x0 : Sym.lane64 (st.data.zmms.get512 .mm0) 0 = (accAt y m c c.stop).extractLsb' 0 64
  x1 : Sym.lane64 (st.data.zmms.get512 .mm0) 1 = (accAt y m c c.stop).extractLsb' 64 64
  r13 : reg st.data .r13 = (accAt y m c c.stop).extractLsb' 128 64
  mid : Mid S y c.worker m dT st.data.dmem
  df : st.data.df = false

end

set_option Elab.async false

-- `b12` from the frame with XMM0's lanes its atoms, so that its run keeps them.
sym_part q12v := exec b12 (frS.setVReg .mm0 (mkLanes 8 (.vreg .mm0)))

public section

theorem q12v_out : q12v.exit = .fall ∧ q12v.out.reg .rsp = some (.ptr 0 16) ∧
    q12v.out.reg .r12 = some (.load 0 64 8) ∧ keepsAll q12v.out [.rbx, .rbp, .r13, .r14, .r15] = true ∧
    q12v.out.mem = [] ∧ q12v.out.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) := by decide +kernel

end

public section

theorem accAt_succ (y : MleLayout) (m : MachineData) (c : Claim) {i : Nat} (h : c.start ≤ i) :
    accAt y m c (i + 1) = accAt y m c i ^^^ mleEv y m.dmem i := by
  unfold accAt xorFold
  rw [show i + 1 - c.start = (i - c.start) + 1 by omega, List.range'_1_concat, List.foldl_append,
    show c.start + (i - c.start) = i by omega]
  simp [BitVec.xor_assoc]

/-- The frame's base is 16-aligned. -/
theorem fb_and15 {m : MachineData} (h : (rspOf m).toNat % 16 = 8) (h152 : 152 ≤ (rspOf m).toNat) :
    (fb m &&& 15#64).toNat = 0 := by
  rw [BitVec.toNat_and, fb_toNat h152, show (15#64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

end

public section
variable [Host] {k S S' : Nat} {y : MleLayout} {cell : BitVec 64} {m : MachineData}
  {c : Claim} {dT : DataMem} {Rd Wr : BitVec 64 → Prop}

/-- The frame's environment at a block of the loop. -/
abbrev envF (m : MachineData) (st : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine st [(fb m, 160)] (fun _ ↦ 0) ret

theorem envF_wf (hx : Ctx S S' y cell m c) (hT : MemIn S y cell c.worker m dT) {st : MachineData}
    (hmid : Mid S y c.worker m dT st.dmem) (ret : BitVec 64) : (envF m st ret).WF := by
  have := hx.st.1
  have := hx.st.2.1
  have := hx.hS
  have hfb := fb_toNat (m := m) (by omega)
  exact Env.wf_of ⟨⟨fun j hj ↦ hmid.2 _ (hT.kept _ (.inl (frame_inStack hx.st (by omega) hj))), by
    show (fb m).toNat + 160 ≤ 2 ^ 64; omega⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem envF_in (hx : Ctx S S' y cell m c) (ha : MleIn S y cell c.worker m Rd Wr) (st : MachineData) (ret : BitVec 64) :
    EnvIn Rd Wr (envF m st ret) :=
  EnvIn.of ⟨rwIn fun _ hi ↦ ha.stk _ (frame_inStack hx.st (by have := hx.hS; omega) hi), trivial⟩

theorem envF_align (hx : Ctx S S' y cell m c) (st : MachineData) (ret : BitVec 64) :
    ((Sym.bin .and .W64 (.ptr 0 0) (.lit 15)).eval (envF m st ret)).toNat < 1 := by
  have := hx.st.1
  have := hx.hS
  have h := fb_and15 hx.al (by omega)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  show ((fb m + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 15).toNat < 1
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact h ▸ Nat.zero_lt_one

set_option linter.unusedSimpArgs false in
/-- **One turn of the loop**: from `L7` before row `i`, row `i`'s value folded in, at `L7` before
row `i + 1` or, past the last row, at the epilogue. -/
theorem loop_step (hp : Placed code k) (hev : EvalSpec S') (hx : Ctx S S' y cell m c)
    (ha : MleIn S y cell c.worker m Rd Wr)
    (hT : MemIn S y cell c.worker m dT) {i : Nat} (hsi : c.start ≤ i) {st : MachineState}
    (h : LoopAt k S y c m dT i st) :
    Eventually (step1Acc Rd Wr Host.exe)
      (fun st' ↦ LoopAt k S y c m dT (i + 1) st' ∨ EpiAt k S y c m dT st') st := by
  have hS := hx.hS
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hfb := fb_toNat (m := m) (by omega)
  have hiS : i + 1 < 2 ^ 64 := by
    have := h.hi
    have := hx.claim.2.1
    have := hx.inv.ok.rows_le
    have := hx.inv.ok.hp_lt
    omega
  let ret := (Host.addrOf (k + b10Offset + b10.length)).toBitVec
  have hwf := envF_wf hx hT h.mid ret
  have hm : Match (envF m st.data ret) loopS st.data :=
    (match_ofMachine (m := st.data) (regions := [(fb m, 160)]) (vars := fun _ ↦ 0) (ret := ret)
      (sregions := [160]) (known := [(.rsp, .ptr 0 16), (.r15, .ptr 0 32)]) (labels := [])
      (bounds := [alignFact 0 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show rspOf st.data = _; rw [h.sp]; rfl, by show reg st.data .r15 = _; rw [h.r15]; rfl,
        trivial⟩ trivial ⟨envF_align hx st.data ret, trivial⟩ trivial).withVReg .mm0
      (vecOk_vreg .mm0)
  have hk : b10.IsInfixAt Host.prog (k + b10Offset) := b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atIn hk q10.run hwf.toWFRo (envF_in hx ha _ _) (fun _ _ ↦ rfl) h.pc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hx10, hrsi, hrdi, hrsp, hr12, hr15, hkeep, hmem⟩ := q10_out
  rw [hx10] at hpc1
  have e8 : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval (envF m st.data ret) = fb m + BitVec.ofNat 64 o :=
    fun o ↦ by show fb m + BitVec.ofInt 64 (o : Int) = _; rw [BitVec.ofInt_natCast]
  have hreg1 : ∀ r v, q10.out.reg r = some v → reg st1.data r = v.eval (envF m st.data ret) :=
    fun r v hv ↦ hm1.regs r v hv
  have kreg : ∀ r ∈ [Reg64.rdx, .rbx, .rbp, .r13, .r14], reg st1.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll hreg1 hkeep hr
  have hb0 : (envF m st.data ret).regions[0]? = some (fb m, 160) := rfl
  have hw1 : ∀ j < 2, WordAt st1.data.dmem (fb m + BitVec.ofNat 64 (16 + 8 * j)) 8
      (Sym.lane64 (st.data.zmms.get512 .mm0) j).toNat := fun j hj ↦ by
    have := hm1.bytesAt_write hb0 (o := 16 + 8 * j) (n := 8) (v := .vreg .mm0 j) (by omega)
      (fun t ht ↦ by rw [hmem]; interval_cases j <;> interval_cases t <;> decide)
    exact wordAt_of_bytesAt this
  have hso1 : ∀ p, ¬ InRange (fb m) 32 p → st1.data.dmem.get? p = st.data.dmem.get? p := by
    intro p hp
    refine hm1.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, hb1, hb2⟩ ↦ hp ?_
    rw [hmem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    unfold InRange
    rcases hw with rfl | rfl | rfl <;> simp only [Option.some.injEq, Prod.mk.injEq] at hbs <;>
      obtain ⟨rfl, rfl⟩ := hbs <;> simp only at hb1 hb2 <;> unfold fb stackBelow at hb1 hb2 ⊢ <;> bv_omega
  have hmid1 : Mid S y c.worker m dT st1.data.dmem :=
    ⟨fun p hp ↦ (hso1 p fun h ↦ hp (.inl (by simp only [Low, InRange, fb, stackBelow] at h ⊢; bv_omega))).trans
      (h.mid.1 p hp),
      fun q hq ↦ hm1.kept hwf q (h.mid.2 q hq)⟩
  have hrsp1 : rspOf st1.data = fb m + 8#64 := by
    show reg st1.data .rsp = _; rw [hreg1 _ _ hrsp]; rfl
  have hrdi1 : reg st1.data .rdi = fb m + BitVec.ofNat 64 32 := by rw [hreg1 _ _ hrdi]; rfl
  have hrsi1 : reg st1.data .rsi = y.mc := by
    rw [hreg1 _ _ hrsi]; exact h.r14
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 i := (kreg .rdx (by simp)).trans h.dx
  have hdf1 : st1.data.df = false := hm1.df.trans h.df
  refine eval_call hev hx ha hT hpc1.1 hpc1.2 hrsp1 (by decide) (by decide) hrdi1 hrsi1 h.hi hrdx1
    hmid1 hdf1 fun st2 hpc2 hrsp2 hsv2 hw2 hmid2 hkeep2 hdf2 ↦ ?_
  -- After the call: `b11` from the frame.
  have hfw : ∀ o v, 16 ≤ o → o + 8 ≤ 32 → WordAt st1.data.dmem (fb m + BitVec.ofNat 64 o) 8 v →
      WordAt st2.data.dmem (fb m + BitVec.ofNat 64 o) 8 v := fun o v ho1 ho2 hw ↦
    hw.of_agree fun t ht ↦ hkeep2 _ (fun hin ↦ by unfold InRange fb stackBelow at hin; bv_omega)
      (fun hin ↦ by unfold InRange fb stackBelow at hin; bv_omega)
  have hsl2 : WordAt st2.data.dmem (fb m + 64#64) 8 (y.slot c.worker).toNat :=
    (h.sl.of_agree fun t ht ↦ hso1 _ fun hin ↦ by unfold InRange fb stackBelow at hin; bv_omega).of_agree
      fun t ht ↦ hkeep2 _ (fun hin ↦ by unfold InRange fb stackBelow at hin; bv_omega)
        (fun hin ↦ by unfold InRange fb stackBelow at hin; bv_omega)
  have hlanes2 : ∀ j < 2, WordAt st2.data.dmem (fb m + BitVec.ofNat 64 (16 + 8 * j)) 8
      (Sym.lane64 (st.data.zmms.get512 .mm0) j).toNat := fun j hj ↦
    hfw _ _ (by omega) (by omega) (hw1 j hj)
  have hev2 : ∀ j < 3, BitVec.ofNat 64 (wordOf st2.data.dmem (fb m + BitVec.ofNat 64 (32 + 8 * j)) 8) =
      (mleEv y m.dmem i).extractLsb' (64 * j) 64 := fun j hj ↦ by
    have := lane_of_wordAt24 hw2 j hj
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hwf2 := envF_wf hx hT hmid2 0
  have hm2 : Match (envF m st2.data 0) frS st2.data :=
    match_ofMachine (m := st2.data) (regions := [(fb m, 160)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [160]) (known := [(.rsp, .ptr 0 16)]) (labels := [])
      (bounds := [alignFact 0 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show rspOf st2.data = _; rw [hrsp2]; rfl, trivial⟩ trivial
      ⟨envF_align hx st2.data 0, trivial⟩ trivial
  have hk11 : b11.IsInfixAt Host.prog (k + b11Offset) := b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc2' : st2.pc = Host.addrOf (k + b11Offset) := by rw [hpc2, Nat.add_assoc, b10_next]
  refine exec_atIn hk11 q11.run hwf2.toWFRo (envF_in hx ha _ _) (fun _ h ↦ by rw [q11_out.1] at h; cases h) hpc2' hm2
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hx11, hrdx3, hrsp3, hr13, hkeep3, hmem3, hv3⟩ := q11_out
  have hL : ∀ o, (envF m st2.data 0).load 0 o 8 =
      BitVec.ofNat 64 (wordOf st2.data.dmem (fb m + BitVec.ofNat 64 o) 8) := fun o ↦
    load_eq_wordOf _ 0 o
  have hacc := accAt_succ y m c (i := i) hsi
  have hv0 : Sym.lane64 (st3.data.zmms.get512 .mm0) 0 = (accAt y m c (i + 1)).extractLsb' 0 64 := by
    have := hm3.vregs .mm0 _ hv3 0 (by decide)
    rw [this]
    simp only [vlaneAt, List.getD_cons_zero, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hL, hL, ofNat_wordOf (hlanes2 0 (by decide)), hev2 0 (by decide), h.x0, hacc,
      BitVec.extractLsb'_xor]
  have hv1 : Sym.lane64 (st3.data.zmms.get512 .mm0) 1 = (accAt y m c (i + 1)).extractLsb' 64 64 := by
    have := hm3.vregs .mm0 _ hv3 1 (by decide)
    rw [this]
    simp only [vlaneAt, List.getD_cons_succ, List.getD_cons_zero, Sym.eval, BinOp.apply, low_W64,
      ext_W64]
    rw [hL, hL, ofNat_wordOf (hlanes2 1 (by decide)), hev2 1 (by decide), h.x1, hacc,
      BitVec.extractLsb'_xor]
  have hreg3 : ∀ r v, q11.out.reg r = some v → reg st3.data r = v.eval (envF m st2.data 0) :=
    fun r v hv ↦ hm3.regs r v hv
  have k3 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg st3.data r = reg st2.data r :=
    fun r hr ↦ reg_of_keepsAll hreg3 hkeep3 hr
  have hr13' : reg st3.data .r13 = (accAt y m c (i + 1)).extractLsb' 128 64 := by
    rw [hreg3 _ _ hr13]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hL]
    show reg st2.data .r13 ^^^ _ = _
    rw [hsv2 .r13 rfl, kreg .r13 (by simp), h.r13, hev2 2 (by decide), hacc, BitVec.extractLsb'_xor]
  have hr12_2 : reg st2.data .r12 = BitVec.ofNat 64 (i + 1) := by
    rw [hsv2 .r12 rfl, hreg1 _ _ hr12]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg st.data .rdx + _ = _
    rw [h.dx]
    exact (BitVec.ofNat_add _ _).symm
  have hbx2 : reg st2.data .rbx = BitVec.ofNat 64 c.stop := by
    rw [hsv2 .rbx rfl, kreg .rbx (by simp), h.bx]
  have hbp3 : reg st3.data .rbp = 1#64 := by
    rw [k3 .rbp (by simp), hsv2 .rbp rfl, kreg .rbp (by simp), h.bp]
  have hr14_3 : reg st3.data .r14 = y.mc := by
    rw [k3 .r14 (by simp), hsv2 .r14 rfl, kreg .r14 (by simp), h.r14]
  have hr15_3 : reg st3.data .r15 = fb m + 32#64 := by
    rw [k3 .r15 (by simp), hsv2 .r15 rfl, hreg1 _ _ hr15]; rfl
  have hrsp3' : rspOf st3.data = fb m + 16#64 := by
    show reg st3.data .rsp = _; rw [hreg3 _ _ hrsp3]; rfl
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
  have hmid3 : Mid S y c.worker m dT st3.data.dmem := hd3 ▸ hmid2
  have hdf3 : st3.data.df = false := hm3.df.trans hdf2
  have hstop : c.stop < 2 ^ 64 := by
    have := hx.claim.2.1
    have := hx.inv.ok.tp_lt
    have : y.rows ≤ y.tl := Nat.div_le_self _ _
    omega
  have hcond : (SBool.not (.cmp .eq .W64 (.reg .rbx) (.reg .r12))).eval (envF m st2.data 0) =
      !decide (c.stop = i + 1) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    show (!(reg st2.data .rbx == reg st2.data .r12)) = _
    rw [hbx2, hr12_2]
    congr 1
    rw [beq_eq_decide, decide_eq_decide]
    exact ⟨fun he ↦ by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop, Nat.mod_eq_of_lt hiS] at this,
      fun he ↦ by rw [he]⟩
  rw [hx11] at hpc3
  by_cases hlast : i + 1 = c.stop
  · -- Past the last row: `b12` reloads the slot's address, on to the epilogue.
    have hpc3' := pc_cond_false hpc3 (by rw [hcond, decide_eq_true (Eq.symm hlast)]; rfl)
    rw [Nat.add_assoc, b11_next] at hpc3'
    have hk12 : b12.IsInfixAt Host.prog (k + b12Offset) :=
      b12_in_code.trans hp.1 (List.cons_ne_nil _ _)
    have hwf3 := envF_wf hx hT hmid3 0
    have hm3' : Match (envF m st3.data 0) (frS.setVReg .mm0 (mkLanes 8 (.vreg .mm0))) st3.data :=
      (match_ofMachine (m := st3.data) (regions := [(fb m, 160)]) (vars := fun _ ↦ 0) (ret := 0)
        (sregions := [160]) (known := [(.rsp, .ptr 0 16)]) (labels := [])
        (bounds := [alignFact 0 16]) (aliases := []) ⟨rfl, trivial⟩
        ⟨by show rspOf st3.data = _; rw [hrsp3']; rfl, trivial⟩ trivial
        ⟨envF_align hx st3.data 0, trivial⟩ trivial).withVReg .mm0 (vecOk_vreg .mm0)
    refine exec_atIn hk12 q12v.run hwf3.toWFRo (envF_in hx ha _ _) (fun _ h ↦ by rw [q12v_out.1] at h; cases h) hpc3' hm3'
      fun st4 hm4 hpc4 ↦ ?_
    obtain ⟨hx12, hrsp4, hr12_4, hkeep4, hmem4, hv4⟩ := q12v_out
    rw [hx12] at hpc4
    have hreg4 : ∀ r v, q12v.out.reg r = some v → reg st4.data r = v.eval (envF m st3.data 0) :=
      fun r v hv ↦ hm4.regs r v hv
    have k4 : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg st4.data r = reg st3.data r :=
      fun r hr ↦ reg_of_keepsAll hreg4 hkeep4 hr
    have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf3 hmem4
    have hlane : ∀ j < 2, Sym.lane64 (st4.data.zmms.get512 .mm0) j =
        Sym.lane64 (st3.data.zmms.get512 .mm0) j := fun j hj ↦ by
      rw [hm4.vregs .mm0 _ hv4 j (by simp [mkLanes]; omega)]
      interval_cases j <;> rfl
    rw [hlast] at hv0 hv1 hr13'
    refine .done _ (Or.inr ⟨by show st4.pc = _; rw [hpc4, Nat.add_assoc, b12_next], ?_, ?_,
      by rw [k4 .rbp (by simp), hbp3], by rw [hlane 0 (by decide), hv0],
      by rw [hlane 1 (by decide), hv1], by rw [k4 .r13 (by simp), hr13'], hd4 ▸ hmid3,
      hm4.df.trans hdf3⟩)
    · show reg st4.data .rsp = _; rw [hreg4 _ _ hrsp4]; rfl
    · rw [hreg4 _ _ hr12_4]
      show (envF m st3.data 0).load 0 64 8 = _
      rw [load_eq_wordOf _ 0 64]
      exact ofNat_wordOf (show WordAt st3.data.dmem (fb m + 64#64) 8 _ by rw [hd3]; exact hsl2)
  · -- Another row: back to `L7`.
    have hpc3' := pc_cond_true hpc3 (by rw [hcond, decide_eq_false (Ne.symm hlast)]; rfl)
    refine .done _ (Or.inl ⟨by rw [hpc3', hp.label label_7_at, show label_7Offset = b10Offset by decide], hrsp3',
      by rw [k3 .rbx (by simp), hbx2], (hreg3 _ _ hrdx3).trans hr12_2, hr14_3, hr15_3, hbp3,
      by rw [hd3]; exact hsl2, hv0, hv1, hr13', hmid3, hdf3, by have := h.hi; omega⟩)


/-- **The loop**: from `L7` before row `i`, the epilogue with every row folded in. -/
theorem loop_run (hp : Placed code k) (hev : EvalSpec S') (hx : Ctx S S' y cell m c)
    (ha : MleIn S y cell c.worker m Rd Wr)
    (hT : MemIn S y cell c.worker m dT) :
    ∀ (n i : Nat) (st : MachineState), c.stop - i = n → c.start ≤ i → LoopAt k S y c m dT i st →
      Eventually (step1Acc Rd Wr Host.exe) (EpiAt k S y c m dT) st := by
  intro n
  induction n with
  | zero => intro i st hn _ h; exact absurd h.hi (by omega)
  | succ n ih =>
    intro i st hn hsi h
    exact Eventually.bindR (loop_step hp hev hx ha hT hsi h) fun st' h' ↦
      h'.elim (fun hl ↦ ih (i + 1) st' (by omega) (by omega) hl) (fun he ↦ .done _ he)

end

end ProverX64V3Clmul.Pool.MleEvalPar
