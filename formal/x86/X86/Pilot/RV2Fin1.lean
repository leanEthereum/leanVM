module

public import X86.Pilot.RV2Mid4
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: the last level, its scalars and queries

`s156`: `skip_scalars((1 << mu) + fold_count)`; `s164`: its result tested, `grind_check(QUERY_GRINDING_BITS)`;
`s185`: its result tested, the bounds check refuted, `sample_queries(block_length, queries[last])` (`P216`). The
queries' call is taken with the ground word cleared (`WsqG`: `Sponge::sample` clears it).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

variable [AllocModel] [XHostV]

/-- `sample_queries`'s contract with the ground word cleared after a nonzero count at a power of two. -/
def WsqG (m m' : MachineData) : Prop :=
  WsqModel.Post m m' ∧
    (WsqModel.cntOf m ≠ 0 → (∃ d, WsqModel.blOf m = 2 ^ d) → X86.word m'.dmem (WsqModel.selfOf m) = 0)

omit [AllocModel] [XHostV] in
theorem shl1 : ∀ d : Fin 64, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 d.val) =
    BitVec.ofNat 64 (2 ^ d.val) := by decide +kernel

omit [AllocModel] [XHostV] in
theorem shl1' {d : Nat} (h : d < 64) : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 d) =
    BitVec.ofNat 64 (2 ^ d) := shl1 ⟨d, h⟩

omit [AllocModel] in
theorem not_of_true {E : Env} {c : SBool} (h : c.eval E = true) : (SBool.not c).eval E = false := by
  show (!c.eval E) = false; rw [h]; rfl

omit [AllocModel] in
theorem not_of_false {E : Env} {c : SBool} (h : c.eval E = false) : (SBool.not c).eval E = true := by
  show (!c.eval E) = true; rw [h]; rfl


/-- The last level's registers after its scalars: `mu`, the leaf words; `block_length`. -/
def RF2 (m : MachineData) (d : MachineData) : Prop :=
  reg d .r12 = BitVec.ofNat 64 ((wpOf m).mu (wpOf m).R) ∧ reg d .r13 = BitVec.ofNat 64 (lw (wpOf m).R) ∧
    WordsAt d.dmem (B m) [(32, BitVec.ofNat 64 ((wpOf m).bl (wpOf m).R))]

def B164 (k : Nat) (m : MachineData) (c : Cfg) (st : MachineState) : Prop :=
  ∃ x, Back k m c 164 (skS (wpOf m) (2 ^ (wpOf m).mu (wpOf m).R + WdcModel.foldAt (wpOf m).R) x)
    (fn2 (wpOf m) (wpOf m).R) (RF2 m) true st

def B185 (k : Nat) (m : MachineData) (c : Cfg) (st : MachineState) : Prop :=
  ∃ y, Back k m c 185 (gr (wpOf m) 17 y) (fn3 (wpOf m) (wpOf m).R) (RF2 m) false st

omit [AllocModel] in
theorem mu_lt {m : MachineData} (hok : OkCfg m) {l : Nat} : (wpOf m).mu l < 64 := by
  have := hok.1.2.2.2
  show nOf m - (6 + 4 * l) < 64
  omega

theorem s156 {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) (hok : OkCfg m) {c : Cfg} {st : MachineState} (hA : A156 k m c st) :
    Eventually stepX (B164 k m c) st := by
  obtain ⟨x, hA⟩ := hA
  obtain ⟨r12, rbp, rbx, hw⟩ := hA.regs
  have hwf := E1_wf hpre hA.b.ko (Host.addrOf (k + 164)).toBitVec
  have hm := E1_match hA.b (Host.addrOf (k + 164)).toBitVec
  ok_split w156_ok with k0 ax0 si0 di0 sp0 r13' ra0 ww0 rg0
  refine walk_then hp w156 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := slot_of hpre hA.b.ko hm1 ww0
  have hk1 := hm1.kept hwf
  obtain ⟨hdi1, hsp1, hdf1⟩ := callFactsF hA.b hm1 di0 sp0
  have hcs : ∀ q ∈ [Reg64.rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15],
      reg st1.data q = reg st.data q := fun q hq => reg_all hm1 k0 hq
  have hM1 := hA.mem.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [gnd_frame hpre (hf1.mono fun q h => by unfold InRange at *; omega)]; exact hA.gnd
  have hmu := mu_lt hok (l := (wpOf m).R)
  have hfc : WdcModel.foldAt (wpOf m).R ≤ 6 := by unfold WdcModel.foldAt; split <;> omega
  have h2 : 2 ^ (wpOf m).mu (wpOf m).R < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by
    have := hok.1.2.2.2; show nOf m - (6 + 4 * (wpOf m).R) < 63; omega)
  have hcnt : SkipScalars.cntOf st1.data = 2 ^ (wpOf m).mu (wpOf m).R + WdcModel.foldAt (wpOf m).R := by
    unfold SkipScalars.cntOf
    rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 si0]
    show (BinOp.apply .add .W64 (reg st.data .rbx) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
      (reg st.data .r12))).toNat = _
    rw [rbx, r12, shl1' hmu, addN, lt64 (by omega)]
    omega
  refine call_leaf hpc1 hss (sscPre hpre hM1 hg1 hdi1 hsp1 (hdf1.trans (hA.b.df.trans hpre.stk.df)))
    fun st2 hpc2 hsp2 hq => .done _ ⟨x, ?_⟩
  obtain ⟨hax, hok2, hgr, hxc, hsv⟩ := sscStep hpre hM1 hdi1 hsp1 hcnt hq
  refine ⟨hpc2, ptb_call hpre hA.b hf1 hk1 hsp1 hdf1 (hcs .r14 (by simp)) hxc (fun _ h => h) hsv hsp2, hA.run,
    by rw [hax]; exact (lift_word _ x).symm, fun e he => RVKc.skip_ne (lift_err he),
    ⟨(hsv.1 .r12 rfl).trans ((hcs .r12 (by simp)).trans r12), (hsv.1 .r13 rfl).trans ((reg_of hm1 r13').trans rbp),
      words_xt hpre rfl (words_xt hpre rfl hw hf1 fun _ => slot_xt hpre) hxc fun _ h => h⟩, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := lift_ok hy
  rw [h2]
  exact ⟨hok2 _ h1, fun _ => hgr⟩

theorem s164 {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    {m : MachineData} (hpre : Pre m) {c : Cfg} {st : MachineState} (hB4 : B164 k m c st) :
    Eventually stepX (fun st' => At189 k m c st' ∨ B185 k m c st') st := by
  obtain ⟨x, hB⟩ := hB4
  have hwf := E1_wf hpre hB.b.ko (Host.addrOf (k + 185)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 185)).toBitVec
  ok_split w164_ok with cs0 k0 hsi di0 sp0 ra0 ww0 rg0 k1 bp1 sp1 r15' mem1 rg1
  have hcall := callOk_of di0 sp0 ra0 ww0 rg0 cs0
  have herr := errAt_of bp1 sp1 (kreg k1 (by simp)) mem1 rg1
  refine walk_then hp w164 hwf (by walk_ret) hB.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl (errLeaf hpre hB hm1 herr hpc1 (not_of_false hc1.1))), trivial⟩
  obtain ⟨y, hy⟩ := back_ok hB (not_of_true hc1.1)
  obtain ⟨hMy, hgy⟩ := hB.ok y hy
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hcs1 := hm1.calleeSaved cs0
  have hM1 := hMy.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [gnd_frame hpre (hf1.mono fun q h => by unfold InRange at *; omega)]; exact hgy rfl
  have hbits : GrindCheck.bitsOf st1.data = 17 := by
    unfold GrindCheck.bitsOf; rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi]; rfl
  have hdf : st1.data.df = false := hdf1.trans (hB.b.df.trans hpre.stk.df)
  refine call_leaf hpc1 hgr (grindPre hpre hM1 hg1 hdi1 hsp1 hdf (by rw [hbits]; decide))
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨y, ?_⟩)
  obtain ⟨hax, hok2, hxc, hsv⟩ := grindStep hpre hM1 hg1 hdi1 hsp1 hdf hbits (by decide) hq
  refine ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs1 .r14 rfl) hxc (fun _ h => h) hsv hsp2,
    by rw [hB.run, hy]; rfl, by rw [hax]; exact (lift_word _ y).symm, fun e he => RVKc.grind_ne (lift_err he),
    ⟨(hsv.1 .r12 rfl).trans ((hcs1 .r12 rfl).trans hB.regs.1), (hsv.1 .r13 rfl).trans ((hcs1 .r13 rfl).trans
      hB.regs.2.1), words_xt hpre rfl (words_xt hpre rfl hB.regs.2.2 hf1 fun _ => slot_xt hpre) hxc fun _ h => h⟩,
    fun y' hy' => ?_⟩
  obtain ⟨h1, h2⟩ := lift_ok hy'
  rw [h2]
  exact ⟨(hok2 _ h1).1, fun h => absurd h (by decide)⟩

end

end X86.Pilot.RV2
