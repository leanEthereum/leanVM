module

public import X86.Pilot.RV2Mid2
public import X86.Pilot.RV2CallsE
public import X86.Code.F.Merkle_paths_ccc77754
public import X86.Code.F.Sample_527dd245
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: a level below the last, its openings

`s119`: back from `sample_queries`, its error refuted (the count is its first word), `Sponge::sample` (`P126`);
`s126`: `merkle_paths(block_length, queries, leaf_words)` (`P133`: its result in the slot).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

def smL : Label := X86.Code.F.Sample_527dd245.sym
def mpL : Label := X86.Code.F.Merkle_paths_ccc77754.sym

variable [AllocModel] [XHostV]

/-- The state after the queries and the sample. -/
abbrev zq (m : MachineData) (l : Nat) (y : WS) : WS := smp (sq (wpOf m) l y).2

/-- Back at 126 from `sample`. -/
structure P126 (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (y : WS) (q : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 126)
  b : PtB m c st
  run : runOf m = (merk (wpOf m) l (sq (wpOf m) l y).1 (zq m l y)).bind (Kl m l)
  r12 : reg st.data .r12 = BitVec.ofNat 64 ((wpOf m).qc l)
  rbp : reg st.data .rbp = q
  r13 : reg st.data .r13 = BitVec.ofNat 64 l
  r15 : reg st.data .r15 = BitVec.ofNat 64 ((wpOf m).qc l)
  rbx : reg st.data .rbx = BitVec.ofNat 64 ((wpOf m).bl l)
  words : WordsAt st.data.dmem (B m) (mW m l)
  w128 : X86.word st.data.dmem (B m + BitVec.ofNat 64 128) = BitVec.ofNat 64 (lw l)
  qb : QB m q (sq (wpOf m) l y).1 st.data.dmem
  qa : QA c q (8 * (sq (wpOf m) l y).1.length)
  len : (sq (wpOf m) l y).1.length = (wpOf m).qc l
  mem : Mem m (zq m l y).1 (zq m l y).2.1 (zq m l y).2.2 st.data.dmem
  gnd : X86.word st.data.dmem (selfOf m) = 0

def A126 (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (st : MachineState) : Prop :=
  l < (wpOf m).R ∧ ∃ y q, P126 k m c l y q st

/-- Back at 133 from `merkle_paths`: its result's tag and error word in the slot. -/
structure P133 (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (y : WS) (q : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 133)
  b : PtB m c st
  run : runOf m = (merk (wpOf m) l (sq (wpOf m) l y).1 (zq m l y)).bind (Kl m l)
  r12 : reg st.data .r12 = BitVec.ofNat 64 ((wpOf m).qc l)
  rbp : reg st.data .rbp = q
  r13 : reg st.data .r13 = BitVec.ofNat 64 l
  words : WordsAt st.data.dmem (B m) (mW m l)
  qb : QB m q (sq (wpOf m) l y).1 st.data.dmem
  qa : QA c q (8 * (sq (wpOf m) l y).1.length)
  len : (sq (wpOf m) l y).1.length = (wpOf m).qc l
  ok : ∀ x, merk (wpOf m) l (sq (wpOf m) l y).1 (zq m l y) = .ok x →
    X86.word st.data.dmem (B m + BitVec.ofNat 64 64) = 0 ∧ Mem m x.1 x.2.1 x.2.2 st.data.dmem ∧
    X86.word st.data.dmem (selfOf m) = 0
  err : ∀ e, merk (wpOf m) l (sq (wpOf m) l y).1 (zq m l y) = .error e →
    X86.word st.data.dmem (B m + BitVec.ofNat 64 64) = 1 ∧ X86.word st.data.dmem (B m + BitVec.ofNat 64 72) = e

def A133 (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (st : MachineState) : Prop :=
  l < (wpOf m).R ∧ ∃ y q, P133 k m c l y q st

theorem s119 {k : Nat} (hp : Placed code k) (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    {m : MachineData} (hpre : Pre m) (hok : OkCfg m) {c : Cfg} {l : Nat} {st : MachineState}
    (hA : A119 k m c l st) : Eventually stepX (A126 k m c l) st := by
  obtain ⟨hl, y, q, hP⟩ := hA
  have hlL : l < LOf m := by unfold LOf; exact Nat.lt_succ_of_lt hl
  obtain ⟨hq1, hq20⟩ := qc_le hpre hok hlL
  have hwf := E1_wf hpre hP.b.ko (Host.addrOf (k + 126)).toBitVec
  have hm := E1_match hP.b (Host.addrOf (k + 126)).toBitVec
  have el : ∀ {o : Nat}, o + 8 ≤ 280 → (Sym.load 0 o 8).eval (E1 m st.data (Host.addrOf (k + 126)).toBitVec) =
      X86.word st.data.dmem (B m + BitVec.ofNat 64 o) := fun ho => E1_load hpre hP.b.ko _ ho
  ok_split w119_ok with k0 bp0 sp0 r0 r15' mem0 rg0 k1 di1 bp1 sp1 r1 f1 ra1 ww1 rg1
  refine walk_then hp w119 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hc : CmpOp.apply .eq .W64 ((Sym.load 0 64 8).eval (E1 m st.data (Host.addrOf (k + 126)).toBitVec))
        (BitVec.ofNat 64 18446744073709551615) = true := hc1.1
    rw [el (by decide), hP.w64, eqN, lt64 (n := (wpOf m).qc l) (by omega), lt64 (by decide)] at hc
    simp only [decide_eq_true_eq] at hc
    omega
  · have hf1 := slot_of hpre hP.b.ko hm1 ww1
    have hk1 := hm1.kept hwf
    have hcs : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 k1 hq
    obtain ⟨hdi1, hsp1, hdf1⟩ := callFactsF hP.b hm1 di1 sp1
    have hM1 := hP.mem.slot hpre hf1 hk1
    have hdf : st1.data.df = false := hdf1.trans (hP.b.df.trans hpre.stk.df)
    refine call_leaf hpc1 hsm (smpPre hpre hM1 hdi1 hsp1 hdf) fun st2 hpc2 hsp2 hq => .done _ ⟨hl, y, q, ?_⟩
    obtain ⟨hM2, hg2, hxc, hsv⟩ := smpStep hpre hM1 hdi1 hsp1 hdf hq
    have hqb1 := hP.qb.xt hpre hf1 (fun _ => slot_xt hpre) hk1
    have w128 : WordsAt st.data.dmem (B m) [(128, BitVec.ofNat 64 (lw l))] := fun p hp => by
      rw [List.mem_singleton.mp hp]; exact hP.w128
    refine ⟨hpc2, ptb_call hpre hP.b hf1 hk1 hsp1 hdf1 (hcs .r14 (by simp)) hxc (fun _ h => h) hsv hsp2, hP.run,
      ?_, ?_, (hsv.1 .r13 rfl).trans ((hcs .r13 (by simp)).trans hP.regs.2.2.1), ?_,
      (hsv.1 .rbx rfl).trans ((hcs .rbx (by simp)).trans hP.rbx), mW_call hpre hP.regs.2.2.2 hf1 hxc fun _ h => h,
      words_xt hpre rfl (words_xt hpre rfl w128 hf1 fun _ => slot_xt hpre) hxc (fun _ h => h) (128, _)
        (List.mem_singleton_self _), hqb1.xt hpre hxc (fun _ h => h) hsv.2.1, hP.qa, hP.len, hM2, hg2⟩
    · refine (hsv.1 .r12 rfl).trans ?_
      rw [reg_of hm1 r1, el (by decide)]; exact hP.w64
    · refine (hsv.1 .rbp rfl).trans ?_
      rw [reg_of hm1 bp1, el (by decide)]; exact hP.w72
    · refine (hsv.1 .r15 rfl).trans ?_
      rw [reg_of hm1 f1, el (by decide)]; exact hP.w80

theorem s126 {k : Nat} (hp : Placed code k) (hmp : Spec (Labels.label mpL) MerklePaths.Pre MerklePaths.Post)
    {m : MachineData} (hpre : Pre m) (hok : OkCfg m) {c : Cfg} {l : Nat} {st : MachineState}
    (hA : A126 k m c l st) : Eventually stepX (A133 k m c l) st := by
  obtain ⟨hl, y, q, hP⟩ := hA
  have hlL : l < LOf m := by unfold LOf; exact Nat.lt_succ_of_lt hl
  obtain ⟨hq1, hq20⟩ := qc_le hpre hok hlL
  obtain ⟨hbl2, hbl64⟩ := bl_lt hok (Nat.le_of_lt hl)
  obtain ⟨hk64, -⟩ := k_lt hok (Nat.le_of_lt hl)
  have hwf := E1_wf hpre hP.b.ko (Host.addrOf (k + 133)).toBitVec
  have hm := E1_match hP.b (Host.addrOf (k + 133)).toBitVec
  ok_split w126_ok with cs0 k0 cx0 dx0 si0 di0 sp0 r8' r9' ra0 ww0 rg0
  refine walk_then hp w126 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := slot_of hpre hP.b.ko hm1 ww0
  have hk1 := hm1.kept hwf
  have hcs1 := hm1.calleeSaved cs0
  have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 64 := (reg_of hm1 di0).trans (eval_ptr rfl 64)
  have hsi1 : reg st1.data .rsi = selfOf m := (reg_of hm1 si0).trans hP.b.r14
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 sp0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 ((wpOf m).bl l) := (reg_of hm1 dx0).trans hP.rbx
  have hcx1 : reg st1.data .rcx = q := (reg_of hm1 cx0).trans hP.rbp
  have hr81 : reg st1.data .r8 = BitVec.ofNat 64 (sq (wpOf m) l y).1.length := by
    rw [show reg st1.data .r8 = _ from reg_of hm1 r8', hP.len]; exact hP.r15
  have hr91 : reg st1.data .r9 = BitVec.ofNat 64 (lw l) := by
    rw [show reg st1.data .r9 = _ from reg_of hm1 r9', E1_load hpre hP.b.ko _ (by decide)]; exact hP.w128
  have hM1 := hP.mem.slot hpre hf1 hk1
  have hqb1 := hP.qb.xt hpre hf1 (fun _ => slot_xt hpre) hk1
  have hdf : st1.data.df = false := hm1.df.trans (hP.b.df.trans hpre.stk.df)
  have hdx0 : reg st1.data .rdx ≠ 0 := by
    rw [hdx1]; intro h
    have := congrArg BitVec.toNat h
    rw [lt64 hbl64] at this
    simp at this
    omega
  refine call_leaf hpc1 hmp (mpPre hpre hM1 hdi1 hsi1 hsp1 hdx0 hcx1 hr81 hqb1 (by rw [hP.len]; omega))
    fun st2 hpc2 hsp2 hq => .done _ ⟨hl, y, q, ?_⟩
  obtain ⟨hok2, herr2, hg2, hxc, hsv⟩ := mpStep hpre hM1 hdi1 hsi1 hsp1 hk64 hdx1 hr91 hcx1 hr81 hqb1 hq
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [gnd_frame hpre (hf1.mono fun q h => by unfold InRange at *; omega)]; exact hP.gnd
  exact ⟨hpc2, ptb_call hpre hP.b hf1 hk1 hsp1 hm1.df (hcs1 .r14 rfl) hxc (fun _ h => h) hsv hsp2, hP.run,
    (hsv.1 .r12 rfl).trans ((hcs1 .r12 rfl).trans hP.r12), (hsv.1 .rbp rfl).trans ((hcs1 .rbp rfl).trans hP.rbp),
    (hsv.1 .r13 rfl).trans ((hcs1 .r13 rfl).trans hP.r13), mW_call hpre hP.words hf1 hxc fun _ h => h,
    hqb1.xt hpre hxc (fun _ h => h) hsv.2.1, hP.qa, hP.len,
    fun x hx => ⟨(hok2 x hx).1, (hok2 x hx).2, hg2.trans hg1⟩, herr2⟩

end

end X86.Pilot.RV2
