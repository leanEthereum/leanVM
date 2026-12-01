module

public import X86.Pilot.RV2S44
public import X86.Pilot.GrowAmortized
public import X86.Code.F.Next_scalar_de082897
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: a level below the last, its OOD and query grinds

From back at 88 (`skip_scalars(2 + fold_count)`): `s88` `grind_check(OOD_GRINDING_BITS)`, `s93` `skip_samples(mu)`,
`s98` `next_scalar` into the results' slot (`BackN`: its tag word and error there), `s102` its tag tested, then
`grind_check(QUERY_GRINDING_BITS)` (`B107`).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

/-! ## Decided facts, assembled -/

theorem kreg {S : SState} {qs : List Reg64} (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) :
    S.reg q = some (.reg q) :=
  beq_iff_eq.mp (List.all_eq_true.mp h q hq)

theorem errAt_of {S : SState} (h1 : S.reg .rbp = some (.reg .rax)) (h2 : S.reg .rsp = some (.ptr 0 8))
    (h3 : S.reg .r14 = some (.reg .r14)) (h4 : S.mem = []) (h5 : S.regions = [280]) : errAt S = true := by
  unfold errAt; rw [h1, h2, h3, h4, h5] <;> decide

theorem callOk_of {S : SState} (h1 : S.reg .rdi = some (.reg .r14)) (h2 : S.reg .rsp = some (.ptr 0 0))
    (h3 : loadSym S.mem 0 0 8 = .retAddr) (h4 : writesWithin S [(0, 0, 8)] = true) (h5 : S.regions = [280])
    (h6 : csOk S = true) : callOk S = true := by
  unfold callOk; rw [h1, h2, h3, h4, h5, h6] <;> decide

def nsL : Label := X86.Code.F.Next_scalar_de082897.sym

variable [AllocModel] [XHostV]

/-- The next level, after this one. -/
abbrev Kl (m : MachineData) (l : Nat) : WS → Res := levels (wpOf m) ((wpOf m).R - l) (l + 1)

/-- **Back from `next_scalar`** into the results' slot: its tag word, the error word or the state. -/
structure BackN (k : Nat) (m : MachineData) (c : Cfg) (i : Nat) (r : Res) (K : WS → Res) (R : MachineData → Prop)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  b : PtB m c st
  run : runOf m = r.bind K
  regs : R st.data
  ok : ∀ x, r = .ok x → X86.word st.data.dmem (B m + BitVec.ofNat 64 64) = 0 ∧
    Mem m x.1 x.2.1 x.2.2 st.data.dmem ∧ X86.word st.data.dmem (selfOf m) = 0
  err : ∀ e, r = .error e → X86.word st.data.dmem (B m + BitVec.ofNat 64 64) = 1 ∧
    X86.word st.data.dmem (B m + BitVec.ofNat 64 72) = e

def B93 (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (st : MachineState) : Prop :=
  l < (wpOf m).R ∧ ∃ y, Back k m c 93 (gr (wpOf m) 15 y) (md3 (wpOf m) l (Kl m l)) (RM m l) false st

def A98 (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (st : MachineState) : Prop :=
  l < (wpOf m).R ∧ ∃ y, At k m c 98 y (fun z => (ns (wpOf m) z).bind (md4 (wpOf m) l (Kl m l))) (RM m l) st

/-- `RM`, RBX the results' slot. -/
def RMb (m : MachineData) (l : Nat) (d : MachineData) : Prop := RM m l d ∧ reg d .rbx = B m + BitVec.ofNat 64 64

def B102 (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (st : MachineState) : Prop :=
  l < (wpOf m).R ∧ ∃ y, BackN k m c 102 (ns (wpOf m) y) (md4 (wpOf m) l (Kl m l)) (RMb m l) st

def B107 (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (st : MachineState) : Prop :=
  l < (wpOf m).R ∧ ∃ y, Back k m c 107 (gr (wpOf m) 17 y) (md5 (wpOf m) l (Kl m l)) (RMb m l) false st

omit [AllocModel] in
theorem RM.call {m : MachineData} {l : Nat} {d d1 d2 : MachineData} (h : RM m l d)
    (h12 : reg d1 .r12 = reg d .r12) (hbp : reg d1 .rbp = reg d .rbp) (h13 : reg d1 .r13 = reg d .r13)
    (hsv : ∀ r, calleeSaved r = true → reg d2 r = reg d1 r)
    (hw : WordsAt d2.dmem (B m) (mW m l)) : RM m l d2 :=
  ⟨(hsv .r12 rfl).trans (h12.trans h.1), (hsv .rbp rfl).trans (hbp.trans h.2.1),
    (hsv .r13 rfl).trans (h13.trans h.2.2.1), hw⟩

theorem mW_call {m : MachineData} (hpre : Pre m) {l : Nat} {d d1 d2 : DataMem} (hw : WordsAt d (B m) (mW m l))
    (hf1 : SameOutside d d1 (InRange (B m) 8)) {X : BitVec 64 → Prop} (hf2 : SameOutside d1 d2 X)
    (hX : ∀ q, X q → XT m q) : WordsAt d2 (B m) (mW m l) :=
  words_xt hpre (mW_off m l) (words_xt hpre (mW_off m l) hw hf1 fun _ => slot_xt hpre) hf2 hX

/-- `next_scalar`'s tag, four bytes of a word zero or one. -/
theorem tag4 {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64)
    {v : Nat} (hv : v < 2) (h : X86.word d.dmem (B m + BitVec.ofNat 64 64) = BitVec.ofNat 64 v) :
    CmpOp.apply .eq .W32 ((Sym.load 0 64 4).eval (E1 m d ret)) (BitVec.ofNat 64 1) = decide (v = 1) := by
  rw [show (Sym.load 0 64 4).eval (E1 m d ret) = _ from load_eqN (r := 0) rfl (B_ok hpre hk).1 (by decide),
    GrowAmortized.wordN4 ((B_ok hpre hk).1.shift (by decide)) hv h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

omit [AllocModel] in
theorem mu_pos {m : MachineData} (hok : OkCfg m) {l : Nat} (hl : l < (wpOf m).R) : (wpOf m).mu l ≠ 0 := by
  have := hok.1.2.2.2
  show nOf m - (6 + 4 * l) ≠ 0
  have : l < (nOf m - 8) / 4 := hl
  omega

theorem s88 {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    {m : MachineData} (hpre : Pre m) {c : Cfg} {l : Nat} {st : MachineState} (hB8 : B88 k m c l st) :
    Eventually stepX (fun st' => At189 k m c st' ∨ B93 k m c l st') st := by
  obtain ⟨hl, x, hB⟩ := hB8
  have hwf := E1_wf hpre hB.b.ko (Host.addrOf (k + 93)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 93)).toBitVec
  ok_split w88_ok with k0 bp0 sp0 r15' mem0 rg0 cs1 k1 hsi di1 sp1 ra1 ww1 rg1
  have herr := errAt_of bp0 sp0 (kreg k0 (by simp)) mem0 rg0
  have hcall := callOk_of di1 sp1 ra1 ww1 rg1 cs1
  refine walk_then hp w88 hwf (by walk_ret) hB.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ =>
    .done _ (.inl (errLeaf hpre hB hm1 herr hpc1 hc1.1)), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  obtain ⟨y, hy⟩ := back_ok hB hc1.1
  obtain ⟨hMy, hgy⟩ := hB.ok y hy
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hcs1 := hm1.calleeSaved cs1
  have hM1 := hMy.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [gnd_frame hpre (hf1.mono fun q h => by unfold InRange at *; omega)]; exact hgy rfl
  have hbits : GrindCheck.bitsOf st1.data = 15 := by
    unfold GrindCheck.bitsOf; rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi]; rfl
  have hdf : st1.data.df = false := hdf1.trans (hB.b.df.trans hpre.stk.df)
  refine call_leaf hpc1 hgr (grindPre hpre hM1 hg1 hdi1 hsp1 hdf (by rw [hbits]; decide))
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨hl, y, ?_⟩)
  obtain ⟨hax, hok2, hxc, hsv⟩ := grindStep hpre hM1 hg1 hdi1 hsp1 hdf hbits (by decide) hq
  refine ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs1 .r14 rfl) hxc (fun _ h => h) hsv hsp2,
    by rw [hB.run, hy]; rfl, by rw [hax]; exact (lift_word _ y).symm, fun e he => RVKc.grind_ne (lift_err he),
    hB.regs.call (hcs1 .r12 rfl) (hcs1 .rbp rfl) (hcs1 .r13 rfl) hsv.1
      (mW_call hpre hB.regs.2.2.2 hf1 hxc fun _ h => h), fun y' hy' => ?_⟩
  obtain ⟨h1, h2⟩ := lift_ok hy'
  rw [h2]
  exact ⟨(hok2 _ h1).1, fun h => absurd h (by decide)⟩

theorem s93 {k : Nat} (hp : Placed code k) (hsk : Spec (Labels.label sksL) SkipSamples.Pre RVSkipS.Post2)
    {m : MachineData} (hpre : Pre m) (hok : OkCfg m) {c : Cfg} {l : Nat} {st : MachineState} (hB9 : B93 k m c l st) :
    Eventually stepX (fun st' => At189 k m c st' ∨ A98 k m c l st') st := by
  obtain ⟨hl, y, hB⟩ := hB9
  have hwf := E1_wf hpre hB.b.ko (Host.addrOf (k + 98)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 98)).toBitVec
  ok_split w93_ok with k0 bp0 sp0 mem0 rg0 cs1 k1 hsi di1 sp1 ra1 ww1 rg1
  have herr := errAt_of bp0 sp0 (kreg k0 (by simp)) mem0 rg0
  have hcall := callOk_of di1 sp1 ra1 ww1 rg1 cs1
  refine walk_then hp w93 hwf (by walk_ret) hB.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ =>
    .done _ (.inl (errLeaf hpre hB hm1 herr hpc1 hc1.1)), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  obtain ⟨y', hy'⟩ := back_ok hB hc1.1
  obtain ⟨hMy, -⟩ := hB.ok y' hy'
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hcs1 := hm1.calleeSaved cs1
  have hM1 := hMy.slot hpre hf1 hk1
  have hmu := mu_pos hok hl
  have hc : SkipSamples.cntOf st1.data = (wpOf m).mu l := by
    unfold SkipSamples.cntOf
    rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi]
    show (reg st.data .r12).toNat = _
    rw [hB.regs.1, lt64 (n := (wpOf m).mu l) (by have := hok.1.2.2.2; show nOf m - (6 + 4 * l) < 2 ^ 64; omega)]
  refine call_leaf hpc1 hsk (sksPre hpre hM1 hdi1 hsp1 (hdf1.trans (hB.b.df.trans hpre.stk.df)))
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨hl, sks ((wpOf m).mu l) y', ?_⟩)
  obtain ⟨hM2, hg2, hxc, hsv⟩ := sksStep hpre hM1 hdi1 hsp1 hc hmu hq
  exact ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs1 .r14 rfl) hxc (fun _ h => h) hsv hsp2,
    by rw [hB.run, hy']; rfl, hB.regs.call (hcs1 .r12 rfl) (hcs1 .rbp rfl) (hcs1 .r13 rfl) hsv.1
      (mW_call hpre hB.regs.2.2.2 hf1 hxc fun _ h => h), hM2, hg2⟩

theorem s98 {k : Nat} (hp : Placed code k) (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post)
    {m : MachineData} (hpre : Pre m) {c : Cfg} {l : Nat} {st : MachineState} (hA9 : A98 k m c l st) :
    Eventually stepX (B102 k m c l) st := by
  obtain ⟨hl, y, hA⟩ := hA9
  have hwf := E1_wf hpre hA.b.ko (Host.addrOf (k + 102)).toBitVec
  have hm := E1_match hA.b (Host.addrOf (k + 102)).toBitVec
  ok_split w98_ok with k0 bx0 si0 di0 sp0 ra0 ww0 rg0
  refine walk_then hp w98 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := slot_of hpre hA.b.ko hm1 ww0
  have hk1 := hm1.kept hwf
  have hcs : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      reg st1.data q = reg st.data q := fun q hq => reg_all hm1 k0 hq
  have hsi1 : reg st1.data .rsi = selfOf m := (reg_of hm1 si0).trans hA.b.r14
  have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 64 := (reg_of hm1 di0).trans (eval_ptr rfl 64)
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 sp0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hM1 := hA.mem.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [gnd_frame hpre (hf1.mono fun q h => by unfold InRange at *; omega)]; exact hA.gnd
  have hdf : st1.data.df = false := hm1.df.trans (hA.b.df.trans hpre.stk.df)
  refine call_leaf hpc1 hns (nsPre hpre hM1 hg1 hsi1 hdi1 hsp1 hdf) fun st2 hpc2 hsp2 hq => .done _ ⟨hl, y, ?_⟩
  obtain ⟨hin, hout, hg2, hxc, hsv⟩ := nsStep hpre hM1 hg1 hsi1 hdi1 hsp1 hq
  refine ⟨hpc2, ptb_call hpre hA.b hf1 hk1 hsp1 hm1.df (hcs .r14 (by simp)) hxc (fun _ h => h) hsv hsp2, hA.run,
    ⟨hA.regs.call (hcs .r12 (by simp)) (hcs .rbp (by simp)) (hcs .r13 (by simp)) hsv.1
      (mW_call hpre hA.regs.2.2.2 hf1 hxc fun _ h => h), (hsv.1 .rbx rfl).trans ((reg_of hm1 bx0).trans
      (eval_ptr rfl 64))⟩, fun x hx => ?_, fun e he => ?_⟩
  · by_cases ho : y.2.1 < lenN m
    · obtain ⟨h0, hns', hM2⟩ := hin ho
      have : ns (wpOf m) y = .ok (absorb y.1 (RVKc.c0 (zOf m) y.2.1) (RVKc.c1 (zOf m) y.2.1) 1, y.2.1 + 1, y.2.2) := by
        unfold ns lift; rw [show (wpOf m).z = zOf m from rfl, hns']
      rw [this] at hx
      cases hx
      exact ⟨h0, hM2, hg2⟩
    · obtain ⟨-, -, hns'⟩ := hout (by omega)
      have : ns (wpOf m) y = .error 2 := by unfold ns lift; rw [show (wpOf m).z = zOf m from rfl, hns']
      rw [this] at hx
      cases hx
  · by_cases ho : y.2.1 < lenN m
    · obtain ⟨-, hns', -⟩ := hin ho
      have : ns (wpOf m) y = .ok (absorb y.1 (RVKc.c0 (zOf m) y.2.1) (RVKc.c1 (zOf m) y.2.1) 1, y.2.1 + 1, y.2.2) := by
        unfold ns lift; rw [show (wpOf m).z = zOf m from rfl, hns']
      rw [this] at he
      cases he
    · obtain ⟨h1, h2, hns'⟩ := hout (by omega)
      have : ns (wpOf m) y = .error 2 := by unfold ns lift; rw [show (wpOf m).z = zOf m from rfl, hns']
      rw [this] at he
      cases he
      refine ⟨h1, ?_⟩
      rw [show B m + BitVec.ofNat 64 72 = B m + BitVec.ofNat 64 64 + BitVec.ofNat 64 8 by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact h2

theorem s102 {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    {m : MachineData} (hpre : Pre m) {c : Cfg} {l : Nat} {st : MachineState} (hB1 : B102 k m c l st) :
    Eventually stepX (fun st' => At189 k m c st' ∨ B107 k m c l st') st := by
  obtain ⟨hl, y, hB⟩ := hB1
  have hwf := E1_wf hpre hB.b.ko (Host.addrOf (k + 107)).toBitVec
  have hm : Match (E1 m st.data (Host.addrOf (k + 107)).toBitVec) S102 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hB.regs.2.trans (eval_ptr rfl 64).symm, hB.b.rsp.trans (eval_ptr rfl 8).symm,
      trivial⟩ trivial trivial trivial
  ok_split w102_ok with k0 bx0 bp0 sp0 r15' mem0 rg0 k1 bx1 hsi di1 sp1 ra1 ww1 rg1
  refine walk_then hp w102 hwf (by walk_ret) hB.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hc : CmpOp.apply .eq .W32 ((Sym.load 0 64 4).eval (E1 m st.data (Host.addrOf (k + 107)).toBitVec))
        (BitVec.ofNat 64 1) = true := hc1.1
    obtain ⟨e, he⟩ : ∃ e, ns (wpOf m) y = .error e := by
      cases h : ns (wpOf m) y with
      | ok z => rw [tag4 hpre hB.b.ko _ (v := 0) (by decide) (hB.ok z h).1] at hc; exact absurd hc (by decide)
      | error e => exact ⟨e, rfl⟩
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem0
    refine .done _ (.inl ⟨hpc1, hB.b.same hd (reg_all hm1 k0 (q := .r14) (by simp))
      ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) hm1.df, e, ?_, by rw [hB.run, he]; rfl⟩)
    rw [show reg st1.data .rbp = _ from reg_of hm1 bp0, E1_load hpre hB.b.ko _ (by decide)]
    exact (hB.err e he).2
  · have hc : CmpOp.apply .eq .W32 ((Sym.load 0 64 4).eval (E1 m st.data (Host.addrOf (k + 107)).toBitVec))
        (BitVec.ofNat 64 1) = false := hc1.1
    obtain ⟨z, hz⟩ : ∃ z, ns (wpOf m) y = .ok z := by
      cases h : ns (wpOf m) y with
      | ok z => exact ⟨z, rfl⟩
      | error e => rw [tag4 hpre hB.b.ko _ (v := 1) (by decide) (hB.err e h).1] at hc; exact absurd hc (by decide)
    obtain ⟨-, hMz, hgz⟩ := hB.ok z hz
    have hf1 := slot_of hpre hB.b.ko hm1 ww1
    have hk1 := hm1.kept hwf
    obtain ⟨hdi1, hsp1, hdf1⟩ := callFactsF hB.b hm1 di1 sp1
    have hcs : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 k1 hq
    have hM1 := hMz.slot hpre hf1 hk1
    have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
      rw [gnd_frame hpre (hf1.mono fun q h => by unfold InRange at *; omega)]; exact hgz
    have hbits : GrindCheck.bitsOf st1.data = 17 := by
      unfold GrindCheck.bitsOf; rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi]; rfl
    have hdf : st1.data.df = false := hdf1.trans (hB.b.df.trans hpre.stk.df)
    refine call_leaf hpc1 hgr (grindPre hpre hM1 hg1 hdi1 hsp1 hdf (by rw [hbits]; decide))
      fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨hl, z, ?_⟩)
    obtain ⟨hax, hok2, hxc, hsv⟩ := grindStep hpre hM1 hg1 hdi1 hsp1 hdf hbits (by decide) hq
    refine ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs .r14 (by simp)) hxc (fun _ h => h) hsv hsp2,
      by rw [hB.run, hz]; rfl, by rw [hax]; exact (lift_word _ z).symm, fun e he => RVKc.grind_ne (lift_err he),
      ⟨hB.regs.1.call (hcs .r12 (by simp)) (hcs .rbp (by simp)) (hcs .r13 (by simp)) hsv.1
        (mW_call hpre hB.regs.1.2.2.2 hf1 hxc fun _ h => h), (hsv.1 .rbx rfl).trans ((reg_of hm1 bx1).trans
        (eval_ptr rfl 64))⟩, fun y' hy' => ?_⟩
    obtain ⟨h1, h2⟩ := lift_ok hy'
    rw [h2]
    exact ⟨(hok2 _ h1).1, fun h => absurd h (by decide)⟩

end

end X86.Pilot.RV2
