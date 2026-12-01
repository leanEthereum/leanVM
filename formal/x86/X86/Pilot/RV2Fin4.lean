module

public import X86.Pilot.RV2Fin3
public import X86.Code.F.Transcript_replay_sumcheck_d20929a6
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: the last level's sumcheck and the `Ok` exit

`s229`: back from `merkle_paths`, its error to the queries' `free` (`At178`), or `replay_sumcheck(3, mu)` (`P243`;
the callee keeps every registry entry, its `vOf` being zero). `s243`: its result tested, its error to the queries'
`free`, or the queries freed (`A257`). `s257`: the `Ok` exit (`At146`). Zero capacities refuted by the count.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

def rsL : Label := X86.Code.F.Transcript_replay_sumcheck_d20929a6.sym

variable [AllocModel] [XHostV]

/-- `replay_sumcheck` with its registry kept at `vOf = 0`. -/
def RsPost (m m' : MachineData) : Prop :=
  ReplaySc.Post m m' ∧ (ReplaySc.vOf m = 0 → ∀ q, live m'.dmem q = live m.dmem q)

/-- Back at 243 from `replay_sumcheck`, the queries' block still owned. -/
structure P243 (k : Nat) (m : MachineData) (c : Cfg) (x : WS) (q : BitVec 64) (qs : List (BitVec 64))
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 243)
  b : PtB m c st
  run : runOf m = rs (wpOf m) 3 ((wpOf m).mu (wpOf m).R) x
  rax : reg st.data .rax = resWord (rs (wpOf m) 3 ((wpOf m).mu (wpOf m).R) x)
  ne : ∀ e, rs (wpOf m) 3 ((wpOf m).mu (wpOf m).R) x = .error e → e ≠ 18446744073709551615#64
  rbx : reg st.data .rbx = BitVec.ofNat 64 qs.length
  rbp : reg st.data .rbp = B m + BitVec.ofNat 64 64
  w8 : X86.word st.data.dmem (B m + BitVec.ofNat 64 8) = q
  qb : QB m q qs st.data.dmem
  qa : QA c q (8 * qs.length)
  len : 0 < qs.length
  ok : ∀ z, rs (wpOf m) 3 ((wpOf m).mu (wpOf m).R) x = .ok z → Mem m z.1 z.2.1 z.2.2 st.data.dmem ∧
    X86.word st.data.dmem (selfOf m) = 0

def A243 (k : Nat) (m : MachineData) (c : Cfg) (st : MachineState) : Prop := ∃ x q qs, P243 k m c x q qs st

/-- Back at 257 from the queries' `free`. -/
structure A257 (k : Nat) (m : MachineData) (c : Cfg) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 257)
  b : PtB m c st
  rbp : reg st.data .rbp = B m + BitVec.ofNat 64 64
  fin : ∃ x, runOf m = .ok x ∧ Mem m x.1 x.2.1 x.2.2 st.data.dmem ∧ X86.word st.data.dmem (selfOf m) = 0

/-- **A point through the call slot and a callee writing in `XT` and the registry, every entry kept.** -/
theorem ptb_rs {m : MachineData} (hpre : Pre m) {c : Cfg} {st st1 st2 : MachineState} (h : PtB m c st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hsp1 : rspOf st1.data = B m) (hdf1 : st1.data.df = st.data.df) (h14 : reg st1.data .r14 = reg st.data .r14)
    (hf2 : SameOutside st1.data.dmem st2.data.dmem (fun a => XT m a ∨ InRange base size a))
    (hl : ∀ p, live st2.data.dmem p = live st1.data.dmem p) (hsv : Saved st1.data st2.data)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) :
    PtB m c st2 ∧ KeepH m st1.data.dmem st2.data.dmem := by
  obtain ⟨hw1, hfr1, hko1, hlv1, hcf1⟩ := h.slot hpre hf1 hk1
  have hK : KeepH m st1.data.dmem st2.data.dmem := ⟨fun a ha hb => hf2 a fun hX => hX.elim (fun hx => by
    have := (xt_data hpre hx).1; rw [ha] at this; exact absurd this (by decide)) hb, hl⟩
  have hf2' : SameOutside st1.data.dmem st2.data.dmem (fun a => XT m a ∨ InRange (0 : BitVec 64) 0 a ∨
      InRange base size a) := hf2.mono fun a h => h.elim .inl fun hb => .inr (.inr hb)
  exact ⟨⟨(hsv.1 .r14 rfl).trans (h14.trans h.r14), by rw [hsp2, hsp1],
    words_alloc hpre (ws_off m c) hw1 (B_ok hpre hko1).1 (q := 0) (n := 0) (fun i hi => absurd hi (by omega)) hf2',
    hsv.2.2.trans (hdf1.trans h.df), (hfr1.trans hf2).mono fun a ha => ha.elim id fun ha =>
      ha.elim (xt_fr hpre) fun hb => .inr (.inr (.inr (.inl hb))), hko1.trans hsv.2.1,
    fun a ha => (hl a).trans (hlv1 a ha), hcf1.keep hK hsv.2.1⟩, hK⟩

theorem s229 {k : Nat} (hp : Placed code k) (hrs : Spec (Labels.label rsL) ReplaySc.Pre RsPost)
    {m : MachineData} (hpre : Pre m) (hok : OkCfg m) {c : Cfg} {st : MachineState} (hA : A229 k m c st) :
    Eventually stepX (fun st' => At178 k m c st' ∨ A243 k m c st') st := by
  obtain ⟨y, q, hP⟩ := hA
  have hlL : (wpOf m).R < LOf m := Nat.lt_succ_self _
  obtain ⟨hq1, hq20⟩ := qc_le hpre hok hlL
  have hwf := E1_wf hpre hP.b.ko (Host.addrOf (k + 243)).toBitVec
  have hm : Match (E1 m st.data (Host.addrOf (k + 243)).toBitVec) S229 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hP.b.rsp.trans (eval_ptr rfl 8).symm, hP.rbp.trans (eval_ptr rfl 64).symm,
      trivial⟩ trivial trivial trivial
  have el : ∀ {o : Nat}, o + 8 ≤ 280 → (Sym.load 0 o 8).eval (E1 m st.data (Host.addrOf (k + 243)).toBitVec) =
      X86.word st.data.dmem (B m + BitVec.ofNat 64 o) := fun ho => E1_load hpre hP.b.ko _ ho
  have hz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rbx) (reg st.data .rbx)) (BitVec.ofNat 64 0)
      = false := by
    rw [andZ, eqN, hP.rbx, lt64 (n := (wpOf m).qc (wpOf m).R) (by omega), lt64 (n := 0) (by decide)]
    simp only [decide_eq_false_iff_not]
    omega
  have hlen0 : 0 < (sq (wpOf m) (wpOf m).R y).1.length := by rw [hP.len]; omega
  ok_split w229_ok with k0 cx0 dx0 si0 di0 bp0 sp0 ra0 ww0 rg0 k1 di1 bp1 sp1 r15' mem1 rg1
  refine walk_then hp w229 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- `replay_sumcheck(3, mu)`
    have hc : (!(CmpOp.apply .eq .W32 ((Sym.load 0 64 4).eval (E1 m st.data (Host.addrOf (k + 243)).toBitVec))
        (BitVec.ofNat 64 1))) = true := hc1.1
    obtain ⟨x, hx⟩ : ∃ x, merk (wpOf m) (wpOf m).R (sq (wpOf m) (wpOf m).R y).1 (sq (wpOf m) (wpOf m).R y).2 =
        .ok x := by
      cases h : merk (wpOf m) (wpOf m).R (sq (wpOf m) (wpOf m).R y).1 (sq (wpOf m) (wpOf m).R y).2 with
      | ok x => exact ⟨x, rfl⟩
      | error e => rw [tag4 hpre hP.b.ko _ (v := 1) (by decide) (hP.err e h).1] at hc; exact absurd hc (by decide)
    obtain ⟨-, hMx, hgx⟩ := hP.ok x hx
    have hf1 := slot_of hpre hP.b.ko hm1 ww0
    have hk1 := hm1.kept hwf
    obtain ⟨hdi1, hsp1, hdf1⟩ := callFactsF hP.b hm1 di0 sp0
    have hcs : ∀ q ∈ [Reg64.rax, .rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 k0 hq
    have hM1 := hMx.slot hpre hf1 hk1
    have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
      rw [gnd_frame hpre (hf1.mono fun q h => by unfold InRange at *; omega)]; exact hgx
    have hdf : st1.data.df = false := hdf1.trans (hP.b.df.trans hpre.stk.df)
    have hcx : reg st1.data .rcx = 0 := reg_of hm1 cx0
    have hcnt : ReplaySc.cntOf st1.data = 3 := by
      unfold ReplaySc.cntOf; rw [show reg st1.data .rsi = _ from reg_of hm1 si0]; rfl
    have hmu := mu_lt hok (l := (wpOf m).R)
    have hrnd : ReplaySc.rndOf st1.data = (wpOf m).mu (wpOf m).R := by
      unfold ReplaySc.rndOf
      rw [show reg st1.data .rdx = _ from reg_of hm1 dx0]
      show (reg st.data .r12).toNat = _
      rw [hP.r12, lt64 (by omega)]
    refine call_leaf hpc1 hrs (rsPre hpre hM1 hg1 hdi1 hsp1 hdf hcx (by rw [hcnt]; decide))
      fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨x, q, (sq (wpOf m) (wpOf m).R y).1, ?_⟩)
    obtain ⟨hq, hlv⟩ := hq
    have hl := hlv hcx
    obtain ⟨hax, hok2, hg2, hxc, hsv⟩ := rsStep hpre hM1 hdi1 hsp1 hcx hcnt hrnd hq hl
    obtain ⟨hb2, hK⟩ := ptb_rs hpre hP.b hf1 hk1 hsp1 hdf1 (hcs .r14 (by simp)) hxc hl hsv hsp2
    have hqb1 := hP.qb.xt hpre hf1 (fun _ => slot_xt hpre) hk1
    have h8 : WordsAt st.data.dmem (B m) [(8, q)] := fun p hp => by rw [List.mem_singleton.mp hp]; exact hP.w8
    have hxc' : SameOutside st1.data.dmem st2.data.dmem (fun a => XT m a ∨ InRange (0 : BitVec 64) 0 a ∨
        InRange base size a) := hxc.mono fun a h => h.elim .inl fun hb => .inr (.inr hb)
    refine ⟨hpc2, hb2, by rw [hP.run, hx]; rfl, by rw [hax]; exact (lift_word _ x).symm,
      fun e he => RVKc.rs_ne (lift_err he), (hsv.1 .rbx rfl).trans ((hcs .rbx (by simp)).trans (by
        rw [hP.rbx, hP.len])), (hsv.1 .rbp rfl).trans ((reg_of hm1 bp0).trans (eval_ptr rfl 64)),
      words_alloc hpre rfl (words_xt hpre rfl h8 hf1 fun _ => slot_xt hpre) (B_ok hpre (hP.b.ko.trans hk1)).1
        (q := 0) (n := 0) (fun i hi => absurd hi (by omega)) hxc' (8, q) (List.mem_singleton_self _),
      hqb1.keep hK hsv.2.1, hP.qa, hlen0, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := lift_ok hz
    rw [h2]
    exact ⟨hok2 _ h1, hg2⟩
  · -- the openings' error: the queries' `free`, then the exit
    have hc : (!(CmpOp.apply .eq .W32 ((Sym.load 0 64 4).eval (E1 m st.data (Host.addrOf (k + 243)).toBitVec))
        (BitVec.ofNat 64 1))) = false := hc1.2.1
    obtain ⟨e, he⟩ : ∃ e, merk (wpOf m) (wpOf m).R (sq (wpOf m) (wpOf m).R y).1 (sq (wpOf m) (wpOf m).R y).2 =
        .error e := by
      cases h : merk (wpOf m) (wpOf m).R (sq (wpOf m) (wpOf m).R y).1 (sq (wpOf m) (wpOf m).R y).2 with
      | ok z => rw [tag4 hpre hP.b.ko _ (v := 0) (by decide) (hP.ok z h).1] at hc; exact absurd hc (by decide)
      | error e => exact ⟨e, rfl⟩
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem1
    refine .done _ (.inl ⟨hpc1, hP.b.same hd (reg_all hm1 k1 (q := .r14) (by simp))
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) hm1.df, ⟨q, (sq (wpOf m) (wpOf m).R y).1, ?_,
      by rw [hd]; exact hP.qb, hP.qa, hlen0⟩, e, ?_, by rw [hP.run, he]; rfl⟩)
    · rw [show reg st1.data .rdi = _ from reg_of hm1 di1, el (by decide)]; exact hP.w8
    · rw [show reg st1.data .rbp = _ from reg_of hm1 bp1, el (by decide)]; exact (hP.err e he).2
  · have hc : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rbx) (reg st.data .rbx))
        (BitVec.ofNat 64 0))) = false := hc1.1
    rw [hz] at hc
    exact absurd hc (by decide)

theorem s243 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {c : Cfg} {st : MachineState} (hA : A243 k m c st) :
    Eventually stepX (fun st' => At178 k m c st' ∨ A257 k m c st') st := by
  obtain ⟨x, q, qs, hP⟩ := hA
  have hwf := E1_wf hpre hP.b.ko (Host.addrOf (k + 257)).toBitVec
  have hm : Match (E1 m st.data (Host.addrOf (k + 257)).toBitVec) S243 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hP.b.rsp.trans (eval_ptr rfl 8).symm, hP.rbp.trans (eval_ptr rfl 64).symm,
      trivial⟩ trivial trivial trivial
  have el : ∀ {o : Nat}, o + 8 ≤ 280 → (Sym.load 0 o 8).eval (E1 m st.data (Host.addrOf (k + 257)).toBitVec) =
      X86.word st.data.dmem (B m + BitVec.ofNat 64 o) := fun ho => E1_load hpre hP.b.ko _ ho
  have hlq : qs.length < 2 ^ 64 := by have := hP.qb.nw; unfold NoWrap at this; omega
  have hz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rbx) (reg st.data .rbx)) (BitVec.ofNat 64 0)
      = false := by
    rw [andZ, eqN, hP.rbx, lt64 hlq, lt64 (n := 0) (by decide)]
    simp only [decide_eq_false_iff_not]
    have := hP.len
    omega
  ok_split w243_ok with k0 di0 bp0 sp0 mem0 rg0 k1 di1 bp1 sp1 ra1 ww1 rg1 k2 di2 bp2 sp2 r15' mem2 rg2
  refine walk_then hp w243 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    trivial⟩
  · exact absurd (hz.symm.trans hc1.1) (by decide)
  · -- `Ok`: the queries' `free`
    have hc : CmpOp.apply .eq .W64 (reg st.data .rax) (BitVec.ofNat 64 18446744073709551615) = true := hc1.2.1
    obtain ⟨z, hz'⟩ : ∃ z, rs (wpOf m) 3 ((wpOf m).mu (wpOf m).R) x = .ok z := by
      cases h : rs (wpOf m) 3 ((wpOf m).mu (wpOf m).R) x with
      | ok z => exact ⟨z, rfl⟩
      | error e =>
        rw [hP.rax, h] at hc
        have := hP.ne e h
        simp only [resWord, CmpOp.apply, low_W64, beq_iff_eq] at hc
        exact absurd hc this
    obtain ⟨hMz, hgz⟩ := hP.ok z hz'
    have hf1 := slot_of hpre hP.b.ko hm1 ww1
    have hk1 := hm1.kept hwf
    obtain ⟨hw1, hfr1, hko1, hlv1, hcf1⟩ := hP.b.slot hpre hf1 hk1
    have hqb1 := hP.qb.xt hpre hf1 (fun _ => slot_xt hpre) hk1
    have hcs : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 k1 hq
    have hdi1 : reg st1.data .rdi = q := by
      rw [show reg st1.data .rdi = _ from reg_of hm1 di1, el (by decide)]; exact hP.w8
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 sp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdf1 : st1.data.df = false := hm1.df.trans (hP.b.df.trans hpre.stk.df)
    have hM1 := hMz.slot hpre hf1 hk1
    have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
      rw [gnd_frame hpre (hf1.mono fun q h => by unfold InRange at *; omega)]; exact hgz
    refine call_leaf hpc1 hfree (freePre hpre hsp1 hko1 hdf1 hqb1 hdi1 hP.len) fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hw2, hfr2, hko2, hlv2, hcf2, hsv2, hdf2, hself⟩ :=
      freeAfter hpre hsp1 hw1 hfr1 hko1 hlv1 hcf1 hqb1 hP.qa hP.len hdi1 hq
    have hgw : X86.word st2.data.dmem (selfOf m) = X86.word st1.data.dmem (selfOf m) := by
      have := word_congr (d := st1.data.dmem) (d' := st2.data.dmem) (a := selfOf m + BitVec.ofNat 64 0)
        fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hself _ (by omega)
      rwa [add_ofNat_zero] at this
    exact .done _ (.inr ⟨hpc2, ⟨(hsv2 .r14 rfl).trans ((hcs .r14 (by simp)).trans hP.b.r14), by rw [hsp2, hsp1],
      hw2,
      hdf2.trans (hm1.df.trans hP.b.df), hfr2, hko2, hlv2, hcf2⟩,
      (hsv2 .rbp rfl).trans ((reg_of hm1 bp1).trans (eval_ptr rfl 64)),
      z, by rw [hP.run, hz'], hM1.self hself hfr2 hko2 hlv2, by rw [hgw]; exact hg1⟩)
  · -- the sumcheck's error: the queries' `free`, then the exit
    have hc : CmpOp.apply .eq .W64 (reg st.data .rax) (BitVec.ofNat 64 18446744073709551615) = false := hc1.2.1
    obtain ⟨e, he⟩ : ∃ e, rs (wpOf m) 3 ((wpOf m).mu (wpOf m).R) x = .error e := by
      cases h : rs (wpOf m) 3 ((wpOf m).mu (wpOf m).R) x with
      | ok z =>
        rw [hP.rax, h, show resWord (Except.ok z : Res) = 18446744073709551615#64 from rfl, ok_word] at hc
        exact absurd hc (by decide)
      | error e => exact ⟨e, rfl⟩
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem2
    refine .done _ (.inl ⟨hpc1, hP.b.same hd (reg_all hm1 k2 (q := .r14) (by simp))
      ((reg_of hm1 sp2).trans (eval_ptr rfl 8)) hm1.df, ⟨q, qs, ?_, by rw [hd]; exact hP.qb, hP.qa, hP.len⟩, e, ?_,
      by rw [hP.run, he]⟩)
    · rw [show reg st1.data .rdi = _ from reg_of hm1 di2, el (by decide)]; exact hP.w8
    · rw [show reg st1.data .rbp = _ from reg_of hm1 bp2]
      show reg st.data .rax = e
      rw [hP.rax, he]
      rfl
  · have hc : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rbx) (reg st.data .rbx))
        (BitVec.ofNat 64 0))) = false := hc1.1
    rw [hz] at hc
    exact absurd hc (by decide)

theorem s257 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {c : Cfg} {st : MachineState}
    (hA : A257 k m c st) : Eventually stepX (At146 k m c) st := by
  have hwf := E1_wf hpre hA.b.ko 0
  have hm : Match (E1 m st.data 0) S257 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.b.rsp.trans (eval_ptr rfl 8).symm, hA.rbp.trans (eval_ptr rfl 64).symm,
      trivial⟩ trivial trivial trivial
  ok_split w257_ok with k0 bp0 sp0 mem0 rg0
  refine walk_then hp w257 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem0
  obtain ⟨x, hrun, hM, hg⟩ := hA.fin
  exact .done _ ⟨hpc1, hA.b.same hd (reg_all hm1 k0 (q := .r14) (by simp)) ((reg_of hm1 sp0).trans (eval_ptr rfl 8))
    hm1.df, x, hrun, by rw [hd]; exact hM, by rw [hd]; exact hg⟩

end

end X86.Pilot.RV2
