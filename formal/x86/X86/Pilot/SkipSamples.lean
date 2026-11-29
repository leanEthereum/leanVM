module

public import X86.Pilot.SpongeModel
public import X86.Code.F.Skip_samples
public meta import X86.Code.F.Skip_samples
public meta import X86.Sym

/-!
# Pilot: `verifier::transcript::Transcript::skip_samples`, a loop around `Sponge::sample`

`skip_samples(&mut self, count)` (`crates/verifier/src/transcript.rs`): `count` samples, their challenges dropped. The
sponge sits at the transcript's start (RDI), the count in RSI. The contract is the model's: the sponge afterwards is
`Sponge.skip count` of the one before (`SpongeModel.sample_spec` at each call).
-/

namespace X86.Pilot.SkipSamples

open X86.Sym X86.Model.Keccak X86.Model.Sponge X86.Code.F.Skip_samples
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.Duplex (selfOf nOf)
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr sample_spec)

@[expose] public section

def smpL : Label := "_RNvMNtCskJOmfFTGJj7_8verifier10transcriptNtB2_6Sponge6sample"

/-- The stack from `sample`'s return address up (region 0): that slot, the pushes, the return address. -/
def S0 : SState := init [40] [(.rsp, .ptr 0 32)]
def SL : SState := init [40] [(.rsp, .ptr 0 8)]

sym_walk wA := run code jumps [8] 0 S0
sym_walk wL := run code jumps [8] 8 SL
sym_walk wR := run code jumps [8] 11 SL

def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 40) && csOk wA.S0 && wA.S0.mem == [] &&
    wA.S1.reg .rsp == some (.ptr 0 8) && wA.S1.reg .rbx == some (.reg .rsi) && wA.S1.reg .r14 == some (.reg .rdi) &&
    kept4.all (fun q => wA.S1.reg q == some (.reg q)) && loadSym wA.S1.mem 0 16 8 == .reg .rbx &&
    loadSym wA.S1.mem 0 24 8 == .reg .r14 && writesWithin wA.S1 [(0, 8, 32)] && wA.S1.regions == [40]) = true := by
  decide +kernel

theorem wL_ok : (wL.S0.reg .rdi == some (.reg .r14) && wL.S0.reg .rsp == some (.ptr 0 0) &&
    wL.S0.reg .rbx == some (.reg .rbx) && wL.S0.reg .r14 == some (.reg .r14) &&
    kept4.all (fun q => wL.S0.reg q == some (.reg q)) && writesWithin wL.S0 [(0, 0, 8)] &&
    wL.S0.regions == [40]) = true := by decide +kernel

theorem wR_ok : (wR.S0.reg .rsp == some (.ptr 0 8) && wR.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    wR.S0.reg .r14 == some (.reg .r14) && kept4.all (fun q => wR.S0.reg q == some (.reg q)) && wR.S0.mem == [] &&
    wR.S1.reg .rsp == some (.ptr 0 40) && wR.S1.reg .rbx == some (.load 0 16 8) &&
    wR.S1.reg .r14 == some (.load 0 24 8) && kept4.all (fun q => wR.S1.reg q == some (.reg q)) &&
    wR.S1.mem == []) = true := by decide +kernel

theorem kept4_cs : ∀ r ∈ kept4, calleeSaved r = true := by
  intro r hr
  simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

def cntOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
/-- The stack `sample` and the pushes use, 968 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 968
/-- `sample`'s return address slot. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 32

theorem b_eq (m : MachineData) : B m = F m + BitVec.ofNat 64 936 := by
  unfold B F
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem b_add (m : MachineData) : B m + BitVec.ofNat 64 32 = rspOf m := BitVec.sub_add_cancel _ _

section
variable [Host]

/-- The precondition: `sample`'s at each call: at most four scalars pending; `self` and the stack data memory, apart, not
wrapping; the stack aligned and DF clear, as at a call; `keccak_f`'s tables apart from both. -/
structure Pre (m : MachineData) : Prop where
  n4 : nOf m ≤ 4
  sMap : Mapped m.dmem (selfOf m) 328
  sNw : NoWrap (selfOf m) 328
  sp : 968 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 976
  fNw : NoWrap (F m) 976
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sF : Apart (selfOf m) 328 (F m) 976
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 976
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 976
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 976
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  rcS : Apart (tbl rcL) 192 (selfOf m) 328
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 328
  piS : Apart (tbl piL) 200 (selfOf m) 328

/-- The postcondition: the sponge `count` samples on; every byte but `self`'s and the stack's as it was; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  spongeOf m'.dmem (selfOf m) = skip (cntOf m) (spongeOf m.dmem (selfOf m)) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m) 328 p ∨ InRange (F m) 968 p) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What `self`, the stack and the tables keep between calls. -/
def Fr (m : MachineData) (d : DataMem) : Prop :=
  SameOutside m.dmem d (fun p => InRange (selfOf m) 328 p ∨ InRange (F m) 968 p)

/-- At the loop's head, `t` samples done. -/
structure LHead (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 8)
  lt : t < cntOf m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (cntOf m - t)
  r14 : st.data.regs.get64 .r14 = selfOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  sbx : word st.data.dmem (B m + BitVec.ofNat 64 16) = m.regs.get64 .rbx
  s14 : word st.data.dmem (B m + BitVec.ofNat 64 24) = m.regs.get64 .r14
  ret : word st.data.dmem (B m + BitVec.ofNat 64 32) = word m.dmem (rspOf m)
  cs : ∀ r ∈ kept4, st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  frame : Fr m st.data.dmem
  kept : Kept m.dmem st.data.dmem
  sp : spongeOf st.data.dmem (selfOf m) = skip t (spongeOf m.dmem (selfOf m))

theorem fb_nat {m : MachineData} (hpre : Pre m) :
    (F m).toNat = (rspOf m).toNat - 968 ∧ (B m).toNat = (rspOf m).toNat - 32 := by
  have h := hpre.sp
  constructor
  · unfold F
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · unfold B
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- The tables keep their bytes through a frame of `self`, the stack and `sample`'s return slot. -/
theorem tables {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (fun p => InRange (selfOf m) 328 p ∨ InRange (F m) 968 p)) :
    BytesAt d (tbl rcL) rcBytes ∧ BytesAt d (tbl rhoL) rhoBytes ∧ BytesAt d (tbl piL) piBytes := by
  have s0 := hpre.sNw; have f0 := hpre.fNw; have r0 := hpre.rcNw; have rh0 := hpre.rhoNw; have pi0 := hpre.piNw
  have rF := hpre.rcF; have rhF := hpre.rhoF; have piF := hpre.piF
  have rS := hpre.rcS; have rhS := hpre.rhoS; have piS := hpre.piS
  unfold NoWrap at s0 f0 r0 rh0 pi0
  unfold Apart at rF rhF piF rS rhS piS
  refine ⟨hpre.rcAt.of_sameOutside hf fun i hi => ?_, hpre.rhoAt.of_sameOutside hf fun i hi => ?_,
    hpre.piAt.of_sameOutside hf fun i hi => ?_⟩
  · rw [rcBytes_length] at hi; rintro (h | h) <;> revert h <;> range_omega
  · rw [rhoBytes_length] at hi; rintro (h | h) <;> revert h <;> range_omega
  · rw [piBytes_length] at hi; rintro (h | h) <;> revert h <;> range_omega

/-- `sample`'s precondition at its call. -/
theorem smpPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hs : selfOf d = selfOf m)
    (hsp : rspOf d = B m) (hdf : d.df = m.df) (hk : Kept m.dmem d.dmem) (hn : nOf d ≤ 4)
    (hf : SameOutside m.dmem d.dmem (fun p => InRange (selfOf m) 328 p ∨ InRange (F m) 968 p)) :
    SpongeSample.Pre d := by
  obtain ⟨hF, hB⟩ := fb_nat hpre
  have hal := hpre.al
  have hsp' := hpre.sp
  have hFd : SpongeSample.F d = F m := by
    unfold SpongeSample.F
    rw [hsp, b_eq, BitVec.add_sub_cancel]
  obtain ⟨t1, t2, t3⟩ := tables hpre hf
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, t1, hpre.rcNw, hpre.rcLo, ?_, t2, hpre.rhoNw, ?_, t3, hpre.piNw, ?_,
    hpre.rhoPi, ?_, ?_, ?_⟩
  · rw [hs]; exact hpre.sMap.of_kept hk
  · rw [hs]; exact hpre.sNw
  · rw [hsp, hB]; omega
  · rw [hFd]; exact (hpre.fMap.mono (n' := 944) (by omega)).of_kept hk
  · rw [hFd]; exact hpre.fNw.mono (n' := 944) (by omega)
  · rw [hsp, hB]; omega
  · rw [hdf]; exact hpre.df
  · rw [hs, hFd]; exact hpre.sF.mono (Nat.le_refl _) (by omega)
  · rw [hFd]; exact hpre.rcF.mono (Nat.le_refl _) (by omega)
  · rw [hFd]; exact hpre.rhoF.mono (Nat.le_refl _) (by omega)
  · rw [hFd]; exact hpre.piF.mono (Nat.le_refl _) (by omega)
  · rw [hs]; exact hpre.rcS
  · rw [hs]; exact hpre.rhoS
  · rw [hs]; exact hpre.piS

omit [Host] in
/-- `sample` writes only `self` and its stack. -/
theorem smp_frame {d d' : MachineData} (hq : SpongeSample.Post d d') :
    SameOutside d.dmem d'.dmem (fun p => InRange (selfOf d) 328 p ∨ InRange (SpongeSample.F d) 936 p) := by
  obtain ⟨-, hodd, heven, -⟩ := hq
  rcases Nat.mod_two_eq_zero_or_one (SpongeSample.tagOf d) with ht | ht
  · exact (heven ht).2.2.2.2
  · exact (hodd ht).2.2.mono fun p h => .inl (h.mono (by decide))

/-- **A sample**: `sample` called; the head with `t + 1`, or the return. -/
theorem turn {k : Nat} (hp : Placed code k) (hsm : Spec (Labels.label smpL) SpongeSample.Pre SpongeSample.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : LHead k m t st) :
    Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ LHead k m (t + 1) st') st := by
  obtain ⟨hF, hB⟩ := fb_nat hpre
  have s0 := hpre.sNw; have f0 := hpre.fNw; have sF := hpre.sF; have hsp := hpre.sp
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hlt := hH.lt
  have hBk : Mapped st.data.dmem (B m) 40 := by
    rw [b_eq]; exact (hpre.fMap.shift (by omega)).of_kept hH.kept
  have hnB : NoWrap (B m) 40 := by rw [b_eq]; exact hpre.fNw.shift (by omega) (by omega)
  let EL := Env.ofMachine st.data [(B m, 40)] (fun _ => 0) (Host.addrOf (k + 11)).toBitVec
  have hwf : EL.WF := Env.wf_of ⟨⟨hBk, hnB⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EL SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok := wL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdi1, hsp1⟩, hbx1⟩, h141⟩, hk41⟩, hww1⟩, hr1⟩ := hok
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 40) (lo := 0) (hi := 8) rfl (hnB.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hs1 : selfOf st1.data = selfOf m := (hm1.regs .rdi _ hdi1).trans hH.r14
  have hsp1' : rspOf st1.data = B m := (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hfr1 : Fr m st1.data.dmem := (hH.frame.trans hf1).mono fun p h => by
    rcases h with h | h
    · exact h
    · rw [b_eq] at h
      exact .inr (h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide))
  have hself1 : ∀ i < 328, st1.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
      st.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => hf1 _ (by range_omega)
  have hlen : (spongeOf st.data.dmem (selfOf m)).pending.length ≤ 4 := by
    rw [hH.sp]
    refine skip_len _ ?_ t
    rw [len_pending]
    exact hpre.n4
  have hc : (word st.data.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by rw [← len_pending]; exact hlen
  have hsg1 : spongeOf st1.data.dmem (selfOf m) = spongeOf st.data.dmem (selfOf m) := spongeOf_congr hc hself1
  have hn1 : nOf st1.data ≤ 4 := by
    unfold nOf
    rw [hs1, ← len_pending, hsg1]
    exact hlen
  have hpreS := smpPre hpre hs1 hsp1' (hm1.df.trans hH.df) (hH.kept.trans (hm1.kept hwf)) hn1 hfr1
  refine call_leaf hpc1 hsm hpreS fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hsg2, -⟩ := sample_spec hpreS hQ
  rw [hs1, hsg1, hH.sp] at hsg2
  have hFd : SpongeSample.F st1.data = F m := by
    unfold SpongeSample.F
    rw [hsp1', b_eq, BitVec.add_sub_cancel]
  have hf2 := smp_frame hQ
  rw [hs1, hFd] at hf2
  have hsv2 := hQ.2.2.2
  have hk2 : Kept m.dmem st2.data.dmem := hH.kept.trans ((hm1.kept hwf).trans hsv2.2.1)
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
  let ER := Env.ofMachine st2.data [(B m, 40)] (fun _ => 0) 0
  have hwf2 : ER.WF := Env.wf_of ⟨⟨by rw [b_eq]; exact (hpre.fMap.shift (by omega)).of_kept hk2, hnB⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm2 : Match ER SL st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok := wR_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp3, hbx3⟩, h143⟩, hk43⟩, hm3⟩, hsp4⟩, hbx4⟩, h144⟩, hk44⟩, hm4⟩ := hok
  -- The stack words above `sample`'s return slot survive the call.
  have hstk : ∀ o, 8 ≤ o → o + 8 ≤ 40 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
      word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 => by
    rw [hf2.word fun i hi => by rw [b_eq]; rintro (h | h) <;> revert h <;> range_omega,
      hf1.word fun i hi => by range_omega]
  have hbx2 : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (cntOf m - t) :=
    (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx1).trans hH.rbx)
  have h142 : st2.data.regs.get64 .r14 = selfOf m := (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ h141).trans hH.r14)
  have hcs2 : ∀ r ∈ kept4, st2.data.regs.get64 r = m.regs.get64 r := fun r hr =>
    (hsv2.1 r (kept4_cs r hr)).trans ((hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk41 r hr))).trans (hH.cs r hr))
  have hfr2 : Fr m st2.data.dmem := (hfr1.trans hf2).mono fun p h => by
    rcases h with h | h | h
    · exact h
    · exact .inl h
    · exact .inr (h.mono (by omega))
  have hcl : cntOf m - t - 1 < 2 ^ 64 := by
    have := (m.regs.get64 .rsi).isLt; simp only [Width.bits] at this; unfold cntOf; omega
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.lit 0))).eval ER =
      b → (b = true ↔ t + 1 < cntOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [← hb, show ER.regs .rbx = _ from hbx2]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    have e : BitVec.ofNat 64 (cntOf m - t) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (cntOf m - t - 1) := by
      apply BitVec.eq_of_toNat_eq
      have := (m.regs.get64 .rsi).isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits] at this ⊢
      unfold cntOf at hlt ⊢
      omega
    rw [e]
    constructor
    · intro h
      have h1 : cntOf m - t - 1 ≠ 0 := fun h0 => h (by rw [h0])
      omega
    · intro h h'
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hcl] at this
      omega
  refine walk_then hp wR hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3', hc3, hpc3⟩ => .done _ (.inr ?_),
    fun st3 ⟨hm3', hc3, hpc3⟩ => .done _ (.inl ?_), trivial⟩
  · have hn := (hcond _ hc3.1).mp rfl
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3' hwf2 hm3
    refine ⟨hpc3, hn, ?_, (hm3'.regs .r14 _ h143).trans h142,
      (hm3'.regs .rsp _ hsp3).trans (eval_ptr rfl 8), by rw [hd3, hstk 16 (by decide) (by decide)]; exact hH.sbx,
      by rw [hd3, hstk 24 (by decide) (by decide)]; exact hH.s14,
      by rw [hd3, hstk 32 (by decide) (by decide)]; exact hH.ret,
      fun r hr => (hm3'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk43 r hr))).trans (hcs2 r hr),
      hm3'.df.trans (hsv2.2.2.trans (hm1.df.trans hH.df)), hd3 ▸ hfr2, hd3 ▸ hk2, by rw [hd3, hsg2]; rfl⟩
    rw [hm3'.regs .rbx _ hbx3]
    show BinOp.apply .sub .W64 (st2.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hbx2]
    apply BitVec.eq_of_toNat_eq
    have := (m.regs.get64 .rsi).isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits] at this ⊢
    unfold cntOf at hlt ⊢
    omega
  · have hn : ¬t + 1 < cntOf m := fun h => absurd ((hcond _ hc3.1).mpr h) (by decide)
    have hn' : t + 1 = cntOf m := by omega
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3' hwf2 hm4
    have hlK : ∀ o, o + 8 ≤ 40 → (Sym.load 0 o 8).eval ER = word st2.data.dmem (B m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl ((by rw [b_eq]; exact (hpre.fMap.shift (by omega)).of_kept hk2 :
        Mapped st2.data.dmem (B m) 40)) ho
    have hpc3' : st3.pc = Int64.ofBitVec ((Sym.load 0 32 8).eval ER) := hpc3
    refine ⟨by rw [hpc3', hlK 32 (by decide), hstk 32 (by decide) (by decide), hH.ret]; rfl,
      (hm3'.regs .rsp _ hsp4).trans ((eval_ptr rfl 40).trans (by rw [← b_add m, BitVec.add_assoc, ← BitVec.ofNat_add])),
      by rw [hd3, hsg2, ← hn']; rfl, hd3 ▸ hfr2, fun r hr => ?_, hd3 ▸ hk2,
      hm3'.df.trans (hsv2.2.2.trans (hm1.df.trans hH.df))⟩
    have hcases : r = .rbx ∨ r = .r14 ∨ r ∈ kept4 := by cases r <;> simp_all [calleeSaved, kept4]
    rcases hcases with rfl | rfl | hmem
    · rw [hm3'.regs .rbx _ hbx4, hlK 16 (by decide), hstk 16 (by decide) (by decide)]
      exact hH.sbx
    · rw [hm3'.regs .r14 _ h144, hlK 24 (by decide), hstk 24 (by decide) (by decide)]
      exact hH.s14
    · exact (hm3'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk44 r hmem))).trans (hcs2 r hmem)

/-- **The contract**: placed anywhere, `skip_samples` moves the sponge `count` samples on. -/
theorem spec {k : Nat} (hp : Placed code k) (hsm : Spec (Labels.label smpL) SpongeSample.Pre SpongeSample.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hF, hB⟩ := fb_nat hpre
  have s0 := hpre.sNw; have f0 := hpre.fNw; have sF := hpre.sF; have hsp := hpre.sp
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hBk : Mapped m.dmem (B m) 40 := by rw [b_eq]; exact hpre.fMap.shift (by omega)
  have hnB : NoWrap (B m) 40 := by rw [b_eq]; exact hpre.fNw.shift (by omega) (by omega)
  let E := Env.ofMachine m [(B m, 40)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBk, hnB⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 32).trans (b_add m)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hm0⟩, hsp1⟩, hbx1⟩, h141⟩, hk41⟩, hwbx⟩, hw14⟩, hww1⟩, hr1⟩ := hok
  have hret : (Sym.load 0 32 8).eval E = word m.dmem (rspOf m) := by
    show E.load 0 32 8 = _
    rw [load_eq (r := 0) rfl hBk (by decide), b_add]
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval E = b →
      (b = true ↔ cntOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq]
    unfold cntOf
    constructor
    · intro h; rw [show E.regs .rsi = m.regs.get64 .rsi from rfl] at h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [show E.regs .rsi = m.regs.get64 .rsi from rfl, h]; rfl)
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- No samples.
    have h0 := (hz _ hc.1).mp rfl
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm0
    have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 32 8).eval E) := hpc'
    refine ⟨by rw [hpc0, hret]; rfl, (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 40).trans
      (by rw [← b_add m, BitVec.add_assoc, ← BitVec.ofNat_add])), ⟨by rw [hd, h0]; rfl, fun p _ => by rw [hd],
      hm'.calleeSaved hcs0, hd ▸ Kept.refl _, hm'.df⟩⟩
  · -- The loop.
    have h0 : cntOf m ≠ 0 := fun h => absurd ((hz _ hc.1).mpr h) (by decide)
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 24) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 40) (lo := 8) (hi := 32) rfl (hnB.mono (by decide))
        (by decide)
      exact h
    have hw1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (by rw [hr1]; rfl) rfl ho
    have hself : ∀ i < 328, st1.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
        m.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => hf1 _ (by rw [b_eq]; range_omega)
    have hH : LHead k m 0 st1 := by
      refine ⟨hpc1, by omega, ?_, hm1.regs .r14 _ h141, (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 8),
        by rw [hw1 16 (by decide), hwbx]; rfl, by rw [hw1 24 (by decide), hw14]; rfl,
        by rw [hf1.word fun i hi => by range_omega, b_add], fun r hr => hm1.regs r _
          (beq_iff_eq.mp (List.all_eq_true.mp hk41 r hr)), hm1.df, hf1.mono fun p h => .inr ?_, hm1.kept hwf,
        spongeOf_congr hpre.n4 hself⟩
      · rw [hm1.regs .rbx _ hbx1, Nat.sub_zero]
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)
      · rw [b_eq, BitVec.add_assoc, ← BitVec.ofNat_add] at h
        exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)
    exact Sym.loop (Q := Ret m) (fun n st => ∃ t, n = cntOf m - t ∧ LHead k m t st)
      (fun _ st ⟨t, hn, hH⟩ => Eventually.mono (turn hp hsm hpre st hH) fun st' h =>
        h.elim .inl fun hH' => .inr ⟨cntOf m - (t + 1), by have := hH.lt; omega, t + 1, rfl, hH'⟩)
      ⟨0, rfl, hH⟩

end

end

end X86.Pilot.SkipSamples
