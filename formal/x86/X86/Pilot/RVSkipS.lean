module

public import X86.Pilot.SkipSamples
public meta import X86.Code.F.Skip_samples_42bcc216
public meta import X86.Sym

/-!
# `Transcript::skip_samples`: the contract a caller chains

`SkipSamples.Post` gives the sponge as a value, whose ground challenge reads only the low bit of the byte at 0. A
caller of `next_scalar` or `skip_scalars` afterwards needs the whole ground word zero, which every `sample` writes:
`Post2`, over `SkipSamples`' walks (`turn2` is `turn` with the word added at the return).
-/

namespace X86.Pilot.RVSkipS

open X86 X86.Sym X86.Model.Keccak X86.Model.Sponge X86.Code.F.Skip_samples_42bcc216 X86.Pilot.SkipSamples
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.Duplex (selfOf nOf)
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr sample_spec)

@[expose] public section

/-- `Post`, and the ground word zero after at least one sample. -/
def Post2 (m m' : MachineData) : Prop := Post m m' ∧ (cntOf m ≠ 0 → word m'.dmem (selfOf m) = 0)

section
variable [XHostV]

def Ret2 (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post2 m st.data

/-- `turn`, the return with `Post2`. -/
theorem turn2 {k : Nat} (hp : Placed code k) (hsm : Spec (Labels.label smpL) SpongeSample.Pre SpongeSample.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : LHead k m t st) :
    Eventually (stepX) (fun st' => Ret2 m st' ∨ LHead k m (t + 1) st') st := by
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
  ok_split wL_ok with hdi1 hsp1 hbx1 h141 hk41 hww1 hr1
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 40) (lo := 0) (hi := 8) rfl (hnB.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hs1 : selfOf st1.data = selfOf m := (hm1.regs .rdi _ hdi1).trans hH.r14
  have hsp1' : rspOf st1.data = B m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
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
  have hz2 : word st2.data.dmem (selfOf m) = 0 := by have h := hQ.1; rwa [hs1] at h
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
  ok_split wR_ok with hsp3 hbx3 h143 hk43 hm3 hsp4 hbx4 h144 hk44 hm4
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
      ⟨by rw [hd3, hsg2, ← hn']; rfl, hd3 ▸ hfr2, ⟨fun r hr => ?_, hd3 ▸ hk2,
      hm3'.df.trans (hsv2.2.2.trans (hm1.df.trans hH.df))⟩⟩, fun _ => by rw [hd3]; exact hz2⟩
    have hcases : r = .rbx ∨ r = .r14 ∨ r ∈ kept4 := by cases r <;> simp_all [calleeSaved, kept4]
    rcases hcases with rfl | rfl | hmem
    · rw [hm3'.regs .rbx _ hbx4, hlK 16 (by decide), hstk 16 (by decide) (by decide)]
      exact hH.sbx
    · rw [hm3'.regs .r14 _ h144, hlK 24 (by decide), hstk 24 (by decide) (by decide)]
      exact hH.s14
    · exact (hm3'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk44 r hmem))).trans (hcs2 r hmem)


/-- **The contract a caller chains**: `Post`, the ground word zero after a sample. -/
theorem spec2 {k : Nat} (hp : Placed code k) (hsm : Spec (Labels.label smpL) SpongeSample.Pre SpongeSample.Post) :
    Spec (Host.addrOf k) Pre Post2 := by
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
  ok_split wA_ok with hsp0 hcs0 hm0 hsp1 hbx1 h141 hk41 hwbx hw14 hww1 hr1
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
      hm'.calleeSaved hcs0, hd ▸ Kept.refl _, hm'.df⟩, fun h => absurd h0 h⟩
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
    exact Sym.loop (Q := Ret2 m) (fun n st => ∃ t, n = cntOf m - t ∧ LHead k m t st)
      (fun _ st ⟨t, hn, hH⟩ => Eventually.mono (turn2 hp hsm hpre st hH) fun st' h =>
        h.elim .inl fun hH' => .inr ⟨cntOf m - (t + 1), by have := hH.lt; omega, t + 1, rfl, hH'⟩)
      ⟨0, rfl, hH⟩


end

end

end X86.Pilot.RVSkipS
