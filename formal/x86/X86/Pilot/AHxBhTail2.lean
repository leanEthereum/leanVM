module

public import X86.Pilot.AHxBhTail1

/-!
# `apply_hint`, arms 9 and 10, heap destination: after `bits_base`

`tailH2`: from `H569`, `w569`: `bits_base`'s box returned (`log_at`'s `Err` passed on, or `Fault::OutOfMemory` past
`MAX_CELLS`), else the tail jump to `put_bits(m, K, nbits, lo + 2^64 hi)` from `log_at`'s result `K`, whose run on the
`Mem` of `a` is asked to be defined from every base below `MAX_CELLS`.
-/

namespace X86.Pilot.AHxBh

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.AHxBd
open X86.Pilot.PBits (MemAt WinN putsF memEff_trans)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.ExecDlogAt (BoxD)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **After `bits_base`** on a heap destination: see the module doc. -/
theorem tailH2 {k : Nat} (hp : Placed code k) (hpb : Spec (Labels.label pbL) PBits.Pre PBits.Post)
    {m a : MachineData} {lo hi nb : BitVec 64} {st : MachineState} (hH : H569 k m a lo hi nb st)
    (hra : rspOf a = rspOf m) (hdf0 : m.df = false) (hnb : nb.toNat < 2 ^ 32)
    (hma : memOf a.dmem (MOf m) = memOf m.dmem (MOf m))
    (hfit : ∀ K, K + nb.toNat ≤ 2 ^ 28 → (putsF (fBv lo hi K) (memOf a.dmem (MOf m)) nb.toNat).isSome) :
    Eventually (stepX) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
      LogQ m a lo hi nb.toNat s.data ∧ Regs m s.data) st := by
  obtain ⟨b, d, e, hBB, hat, hpost, hA, hO, hHF⟩ := hH.log
  have hF2 := hH.mp
  have hra' : rspOf (withMem a e.dmem) = rspOf m := hra
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hA hra'
  have hFn : NoWrap (R 240 m) 248 := by unfold NoWrap; rw [g1]; omega_only [g3, g4, g2, hc]
  let E2 := Env.ofMachine st.data [(R 240 m, 248)] (fun _ => 0) (Host.addrOf (k + 569)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hF2, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm2 : Match E2 S569 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hH.rsp.trans (eval_ptr rfl 8).symm, hH.r15.trans (eval_ptr rfl 104).symm, trivial⟩ trivial trivial trivial
  ok_split w569_ok with a0 sp0 pop0 ww0 rg0 cx3 dx3 si3 di3 sp3 r83 pop3 ww3 rg3
  have hl104 : (Sym.load 0 104 4).eval E2 = wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 4 :=
    load_eqN (r := 0) rfl hF2 (by decide)
  obtain ⟨hpops, hkeep⟩ := exit32 hH.ws
  obtain ⟨htg, hok, hoom, herr⟩ := hHF
  walk_open hp w569 hwf2 hH.pc hm2 [] [] as st3 hm3 hc3 hpc3
  · -- a box returned
    have hf23 : SameOutside st.data.dmem st3.data.dmem (fun _ => False) :=
      (hm3.sameOutside_within hwf2 ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk23 : Kept st.data.dmem st3.data.dmem := hm3.kept hwf2
    have hl23 : ∀ q, live st3.data.dmem q = live st.data.dmem q := live_eq hf23 fun _ _ h => h
    have hax : reg st3.data .rax = word st.data.dmem (R 240 m + BitVec.ofNat 64 112) :=
      (hm3.regs .rax _ a0).trans (load_eq (r := 0) rfl hF2 (by decide))
    refine .done _ ⟨exit_ret (r := 0) rfl hF2 (o := 240) (by decide)
      (hH.ws (240, word m.dmem (rspOf m)) (by simp [ws32])) hpc3,
      exit_rsp hm3 rfl sp0 (k := 248) (by rw [← r_add 240 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ⟨b, d, e, hBB, hat, hpost, hO, fun t1 => ?_, fun t0 => ⟨fun hgt => ?_, fun hle => ?_⟩⟩,
      exit_saved hm3 rfl hF2 pop0 hpops hkeep, hm3.df.trans hH.df⟩
    · obtain ⟨-, o2, o3, o4⟩ := herr t1
      exact ⟨hax.trans o2, (o3.trans hf23).mono fun q h => h.elim id False.elim, o4.trans hk23⟩
    · obtain ⟨-, ⟨b0, b16, bF, bL, b4⟩, o3, -, o5⟩ := hoom t0 hgt
      rw [hax]
      exact ⟨⟨b0, b16, ⟨bF.1, bF.2.1, bF.2.2.1.of_kept hk23, bF.2.2.2⟩, by rw [hl23]; exact bL,
        by rw [hf23.wordN fun _ _ h => h]; exact b4⟩, (o3.trans hf23).mono fun q h => h.elim id False.elim,
        fun q hq => by rw [hl23, o5 q hq]⟩
    · obtain ⟨t0', -, -, -⟩ := hok t0 hle
      exact absurd ((tag0 (hl104.trans t0')).symm.trans hc3.1) (by decide)
  · -- the tail jump to `put_bits`
    have t0 : wordN e.dmem (R 320 m) 4 = 0 := htg.elim id fun t1 => by
      obtain ⟨t1', -, -, -⟩ := herr t1
      exact absurd ((tag1 (hl104.trans t1')).symm.trans hc3.1) (by decide)
    have hle : (wordN e.dmem (R 320 m + BitVec.ofNat 64 4) 4).toNat + nb.toNat ≤ 2 ^ 28 := by
      refine Nat.le_of_not_lt fun hgt => ?_
      obtain ⟨t1', -, -, -, -⟩ := hoom t0 hgt
      exact absurd ((tag1 (hl104.trans t1')).symm.trans hc3.1) (by decide)
    obtain ⟨-, v4, so, kp⟩ := hok t0 hle
    have hf23 : SameOutside st.data.dmem st3.data.dmem (fun _ => False) :=
      (hm3.sameOutside_within hwf2 ww3).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk23 : Kept st.data.dmem st3.data.dmem := hm3.kept hwf2
    have hsp3 : rspOf st3.data = rspOf m := (hm3.regs .rsp _ sp3).trans (by
      show R 240 m + BitVec.ofNat 64 240 = rspOf m
      exact r_add 240 m)
    have hdi3 : reg st3.data .rdi = MOf m := (hm3.regs .rdi _ di3).trans hH.rbp
    have hsi3 : reg st3.data .rsi =
        BitVec.ofNat 64 (wordN e.dmem (R 320 m + BitVec.ofNat 64 4) 4).toNat :=
      (hm3.regs .rsi _ si3).trans ((load_eqN (r := 0) rfl hF2 (by decide)).trans v4)
    have hcx3 : reg st3.data .rcx = lo :=
      (hm3.regs .rcx _ cx3).trans ((load_eq (r := 0) rfl hF2 (by decide)).trans hH.w72)
    have h83 : reg st3.data .r8 = hi :=
      (hm3.regs .r8 _ r83).trans ((load_eq (r := 0) rfl hF2 (by decide)).trans hH.w64)
    have hdx3 : (reg st3.data .rdx).toNat % 2 ^ 32 = nb.toNat := by
      rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ dx3]
      show (UnOp.apply .trunc .W32 (st.data.regs.get64 .rbx)).toNat % 2 ^ 32 = _
      rw [show st.data.regs.get64 .rbx = nb from hH.rbx]
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    have hdf3 : st3.data.df = m.df := hm3.df.trans hH.df
    have he3 : MemEff e.dmem st3.data.dmem (MOf m) (WinN N (withMem a e.dmem)) (memOf e.dmem (MOf m)) :=
      hA.walk hA.refl (so.trans hf23) (fun q h => by
        rw [winEq hra']; exact h.elim id False.elim) (kp.trans hk23)
    have hmem3 : MemAt PBits.N st3.data (MOf m) :=
      hA.sub he3 (hdf3.trans (hdf0.trans hA.stk.df.symm)) (by rw [hsp3, hra', BitVec.sub_zero])
        (by unfold PBits.N N; omega) (by decide)
    have hf3 : PBits.fOf st3.data = fBv lo hi (wordN e.dmem (R 320 m + BitVec.ofNat 64 4) 4).toNat := by
      funext j
      unfold PBits.fOf fBv PBits.bOf
      rw [hsi3, hcx3, h83, BitVec.toNat_ofNat]
      congr 2
      have := (wordN e.dmem (R 320 m + BitVec.ofNat 64 4) 4).isLt
      omega
    have hR0 : PBits.R0 st3.data = putsF (fBv lo hi (wordN e.dmem (R 320 m + BitVec.ofNat 64 4) 4).toNat)
        (memOf a.dmem (MOf m)) nb.toNat := by
      unfold PBits.R0 PBits.MOf PBits.nOf
      rw [hf3, hdi3, he3.dec, hdx3, hO]
    have hP3 : PBits.Pre st3.data := ⟨by unfold PBits.MOf; rw [hdi3]; exact hmem3, by rw [hR0]; exact hfit _ hle⟩
    have hcs := exit_saved hm3 rfl hF2 pop3 hpops hkeep
    have hra3 : word st3.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
      have e := hH.ws (240, word m.dmem (rspOf m)) (by simp [ws32])
      rw [r_add 240 m] at e
      exact (hf23.word fun _ _ h => h).trans e
    refine (AHx.tail_spec hpb hpc3 hP3).mono fun s ⟨h1, h2, h3⟩ => ⟨?_, by rw [h2, hsp3],
      ⟨b, d, e, hBB, hat, hpost, hO, fun t1 => absurd (t0.symm.trans t1) (by decide),
        fun _ => ⟨fun h => absurd hle (Nat.not_le.mpr h), fun _ mw hmw => ?_⟩⟩,
      fun r hr => (h3.2.1 r hr).trans (hcs r hr), h3.2.2.trans hdf3⟩
    · rw [h1]
      show Int64.ofBitVec (word st3.data.dmem (rspOf st3.data)) = Int64.ofBitVec (word m.dmem (rspOf m))
      rw [hsp3, hra3]
    · obtain ⟨hax, he⟩ := h3.1 mw (by rw [hR0, hma]; exact hmw)
      unfold PBits.MOf at he
      rw [hdi3] at he
      have he' := memEff_trans he3 he fun q h => hA.winSub (d1 := st3.data) (k := 0)
        (by rw [hsp3, hra', BitVec.sub_zero]) (by unfold PBits.N N; omega) h
      rw [winEq hra'] at he'
      exact ⟨hax, he'⟩

end

end X86.Pilot.AHxBh
