module

public import Bridge.NativeRustcVmArm.Code.Vm.BuildLayout.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ReadAnnouncedSizes.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars.Names
public import NativeRustcVmArm.Layout.ReadAnnouncedSizes.Tail
public import NativeRustcVmArm.Transcript.Callee

/-!
# `read_announced_sizes` on AArch64

**`readAnnouncedSizes_spec`**: rustc's `read_announced_sizes(t, bytecode_len, layout)`, placed
anywhere in the program, meets `ReadAnnouncedSizesPre`/`Post` given `read_scalars`' and
`build_layout`'s contracts. `b0` saves the registers and zeros eight scalar slots with `memset`,
`b1` reads the scalars, `b2` tests the read, and `b3`–`b10` check their high limbs. The remaining
blocks copy six row counts and call `build_layout`, returning the result and rate.
-/

namespace NativeRustcVmArm.Layout.ReadAnnouncedSizes

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ReadAnnouncedSizes NativeVm.Model
open NativeRustcVm.Layout NativeRustcVm.Transcript
open NativeRustcVm (WordAt EWsAt)
open NativeVm.Math.Layout (readAnnouncedSizes_run)

public section

variable [Host] {k : Nat}

/-- **`read_announced_sizes`' contract.** -/
theorem readAnnouncedSizes_spec (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hbl : ∀ bc, Spec (Labels.label NativeRustcVmArm.Vm.BuildLayout.entryLabel) (BuildLayoutPre bc) (BuildLayoutPost bc))
    (bc : Nat) (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmArm.Vm.ReadAnnouncedSizes.entryLabel) (ReadAnnouncedSizesPre bc a s)
      (ReadAnnouncedSizesPost bc a s) := by
  intro m0 hpre
  obtain ⟨hst, hrc, -, hts0, htok, -⟩ := id hpre
  have hF : 288 ≤ N := by have := le_rs; omega
  have hn : N ≤ m0.regs.SP.toNat := hst.2.1
  obtain ⟨⟨-, hTn⟩, -, -⟩ := hts0.footprint
  obtain ⟨-, hfn, hfb⟩ := Arrays.frame_ok hst hF
  obtain ⟨hwf0, hm0⟩ := Arrays.entry_match hst hF (by native_decide)
  rw [lbl_entry hp]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 hm0 fun st0 hm0 hpc0 ↦ ?_
  obtain ⟨hw0, hmem0, hregs0⟩ := after_eq run_b0 ▸ b0_frame
  obtain ⟨hsp0, x0, x2, x19, x20, x21⟩ := after_eq run_b0 ▸ b0_regs
  have hfr0 : Fr m0 st0.data := Frame.of_entry hst hF hm0 hwf0 hsp0 hw0 hregs0 hmem0
  have hs0 : SameOutside m0.dmem st0.data.dmem (InRange (fbase m0 288) 288) :=
    same_of_region hm0 hwf0 (r := 0) rfl hmem0
  have ht0 : TStateAt st0.data.dmem (tt m0) a s := hts0.frame (hm0.kept hwf0) (frame_tstate hpre) hs0
  have hx0 : st0.data.regs.X0.toBitVec = fbase m0 288 := by
    change (st0.data.regs.getXReg .X0).toBitVec = _
    rw [hm0.regs .X0 _ x0]
    change fbase m0 288 + BitVec.ofInt 64 0 = _
    rw [ofInt_zero, BitVec.add_zero]
  have hx2 : st0.data.regs.X2.toNat = 192 := congrArg BitVec.toNat (hm0.regs .X2 _ x2)
  have hmspre : MemsetPre st0.data := by
    show Readable st0.data _ _
    rw [hx0, hx2]
    have he := frame_readable hst hF hfr0 (o := 0) (k := 192) (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at he
    exact he
  refine call_then hpc0 hms hmspre fun stm hpcm ⟨_, _, hmem, hsv⟩ ↦ ?_
  rw [hx0, hx2] at hmem
  have hen : NoWrap (fbase m0 288) 192 := NativeRustcVm.NoWrap.mono (show NoWrap (fbase m0 288) 288 from hfn)
    (by native_decide)
  have hfsub : ∀ q, InRange (fbase m0 288) 192 q → InRange (fbase m0 288) 288 q :=
    fun q h ↦ Arrays.inRange_mono (c := 0) (by rwa [NativeRustcVm.addr_add_zero]) (by native_decide)
  have hfrm : Fr m0 stm.data := Frame.call hfr0 hmem hsv
      (fun q h ↦ .inr (frame_in_stack hst hF (hfsub q h))) (by
    intro p hp i hi
    have hl := (show ∀ p ∈ slots, 240 ≤ p.1 ∧ p.1 + 8 ≤ 288 from by native_decide) p hp
    have hnw : (fbase m0 288).toNat + 288 ≤ 2 ^ 64 := hfn
    rw [NativeRustcVm.addr_add, inRange_iff hen, Arrays.toNat_add_ofNat' (by omega)]
    omega)
  have htsm : TStateAt stm.data.dmem (tt m0) a s := ht0.frame hsv.2.2
    (fun q h ↦ frame_tstate hpre q (hfsub q h)) hmem
  have h19m : stm.data.regs.X19 = m0.regs.X2 :=
    (hsv.1 .X19 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X19 _ x19))
  have h20m : stm.data.regs.X20 = m0.regs.X1 :=
    (hsv.1 .X20 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X20 _ x20))
  have h21m : stm.data.regs.X21 = m0.regs.X0 :=
    (hsv.1 .X21 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X21 _ x21))
  obtain ⟨hwfm, hmm⟩ := fr_match hst hfrm
  obtain ⟨x0, x1, x2, hk1, hm1⟩ := after_eq run_b1 ▸ b1_regs
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwfm
    (hpcm.trans (by rw [Nat.add_assoc, b0_next])) hmm fun st1 hm1' hpc1 ↦ ?_
  obtain ⟨hfr1, hd1⟩ := fr_step hst hfrm hmm hm1' hwfm hk1 hm1
  have hs1 : SameOutside m0.dmem st1.data.dmem (InRange (fbase m0 288) 288) := fun q hq ↦ by
    rw [hd1, hmem q (fun h ↦ hq (hfsub q h)), hs0 q hq]
  have hX0 : st1.data.regs.X0.toBitVec = tt m0 :=
    (hm1'.regs .X0 _ x0).trans (congrArg UInt64.toBitVec h21m)
  have hX1 : st1.data.regs.X1.toBitVec = fbase m0 288 := by
    change (st1.data.regs.getXReg .X1).toBitVec = _
    rw [hm1'.regs .X1 _ x1]
    change fbase m0 288 + BitVec.ofInt 64 0 = _
    rw [ofInt_zero, BitVec.add_zero]
  have hX2 : st1.data.regs.X2.toNat = 8 := congrArg BitVec.toNat (hm1'.regs .X2 _ x2)
  have hX19 : st1.data.regs.X19 = m0.regs.X2 :=
    (Match.reg_eq hmm hm1' (r := .X19) rfl rfl).trans h19m
  have hX20 : st1.data.regs.X20 = m0.regs.X1 :=
    (Match.reg_eq hmm hm1' (r := .X20) rfl rfl).trans h20m
  have hts1 : TStateAt st1.data.dmem (tt m0) a s := hd1 ▸ htsm
  have hsp1 : st1.data.regs.SP.toNat = m0.regs.SP.toNat - 288 := by
    rw [← UInt64.toNat_toBitVec, hfr1.sp, hfb]; rfl
  have hrs' : readScalarsStack ≤ N - 288 := by have := le_rs; omega
  have hprs : ReadScalarsPre a s st1.data := by
    show StackOk _ _ ∧ RcAt _ _ ∧ TStateAt _ st1.data.regs.X0.toBitVec a s ∧
      TStateOk _ st1.data.regs.X0.toBitVec a _ ∧
      OutOk _ st1.data.regs.X0.toBitVec a st1.data.regs.X1.toBitVec (24 * st1.data.regs.X2.toNat) _
    rw [hX0, hX1, hX2]
    have hout := NativeRustcVmArm.Transcript.OutOk.frame (n' := readScalarsStack) (ob := 0)
      (l := 24 * 8) hst hF hrs' hfr1.sp hfr1.kept (by native_decide) htok hrc
    rw [off_zero] at hout
    exact ⟨stackOk_callee hst hfr1 (by native_decide) le_rs,
      NativeRustcVmArm.Transcript.RcAt.callee hrc
        (NativeRustcVmArm.Transcript.rc_keep hfr1.same (rc_out hpre)) hn hF hsp1 hrs',
      hts1, NativeRustcVmArm.Transcript.TStateOk.callee htok hfr1.sp hn hF hrs', hout⟩
  refine call_then hpc1 (hrs a s) hprs fun st2 hpc2 ⟨hok2, hxs2, hnext2, hs2, hsv2⟩ ↦ ?_
  rw [hX0, hX1, hX2] at hs2
  rw [hX1, hX2] at hxs2
  rw [hX0, hX2] at hnext2
  rw [show (24 * 8 : Nat) = 192 from rfl] at hs2
  have hfr2 : Fr m0 st2.data := by
    refine Frame.call hfr1 hs2 hsv2 (fun p hp ↦ ?_) fun q hq i hi ↦ ?_
    · rcases hp with hp | hp | hp
      · exact Or.inr (frame_in_stack hst hF (NativeRustcVmArm.Transcript.inRange_sub hfn le_rfl
          (by omega) hp))
      · exact Or.inl (Or.inr hp)
      · exact Or.inr (callee_stack hst hfr1.sp le_rs hp)
    · have hq8 : 240 ≤ q.1 ∧ q.1 + 8 ≤ 288 := by
        revert q; native_decide
      rw [NativeRustcVm.addr_add]
      have hfbN := fbase_toNat hst hF
      have hlt := m0.regs.SP.toNat_lt
      have e : (fbase m0 288 + BitVec.ofNat 64 (q.1 + i)).toNat =
          (fbase m0 288).toNat + (q.1 + i) := Arrays.toNat_add_ofNat' (by omega)
      have hin : InRange (fbase m0 288) 288 (fbase m0 288 + BitVec.ofNat 64 (q.1 + i)) :=
        (Sym.inRange_iff (show NoWrap (fbase m0 288) 288 by unfold NoWrap; omega)).mpr
          (by rw [e]; omega)
      rintro (h | h | h)
      · rw [Sym.inRange_iff (show NoWrap (fbase m0 288) 192 by unfold NoWrap; omega), e] at h
        omega
      · exact (frame_tstate hpre _ hin).1 h
      · exact callee_below hst hfr1.sp le_rs (by omega) h
  have h19 : st2.data.regs.X19 = m0.regs.X2 := (hsv2.1 .X19 rfl).trans hX19
  have h20 : st2.data.regs.X20 = m0.regs.X1 := (hsv2.1 .X20 rfl).trans hX20
  obtain ⟨hwf2, hm2⟩ := fr_match hst hfr2
  obtain ⟨k2, m2, -⟩ := read_checks_keep
  rw [after_eq run_b2] at k2 m2
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf2
    (hpc2.trans (by rw [Nat.add_assoc, NativeRustcVmArm.Vm.ReadAnnouncedSizes.b1_next])) hm2 fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hfr3, hd3⟩ := fr_step hst hfr2 hm2 hm3 hwf2 k2 m2
  have he3 := Arrays.regs_eq_of hm2 hm3 _ (show ([XReg.X19, .X20].all fun r ↦
    (frS.reg r).isSome && (after b2 frS).reg r == frS.reg r) = true by rw [after_eq run_b2]; native_decide)
  have h0v : (st2.data.regs.getXReg .X0).toBitVec = (okWord ((readScalars 8).run s).isSome).toBitVec := by
    show st2.data.regs.X0.toBitVec = _; rw [hok2, hX2]
  simp only [PcOk] at hpc3
  sym_simp at hpc3
  simp only [Env.ofMachine_regs, h0v] at hpc3
  cases hr : (readScalars 8).run s with
  | none =>
    simp (config := { decide := true }) only [hr, Option.isSome_none, okWord, ↓reduceIte] at hpc3
    refine fail15 hp hst (hpc3.trans (lbl_12 hp)) hfr3 ?_
    rw [readAnnouncedSizes_run, show 2 + nTables = 8 by rw [size_tables], hr]; rfl
  | some p =>
  obtain ⟨xs, s1⟩ := p
  simp (config := { decide := true }) only [hr, Option.isSome_some, okWord, ↓reduceIte] at hpc3
  have hsz := NativeRustcVm.Sumcheck.readScalars_size hr
  have hM : Mid m0 xs st2.data.dmem st3.data :=
    ⟨hfr3, hd3, ⟨(he3 .X19 (by simp)).trans h19, (he3 .X20 (by simp)).trans h20⟩,
      by rw [hd3]; exact hxs2 xs s1 hr, hsz⟩
  exact checks hp hst hr (hpc3.trans (by rw [Nat.add_assoc, NativeRustcVmArm.Vm.ReadAnnouncedSizes.b2_next]))
    hM fun s' hpc' hM' hc ↦ from11 hp hbl hpre hr (hnext2 xs s1 hr) hpc' hM' hc

end

end NativeRustcVmArm.Layout.ReadAnnouncedSizes
