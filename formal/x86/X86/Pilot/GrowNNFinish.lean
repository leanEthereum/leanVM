module

public import X86.Pilot.FinishGrow
public import X86.Pilot.MallocKit
public meta import X86.Sym

/-!
# Pilot: `finish_grow`, the generic copy, from allocators that succeed

`FinishGrow.spec` again from `__rust_alloc` and `__rust_realloc` with nonnull results (`MallocKit.NonNull`): a valid
layout then never gives `Err(AllocError)` (`PostNN`: `Ok`, tag 0). The walks are `FinishGrow`'s.
-/

namespace X86.Pilot.FinishGrow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GrowKit

@[expose] public section

section
variable [AllocModel]

/-- `Post`, and a valid layout gives `Ok`. -/
def PostNN (m m' : MachineData) : Prop := Post m m' ∧ (fits m → word m'.dmem (outOf m) = 0)

/-- **From a callee's return to the exit**, the callee's result nonnull. -/
theorem finishNN [Host] {c : List Directive} {jt : List (Nat × Nat)} {k i : Nat} (hp : Placed c k)
    (hB : run c jt [] i SB = run rc rj [] 38 SB) {m d1 : MachineData} {st2 : MachineState} (hpre : Pre m)
    (hfit : fits m) (hA : AtCall m d1) (ho : Outcome m d1 st2.data)
    (hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg d1 r) (hdf : st2.data.df = d1.df)
    (hsp : rspOf st2.data = rspOf d1 + 8#64) (hpc : st2.pc = Host.addrOf (k + i)) (hnz : reg st2.data .rax ≠ 0) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostNN m st.data) st2 := by
  have hB2 := atB_of hpre hA ho hcs hsp
  refine Eventually.mono (fromB hp hB hB2 hpc) fun st3 ⟨hpc3, hsp3, hcs3, hdf3, hfr3, hk3, h16, hok, hnull⟩ =>
    ⟨hpc3, hsp3, ?_, fun _ => (hok hnz).1⟩
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have o0 := hpre.oNw; have b0 := base_nw (self := ‹AllocModel›)
  have g := hpre.wG; have og := hpre.oG; have ow := hpre.oW
  unfold NoWrap at w0 o0 b0
  unfold Apart at g og ow
  have hl1 : ∀ q, live d1.dmem q = live m.dmem q := live_of_same hA.fr fun i hi h => by revert h; range_omega
  have hl3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_of_same hfr3 fun i hi h => by
    revert h; range_omega
  have hF48 : ∀ q, InRange (F m) 48 q → InRange (W m) (stack + 136) q := fun q h => by revert h; range_omega
  have hF48' : ∀ q, InRange (F m) 48 q → InRange (W m) (stack + 144) q := fun q h => (hF48 q h).mono (by omega)
  have hW88 : ∀ q, InRange (W m) (stack + 88) q → InRange (W m) (stack + 136) q := fun q h => h.mono (by omega)
  have h16' : word st3.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nsz m) :=
    h16.trans ((hcs .r14 rfl).trans hA.r14)
  refine ⟨fun h => absurd hfit h, fun _ => ⟨h16', ?_⟩,
    ⟨hcs3, fun q hq hs => ?_, hdf3.trans (hdf.trans hA.df)⟩⟩
  · by_cases h0 : reg st2.data .rax = 0
    · obtain ⟨hsame, hf2, -⟩ := ho.1 h0
      obtain ⟨w0', w8⟩ := hnull h0
      refine .inl ⟨w0', w8.trans ((hcs .r15 rfl).trans hA.r15), fun q => by rw [hl3, hsame, hl1], ?_⟩
      refine ((hA.fr.trans hf2).trans hfr3).mono fun q h => ?_
      rcases h with (h | h | h) | h
      · exact .inr (.inr (hF48 q h))
      · exact .inr (.inl h)
      · exact .inr (.inr (hW88 q h))
      · exact .inl h
    · obtain ⟨hmv, hf2, -⟩ := ho.2 h0
      obtain ⟨w0', w8⟩ := hok h0
      rw [w8]
      refine .inr ⟨w0', ?_, ?_⟩
      · exact (hmv.pre hA.fr (fun q h => win_mapped hpre (hF48' q h)) hA.kept hl1
          fun i hi h => not_old hpre (.inl (hF48' _ h)) (old_byte hpre hi)).post hfr3
          (fun q h => ⟨top_mapped hpre (.inr h), not_old hpre (.inr (.inl h))⟩)
          (fun q h => (top_keep hpre hA ho (.inr h)).2) hk3 hl3
      · refine ((hA.fr.trans hf2).trans hfr3).mono fun q h => ?_
        rcases h with (h | h | h | h | h) | h
        · exact .inr (.inr (.inr (.inr (hF48 q h))))
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (hW88 q h))))
        · exact .inl h
  · have hs1 := hA.kept q hs
    refine hk3 q ?_
    by_cases h0 : reg st2.data .rax = 0
    · exact (ho.1 h0).2.2 q hs1
    · exact (ho.2 h0).2.2 q hq hs1

/-! ## The walks to the calls -/

/-- **The `__rust_alloc` path**, nonnull. -/
theorem allocPathNN [Host] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hp : Placed c k)
    (hD : run c jt [] 37 SC = run rc rj [] 37 SC) (hB : run c jt [] 38 SB = run rc rj [] 38 SB)
    (hal : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc12___rust_alloc") RustAlloc.Pre
      (MallocKit.NonNull RustAlloc.Post))
    {m : MachineData} (hpre : Pre m) (hfit : fits m) (hc0 : capOf m = 0) {st : MachineState}
    (hm : Match (EA m) wA.S1 st.data) (hpc : st.pc = Host.addrOf (k + 37)) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostNN m st.data) st := by
  ok_split wA_ok with hcut1 hdi1 hsi1 hcut2 hdi2 hsi2 hdx2 hcx2 hsp3 hcs3 hl30 hl38 hww3 hr3
  refine toCall hp hpre hcut1 hm hpc (hD.trans wD) wD_ok fun st1 hpc1 hA hr => ?_
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have g := hpre.wG
  unfold NoWrap at w0
  unfold Apart at g
  have hrsi : reg st1.data .rsi = reg m .r8 := (hr .rsi (by simp [regs10])).trans (hm.regs .rsi _ hsi1)
  have hrdi : (reg st1.data .rdi).toNat = nsz m := by
    rw [show reg st1.data .rdi = BitVec.ofNat 64 (nsz m) from
      ((hr .rdi (by simp [regs10])).trans (hm.regs .rdi _ hdi1)).trans mulS_eval, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (nsz_lt hfit)
  have hRW : (RustAlloc.W st1.data).toNat = (rspOf m).toNat - 48 - (stack + 32) := by
    unfold RustAlloc.W; rw [hA.sp, toNat_below (by omega), hF]
  obtain ⟨hRm, hRn⟩ := part_ok hpre.wMap hpre.wNw hA.kept (b := RustAlloc.W st1.data) (n := stack + 40)
    (by omega) (by omega)
  have hpreA : RustAlloc.Pre st1.data :=
    ⟨by show (reg st1.data .rsi).toNat = 2 ^ (reg st1.data .rsi).toNat.log2; rw [hrsi]; exact hpre.al2,
      by rw [hA.sp, hF]; omega, hRm, hRn, by unfold Apart; omega, hA.df.trans hpre.df⟩
  refine call_leaf (env := EA m) hpc1 hal hpreA fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨⟨hnull, hok, hsv⟩, hnz⟩ := hQ
  have hRW' : ∀ q, InRange (RustAlloc.W st1.data) (stack + 32) q → InRange (W m) (stack + 88) q := fun q h => by
    revert h; range_omega
  have ho0 : osz m = 0 := by simp [osz, hc0]
  have ho : Outcome m st1.data st2.data := by
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨hs, hf⟩ := hnull h0
      exact ⟨hs, hf.mono fun q h => h.elim .inl (.inr ∘ hRW' q), hsv.2.1⟩
    · obtain ⟨hF', hal', hA', hf⟩ := hok h0
      rw [RustAlloc.sizeOf, hrdi] at hF' hA' hf
      rw [RustAlloc.alignOf, hrsi] at hal'
      rw [ho0]
      exact ⟨moved_of_fresh h0 hF' hal' hA', hf.mono fun q h => h.elim (.inr ∘ .inl) fun h =>
        h.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ hRW' q), fun q _ hq => hsv.2.1 q hq⟩
  exact finishNN (i := 38) hp hB hpre hfit hA ho hsv.1 hsv.2.2 hsp2 hpc2 hnz

/-- **The `__rust_realloc` path**, nonnull. -/
theorem reallocPathNN [Host] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hp : Placed c k)
    (hC : run c jt [] 30 SC = run rc rj [] 30 SC) (hB : run c jt [] 31 SB = run rc rj [] 38 SB)
    (hrl : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc14___rust_realloc") Realloc.Pre
      (MallocKit.NonNull Realloc.Post))
    {m : MachineData} (hpre : Pre m) (hfit : fits m) (hc0 : capOf m ≠ 0) {st : MachineState}
    (hm : Match (EA m) wA.S2 st.data) (hpc : st.pc = Host.addrOf (k + 30)) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostNN m st.data) st := by
  ok_split wA_ok with hcut1 hdi1 hsi1 hcut2 hdi2 hsi2 hdx2 hcx2 hsp3 hcs3 hl30 hl38 hww3 hr3
  refine toCall hp hpre hcut2 hm hpc (hC.trans wC) wC_ok fun st1 hpc1 hA hr => ?_
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have hal := hpre.al
  have w0 := hpre.wNw; have g := hpre.wG
  unfold NoWrap at w0
  unfold Apart at g
  obtain ⟨hp0, hlive, hmap, hnw, hg, hw, -⟩ := hpre.own hc0
  have hpn : 1 ≤ (ptrOf m).toNat := by
    rcases Nat.eq_zero_or_pos (ptrOf m).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hp0
    · exact h
  have hnw' := hnw
  unfold NoWrap at hnw'
  unfold Apart at hw
  have hn0 : capOf m * elemOf m ≠ 0 := Nat.mul_ne_zero hc0 hpre.e0
  have ho : osz m = capOf m * elemOf m := by simp [osz, hc0]
  have hrdi : reg st1.data .rdi = ptrOf m := (hr .rdi (by simp [regs10])).trans (hm.regs .rdi _ hdi2)
  have hrdx : reg st1.data .rdx = reg m .r8 := (hr .rdx (by simp [regs10])).trans (hm.regs .rdx _ hdx2)
  have hrsi : (reg st1.data .rsi).toNat = osz m := by
    rw [show reg st1.data .rsi = reg m .rsi * reg m .r9 from (hr .rsi (by simp [regs10])).trans (hm.regs .rsi _ hsi2),
      BitVec.toNat_mul, ho]
    exact Nat.mod_eq_of_lt (by unfold capOf elemOf at hnw'; omega)
  have hrcx : (reg st1.data .rcx).toNat = nsz m := by
    rw [show reg st1.data .rcx = BitVec.ofNat 64 (nsz m) from
      ((hr .rcx (by simp [regs10])).trans (hm.regs .rcx _ hcx2)).trans mulS_eval, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (nsz_lt hfit)
  have hRW : (Realloc.W st1.data).toNat = (rspOf m).toNat - 48 - (stack + 48) := by
    unfold Realloc.W; rw [hA.sp, toNat_below (by omega), hF]
  have hRZ : (Realloc.Z st1.data).toNat = (rspOf m).toNat - 48 - 88 := by
    unfold Realloc.Z; rw [hA.sp, toNat_below (by omega), hF]
  obtain ⟨hRm, hRn⟩ := part_ok hpre.wMap hpre.wNw hA.kept (b := Realloc.W st1.data) (n := stack + 56)
    (by omega) (by omega)
  obtain ⟨hZm, hZn⟩ := part_ok hpre.wMap hpre.wNw hA.kept (b := Realloc.Z st1.data) (n := 48) (by omega) (by omega)
  have hl1 : ∀ q, live st1.data.dmem q = live m.dmem q := live_of_same hA.fr fun i hi h => by
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    revert h; range_omega
  have hold : Realloc.oldOf st1.data = capOf m * elemOf m := hrsi.trans ho
  have hptr : Realloc.ptrOf st1.data = ptrOf m := hrdi
  have hpreR : Realloc.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hRm, hRn, ?_, hZm, hZn, ?_, ?_, hA.df.trans hpre.df⟩
    · show (reg st1.data .rdx).toNat = 2 ^ (reg st1.data .rdx).toNat.log2; rw [hrdx]; exact hpre.al2
    · show (reg st1.data .rcx).toNat ≠ 0; rw [hrcx]; exact Nat.mul_ne_zero hpre.e0 hpre.c0
    · rw [hold]; exact hn0
    · rw [hptr]; exact hp0
    · rw [hptr, hold, hl1]; exact hlive
    · rw [hptr, hold]; exact hmap.of_kept hA.kept
    · rw [hptr, hold]; exact hnw
    · rw [hptr, hold]; exact hg
    · rw [hptr, hold]; unfold Apart; omega
    · rw [hptr, hold]; unfold Apart; omega
    · rw [hA.sp, hF]; omega
    · rw [hA.sp, hF]; omega
    · unfold Apart; omega
    · unfold Apart; omega
    · rw [hA.sp, hF]; omega
  refine call_leaf (env := EA m) hpc1 hrl hpreR fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨⟨hnull, hok⟩, hnz⟩ := hQ
  simp only [Realloc.ptrOf, Realloc.oldOf, Realloc.newOf, Realloc.alignOf] at hnull hok
  rw [hrdi, hrsi, hrcx, hrdx] at hok
  have hRW' : ∀ q, InRange (Realloc.W st1.data) (stack + 48) q → InRange (W m) (stack + 88) q := fun q h => by
    revert h; range_omega
  have hRZ' : ∀ q, InRange (Realloc.Z st1.data) 40 q → InRange (W m) (stack + 88) q := fun q h => by
    revert h; range_omega
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := by
    intro r hr'
    by_cases h0 : reg st2.data .rax = 0
    · exact (hnull h0).2.2.1 r hr'
    · exact (hok h0).2.2.2.2.2.2.2.2.2.2.2.1 r hr'
  have hdf : st2.data.df = st1.data.df := by
    by_cases h0 : reg st2.data .rax = 0
    · exact (hnull h0).2.2.2.2
    · exact (hok h0).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hout : Outcome m st1.data st2.data := by
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨hs, hf, hsv⟩ := hnull h0
      exact ⟨hs, hf.mono fun q h => h.elim .inl (.inr ∘ hRW' q), hsv.2.1⟩
    · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := hok h0
      refine ⟨⟨h0, n1, n2, n3, n4, n5, n6, n7, n8, fun _ => n9, fun q hq hq' => n10 q (hq (by rw [ho]; exact hn0))
        hq'⟩, n11.mono fun q h => ?_, n12.2.1⟩
      rcases h with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (hRW' q h)))
      · exact .inr (.inr (.inr (hRZ' q h)))
  exact finishNN (i := 31) hp hB hpre hfit hA hout hcs hdf hsp2 hpc2 hnz

/-- **The contract from allocators that succeed**: placed anywhere, a code whose walks are the reference copy's writes
`finish_grow`'s result, `Ok` for a valid layout. -/
theorem specNN [Host] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hp : Placed c k)
    (hA : run c jt [30, 37] 0 SA = run rc rj [30, 37] 0 SA) (hC : run c jt [] 30 SC = run rc rj [] 30 SC)
    (hD : run c jt [] 37 SC = run rc rj [] 37 SC) (hB : run c jt [] 38 SB = run rc rj [] 38 SB)
    (hB' : run c jt [] 31 SB = run rc rj [] 38 SB)
    (hal : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc12___rust_alloc") RustAlloc.Pre
      (MallocKit.NonNull RustAlloc.Post))
    (hrl : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc14___rust_realloc") Realloc.Pre
      (MallocKit.NonNull Realloc.Post)) :
    Spec (Host.addrOf k) Pre PostNN := by
  intro m hpre
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  obtain ⟨hFm, hFn, hoF, hFW⟩ := frame_ok hpre
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) 0
  have hm : Match (EA m) SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨(ptr0 rfl).symm, ((eval_ptr rfl 48).trans (f48 m)).symm, trivial⟩ trivial trivial trivial
  have hal' := pow2_le hpre.al2 (reg m .r8).isLt
  ok_split wA_ok with hcut1 hdi1 hsi1 hcut2 hdi2 hsi2 hdx2 hcx2 hsp3 hcs3 hl30 hl38 hww3 hr3
  refine walk_then hp (hA.trans wA) hwf (by walk_ret) rfl hm ⟨fun st ⟨_, hc, _⟩ => ?_,
    fun st ⟨hm1, hc, hpc⟩ => ?_, fun st ⟨hm2, hc, hpc⟩ => ?_, fun st ⟨hm3, hc, hpc⟩ => .done _ ?_,
    trivial⟩
  · -- `new_cap * elem_size` zero: excluded.
    have hok : okC.eval (EA m) = true := hc.2.2.1
    have hfit := (ok_eval hal').mp hok
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 mulS mulS) (.lit 0)).eval (EA m) = true := hc.1
    rw [zS_eval, mulS_eval] at h1
    have h2 := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nsz_lt hfit)] at h2
    exact absurd h2 (Nat.mul_ne_zero hpre.e0 hpre.c0)
  · -- No old block: `__rust_alloc`.
    have hok : okC.eval (EA m) = true := hc.2.2.1
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval (EA m) = true := hc.2.1
    rw [zS_eval] at h1
    exact allocPathNN hp hD hB hal hpre ((ok_eval hal').mp hok)
      (show (reg m .rsi).toNat = 0 by rw [show reg m .rsi = 0 from h1]; rfl) hm1 hpc
  · -- The old block: `__rust_realloc`.
    have hok : okC.eval (EA m) = true := hc.2.1
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval (EA m) = false := hc.1
    have hc0 : capOf m ≠ 0 := fun h => by
      have e : reg m .rsi = 0 := BitVec.eq_of_toNat_eq (by rw [show (reg m .rsi).toNat = 0 from h]; rfl)
      rw [(zS_eval (EA m) (.reg .rsi)).mpr e] at h1
      exact absurd h1 (by decide)
    exact reallocPathNN hp hC hB' hrl hpre ((ok_eval hal').mp hok) hc0 hm2 hpc
  · -- An invalid layout: `Err(CapacityOverflow)`.
    have hok : okC.eval (EA m) = false := hc.1
    have hnf : ¬fits m := fun h => by rw [(ok_eval hal').mpr h] at hok; exact absurd hok (by decide)
    have w0 := hpre.wNw; have o0 := hpre.oNw; have b0 := base_nw (self := ‹AllocModel›)
    have g := hpre.wG; have og := hpre.oG
    unfold NoWrap at w0 o0 b0
    unfold Apart at g og
    have hw : ∀ o, o + 8 ≤ 24 → word st.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wA.S3.mem 0 o 8).eval (EA m) :=
      fun o ho => hm3.word hwf (r := 0) (sz := 24) (by rw [hr3]; rfl) rfl ho
    have hfr : SameOutside m.dmem st.data.dmem (fun q => InRange (outOf m) 16 q ∨ InRange (W m) (stack + 136) q) := by
      refine (hm3.sameOutside_within hwf hww3).mono fun q hq => ?_
      obtain ⟨p, hp', b, sz, hb, h1, h2⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> dsimp only at h1 h2
      · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        left; rw [inRange_iff (by omega)]; omega
      · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        right; rw [inRange_iff (by omega)]; omega
    refine ⟨exit_ret (r := 1) (o := 48) rfl hFm (by decide) (by rw [f48]) hpc,
      exit_rsp hm3 (r := 1) (k := 56) rfl hsp3 (f56 m), ⟨fun _ => ⟨?_, ?_, ?_, hfr⟩, fun h => absurd h hnf,
      ⟨hm3.calleeSaved hcs3, fun q _ hs => hm3.kept hwf q hs, hm3.df⟩⟩, fun h => absurd h hnf⟩
    · have e := hw 0 (by decide)
      simp only [BitVec.add_zero] at e
      rw [e, hl30]; rfl
    · rw [hw 8 (by decide), hl38]; rfl
    · exact live_of_same hfr fun i hi h => by revert h; range_omega


end

end

end X86.Pilot.FinishGrow
