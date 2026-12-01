module

public import X86.Pilot.FromSumsEq

/-!
# `from_sums`: `field::dot(eq, sums)`

`w19` loads the table's pointer and length from its `Vec` and calls `dot`; `A25` is the point after it returns: the
value in RDX:RAX, `DotOk` describing what `dot` read.
-/

namespace X86.Pilot.FromSums

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.From_sums_9778c5b9
open X86.Pilot.EqTableSerial (El eqT TblAt)

@[expose] public section

def dotL : Label := X86.Code.F.Field_dot_132b9ce2.sym

section
variable [XHostV] [AllocModel]

/-- Back from `dot`: the value in RDX:RAX. -/
structure A25 (k : Nat) (m : MachineData) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 25)
  rsp : rspOf st.data = R 80 m + BitVec.ofNat 64 8
  rbp : reg st.data .rbp = R 80 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outOf m
  r13 : reg st.data .r13 = q
  r14 : reg st.data .r14 = pvOf m
  cf : CallFrame m (R 80 m) (ws m) st.data
  w8 : word st.data.dmem (R 80 m + BitVec.ofNat 64 8) = BitVec.ofNat 64 1024
  q0 : q ≠ 0
  fresh : Fresh m.dmem st.data.dmem q 16384
  lq : live st.data.dmem q = some 16384
  fr : SameOutside m.dmem st.data.dmem (Fr m q)
  lv : ∀ a, (m.dmem.get? a).isSome → live st.data.dmem a = live m.dmem a
  val : ∃ md, DotOk m md ∧ reg st.data .rax = FieldDot.rv md 0 ∧ reg st.data .rdx = FieldDot.rv md 1

/-- **`dot(eq, sums)`**: from `eq_table_serial`'s return to `dot`'s. -/
theorem toDot {k : Nat} (hp : Placed code k) (hdot : Spec (Labels.label dotL) FieldDot.Pre FieldDot.Post)
    {m : MachineData} (hpre : Pre m) {q : BitVec 64} (st : MachineState) (hA : A19 k m q st) :
    Eventually (stepX) (A25 k m q) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hA.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hF := hA.fresh
  let E := Env.ofMachine st.data [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 25)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S19 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, hA.rbp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl16 : E.load 0 16 8 = q := (load_eq (r := 0) rfl hFm (by decide)).trans hA.w16
  have hl24 : E.load 0 24 8 = BitVec.ofNat 64 1024 := (load_eq (r := 0) rfl hFm (by decide)).trans hA.w24
  walk_open hp w19 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split w19_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 80 m) 8) := by
    have h := hm1.sameOutside_range hwf o9 (r := 0) (sz := 88) (lo := 0) (hi := 8) rfl (hFn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hfrM : SameOutside m.dmem st1.data.dmem (Fr m q) := (hA.fr.trans hf1).mono fun a h => h.elim id fun h =>
    .inr (.inr (inW_sub hpre (by omega_only []) (by omega_only [g0, g2]) (by omega_only [g0, g2]) h))
  have hcf1 : CallFrame m (R 80 m) (ws m) st1.data :=
    CallFrame.walk hA.cf hm1 hwf o9 (r := 0) (sz := 88) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hsp1 : rspOf st1.data = R 80 m := (hm1.regs .rsp _ o7).trans (ptr0 rfl)
  have hR : (rspOf st1.data).toNat = (rspOf m).toNat - 80 := by rw [hsp1, g2]
  have eT : (FieldDot.T st1.data).toNat = (rspOf m).toNat - 1024 := by
    unfold FieldDot.T
    rw [toNat_below (by omega_only [hR, g0]), hR]
    omega_only [g0]
  have ha : FieldDot.aP st1.data = q := (hm1.regs .rdi _ o5).trans hl16
  have hn : FieldDot.nOf st1.data = 1024 := by
    unfold FieldDot.nOf
    rw [hm1.regs .rsi _ o4]
    show (E.load 0 24 8).toNat = _
    rw [hl24]
    rfl
  have hb : FieldDot.bP st1.data = sP m := (hm1.regs .rdx _ o3).trans hA.r12
  have hmn : FieldDot.mOf st1.data = 1024 := by
    unfold FieldDot.mOf
    rw [hm1.regs .rcx _ o2]
    show (st.data.regs.get64 .r15).toNat = _
    rw [show st.data.regs.get64 .r15 = reg m .rcx from hA.r15]
    exact hpre.sn
  obtain ⟨kM0, kN⟩ := win_part hpre (d := m.dmem) (fun _ h => h) (b := FieldDot.T st1.data) (n := 952)
    (by omega_only [eT, g0]) (by omega_only [eT, g0])
  have sW := hpre.sW
  have fW := hpre.fW
  unfold Apart at sW fW
  have hP : FieldDot.Pre st1.data := by
    refine ⟨by omega_only [hR, g0], kM0.of_kept hkm, kN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha, hn]; exact hF.2.2.1.of_kept hk1
    · rw [ha, hn]; exact hF.1
    · rw [hb, hmn]; exact hpre.sMap.of_kept hkm
    · rw [hb, hmn]; exact hpre.sNw
    · rw [ha, hn]; exact AllocZeroed.fresh_apart hF (by decide) kM0 (by decide) kN
    · rw [hb, hmn]; unfold Apart; rw [eT]; omega_only [sW, g1, g0]
    · rw [ha, hn, hb, hmn]; exact AllocZeroed.fresh_apart hF (by decide) hpre.sMap (by decide) hpre.sNw
    · intro _ _; rw [hn, hmn]
    · exact hpre.fMap.of_kept hkm
    · exact hpre.fNw
    · exact hpre.fAl
    · unfold Apart; rw [eT]; omega_only [fW, g1, g0]
  have hX : ∀ p ∈ ws m, ∀ j < 8, ¬InRange (FieldDot.T st1.data) 944 (R 80 m + BitVec.ofNat 64 p.1 +
      BitVec.ofNat 64 j) := by
    intro p hp j hj hx
    have ho : 32 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hn' := hFn
    unfold NoWrap at hn'
    rw [inRange_iff (by omega_only [eT, g0, g3]), BitVec.add_assoc, ← BitVec.ofNat_add,
      toNat_add_ofNat _ _ (by omega_only [hn', ho, hj]), eT, g2] at hx
    omega_only [hx, g0, ho, hj]
  refine CallFrame.step hcf1 hpc1 hdot hP (X := InRange (FieldDot.T st1.data) 944)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) hX fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx, hfr, hsv⟩ := hq
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hT : ∀ a, InRange (FieldDot.T st1.data) 944 a → InRange (W 1024 m) (stack + 976) a := fun a h =>
    inW_sub hpre (by omega_only []) (by omega_only [eT, g0]) (by omega_only [eT, g0]) h
  have hlv2 : ∀ a, live st2.data.dmem a = live st1.data.dmem a := MallocKit.live_eq hfr fun i hi h => by
    have wG := hpre.stk.wG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at wG
    unfold NoWrap at b0
    have h' := hT _ h
    rw [inRange_iff (by omega_only [g0, g1, g3]), toNat_add_ofNat _ _ (by omega_only [b0, hi]), g1] at h'
    rw [g1] at wG
    omega_only [h', wG, hi, g0]
  have hlv1 : ∀ a, live st1.data.dmem a = live st.data.dmem a := live_frame hpre (by decide) hf1
  have hw8 : word st2.data.dmem (R 80 m + BitVec.ofNat 64 8) = BitVec.ofNat 64 1024 := by
    refine ((hf1.trans hfr).word fun j hj h => ?_).trans hA.w8
    have hn' := hFn
    unfold NoWrap at hn'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with h | h
    · rw [inRange_iff (by omega_only [hn']), toNat_add_ofNat _ _ (by omega_only [hn', hj])] at h
      omega_only [h, hj]
    · rw [inRange_iff (by omega_only [eT, g0, g3]), toNat_add_ofNat _ _ (by omega_only [hn', hj]), eT, g2] at h
      omega_only [h, hj, g0]
  have hblk : ∀ o, o + 8 ≤ 16384 → word st1.data.dmem (q + BitVec.ofNat 64 o) = word st.data.dmem
      (q + BitVec.ofNat 64 o) := fun o ho => hf1.word fun j hj h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    obtain ⟨u, hu, he⟩ := inR_ex h
    have h1 := (frame_ok hpre (d := m.dmem) fun _ h => h).1 u (by omega)
    rw [← he, hF.2.1 _ (by omega)] at h1
    exact absurd h1 (by decide)
  have hok : DotOk m st1.data := by
    refine ⟨hn, hb, hmn, fun j hj => ?_, fun i hi h hh => ?_, ?_⟩
    · rw [ha]
      unfold FieldDot.eW
      obtain ⟨t0, t1⟩ := hA.tbl j hj
      constructor
      · rw [Nat.mul_zero, Nat.add_zero, hblk _ (by omega)]
        exact t0
      · rw [Nat.mul_one, hblk _ (by omega), add_ofNat_add]
        exact t1
    · unfold FieldDot.eW
      exact keepFr hpre hF (fun _ h => h) hfrM hpre.sMap hpre.sNw hpre.sG hpre.sW (by omega)
    · unfold FieldDot.gOf
      refine hfrM.word128 fun i hi h => ?_
      rcases h with h | h | h
      · exact RustAlloc.not_fresh hF (hpre.fMap i hi) h
      · exact not_inRange_of_apart hpre.fG hpre.fNw base_nw hi h
      · exact notW hpre hpre.fNw hpre.fW hi (by omega) h
  refine ⟨hpc2, rsp_back (o := 0) (by rw [hsp1, BitVec.add_zero]) hsp2,
    (hcs2 .rbp rfl).trans ((hm1.regs .rbp _ o6).trans (eval_ptr rfl 8)),
    (hcs2 .rbx rfl).trans ((reg_all hm1 o1 (by simp)).trans hA.rbx),
    (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ o8).trans hl16),
    (hcs2 .r14 rfl).trans ((reg_all hm1 o1 (by simp)).trans hA.r14), hcf2, hw8, hA.q0,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hk1.trans hk2), hF.2.2.2⟩, by rw [hlv2, hlv1]; exact hA.lq,
    (hfrM.trans hfr).mono fun a h => h.elim id fun h => .inr (.inr (inW_sub hpre (by omega_only [])
      (by omega_only [eT, g0]) (by omega_only [eT, g0]) h)), fun a ha => by rw [hlv2, hlv1]; exact hA.lv a ha,
    ⟨st1.data, hok, hax, hdx⟩⟩

end

end

end X86.Pilot.FromSums
