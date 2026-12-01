module

public import X86.Pilot.FromSumsDefs
public import X86.Auto.ETSDefs

/-!
# `from_sums`: the entry through `eq_table_serial(point[..10])`

`w0` pushes, checks `point.len() > 9` (the trap the precondition excludes) and calls `eq_table_serial` with the `Vec`
slot at 8 in the frame; `A19` is the point after it returns: the table `eqT (ptV m) 10` in a fresh block `q`.
-/

namespace X86.Pilot.FromSums

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.From_sums_9778c5b9
open X86.Pilot.EqTableSerial (El eqT TblAt)

@[expose] public section

def eqL : Label := X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.sym

theorem inR_ex {p x : BitVec 64} {n : Nat} (h : InRange p n x) : ∃ j < n, x = p + BitVec.ofNat 64 j :=
  ⟨(x - p).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hq : d.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

section
variable [XHostV] [AllocModel]

/-- Back from `eq_table_serial`: the table in the fresh block `q`, its `Vec` at 8 in the frame. -/
structure A19 (k : Nat) (m : MachineData) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 19)
  rsp : rspOf st.data = R 80 m + BitVec.ofNat 64 8
  rbp : reg st.data .rbp = R 80 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outOf m
  r12 : reg st.data .r12 = sP m
  r14 : reg st.data .r14 = pvOf m
  r15 : reg st.data .r15 = reg m .rcx
  cf : CallFrame m (R 80 m) (ws m) st.data
  w8 : word st.data.dmem (R 80 m + BitVec.ofNat 64 8) = BitVec.ofNat 64 1024
  w16 : word st.data.dmem (R 80 m + BitVec.ofNat 64 16) = q
  w24 : word st.data.dmem (R 80 m + BitVec.ofNat 64 24) = BitVec.ofNat 64 1024
  q0 : q ≠ 0
  fresh : Fresh m.dmem st.data.dmem q 16384
  lq : live st.data.dmem q = some 16384
  tbl : TblAt st.data.dmem q (eqT (ptV m) 10) 1024
  fr : SameOutside m.dmem st.data.dmem (Fr m q)
  lv : ∀ a, (m.dmem.get? a).isSome → live st.data.dmem a = live m.dmem a

/-- `eq_table_serial`'s stack at its entry, RSP at the frame's base. -/
theorem stk96 {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = R 80 m) (hk : Kept m.dmem d.dmem)
    (hdf : d.df = m.df) : Stk 96 d ∧ (W 96 d).toNat = (rspOf m).toNat - (stack + 176) := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hR : (rspOf d).toNat = (rspOf m).toNat - 80 := by rw [hsp, g2]
  have e : (W 96 d).toNat = (rspOf m).toNat - (stack + 176) := by
    unfold W
    rw [toNat_below (by omega), hR]
    omega
  have wG := hpre.stk.wG
  unfold Apart at wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  obtain ⟨wm, wn⟩ := win_part hpre hk (b := W 96 d) (n := stack + 96 + 8) (by omega) (by omega)
  exact ⟨⟨by omega, wm, wn, by unfold Apart; rw [e]; omega, hdf.trans hpre.stk.df⟩, e⟩

/-- **The entry**: through `eq_table_serial(point[..10])`. -/
theorem toEq {k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqL) X86.Auto.ETS.Pre X86.Auto.ETS.Post)
    {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => ∃ q, A19 k m q st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨hFm, hFn⟩ := frame_ok hpre (d := m.dmem) fun _ h => h
  have pW := hpre.pvW
  have pN := hpre.pvNw
  unfold Apart at pW
  unfold NoWrap at pN
  let E := Env.ofMachine m [(R 80 m, 88), (pvOf m, 24)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm, hFn⟩, ⟨hpre.pvMap, hpre.pvNw⟩] [g0, g1, g2, g3, pW, pN]
  have hm : Match E S0 m := by
    have h0 : Match E (init [88, 24] [(.rsp, .ptr 0 80)]) m := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((eval_ptr rfl 80).trans (r_add 80 m)).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show m.regs.get64 .rsi = _
    rw [Env.base_eq (b := pvOf m) (n := 24) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    rfl
  have hl16 : E.load 1 16 8 = word m.dmem (pvOf m + BitVec.ofNat 64 16) := load_eq (r := 1) rfl hpre.pvMap (by decide)
  have hl8 : E.load 1 8 8 = ptP m := load_eq (r := 1) rfl hpre.pvMap (by decide)
  have hlen := hpre.len
  unfold ptLen at hlen
  walk_open hp w0 hwf rfl hm [hl16] [hlen] as st1 hm1 hc1 hpc1
  ok_split w0_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 80 m) 80) := by
    have h := hm1.sameOutside_range hwf o18 (r := 0) (sz := 88) (lo := 0) (hi := 80) rfl (hFn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hsp1 : rspOf st1.data = R 80 m := (hm1.regs .rsp _ o7).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 88 → word st1.data.dmem (R 80 m + BitVec.ofNat 64 o) =
      (loadSym w0.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 88) (by rw [o19]; rfl) rfl ho
  have hcf1 : CallFrame m (R 80 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW1 32 (by decide)).trans (by rw [o11]; rfl)
    · exact (hW1 40 (by decide)).trans (by rw [o12]; rfl)
    · exact (hW1 48 (by decide)).trans (by rw [o13]; rfl)
    · exact (hW1 56 (by decide)).trans (by rw [o14]; rfl)
    · exact (hW1 64 (by decide)).trans (by rw [o15]; rfl)
    · exact (hW1 72 (by decide)).trans (by rw [o16]; rfl)
    · refine (hW1 80 (by decide)).trans ?_
      rw [o17]
      show E.load 0 80 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hFm (by decide), r_add]
  have hdi : reg st1.data .rdi = R 80 m + BitVec.ofNat 64 8 := (hm1.regs .rdi _ o5).trans (eval_ptr rfl 8)
  have hsi : reg st1.data .rsi = ptP m := (hm1.regs .rsi _ o4).trans hl8
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 10 := hm1.regs .rdx _ o3
  have hn1 : EqTableSerial.nOf st1.data = 10 := by unfold EqTableSerial.nOf; rw [hdx]; rfl
  obtain ⟨hstk, eW96⟩ := stk96 hpre hsp1 hk1 hm1.df
  have eR8 : (R 80 m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 72 := by
    rw [toNat_add_ofNat _ _ (by omega_only [g0, g2, g3]), g2]
    omega_only [g0]
  obtain ⟨oM, oN⟩ := win_part hpre hk1 (b := R 80 m + BitVec.ofNat 64 8) (n := 24) (by omega_only [eR8, g0])
    (by omega_only [eR8, g0])
  have wG := hpre.stk.wG
  have rW := hpre.rW
  have rN := hpre.rNw
  have tW := hpre.fW
  have tN := hpre.fNw
  unfold Apart at wG rW tW
  unfold NoWrap at rN tN
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hT : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) =
      word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) := fun o ho => hf1.word fun j hj h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact notR hpre hpre.fNw hpre.fW (by omega) (by decide) h
  have eo : EqTableSerial.outOf st1.data = R 80 m + BitVec.ofNat 64 8 := hdi
  have er : EqTableSerial.rP st1.data = ptP m := hsi
  have hP : X86.Auto.ETS.Pre st1.data := by
    refine ⟨hstk, by rw [hn1]; decide, by rw [eo]; exact oM, by rw [eo]; exact oN,
      by rw [eo]; unfold Apart; rw [eR8, eW96]; omega_only [g0],
      by rw [eo]; unfold Apart; rw [eR8]; omega_only [wG, g1, g0, b0],
      by rw [er, hn1]; exact hpre.rMap.of_kept hk1, by rw [er, hn1]; exact hpre.rNw,
      by rw [er, hn1]; unfold Apart; rw [eW96]; omega_only [rW, g1, g0], by rw [er, hn1]; exact hpre.rG,
      by rw [er, hn1, eo]; unfold Apart; rw [eR8]; omega_only [rW, g1, g0], hpre.fMap.of_kept hk1, hpre.fNw, hpre.fAl,
      ?_, (hT 8 (by decide)).trans hpre.f1, by unfold Apart; rw [eW96]; omega_only [tW, g1, g0], hpre.fG,
      by rw [eo]; unfold Apart; rw [eR8]; omega_only [tW, g1, g0]⟩
    have h := hT 0 (by decide)
    rw [BitVec.add_zero] at h
    exact h.trans hpre.f0
  have aRG := apartRG hpre
  let X : BitVec 64 → Prop := fun a => st1.data.dmem.get? a = none ∨ InRange base size a ∨ Cs m a
  have hQX : ∀ d', X86.Auto.ETS.Post st1.data d' → SameOutside st1.data.dmem d'.dmem X ∧ Saved st1.data d' := by
    intro d' hq
    obtain ⟨-, -, -, -, hF, -, -, hfr, hsv⟩ := hq
    refine ⟨hfr.mono fun a h => ?_, hsv⟩
    rcases h with h | h | h | h
    · rw [eo] at h
      exact .inr (.inr (inW_sub hpre (by omega_only []) (by omega_only [eR8, g0]) (by omega_only [eR8, g0]) h))
    · obtain ⟨u, hu, rfl⟩ := inR_ex h
      exact .inl (hF.2.1 u hu)
    · exact .inr (.inl h)
    · exact .inr (.inr (inW_sub hpre (by omega_only []) (by omega_only [eW96, g0]) (by omega_only [eW96, g0]) h))
  have hX : ∀ p ∈ ws m, ∀ j < 8, ¬X (R 80 m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    intro p hp j hj hx
    have ho : 32 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with h | h | h
    · have := (hFm.of_kept hk1) (p.1 + j) (by omega)
      rw [h] at this
      exact absurd this (by decide)
    · exact not_inRange_of_apart aRG hFn base_nw (by omega) h
    · have hn := hFn
      unfold NoWrap at hn
      unfold Cs at h
      rw [inRange_iff (by omega_only [g0, g1, g3]), toNat_add_ofNat _ _ (by omega_only [hn, ho, hj]), g1, g2] at h
      omega_only [h, g0, ho, hj]
  refine CallFrame.step hcf1 hpc1 heq hP hQX hX fun st2 hpc2 hsp2 hq hcf2 hcs2 =>
    .done _ ⟨EqTableSerial.blk st1.data st2.data, ?_⟩
  obtain ⟨h0, h16, hq0, -, hF, hadd, htb, hfr, -⟩ := hq
  have hlen1 : EqTableSerial.lenOf st1.data = 1024 := by unfold EqTableSerial.lenOf; rw [hn1]
  have hsz1 : EqTableSerial.szOf st1.data = 16384 := by unfold EqTableSerial.szOf; rw [hlen1]
  rw [hsz1] at hF hadd hfr
  rw [hlen1, eo] at h0
  rw [hlen1, eo, ← add_ofNat_add] at h16
  rw [hlen1, hn1] at htb
  have hrv : ∀ j < 10, ptV m j = EqTableSerial.rV st1.data j := by
    intro j hj
    have e1 : word st1.data.dmem (ptP m + BitVec.ofNat 64 (16 * j)) = word m.dmem (ptP m + BitVec.ofNat 64 (16 * j)) :=
      hf1.word fun i hi h => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
        exact notR hpre hpre.rNw hpre.rW (by omega) (by decide) h
    have e2 : word st1.data.dmem (ptP m + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) =
        word m.dmem (ptP m + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) := hf1.word fun i hi h => by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h
      exact notR hpre hpre.rNw hpre.rW (by omega) (by decide) h
    unfold ptV EqTableSerial.rV
    rw [er, e1, e2]
  have hk2 := hcf2.kept
  refine ⟨hpc2, rsp_back (o := 0) (by rw [hsp1, BitVec.add_zero]) hsp2,
    (hcs2 .rbp rfl).trans ((hm1.regs .rbp _ o6).trans (eval_ptr rfl 8)), (hcs2 .rbx rfl).trans (hm1.regs .rbx _ o2),
    (hcs2 .r12 rfl).trans (hm1.regs .r12 _ o8), (hcs2 .r14 rfl).trans (hm1.regs .r14 _ o9),
    (hcs2 .r15 rfl).trans (hm1.regs .r15 _ o10), hcf2, h0, ?_, h16, hq0,
    ⟨hF.1, fun i hi => none_of_kept hk1 (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩, hadd.1,
    fun j hj => by rw [eqT_congr hrv]; exact htb j hj, (hf1.trans hfr).mono fun a h => ?_,
    fun a ha => ?_⟩
  · show word _ _ = word st2.data.dmem (EqTableSerial.outOf st1.data + BitVec.ofNat 64 8)
    rw [eo, ← add_ofNat_add]
  · rcases h with h | (h | h | h | h)
    · exact .inr (.inr (inW_sub hpre (by omega_only []) (by omega_only [g0, g2]) (by omega_only [g0, g2]) h))
    · rw [eo] at h
      exact .inr (.inr (inW_sub hpre (by omega_only []) (by omega_only [eR8, g0]) (by omega_only [eR8, g0]) h))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (inW_sub hpre (by omega_only []) (by omega_only [eW96, g0]) (by omega_only [eW96, g0]) h))
  · have hne : a ≠ EqTableSerial.blk st1.data st2.data := fun he => by
      have h1 := hF.2.1 0 (by decide)
      rw [BitVec.add_zero, ← he] at h1
      have h2 := hk1 a ha
      rw [h1] at h2
      exact absurd h2 (by decide)
    rw [hadd.2 a hne, live_frame hpre (by decide) hf1]

end

end

end X86.Pilot.FromSums
