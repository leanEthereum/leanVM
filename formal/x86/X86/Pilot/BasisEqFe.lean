module

public import X86.Pilot.BasisEqEq
public import X86.Pilot.NC35Body

/-!
# `eq_part`: `vec![F128::ZERO; 1 << (end - start)]`

`w35` computes `1 << (end - start)` and calls `<F128 as SpecFromElem>::from_elem` with the result's `Vec` slot at 40
in the frame; `A42` is the point after it returns: the zeroed buffer `p` of capacity `c`, the table as at `A35`.
-/

namespace X86.Pilot.BasisEq

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Basis_eq_part_396ddf76
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)
open X86.Pilot.FromSums (inR_ex none_of_kept)

@[expose] public section

def feL : Label := X86.Code.F.From_elem_7ea7f35c.sym

/-- A byte of a fresh block is no byte of a range that was data memory. -/
theorem fresh_out [AllocModel] {d0 d : DataMem} {q : BitVec 64} {n : Nat} (hF : Fresh d0 d q n) {b : BitVec 64}
    {L : Nat}
    (hm : Mapped d0 b L) {i : Nat} (hi : i < n) : ¬InRange b L (q + BitVec.ofNat 64 i) := fun h => by
  obtain ⟨u, hu, he⟩ := inR_ex h
  have h1 := hm u hu
  rw [← he, hF.2.1 i hi] at h1
  exact absurd h1 (by decide)

theorem inR_mono {a x : BitVec 64} {n N : Nat} (h : InRange a n x) (hle : n ≤ N) : InRange a N x := by
  unfold InRange at h ⊢
  omega

theorem lenR_le {m : MachineData} (hse : eOf m - sOf m ≤ 58) : lenR m ≤ 2 ^ 58 :=
  Nat.pow_le_pow_right (by decide) hse

section
variable [XHostV] [AllocModel]

/-- Back from `from_elem`: the zeroed buffer `p` of capacity `c`, its `Vec` at 40 in the frame. -/
structure A42 (k : Nat) (m : MachineData) (q p : BitVec 64) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 42)
  rsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outOf m
  rbp : reg st.data .rbp = BitVec.ofNat 64 (midOf m)
  r12 : reg st.data .r12 = R 112 m + BitVec.ofNat 64 40
  r13 : reg st.data .r13 = BitVec.ofNat 64 (kOf m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (eOf m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (offOf m)
  cf : CallFrame m (R 112 m) (ws m) st.data
  w16 : word st.data.dmem (R 112 m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (2 ^ kOf m)
  w24 : word st.data.dmem (R 112 m + BitVec.ofNat 64 24) = q
  w32 : word st.data.dmem (R 112 m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (2 ^ kOf m)
  w40 : word st.data.dmem (R 112 m + BitVec.ofNat 64 40) = BitVec.ofNat 64 c
  w48 : word st.data.dmem (R 112 m + BitVec.ofNat 64 48) = p
  w56 : word st.data.dmem (R 112 m + BitVec.ofNat 64 56) = BitVec.ofNat 64 (lenR m)
  q0 : q ≠ 0
  fresh : Fresh m.dmem st.data.dmem q (16 * 2 ^ kOf m)
  lq : live st.data.dmem q = some (16 * 2 ^ kOf m)
  tbl : TblAt st.data.dmem q (eqT (ptV m) (kOf m)) (2 ^ kOf m)
  cl : lenR m ≤ c
  c63 : c * 16 < 2 ^ 63
  p0 : p ≠ 0
  pfresh : Fresh m.dmem st.data.dmem p (c * 16)
  pq : Apart p (c * 16) q (16 * 2 ^ kOf m)
  lp : live st.data.dmem p = some (c * 16)
  zero : ∀ t < lenR m, word st.data.dmem (p + BitVec.ofNat 64 (16 * t)) = 0 ∧
    word st.data.dmem (p + BitVec.ofNat 64 (16 * t + 8)) = 0
  fr : SameOutside m.dmem st.data.dmem (fun a => InRange base size a ∨ InRange (W 408 m) (stack + 408) a ∨
    m.dmem.get? a = none)
  lv : ∀ a, (m.dmem.get? a).isSome → live st.data.dmem a = live m.dmem a

/-- A byte of a block fresh at the entry is outside the window. -/
theorem fresh_notW {m : MachineData} (hpre : Pre m) {d : DataMem} {q : BitVec 64} {n : Nat}
    (hF : Fresh m.dmem d q n) {i : Nat} (hi : i < n) {L : Nat} (hL : L ≤ stack + 416) :
    ¬InRange (W 408 m) L (q + BitVec.ofNat 64 i) := fun h =>
  fresh_out hF hpre.stk.wMap hi (inR_mono h hL)

/-- **`vec![0; 1 << (end - start)]`**: from `eq_table_serial`'s return to `from_elem`'s. -/
theorem toFe {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemF128.Pre NC35Body.FeLv)
    {m : MachineData} (hpre : Pre m) {q : BitVec 64} (st : MachineState) (hA : A35 k m q st) :
    Eventually (stepX) (fun st' => ∃ p c, A42 k m q p c st') st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hA.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hF := hA.fresh
  have hL58 := lenR_le hpre.e58
  let E := Env.ofMachine st.data [(R 112 m, 120)] (fun _ => 0) (Host.addrOf (k + 42)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S35 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  walk_open hp w35 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split w35_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 112 m) 8) := by
    have h := hm1.sameOutside_range hwf o9 (r := 0) (sz := 120) (lo := 0) (hi := 8) rfl (hFn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hcf1 : CallFrame m (R 112 m) (ws m) st1.data :=
    CallFrame.walk hA.cf hm1 hwf o9 (r := 0) (sz := 120) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hsp1 : rspOf st1.data = R 112 m := (hm1.regs .rsp _ o6).trans (ptr0 rfl)
  have hR : (rspOf st1.data).toNat = (rspOf m).toNat - 112 := by rw [hsp1, g2]
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 (lenR m) := by
    refine (hm1.regs .rsi _ o4).trans ?_
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .sub .W32
      (UnOp.apply .trunc .W32 (reg st.data .r14)) (reg st.data .r12)) = _
    rw [hA.r14, hA.r12, one_shl hpre.se hpre.e63]
    rfl
  have eo : FromElemF128.outOf st1.data = R 112 m + BitVec.ofNat 64 40 := (hm1.regs .rdi _ o5).trans (eval_ptr rfl 40)
  have hn : FromElemF128.nOf st1.data = lenR m := by
    unfold FromElemF128.nOf
    rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hL58])]
  have eW : (FromElemF128.W st1.data).toNat = (rspOf m).toNat - (stack + 408) := by
    unfold FromElemF128.W
    rw [toNat_below (by omega_only [hR, g0]), hR]
    omega_only [g0]
  have eO : (R 112 m + BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 72 := by
    rw [toNat_add_ofNat _ _ (by omega_only [g0, g2, g3]), g2]
    omega_only [g0]
  obtain ⟨wM0, wN⟩ := win_part hpre (d := m.dmem) (fun _ h => h) (b := FromElemF128.W st1.data) (n := stack + 304)
    (by omega_only [eW, g0]) (by omega_only [eW, g0])
  have wM := wM0.of_kept hkm
  obtain ⟨oM, oN⟩ := win_part hpre hkm (b := R 112 m + BitVec.ofNat 64 40) (n := 24) (by omega_only [eO, g0])
    (by omega_only [eO, g0])
  have wG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at wG
  unfold NoWrap at b0
  rw [g1] at wG
  have hP : FromElemF128.Pre st1.data := by
    refine ⟨by omega_only [hR, g0], by rw [hR]; have := hpre.al; omega_only [this, g0], wM, wN,
      by unfold Apart; rw [eW]; omega_only [wG, g0, b0], by rw [eo]; exact oM, by rw [eo]; exact oN,
      by rw [eo]; unfold Apart; rw [eO, eW]; omega_only [g0],
      by rw [eo]; unfold Apart; rw [eO]; omega_only [wG, g0, b0],
      by rw [hn]; omega_only [hL58], hm1.df.trans (hA.cf.df.trans hpre.stk.df)⟩
  obtain ⟨hFm1, -⟩ := frame_ok hpre hkm
  let X : BitVec 64 → Prop := fun a => InRange (FromElemF128.outOf st1.data) 24 a ∨ InRange base size a ∨
    InRange (FromElemF128.W st1.data) (stack + 296) a ∨ st1.data.dmem.get? a = none
  have notX : ∀ j, j < 120 → ¬(40 ≤ j ∧ j < 64) → ¬X (R 112 m + BitVec.ofNat 64 j) := by
    intro j hj hj2 hx
    have hn' := hFn
    unfold NoWrap at hn'
    rcases hx with h | h | h | h
    · rw [eo, inRange_iff (by omega_only [eO, g0, g3]), eO, toNat_add_ofNat _ _ (by omega_only [hn', hj]),
        g2] at h
      omega_only [h, hj, hj2, g0]
    · exact not_inRange_of_apart (apartRG hpre) hFn base_nw hj h
    · rw [inRange_iff (by omega_only [eW, g0, g3]), toNat_add_ofNat _ _ (by omega_only [hn', hj]), eW, g2] at h
      omega_only [h, hj, g0]
    · have := hFm1 j hj
      rw [h] at this
      exact absurd this (by decide)
  have hX : ∀ p ∈ ws m, ∀ j < 8, ¬X (R 112 m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    intro p hp j hj hx
    have ho : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact notX (p.1 + j) (by omega) (by omega) hx
  refine CallFrame.step hcf1 hpc1 hfe hP (X := X) (fun d' hq => ⟨hq.1.2.2.2.2.2.2.1, hq.1.2.2.2.2.2.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨FromElemF128.ptrO st1.data st2.data,
      FromElemF128.capO st1.data st2.data, ?_⟩
  obtain ⟨⟨h16, hcl, hc63, hnz, hz, -, hfr, hsv⟩, hlvL⟩ := hq
  rw [hn] at hcl hz hlvL
  rw [eo] at h16 hfr
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hc0 : FromElemF128.capO st1.data st2.data ≠ 0 := by
    have := Nat.one_le_two_pow (n := eOf m - sOf m)
    unfold lenR at hcl
    omega
  obtain ⟨hp0, hpF, hpl⟩ := hnz hc0
  have hlv1 : ∀ a, live st1.data.dmem a = live st.data.dmem a := live_frame hpre (by decide) hf1
  have h16k := Nat.one_le_two_pow (n := kOf m)
  have hqM1 : Mapped st1.data.dmem q (16 * 2 ^ kOf m) := hF.2.2.1.of_kept hk1
  have hpq : Apart (FromElemF128.ptrO st1.data st2.data) (FromElemF128.capO st1.data st2.data * 16) q
      (16 * 2 ^ kOf m) := AllocZeroed.fresh_apart hpF (by omega) hqM1 (by omega) hF.1
  have hpne : FromElemF128.ptrO st1.data st2.data ≠ q := fun he => by
    have h1 := hpF.2.1 0 (by omega)
    have h2 := hqM1 0 (by omega)
    rw [BitVec.add_zero, he] at h1
    rw [BitVec.add_zero, h1] at h2
    exact absurd h2 (by decide)
  have hRw : ∀ o, 8 ≤ o → o + 8 ≤ 40 → word st2.data.dmem (R 112 m + BitVec.ofNat 64 o) =
      word st.data.dmem (R 112 m + BitVec.ofNat 64 o) := by
    intro o ho1 ho2
    have hn' := hFn
    unfold NoWrap at hn'
    refine (hf1.trans hfr).word fun j hj h => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with h | h
    · rw [inRange_iff (by omega_only [hn']), toNat_add_ofNat _ _ (by omega_only [hn', hj, ho2])] at h
      omega_only [h, hj, ho1]
    · have hx : X (R 112 m + BitVec.ofNat 64 (o + j)) := by
        rcases h with h | h | h | h
        · exact .inl (by rw [eo]; exact h)
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
      exact notX (o + j) (by omega) (by omega) hx
  have hqk : ∀ i < 16 * 2 ^ kOf m, ¬(InRange (R 112 m) 8 (q + BitVec.ofNat 64 i) ∨
      (InRange (R 112 m + BitVec.ofNat 64 40) 24 (q + BitVec.ofNat 64 i) ∨
        InRange base size (q + BitVec.ofNat 64 i) ∨
        InRange (FromElemF128.W st1.data) (stack + 296) (q + BitVec.ofNat 64 i) ∨
        st1.data.dmem.get? (q + BitVec.ofNat 64 i) = none)) := by
    intro i hi h
    rcases h with h | h | h | h | h
    · exact fresh_out hF (frame_ok hpre (d := m.dmem) fun _ h => h).1 hi (inR_mono h (by omega))
    · exact fresh_out hF (win_part hpre (d := m.dmem) (fun _ h => h) (b := R 112 m + BitVec.ofNat 64 40) (n := 24)
        (by omega_only [eO, g0]) (by omega_only [eO, g0])).1 hi h
    · exact not_inRange_of_apart hF.2.2.2 hF.1 base_nw hi h
    · exact fresh_out hF wM0 hi (inR_mono h (by omega))
    · have := hqM1 i hi
      rw [h] at this
      exact absurd this (by decide)
  have hqw : ∀ o, o + 8 ≤ 16 * 2 ^ kOf m → word st2.data.dmem (q + BitVec.ofNat 64 o) =
      word st.data.dmem (q + BitVec.ofNat 64 o) := fun o ho => (hf1.trans hfr).word fun j hj h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact hqk (o + j) (by omega) h
  refine ⟨hpc2, rsp_back (o := 0) (by rw [hsp1, BitVec.add_zero]) hsp2,
    (hcs2 .rbx rfl).trans ((reg_all hm1 o1 (by simp)).trans hA.rbx),
    (hcs2 .rbp rfl).trans ((reg_all hm1 o1 (by simp)).trans hA.rbp),
    (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ o7).trans (eval_ptr rfl 40)),
    (hcs2 .r13 rfl).trans ((reg_all hm1 o1 (by simp)).trans hA.r13),
    (hcs2 .r14 rfl).trans ((reg_all hm1 o1 (by simp)).trans hA.r14),
    (hcs2 .r15 rfl).trans ((reg_all hm1 o1 (by simp)).trans hA.r15), hcf2,
    (hRw 16 (by decide) (by decide)).trans hA.w16, (hRw 24 (by decide) (by decide)).trans hA.w24,
    (hRw 32 (by decide) (by decide)).trans hA.w32, ?_, ?_, ?_, hA.q0,
    ⟨hF.1, hF.2.1, hqM1.of_kept hk2, hF.2.2.2⟩, ?_, fun j hj => ?_, hcl, hc63, hp0,
    ⟨hpF.1, fun i hi => none_of_kept hkm (hpF.2.1 i hi), hpF.2.2.1, hpF.2.2.2⟩, hpq, hpl, hz,
    (hA.fr.trans (hf1.trans hfr)).mono fun a h => ?_, fun a ha => ?_⟩
  · show _ = BitVec.ofNat 64 (word st2.data.dmem (FromElemF128.outOf st1.data)).toNat
    rw [eo]
    exact ofNatTo _
  · show _ = word st2.data.dmem (FromElemF128.outOf st1.data + BitVec.ofNat 64 8)
    rw [eo, ← add_ofNat_add]
  · show word _ (R 112 m + BitVec.ofNat 64 (40 + 16)) = _
    rw [add_ofNat_add]
    exact h16.trans hsi
  · rw [hlvL q (fun _ => Ne.symm hpne) (by have h := hqM1 0 (by omega); rwa [BitVec.add_zero] at h), hlv1]
    exact hA.lq
  · obtain ⟨t0, t1⟩ := hA.tbl j hj
    refine ⟨(hqw _ (by omega)).trans t0, ?_⟩
    rw [← add_ofNat_add, hqw _ (by omega), add_ofNat_add]
    exact t1
  · rcases h with (h | h | h) | (h | h | h | h | h)
    · obtain ⟨u, hu, rfl⟩ := inR_ex h
      exact .inr (.inr (hF.2.1 u hu))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inl (inW_sub hpre (by omega_only []) (by omega_only [g0, g2]) (by omega_only [g0, g2]) h))
    · exact .inr (.inl (inW_sub hpre (by omega_only []) (by omega_only [eO, g0]) (by omega_only [eO, g0]) h))
    · exact .inl h
    · exact .inr (.inl (inW_sub hpre (by omega_only []) (by omega_only [eW, g0]) (by omega_only [eW, g0]) h))
    · exact .inr (.inr (none_of_kept hkm h))
  · have hne : a ≠ FromElemF128.ptrO st1.data st2.data := fun he => by
      have h1 := hpF.2.1 0 (by omega)
      rw [BitVec.add_zero, ← he] at h1
      have h2 := hkm a ha
      rw [h1] at h2
      exact absurd h2 (by decide)
    rw [hlvL a (fun _ => hne) (hkm a ha), hlv1]
    exact hA.lv a ha

end

end

end X86.Pilot.BasisEq
