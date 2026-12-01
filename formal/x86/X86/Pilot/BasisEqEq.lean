module

public import X86.Pilot.BasisEqDefs
public import X86.Auto.ETSDefs
public import X86.Pilot.FromSumsEq

/-!
# `eq_part`: the entry through `eq_table_serial(point.get(start..mid).unwrap_or_default())`

`w0` pushes, asserts `start ≤ end` (the `clamp`'s trap, excluded), computes `mid` and the slice (`point + 16 start`
of `mid - start` elements, or the empty slice at 8 for `len < start`, `zS_eval`), and calls `eq_table_serial` with the
`Vec` slot at 16 in the frame; `A35` is the point after it returns: the table `eqT (ptV m) (kOf m)` in a fresh block.
-/

namespace X86.Pilot.BasisEq

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Basis_eq_part_396ddf76
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)
open X86.Pilot.FromSums (eqL inR_ex none_of_kept eqT_congr)

@[expose] public section

/-- The slice `eq_table_serial` gets. -/
def rB (m : MachineData) : BitVec 64 := if nOf m < sOf m then 8#64 else rS m

section
variable [XHostV] [AllocModel]

/-- Back from `eq_table_serial`: the table in the fresh block `q`, its `Vec` at 16 in the frame. -/
structure A35 (k : Nat) (m : MachineData) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 35)
  rsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outOf m
  rbp : reg st.data .rbp = BitVec.ofNat 64 (midOf m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (sOf m)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (kOf m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (eOf m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (offOf m)
  cf : CallFrame m (R 112 m) (ws m) st.data
  w16 : word st.data.dmem (R 112 m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (2 ^ kOf m)
  w24 : word st.data.dmem (R 112 m + BitVec.ofNat 64 24) = q
  w32 : word st.data.dmem (R 112 m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (2 ^ kOf m)
  q0 : q ≠ 0
  fresh : Fresh m.dmem st.data.dmem q (16 * 2 ^ kOf m)
  lq : live st.data.dmem q = some (16 * 2 ^ kOf m)
  tbl : TblAt st.data.dmem q (eqT (ptV m) (kOf m)) (2 ^ kOf m)
  fr : SameOutside m.dmem st.data.dmem (fun a => InRange q (16 * 2 ^ kOf m) a ∨ InRange base size a ∨
    InRange (W 408 m) (stack + 408) a)
  lv : ∀ a, (m.dmem.get? a).isSome → live st.data.dmem a = live m.dmem a

theorem k58 {m : MachineData} (hpre : Pre m) : kOf m ≤ 58 := by
  obtain ⟨h1, h2⟩ := mid_le (n := nOf m) hpre.se
  have := hpre.e58
  unfold kOf midOf
  omega

omit [XHostV] [AllocModel] in
/-- The empty slice for `len < start`: `kOf m = 0`. -/
theorem k0 {m : MachineData} (h : nOf m < sOf m) : kOf m = 0 := by
  unfold kOf midOf midN
  simp only [h, ↓reduceIte, Nat.sub_self]

/-- `eq_table_serial`'s stack at its entry, RSP at the frame's base. -/
theorem stk96 {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = R 112 m)
    (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df) : Stk 96 d ∧ (W 96 d).toNat = (rspOf m).toNat - (stack + 208) := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hR : (rspOf d).toNat = (rspOf m).toNat - 112 := by rw [hsp, g2]
  have e : (W 96 d).toNat = (rspOf m).toNat - (stack + 208) := by
    unfold W
    rw [toNat_below (by omega), hR]
    omega
  have wG := hpre.stk.wG
  unfold Apart at wG
  rw [g1] at wG
  obtain ⟨wm, wn⟩ := win_part hpre hk (b := W 96 d) (n := stack + 96 + 8) (by omega) (by omega)
  exact ⟨⟨by omega, wm, wn, by unfold Apart; rw [e]; omega, hdf.trans hpre.stk.df⟩, e⟩

/-- The slice's facts `eq_table_serial` needs, in both cases. -/
theorem rB_ok {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (rB m) (16 * kOf m) ∧ NoWrap (rB m) (16 * kOf m) ∧ Apart (rB m) (16 * kOf m) base size ∧
      ((rB m).toNat + 16 * kOf m ≤ (rspOf m).toNat - (stack + 408) ∨ (rspOf m).toNat + 8 ≤ (rB m).toNat ∨
        (16 * kOf m = 0 ∧ (rB m).toNat = 8)) := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  unfold rB
  by_cases h : nOf m < sOf m
  · simp only [h, ↓reduceIte, k0 h, Nat.mul_zero]
    exact ⟨fun _ hi => absurd hi (by omega), by unfold NoWrap; decide, hpre.e8 h, .inr (.inr (by simp))⟩
  · simp only [h, ↓reduceIte]
    have hw := hpre.rW (by omega)
    unfold Apart at hw
    rw [g1] at hw
    exact ⟨hpre.rMap (by omega), hpre.rNw (by omega), hpre.rG (by omega), by omega⟩

/-- **The entry**: through `eq_table_serial`. -/
theorem toEq {k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqL) X86.Auto.ETS.Pre X86.Auto.ETS.Post)
    {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => ∃ q, A35 k m q st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨hFm, hFn⟩ := frame_ok hpre (d := m.dmem) fun _ h => h
  have hse := hpre.se
  have he63 := hpre.e63
  have hk58 := k58 hpre
  obtain ⟨hm1s, hm2s⟩ := mid_le (n := nOf m) hse
  let E := Env.ofMachine m [(R 112 m, 120)] (fun _ => 0) (Host.addrOf (k + 35)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S0 m := match_ofMachine ⟨rfl, trivial⟩
    ⟨((eval_ptr rfl 112).trans (r_add 112 m)).symm, trivial⟩ trivial trivial trivial
  have hA : Args E (nOf m) (sOf m) (eOf m) :=
    ⟨ofNatTo _, ofNatTo _, ofNatTo _, (m.regs.get64 .rdx).isLt, hse, (m.regs.get64 .r9).isLt⟩
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : (SBool.cmp .ult .W64 (.reg .r9) (.reg .r8)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, hA.r8, hA.r9, ult_ofNat (a := eOf m) (b := sOf m) hA.eLt (by omega),
      decide_eq_true_eq] at h
    omega
  ok_split w0_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25 o26
    o27 o28 o29
  ok_split w0_args with oa ob
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 112 m) 112) := by
    have h := hm1.sameOutside_range hwf o28 (r := 0) (sz := 120) (lo := 0) (hi := 112) rfl (hFn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hsp1 : rspOf st1.data = R 112 m := (hm1.regs .rsp _ o16).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 120 → word st1.data.dmem (R 112 m + BitVec.ofNat 64 o) =
      (loadSym w0.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 120) (by rw [o29]; rfl) rfl ho
  have hcf1 : CallFrame m (R 112 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW1 64 (by decide)).trans (by rw [o22]; rfl)
    · exact (hW1 72 (by decide)).trans (by rw [o23]; rfl)
    · exact (hW1 80 (by decide)).trans (by rw [o24]; rfl)
    · exact (hW1 88 (by decide)).trans (by rw [o25]; rfl)
    · exact (hW1 96 (by decide)).trans (by rw [o26]; rfl)
    · exact (hW1 104 (by decide)).trans (by rw [o27]; rfl)
    · refine (hf1.word fun j hj h => ?_).trans (by rw [r_add])
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [g0, g2, g3]),
        toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hj]), g2] at h
      omega_only [h, g0]
  have hdi : reg st1.data .rdi = R 112 m + BitVec.ofNat 64 16 := (hm1.regs .rdi _ o14).trans (eval_ptr rfl 16)
  have hsi : reg st1.data .rsi = rB m := by
    refine (hm1.regs .rsi _ oa).trans ?_
    simp only [rsiS, Sym.eval, zS_eval hA]
    unfold rB
    by_cases h : nOf m < sOf m
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
      rw [hA.r8, EqTableSerial.shlB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold rS
      rw [BitVec.add_comm, show sOf m * 2 ^ 4 = 16 * sOf m by omega]
      rfl
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 (kOf m) := by
    refine (hm1.regs .rdx _ ob).trans ?_
    simp only [rdxS, Sym.eval, zS_eval hA]
    by_cases h : nOf m < sOf m
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, k0 h]
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
      rw [midS_eval hA, hA.r8, subN hm1s]
      rfl
  have hn1 : EqTableSerial.nOf st1.data = kOf m := by
    unfold EqTableSerial.nOf
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hstk, eW96⟩ := stk96 hpre hsp1 hk1 hm1.df
  have eR16 : (R 112 m + BitVec.ofNat 64 16).toNat = (rspOf m).toNat - 96 := by
    rw [toNat_add_ofNat _ _ (by omega_only [g0, g2, g3]), g2]
    omega_only [g0]
  obtain ⟨oM, oN⟩ := win_part hpre hk1 (b := R 112 m + BitVec.ofNat 64 16) (n := 24) (by omega_only [eR16, g0])
    (by omega_only [eR16, g0])
  obtain ⟨rM, rN, rG, rD⟩ := rB_ok hpre
  have wG := hpre.stk.wG
  have tW := hpre.tW
  unfold Apart at wG tW
  rw [g1] at wG tW
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have notF : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Apart a n (W 408 m) (stack + 416) → ∀ i < n,
      ¬InRange (R 112 m) 112 (a + BitVec.ofNat 64 i) := fun hn ha i hi =>
    not_inRange_of_apart ((apartR hpre ha).mono (Nat.le_refl _) (by decide)) hn (hFn.mono (by decide)) hi
  have hT : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) =
      word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) := fun o ho => hf1.word fun j hj h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact notF hpre.tNw hpre.tW _ (by omega) h
  have eo : EqTableSerial.outOf st1.data = R 112 m + BitVec.ofNat 64 16 := hdi
  have er : EqTableSerial.rP st1.data = rB m := hsi
  have hP : X86.Auto.ETS.Pre st1.data := by
    refine ⟨hstk, by rw [hn1]; exact hk58, by rw [eo]; exact oM, by rw [eo]; exact oN,
      by rw [eo]; unfold Apart; rw [eR16, eW96]; omega_only [g0],
      by rw [eo]; unfold Apart; rw [eR16]; omega_only [wG, g0, b0],
      by rw [er, hn1]; exact rM.of_kept hk1, by rw [er, hn1]; exact rN,
      by rw [er, hn1]; unfold Apart; rw [eW96]; omega_only [rD, g0], by rw [er, hn1]; exact rG,
      by rw [er, hn1, eo]; unfold Apart; rw [eR16]; omega_only [rD, g0], hpre.tMap.of_kept hk1, hpre.tNw, hpre.tAl,
      ?_, (hT 8 (by decide)).trans hpre.t1, by unfold Apart; rw [eW96]; omega_only [tW, g0], hpre.tG,
      by rw [eo]; unfold Apart; rw [eR16]; omega_only [tW, g0]⟩
    have h := hT 0 (by decide)
    rw [BitVec.add_zero] at h
    exact h.trans hpre.t0
  have aRG := apartRG hpre
  have inC : ∀ {b a : BitVec 64} {n : Nat}, (rspOf m).toNat - (stack + 408) ≤ b.toNat →
      b.toNat + n ≤ (rspOf m).toNat - 48 → InRange b n a → InRange (W 408 m) (stack + 360) a :=
    fun h1 h2 h => inW_sub hpre (by omega_only []) h1 (by omega_only [h2, g0]) h
  let X : BitVec 64 → Prop := fun a => st1.data.dmem.get? a = none ∨ InRange base size a ∨
    InRange (W 408 m) (stack + 360) a
  have hQX : ∀ d', X86.Auto.ETS.Post st1.data d' → SameOutside st1.data.dmem d'.dmem X ∧ Saved st1.data d' := by
    intro d' hq
    obtain ⟨-, -, -, -, hF, -, -, hfr, hsv⟩ := hq
    refine ⟨hfr.mono fun a h => ?_, hsv⟩
    rcases h with h | h | h | h
    · rw [eo] at h
      exact .inr (.inr (inC (by omega_only [eR16, g0]) (by omega_only [eR16, g0]) h))
    · obtain ⟨u, hu, rfl⟩ := inR_ex h
      exact .inl (hF.2.1 u hu)
    · exact .inr (.inl h)
    · exact .inr (.inr (inC (by omega_only [eW96, g0]) (by omega_only [eW96, g0]) h))
  have hX : ∀ p ∈ ws m, ∀ j < 8, ¬X (R 112 m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    intro p hp j hj hx
    have ho : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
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
      rw [inRange_iff (by omega_only [g0, g1, g3]), toNat_add_ofNat _ _ (by omega_only [hn, ho, hj]), g1, g2] at h
      omega_only [h, g0, ho, hj]
  refine CallFrame.step hcf1 hpc1 heq hP hQX hX fun st2 hpc2 hsp2 hq hcf2 hcs2 =>
    .done _ ⟨EqTableSerial.blk st1.data st2.data, ?_⟩
  obtain ⟨h0, h16, hq0, -, hF, hadd, htb, hfr, -⟩ := hq
  have hlen1 : EqTableSerial.lenOf st1.data = 2 ^ kOf m := by unfold EqTableSerial.lenOf; rw [hn1]
  have hsz1 : EqTableSerial.szOf st1.data = 16 * 2 ^ kOf m := by unfold EqTableSerial.szOf; rw [hlen1]
  rw [hsz1] at hF hadd hfr
  rw [hlen1, eo] at h0
  rw [hlen1, eo, ← add_ofNat_add] at h16
  rw [hlen1, hn1] at htb
  have hrv : ∀ j < kOf m, ptV m j = EqTableSerial.rV st1.data j := by
    intro j hj
    have hne : ¬nOf m < sOf m := fun h => by rw [k0 h] at hj; omega
    have er' : EqTableSerial.rP st1.data = rS m := by rw [er]; unfold rB; simp only [hne, ↓reduceIte]
    have hrn := hpre.rNw (by omega)
    have hrw := hpre.rW (by omega)
    have e1 : word st1.data.dmem (rS m + BitVec.ofNat 64 (16 * j)) = word m.dmem (rS m + BitVec.ofNat 64 (16 * j)) :=
      hf1.word fun i hi h => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
        exact notF hrn hrw _ (by omega) h
    have e2 : word st1.data.dmem (rS m + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) =
        word m.dmem (rS m + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) := hf1.word fun i hi h => by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h
      exact notF hrn hrw _ (by omega) h
    unfold ptV EqTableSerial.rV
    rw [er', e1, e2]
  refine ⟨hpc2, rsp_back (o := 0) (by rw [hsp1, BitVec.add_zero]) hsp2,
    (hcs2 .rbx rfl).trans (hm1.regs .rbx _ o13), (hcs2 .rbp rfl).trans ((hm1.regs .rbp _ o15).trans (midS_eval hA)),
    (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ o17).trans hA.r8),
    (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ o18).trans ?_), (hcs2 .r14 rfl).trans ((hm1.regs .r14 _ o19).trans hA.r9),
    (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ o20).trans (ofNatTo _)), hcf2, h0, ?_, h16, hq0,
    ⟨hF.1, fun i hi => none_of_kept hk1 (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩, hadd.1,
    fun j hj => by rw [eqT_congr hrv]; exact htb j hj, (hf1.trans hfr).mono fun a h => ?_, fun a ha => ?_⟩
  · show BinOp.apply .sub .W64 (midS.eval E) (E.regs .r8) = _
    rw [midS_eval hA, hA.r8, subN hm1s]
    rfl
  · show word _ _ = word st2.data.dmem (EqTableSerial.outOf st1.data + BitVec.ofNat 64 8)
    rw [eo, ← add_ofNat_add]
  · rcases h with h | (h | h | h | h)
    · exact .inr (.inr (inW_sub hpre (by omega_only []) (by omega_only [g0, g2]) (by omega_only [g0, g2]) h))
    · rw [eo] at h
      exact .inr (.inr (inW_sub hpre (by omega_only []) (by omega_only [eR16, g0]) (by omega_only [eR16, g0]) h))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (inW_sub hpre (by omega_only []) (by omega_only [eW96, g0]) (by omega_only [eW96, g0]) h))
  · have hne : a ≠ EqTableSerial.blk st1.data st2.data := fun he => by
      have h1 := hF.2.1 0 (by have := Nat.one_le_two_pow (n := kOf m); omega)
      rw [BitVec.add_zero, ← he] at h1
      have h2 := hk1 a ha
      rw [h1] at h2
      exact absurd h2 (by decide)
    rw [hadd.2 a hne, live_frame hpre (by decide) hf1]

end

end

end X86.Pilot.BasisEq
