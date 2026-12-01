module

public import X86.Auto.RoundJ

/-!
# `Sumcheck::round`: `add_round_poly`'s call as views

The coefficients `[zero, c1, c2]` are written at `R 96` (six words); `add_round_poly(ps, &coeffs, 3, true)` sends `c1`
and `c2`. `arpPre`: its precondition (`ARP.PreV`) from the state's views (`PSV.sub2`: its window the stack's first
cell, `ps`, the coefficients inside the frame cell, the round constants); `arpPost`: the state after it.
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)
open X86.Pilot.KeccakF (rcL rcBytes tbl rcBytes_length)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The coefficients' six words in the frame. -/
def Cf (m : MachineData) (d : DataMem) : Prop :=
  word d (R 96 m) = z0 m ∧ word d (R 96 m + BitVec.ofNat 64 8) = z1 m ∧
    word d (R 96 m + BitVec.ofNat 64 16) = c1lo m ∧ word d (R 96 m + BitVec.ofNat 64 24) = c1hi m ∧
    word d (R 96 m + BitVec.ofNat 64 32) = i0 m ∧ word d (R 96 m + BitVec.ofNat 64 40) = i1 m

omit [AllocModel] in
/-- The coefficients kept through a change that keeps their 48 bytes. -/
theorem Cf.keep {d d' : DataMem} (h : Cf m d) (hs : SameOn d d' (R 96 m, 48)) (hn : NoWrap (R 96 m) 48) : Cf m d' := by
  have w : ∀ o, o + 8 ≤ 48 → word d' (R 96 m + BitVec.ofNat 64 o) = word d (R 96 m + BitVec.ofNat 64 o) :=
    fun o ho => hs.word hn (o := o) ho
  have w0 := w 0 (by decide)
  rw [BitVec.add_zero] at w0
  exact ⟨w0.trans h.1, (w 8 (by decide)).trans h.2.1, (w 16 (by decide)).trans h.2.2.1,
    (w 24 (by decide)).trans h.2.2.2.1, (w 32 (by decide)).trans h.2.2.2.2.1, (w 40 (by decide)).trans h.2.2.2.2.2⟩

omit [AllocModel] in
/-- The scalars `add_round_poly` sends are `sent`. -/
theorem doneL_eq {d1 : MachineData} (hsi : reg d1 .rsi = R 96 m) (hcx : reg d1 .rcx = BitVec.ofNat 64 1)
    (hf : Cf m d1.dmem) : RoundPoly.doneL d1 3 = sent m := by
  have hfix : RoundPoly.fixOf d1 = 0 := by
    unfold RoundPoly.fixOf RoundPoly.eqOf
    rw [hcx]
    decide
  have e1 : RoundPoly.elemAt d1 1 = [c1lo m, c1hi m] := by
    unfold RoundPoly.elemAt elem RoundPoly.xsP
    rw [hsi]
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [show 8 * (2 * 1 + 0) = 16 from rfl, show 8 * (2 * 1 + 1) = 24 from rfl, hf.2.2.1, hf.2.2.2.1]
  have e2 : RoundPoly.elemAt d1 2 = [i0 m, i1 m] := by
    unfold RoundPoly.elemAt elem RoundPoly.xsP
    rw [hsi]
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [show 8 * (2 * 2 + 0) = 32 from rfl, show 8 * (2 * 2 + 1) = 40 from rfl, hf.2.2.2.2.1, hf.2.2.2.2.2]
  unfold RoundPoly.doneL
  rw [hfix]
  simp [List.range_succ, e1, e2, sent]

omit [XHostV] [AllocModel] in
theorem TEq.symm' {t t' : T} (h : TEq t t') : TEq t' t := ⟨fun j hj => (h.1 j hj).symm, h.2.symm⟩

omit [XHostV] in
theorem w648 {m d1 : MachineData} (hsp : rspOf d1 = R 112 m) (h0 : stack + 760 ≤ (rspOf m).toNat) :
    W 648 d1 = W 760 m := by
  apply BitVec.eq_of_toNat_eq
  unfold W
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  rw [hsp, toNat_below (by omega_only [e1, h0]), e1, toNat_below (by omega_only [h0])]
  omega_only [h0]

/-- **`add_round_poly`'s precondition** at the call (RSP at `R 112`, `ps` in RDI, the coefficients at `R 96` in
RSI, three of them, `eq` one). -/
theorem arpPre (hv : PreV m) {d1 : MachineData} (hps : Ps m (t0 m) [] d1.dmem) (hsp : rspOf d1 = R 112 m)
    (hdf : d1.df = m.df) (hdi : reg d1 .rdi = psOf m) (hsi : reg d1 .rsi = R 96 m)
    (hdx : reg d1 .rdx = BitVec.ofNat 64 3) (hcx : reg d1 .rcx = BitVec.ofNat 64 1) : Auto.ARP.PreV d1 := by
  have g := geo hv
  have h0 := g.h0
  have hal := hv.al
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
  have e3 : (R 96 m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [h0])
  have hn3 : RoundPoly.nOf d1 = 3 := by unfold RoundPoly.nOf; rw [hdx]; rfl
  have hsf : RoundPoly.selfOf d1 = psOf m := hdi
  have hxs : RoundPoly.xsP d1 = R 96 m := hsi
  have hW := w648 hsp h0
  have hit : RustStd.items (RustStd.Dec.words 2) d1.dmem (RoundPoly.vOf d1) = ys0 m := by
    have := hps.1.ps.it
    rw [List.append_nil] at this
    unfold RoundPoly.vOf
    rw [hsf]
    exact this
  have hV : PSV d1.dmem (Auto.ARP.own d1) (Auto.ARP.ro d1) (psOf m) (t0 m) (ys0 m ++ []) :=
    hps.1.sub2 (own' := Auto.ARP.own d1) (ro1 := [(RoundPoly.xsP d1, 16 * RoundPoly.nOf d1)])
    (ro2 := [(tbl rcL, 192)]) (I := [0, 3]) (Jo := [1]) (Jr := [1]) (by decide)
    (.cons ⟨_, rfl, by rw [hW]; exact wi_refl _⟩ (.cons ⟨_, rfl, by rw [hsf]; exact wi_refl _⟩ .nil))
    (.cons ⟨_, rfl, by
      rw [hxs, hn3]
      show Within _ _ _ _
      unfold Within
      omega_only [e2, e3, h0]⟩ .nil)
    (.cons ⟨_, rfl, wi_refl _⟩ .nil) (by decide)
  have hn : (t0 m).n < 2 ^ 64 := by have := hps.1.ps.n4; omega
  refine ⟨?_, by rw [hsp, e1]; omega_only [h0], hdf.trans hv.df, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsf]
    refine hV.congr ?_ ?_
    · unfold RoundPoly.t0
      rw [hsf]
      exact TEq.symm' (teq_tOf hps.1.ps.tr hn)
    · show _ = RustStd.items _ d1.dmem (RoundPoly.vOf d1)
      rw [hit, List.append_nil]
  · rw [hsp, e1]
    omega_only [hal, h0]
  · exact bytes_same hv.rcAt (roKeep hv hps (c := (tbl rcL, 192)) (by simp [ro]))
      (by rw [rcBytes_length]; exact Nat.le_refl _)
  · show (RustStd.items _ d1.dmem (RoundPoly.vOf d1)).length + RoundPoly.nOf d1 < _
    rw [hn3, hit]
    exact hv.fitS
  · unfold RoundPoly.eqOf
    rw [hcx]
    decide
  · rw [hn3]
    omega

omit [XHostV] in
/-- The stream's move across `add_round_poly`, its written cells as the entry's. -/
theorem arpMov {d1 d2 : MachineData} (hsp : rspOf d1 = R 112 m) (hdi : reg d1 .rdi = psOf m)
    (h0 : stack + 760 ≤ (rspOf m).toNat) (hq : Auto.ARP.PostV d1 d2) :
    VecMov d1.dmem d2.dmem (vS (psOf m)) 16 [(psOf m + BitVec.ofNat 64 24, 232), (W 760 m, stack + 648)] := by
  have hsf : RoundPoly.selfOf d1 = psOf m := hdi
  have hW := w648 hsp h0
  have := hq.mov
  unfold Auto.ARP.Fw RoundPoly.vOf at this
  rw [hsf, hW] at this
  exact this

/-- **`add_round_poly`'s postcondition**: the state with `c1`, `c2` sent; `self` and the coefficients unchanged. -/
theorem arpPost (hv : PreV m) {d1 d2 : MachineData} (hps : Ps m (t0 m) [] d1.dmem) (hsp : rspOf d1 = R 112 m)
    (hdi : reg d1 .rdi = psOf m) (hsi : reg d1 .rsi = R 96 m) (hdx : reg d1 .rdx = BitVec.ofNat 64 3)
    (hcx : reg d1 .rcx = BitVec.ofNat 64 1) (hcf : Cf m d1.dmem) (hq : Auto.ARP.PostV d1 d2) :
    Ps m (t1 m) (sent m) d2.dmem ∧ SameOn d1.dmem d2.dmem (selfOf m, 40) ∧ SameOn d1.dmem d2.dmem (R 96 m, 48) := by
  have g := geo hv
  have h0 := g.h0
  have hw0 := g.w0
  have hW0 := g.hW
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
  have e3 : (R 96 m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [h0])
  have hn3 : RoundPoly.nOf d1 = 3 := by unfold RoundPoly.nOf; rw [hdx]; rfl
  have hsf : RoundPoly.selfOf d1 = psOf m := hdi
  have hW := w648 hsp h0
  have hit : RustStd.items (RustStd.Dec.words 2) d1.dmem (RoundPoly.vOf d1) = ys0 m := by
    have := hps.1.ps.it
    rw [List.append_nil] at this
    unfold RoundPoly.vOf
    rw [hsf]
    exact this
  have hn : (t0 m).n < 2 ^ 64 := by have := hps.1.ps.n4; omega
  have hdone : RoundPoly.doneL d1 (RoundPoly.nOf d1) = sent m := by rw [hn3]; exact doneL_eq hsi hcx hcf
  have hnwP : NoWrap (psOf m) 256 := hv.toClassic.pN
  have hnwW : NoWrap (W 760 m) (stack + 760) := by unfold NoWrap; omega_only [hw0, hW0, h0]
  have wps : Wi (psOf m + BitVec.ofNat 64 24, 232) (psOf m, 256) := wi_off hnwP (by decide) (by decide)
  have wW : Wi (W 760 m, stack + 648) (W 760 m, stack + 656) := ⟨Nat.le_refl _, by dsimp only; omega_only []⟩
  have wW' : Wi (W 760 m, stack + 648) (W 760 m, stack + 760) := ⟨Nat.le_refl _, by dsimp only; omega_only []⟩
  have hmov := arpMov hsp hdi h0 hq
  have hat : PSAt d2.dmem (psOf m) (t1 m) (ys0 m ++ sent m) := by
    have := hq.ps
    unfold Auto.ARP.ys0 at this
    rw [hsf, hdone, hit] at this
    refine this.congr ?_ rfl
    unfold RoundPoly.t0
    rw [hsf]
    exact observeAll_teq (teq_tOf hps.1.ps.tr hn) _
  obtain ⟨hV', hown, -⟩ := hps.1.call hat hmov (I := [3, 0])
    (.cons ⟨_, rfl, wps⟩ (.cons ⟨_, rfl, wW⟩ .nil))
  refine ⟨⟨hV', (hps.2.trans hmov).mono fun a ⟨x, hx, h'⟩ => ?_⟩, hown 4 _ rfl (by decide), ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact ⟨x, hx, h'⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨(psOf m, 256), by simp [FS0], in_wi wps hnwP h'⟩
      · exact ⟨(W 760 m, stack + 760), by simp [FS0], in_wi wW' hnwW h'⟩
  · have hB := hown 1 _ rfl (by decide)
    have hnwB : NoWrap (R 104 m) 104 := by unfold NoWrap; omega_only [e2, hw0, h0]
    have wB : Wi (R 96 m, 48) (R 104 m, 104) := by
      show Within _ _ _ _
      unfold Within
      omega_only [e2, e3, h0]
    exact fun a ha => hB a (in_wi wB hnwB ha)

/-- **The coefficients' bytes a leaf misses** (`avoid`, decided) kept. -/
theorem leafKeepCf {J : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState} (hA : At2H k (E0 m) 112 (OA m ++ J) A P g st)
    (hm : Match (A.envAt k g st.data) S st1.data) (hr0 : A.rs[0]? = some (17, 120))
    (hav : avoid A.toCut 0 16 64 (limOf S) = true) : SameOn st.data.dmem st1.data.dmem (R 96 m, 48) := by
  have h := At2H.leafKeep hA hm hr0 (by omega) hav
  have e17 : g 17 = rspOf m - BitVec.ofNat 64 112 := Fixed.frame (m0 := E0 m) hA.fixed
  have e : g 17 + BitVec.ofNat 64 16 = R 96 m := by
    rw [e17]
    unfold R
    bv_omega
  rw [e] at h
  exact h

end

end

end X86.Auto.Rnd
