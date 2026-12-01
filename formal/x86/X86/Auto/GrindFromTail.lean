module

public import X86.Auto.GrindFromSearch

/-!
# `grind_from`: the tail (`absorb` of the nonce into `self`, `keccak_f`, the rate zeroed and the challenge held)
-/

namespace X86.Auto.GrindFrom

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Grind_from_9406dc17
  X86.Pilot.ProverTr X86.Pilot.GrindN X86.Pilot.GFr X86.Model.Keccak
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.AddScalar (selfOf)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

/-- Back from `absorb`: the nonce absorbed into `self`. -/
def I12 (m : MachineData) (n0 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Wr m d.dmem ∧ TAt d.dmem (selfOf m) (absorb (tIn m) (BitVec.ofNat 64 n0) 0 4) ∧ g 34 = BitVec.ofNat 64 n0
/-- Back from `keccak_f`: the nonce's permutation in `self`'s lanes. -/
def I13 (m : MachineData) (n0 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Wr m d.dmem ∧
    (∀ j < 25, X86.word d.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = (lane (permN (tIn m) n0) j).toBitVec) ∧
    X86.word d.dmem (selfOf m + BitVec.ofNat 64 224) = BitVec.ofNat 64 (absorb (tIn m) (BitVec.ofNat 64 n0) 0 4).n ∧
    g 34 = BitVec.ofNat 64 n0

/-- Writes inside the frame and `self` keep `Wr`. -/
theorem wrStep (hpre : PreV m) {d d' : DataMem} {F : List Rng} (hw : Wr m d)
    (h : SameOutside d d' fun a => ∃ c ∈ F, In c a) (hF : ∀ c ∈ F, Wi c (S m, 3488) ∨ Wi c (selfOf m, 232)) :
    Wr m d' := fun a ha => (h a fun ⟨c, hc, h'⟩ => ha (by
    rcases hF c hc with hw' | hw'
    · exact ⟨_, List.mem_cons_self, in_wi hw' (by have := nwS hpre; unfold NoWrap at this ⊢; dsimp only; omega) h'⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, in_wi hw' (nwSelf hpre) h'⟩)).trans (hw a ha)

theorem self_wi (hpre : PreV m) {o l : Nat} (h : o + l ≤ 232) (hl : 0 < l) :
    Wi (selfOf m + BitVec.ofNat 64 o, l) (selfOf m, 232) := wi_off (nwSelf hpre) h hl

/-- **`absorb` of the nonce into `self`.** -/
theorem step11 (hp : Placed code k) (hpre : PreV m) {n0 : Nat}
    (hab : Spec (Labels.label X86.Code.F.Absorb_b294ecf2.sym) FsAbsorb.Pre FsAbsorb.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 3488 [] c11 (I11 m n0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 3488 [] c12 (I12 m n0) g' st') st := by
  obtain ⟨hW, hSK, h34⟩ := hA.p
  have hn := nwS hpre
  unfold NoWrap at hn
  have h4 := hpre.n4
  refine hA.walk hp w11 (by walk_ret) ?_
  auto_leaves call (
    refine fun st1 hl => (At2H.callStackW hA hab ok1112 rfl (P' := I12 m n0)
      (fun st1 hm hk hdf _ _ _ => ?_) (fun st1 st2 hm hq => ?_) (fun st1 st2 hm hq _ => ?_) st1 hl).mono
      fun _ h => ⟨_, h⟩
    all_goals
      have hdi : st1.data.regs.get64 .rdi = selfOf m := by
        have := At2H.argP hm (r := 1) (j := 5) (sz := 232) rfl .rdi 0 (by decide +kernel)
        rw [BitVec.add_zero, Fixed.rdi hA.fixed] at this
        exact this
      have hsp := At2H.argFr hA hm (sz := 3496) rfl .rsp 2928 (by decide +kernel)
      rw [show fb m 3488 = S m from rfl] at hsp
      dsimp only [reg] at hsp
      have hF : FsAbsorb.F st1.data = S m + BitVec.ofNat 64 2592 := by
        unfold FsAbsorb.F; rw [show rspOf st1.data = _ from hsp, sub_off _ (by decide)]
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
    · refine absorbPreV (((sepAt hpre hk).pieces (ns := [3496, 232, 192, 32, 32]) (no := 2) rfl rfl
        (P := [(1, 0, 232), (0, 2592, 344)]) (Q := [(2, 0, 192)]) (by decide +kernel)).congr ?_ ?_)
        (tabs hpre hfr.1).rcAt ?_ ?_ ?_
      · simp [pc, own, FsAbsorb.selfOf, hdi, hF, S]
      · simp [pc, own, ro]
      · rw [FsAbsorb.selfOf, hdi, ← BitVec.add_zero (selfOf m), hfr.2.word hpre (by decide), BitVec.add_zero,
          hpre.ground]
      · unfold FsAbsorb.nOf
        rw [FsAbsorb.selfOf, hdi, hfr.2.word hpre (by decide), ← tIn_n, BitVec.toNat_ofNat]
        omega
      · rw [show rspOf st1.data = _ from hsp, toNat_add_ofNat _ _ (by omega)]
        omega
    · obtain ⟨-, -, hf, hs⟩ := hq
      refine ⟨hf.mono fun a h => h.elim (fun h => .inr (At2H.inLimR hA (r := 1) (j := 5) (sz := 232) rfl
        (List.mem_singleton_self _) (by decide) (by rw [FsAbsorb.selfOf, hdi] at h; rw [Fixed.rdi hA.fixed]; exact h)))
        .inl, hs⟩
    · have ht : TAt st1.data.dmem (FsAbsorb.selfOf st1.data) (tIn m) := by
        have := tAt_tCut st1.data.dmem (selfOf m)
        rw [tCut_congr fun o ho => hfr.2.word hpre ho] at this
        rw [FsAbsorb.selfOf, hdi]
        exact this
      reg_of hm .rsi as hsi
      reg_of hm .rdx as hdx
      reg_of hm .rcx as hcx
      have h2 := fsAbsorb_tAt ht h4 hq
      simp only [FsAbsorb.selfOf, FsAbsorb.c0Of, FsAbsorb.c1Of, FsAbsorb.tagOf, hdi, hsi, hdx, hcx] at h2
      have hw2 := wrStep hpre hfr.1 (F := [(selfOf m + BitVec.ofNat 64 24, 208), (S m + BitVec.ofNat 64 2592, 336)])
        (hq.2.2.1.mono fun a h => h.elim (fun h => ⟨_, List.mem_cons_self, by rw [FsAbsorb.selfOf, hdi] at h; exact h⟩)
          fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hF] at h; exact h⟩) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl)
        · exact .inr (self_wi hpre (by decide) (by decide))
        · exact .inl (fr_wi hpre (by decide) (by decide)))
      refine ⟨hw2, ?_, ?_⟩
      · rw [h34] at h2
        exact h2
      · auto_ghosts
        exact h34)


omit [AllocModel] in
/-- Words of `self` in bytes `[lo, hi)` a leaf misses (`avoid` on region 1, decided). -/
theorem selfKeep {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S' : SState} (hA : At2H k m 3488 [] A P g st) (hr : A.rs[1]? = some (5, 232))
    (hm : Match (A.envAt k g st.data) S' st'.data) {lo hi : Nat} (hav : avoid A.toCut 1 lo hi (limOf S') = true)
    (hhi : hi ≤ 232) {o : Nat} (hlo : lo ≤ o) (ho : o + 8 ≤ hi) :
    X86.word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) = X86.word st.data.dmem (selfOf m + BitVec.ofNat 64 o) := by
  have hk := At2H.leafKeep hA hm hr hhi hav
  rw [Fixed.rdi hA.fixed] at hk
  have hk' : ∀ a, InRange (selfOf m + BitVec.ofNat 64 lo) (hi - lo) a →
      st'.data.dmem.get? a = st.data.dmem.get? a := hk
  have hn : NoWrap (selfOf m) 232 := by
    have := hA.wf.noWrap 1 (g 5) 232 (by show (A.regions g)[1]? = _; rw [Cut.regions_get, hr]; rfl)
    rw [Fixed.rdi hA.fixed] at this
    exact this
  refine word_congr fun i hi' => hk' _ ?_
  unfold NoWrap at hn
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    ← add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **`keccak_f` on `self`'s lanes.** -/
theorem step12 (hp : Placed code k) (hpre : PreV m) {n0 : Nat}
    (hkf : Spec (Labels.label X86.Code.F.Keccak256_keccak_f_eceb2b89.sym) Permute.Pre Permute.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 3488 [] c12 (I12 m n0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 3488 [] c13 (I13 m n0) g' st') st := by
  obtain ⟨hW, hT, h34⟩ := hA.p
  have hn := nwS hpre
  unfold NoWrap at hn
  refine hA.walk hp w12 (by walk_ret) ?_
  auto_leaves call (
    refine fun st1 hl => (At2H.callStackW hA hkf ok1213 rfl (P' := I13 m n0)
      (fun st1 hm hk hdf _ _ _ => ?_) (fun st1 st2 hm hq => ?_) (fun st1 st2 hm hq _ => ?_) st1 hl).mono
      fun _ h => ⟨_, h⟩
    all_goals
      have hdi : st1.data.regs.get64 .rdi = selfOf m + BitVec.ofNat 64 24 := by
        have := At2H.argP hm (r := 1) (j := 5) (sz := 232) rfl .rdi 24 (by decide +kernel)
        rw [Fixed.rdi hA.fixed] at this
        exact this
      have hsp := At2H.argFr hA hm (sz := 3496) rfl .rsp 2928 (by decide +kernel)
      rw [show fb m 3488 = S m from rfl] at hsp
      dsimp only [reg] at hsp
      have hG : Permute.G st1.data = S m + BitVec.ofNat 64 2640 := by
        unfold Permute.G; rw [show rspOf st1.data = _ from hsp, sub_off _ (by decide)]
      have hw1 := wrStep hpre hW (F := [(fb m 3488, 3488)]) (At2H.leafFr hA rfl hm (by decide +kernel))
        fun c hc => .inl (by rw [List.mem_singleton.mp hc]; exact wi_refl _)
      have hT1 : TAt st1.data.dmem (selfOf m) (absorb (tIn m) (BitVec.ofNat 64 n0) 0 4) :=
        ⟨fun j hj => (selfKeep hA rfl hm (lo := 0) (hi := 232) (by decide +kernel) (by decide) (by omega)
          (by omega)).trans (hT.1 j hj),
          (selfKeep hA rfl hm (lo := 0) (hi := 232) (by decide +kernel) (by decide) (by omega) (by omega)).trans hT.2⟩
      have ha1 : Pilot.KeccakF.a st1.data = selfOf m + BitVec.ofNat 64 24 := hdi
    · refine permutePreV (((sepAt hpre hk).pieces (ns := [3496, 232, 192, 32, 32]) (no := 2) rfl rfl
        (P := [(1, 24, 200), (0, 2640, 296)]) (Q := [(2, 0, 192)]) (by decide +kernel)).congr ?_ ?_)
        (tabs hpre hw1).rcAt ?_
      · simp [pc, own, KeccakF.a, hdi, hG, S]
      · simp [pc, own, ro]
      · rw [show rspOf st1.data = _ from hsp, toNat_add_ofNat _ _ (by omega)]
        omega
    · obtain ⟨-, hf, hs⟩ := hq
      refine ⟨hf.mono fun a h => h.elim (fun h => .inr (At2H.inLimR hA (r := 1) (j := 5) (sz := 232) rfl
        (List.mem_singleton_self _) (by decide) (by rw [ha1] at h; rw [Fixed.rdi hA.fixed]; exact h)))
        .inl, hs⟩
    · obtain ⟨hl, hf, hs⟩ := hq
      have hA1 : Pilot.KeccakF.A st1.data = stT (absorb (tIn m) (BitVec.ofNat 64 n0) 0 4) := by
        rw [Pilot.KeccakF.A, ha1]; exact tAt_lanes hT1
      have hw2 := wrStep hpre hw1 (F := [(selfOf m + BitVec.ofNat 64 24, 200), (S m + BitVec.ofNat 64 2640, 288)])
        (hf.mono fun a h => h.elim (fun h => ⟨_, List.mem_cons_self, by rw [ha1] at h; exact h⟩)
          fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hG] at h; exact h⟩) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl)
        · exact .inr (self_wi hpre (by decide) (by decide))
        · exact .inl (fr_wi hpre (by decide) (by decide)))
      have hcnt : X86.word st2.data.dmem (selfOf m + BitVec.ofNat 64 224) =
          X86.word st1.data.dmem (selfOf m + BitVec.ofNat 64 224) := word_congr fun i hi => hf _ fun h => by
        rcases h with h | h
        · rw [ha1] at h
          have := nwSelf hpre
          unfold NoWrap at this
          rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
            ← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
          omega
        · rw [hG] at h
          have hap := (hpre.sep.ap_own (i := 0) (j := 1) rfl rfl (by decide)).apart (by dsimp only; omega)
            (by dsimp only; omega)
          have := nwSelf hpre
          unfold NoWrap Apart at *
          dsimp only at hap
          rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
            ← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
          omega
      refine ⟨hw2, fun j hj => ?_, hcnt.trans hT1.2, ?_⟩
      · rw [add_ofNat_add, ← ha1, hl j hj, hA1]
        rfl
      · auto_ghosts
        exact h34)


/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

/-- **The return**: the rate zeroed, nothing pending, the challenge (tag one, the output's first two lanes) held,
`Some(n0)`. -/
theorem step13 (hp : Placed code k) (hpre : PreV m) {n0 : Nat} (hN : N0 m n0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 3488 [] c13 (I13 m n0) g st) : Eventually stepX (Ret m) st := by
  obtain ⟨hW, hl, -, h34⟩ := hA.p
  refine hA.walk hp w13 (by walk_ret) ?_
  auto_leaves ret (
    auto_retW hA [1]
    have hz : ∀ j < 16, loadSym w13.S0.mem 1 (24 + 8 * j) 8 = .lit 0 := by decide +kernel
    have hsw : ∀ {o : Nat} {t : Sym}, o + 8 ≤ 232 → loadSym w13.S0.mem 1 o 8 = t →
        X86.word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) = t.eval (c13.envAt k g st.data) := fun ho ht => by
      rw [show selfOf m = g 5 from (Fixed.rdi hA.fixed).symm]
      exact At2H.leafWord hA hm (r := 1) rfl ho ht
    reg_of hm .rax as hax
    have hdx := At2H.argV hm .rdx 34 (by decide +kernel)
    have hw' := wrStep hpre hW (At2H.leafCells hA rfl hm (R := [(1, 0, 232)]) (by decide +kernel)) (by
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact .inl (wi_refl _)
      · rw [show cellsOf c13 g [(1, 0, 232)] = [(g 5 + BitVec.ofNat 64 0, 232 - 0)] from rfl,
          List.mem_singleton] at hc
        subst hc
        refine .inr ?_
        rw [Fixed.rdi hA.fixed, BitVec.add_zero]
        exact wi_refl _)
    refine ⟨h1, h2, ⟨hw', h3⟩, n0, hN.is, by show st'.data.regs.get64 .rax = 1; rw [hax]; rfl,
      by rw [hdx, h34], ⟨fun j hj => ?_, ?_⟩, ?_, ?_, ?_⟩
    · by_cases h16 : j < 16
      · rw [hsw (by omega) (hz j h16)]
        simp [grindT, h16, ev_lit]
      · rw [selfKeep hA rfl hm (lo := 152) (hi := 224) (by decide +kernel) (by decide) (by omega) (by omega),
          hl j hj]
        simp [grindT, h16]
    · rw [hsw (o := 224) (t := .lit 0) (by decide) (by decide +kernel)]
      rfl
    · rw [← BitVec.add_zero (selfOf m), hsw (o := 0) (t := .lit 1) (by decide) (by decide +kernel)]
      rfl
    · rw [hsw (o := 8) (t := .load 1 24 8) (by decide) (by decide +kernel), ldSelf hpre hA rfl (by decide)]
      exact hl 0 (by decide)
    · rw [hsw (o := 16) (t := .load 1 32 8) (by decide) (by decide +kernel), ldSelf hpre hA rfl (by decide)]
      exact hl 1 (by decide))

end

end

end X86.Auto.GrindFrom
