module

public import X86.Auto.GrindFromInv

/-!
# `grind_from`: the setup (`memcpy` of `self`'s lanes, `absorb` of `(0, 0)` on the copy, `memcpy` of the template)
-/

namespace X86.Auto.GrindFrom

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Grind_from_9406dc17
  X86.Pilot.ProverTr X86.Pilot.GrindN X86.Pilot.GFr
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.AddScalar (selfOf)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

/-- **The entry**: `bits` checked, then `memcpy` of `self`'s lanes to the frame's copy. -/
theorem step0 (hp : Placed code k) (hpre : PreV m)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Eventually stepX (fun st => ∃ g, At2H k m 3488 [] c1 (I1 m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entryA (k := k) hpre
  have hb0 : 0 < (m.regs.get64 .rsi).toNat % 4294967296 := hpre.bits0
  have hb : (m.regs.get64 .rsi).toNat % 4294967296 < 64 := hpre.bits
  have hal0 := hpre.al
  have hn := nwS hpre
  unfold NoWrap at hn
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves ret (auto_no [bitsOf]) call (
    refine fun st1 hl => (At2H.callStackW hE hmc okE1 rfl (P' := I1 m)
      (fun st1 hm hk hdf _ _ hal => ?_) (fun st1 st2 hm hq => ?_) (fun st1 st2 hm hq _ => ?_) st1 hl).mono
      fun _ h => ⟨_, h⟩
    all_goals
      have hdi := At2H.argFr hE hm (sz := 3496) rfl .rdi 3032 (by decide +kernel)
      have hsi := At2H.argP hm (r := 1) (j := 5) (sz := 232) rfl .rsi 24 (by decide +kernel)
      have hsp := At2H.argFr hE hm (sz := 3496) rfl .rsp 2928 (by decide +kernel)
      rw [show fb m 3488 = S m from rfl] at hdi hsp
      reg_of hm .rdx as hdx
      have hl : Memcpy.len st1.data = 200 := by simp [Memcpy.len, hdx]
      have hz : Memcpy.zone st1.data = S m + BitVec.ofNat 64 2888 := by
        unfold Memcpy.zone; rw [show rspOf st1.data = _ from hsp, sub_off _ (by decide)]
      have hs5 : (entryG m 3488 []) 5 = selfOf m := rfl
    · refine memcpyPreV (((sepAt hpre hk).pieces (ns := [3496, 232, 192, 32, 32]) (no := 2) rfl rfl
        (P := [(0, 3032, 200), (0, 2888, 48)]) (Q := [(1, 24, 200)]) (by decide +kernel)).congr ?_ ?_)
        (by omega) (by omega) (hdf.trans hpre.df)
      · simp [pc, own, ro, Memcpy.dst, hdi, hl, hz, S]
      · simp [pc, own, ro, Memcpy.src, hsi, hl, hs5]
    · obtain ⟨-, -, hf, hs⟩ := hq
      refine ⟨hf.mono fun a h => h.elim (fun h => .inr (At2H.inLim0 hE rfl (List.mem_singleton_self _) (by decide)
        (by rw [Memcpy.dst, hdi, hl] at h; exact h))) .inl, hs⟩
    · obtain ⟨hby, -, hf, hs⟩ := hq
      have hk1 := hE.kept.trans (hm.kept hE.wf)
      have h1 := frLeaf hpre (SameOutside.refl _ _) (fun _ _ => rfl) (At2H.leafFr hE rfl hm (by decide +kernel))
      have h2 := frStepO hpre (L := [(3032, 200), (2888, 40)]) (by decide) h1.1 h1.2 (hf.mono fun a h => h.elim
        (fun h => ⟨_, List.mem_cons_self, by rw [Memcpy.dst, hdi, hl] at h; exact h⟩)
        fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hz] at h; exact h⟩)
      refine ⟨h2.1, h2.2, fun j hj => ?_⟩
      rw [Memcpy.dst, Memcpy.src, hdi, hsi, hl, hs5] at hby
      rw [add_ofNat_add, word_of_bytesOf hby (mapSelf hpre hk1 (by decide) (by decide))
        (mapFr hpre (hk1.trans hs.2.1) (by decide) (by decide)) (o := 8 * j) (by omega), ← add_ofNat_add]
      exact h1.2.word hpre (by omega))
    trap (auto_no [bitsOf])

omit [XHost] [AllocModel] in
/-- `tIn`'s count, below `2 ^ 64`. -/
theorem tIn_n (m : MachineData) : BitVec.ofNat 64 (tIn m).n = X86.word m.dmem (selfOf m + BitVec.ofNat 64 224) := by
  simp [tIn, tCut]

omit [XHost] [AllocModel] in
theorem tIn_ln (m : MachineData) {j : Nat} (hj : j < 25) :
    (tIn m).ln j = X86.word m.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) := by
  simp [tIn, tCut, hj]

/-- **`absorb` of `(0, 0)`, tag four, on the frame's copy.** -/
theorem step1 (hp : Placed code k) (hpre : PreV m)
    (hab : Spec (Labels.label X86.Code.F.Absorb_b294ecf2.sym) FsAbsorb.Pre FsAbsorb.Post) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 3488 [] c1 (I1 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 3488 [] c2 (I2 m) g' st') st := by
  obtain ⟨hW, hSK, hCp⟩ := hA.p
  have hn := nwS hpre
  unfold NoWrap at hn
  have h4 := hpre.n4
  refine hA.walk hp w1 (by walk_ret) ?_
  auto_leaves call (
    refine fun st1 hl => (At2H.callStackW hA hab ok12 rfl (P' := I2 m)
      (fun st1 hm hk hdf _ _ _ => ?_) (fun st1 st2 hm hq => ?_) (fun st1 st2 hm hq _ => ?_) st1 hl).mono
      fun _ h => ⟨_, h⟩
    all_goals
      have hdi := At2H.argFr hA hm (sz := 3496) rfl .rdi 3008 (by decide +kernel)
      have hsp := At2H.argFr hA hm (sz := 3496) rfl .rsp 2928 (by decide +kernel)
      rw [show fb m 3488 = S m from rfl] at hdi hsp
      dsimp only [reg] at hdi hsp
      have hF : FsAbsorb.F st1.data = S m + BitVec.ofNat 64 2592 := by
        unfold FsAbsorb.F; rw [show rspOf st1.data = _ from hsp, sub_off _ (by decide)]
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
      have hcnt : X86.word st1.data.dmem (S m + BitVec.ofNat 64 3232) = BitVec.ofNat 64 (tIn m).n := by
        rw [gS hA, At2H.leafWord hA hm (r := 0) rfl (o := 3232) (t := .load 1 224 8) (by decide) (by decide +kernel),
          ldSelf hpre hA rfl (o := 224) (by decide), hSK.word hpre (o := 224) (by decide), tIn_n]
    · have h0 : X86.word st1.data.dmem (S m + BitVec.ofNat 64 3008) = 0 := by
        rw [gS hA, At2H.leafWord hA hm (r := 0) rfl (o := 3008) (t := .load 1 0 8) (by decide) (by decide +kernel),
          ldSelf hpre hA rfl (o := 0) (by decide), hSK.word hpre (o := 0) (by decide), BitVec.add_zero, hpre.ground]
      refine absorbPreV (((sepAt hpre hk).pieces (ns := [3496, 232, 192, 32, 32]) (no := 2) rfl rfl
        (P := [(0, 3008, 232), (0, 2592, 344)]) (Q := [(2, 0, 192)]) (by decide +kernel)).congr ?_ ?_)
        (tabs hpre hfr.1).rcAt (by rw [FsAbsorb.selfOf, hdi, h0]) ?_ ?_
      · simp [pc, own, ro, FsAbsorb.selfOf, hdi, hF, S]
      · simp [pc, own, ro]
      · unfold FsAbsorb.nOf
        rw [FsAbsorb.selfOf, hdi, ← add_ofNat_add, hcnt, BitVec.toNat_ofNat]
        omega
      · rw [show rspOf st1.data = _ from hsp, toNat_add_ofNat _ _ (by omega)]
        omega
    · obtain ⟨-, -, hf, hs⟩ := hq
      refine ⟨hf.mono fun a h => h.elim (fun h => .inr (At2H.inLim0 hA rfl (List.mem_singleton_self _) (by decide)
        (by rw [FsAbsorb.selfOf, hdi, ← add_ofNat_add] at h; exact h))) .inl, hs⟩
    · have ht : TAt st1.data.dmem (FsAbsorb.selfOf st1.data) (tIn m) := by
        have hk := At2H.leafKeep hA hm (r := 0) (j := 17) (sz := 3496) rfl (lo := 3032) (hi := 3232) (by decide)
          (by decide +kernel)
        rw [← gS hA] at hk
        have hk' : SameOn st.data.dmem st1.data.dmem (S m + BitVec.ofNat 64 3032, 200) := hk
        refine ⟨fun j hj => ?_, ?_⟩
        · rw [FsAbsorb.selfOf, hdi, ← add_ofNat_add, show 3008 + (24 + 8 * j) = 3032 + 8 * j by omega,
            add_ofNat_add, SameOn.word hk' (nwFr hpre (o := 3032) (l := 200) (by decide)) (o := 8 * j) (by omega),
            ← add_ofNat_add,
            hCp j hj, tIn_ln m hj]
        · rw [FsAbsorb.selfOf, hdi, ← add_ofNat_add]
          exact hcnt
      reg_of hm .rsi as hsi
      reg_of hm .rdx as hdx
      reg_of hm .rcx as hcx
      have h2 := fsAbsorb_tAt ht h4 hq
      simp only [FsAbsorb.selfOf, FsAbsorb.c0Of, FsAbsorb.c1Of, FsAbsorb.tagOf, hdi, hsi, hdx, hcx] at h2
      have h3 := frStepO hpre (L := [(3032, 208), (2592, 336)]) (by decide) hfr.1 hfr.2 (hq.2.2.1.mono fun a h =>
        h.elim (fun h => ⟨_, List.mem_cons_self, by rw [FsAbsorb.selfOf, hdi, ← add_ofNat_add] at h; exact h⟩)
          fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hF] at h; exact h⟩)
      exact ⟨h3.1, h3.2, h2⟩)


/-- **`memcpy` of the copy's lanes**: the template. -/
theorem step2 (hp : Placed code k) (hpre : PreV m) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 3488 [] c2 (I2 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 3488 [] c3 (I3 m) g' st') st := by
  obtain ⟨hW, hSK, hT⟩ := hA.p
  have hal0 := hpre.al
  refine hA.walk hp w2 (by walk_ret) ?_
  auto_leaves call (
    refine fun st1 hl => (At2H.callStackW hA hmc ok23 rfl (P' := I3 m)
      (fun st1 hm hk hdf _ _ hal => ?_) (fun st1 st2 hm hq => ?_) (fun st1 st2 hm hq _ => ?_) st1 hl).mono
      fun _ h => ⟨_, h⟩
    all_goals
      have hdi := At2H.argFr hA hm (sz := 3496) rfl .rdi 3240 (by decide +kernel)
      have hsi := At2H.argFr hA hm (sz := 3496) rfl .rsi 3032 (by decide +kernel)
      have hsp := At2H.argFr hA hm (sz := 3496) rfl .rsp 2928 (by decide +kernel)
      rw [show fb m 3488 = S m from rfl] at hdi hsi hsp
      reg_of hm .rdx as hdx
      have hl : Memcpy.len st1.data = 200 := by simp [Memcpy.len, hdx]
      have hz : Memcpy.zone st1.data = S m + BitVec.ofNat 64 2888 := by
        unfold Memcpy.zone; rw [show rspOf st1.data = _ from hsp, sub_off _ (by decide)]
      have hk1 := At2H.leafKeep hA hm (r := 0) (j := 17) (sz := 3496) rfl (lo := 3008) (hi := 3240) (by decide)
        (by decide +kernel)
      rw [← gS hA] at hk1
      have hk1' : SameOn st.data.dmem st1.data.dmem (S m + BitVec.ofNat 64 3008, 232) := hk1
    · refine memcpyPreV (((sepAt hpre hk).pieces (ns := [3496, 232, 192, 32, 32]) (no := 2) rfl rfl
        (P := [(0, 3240, 200), (0, 2888, 48)]) (Q := [(0, 3032, 200)]) (by decide +kernel)).congr ?_ ?_)
        (by omega) (by omega) (hdf.trans hpre.df)
      · simp [pc, own, ro, Memcpy.dst, hdi, hl, hz, S]
      · simp [pc, own, ro, Memcpy.src, hsi, hl, S]
    · obtain ⟨-, -, hf, hs⟩ := hq
      refine ⟨hf.mono fun a h => h.elim (fun h => .inr (At2H.inLim0 hA rfl (List.mem_singleton_self _) (by decide)
        (by rw [Memcpy.dst, hdi, hl] at h; exact h))) .inl, hs⟩
    · obtain ⟨hby, -, hf, hs⟩ := hq
      have hk2 := hA.kept.trans (hm.kept hA.wf)
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
      have hF : SameOutside st1.data.dmem st2.data.dmem fun a =>
          ∃ p ∈ [(3240, 200), (2888, 40)], In (S m + BitVec.ofNat 64 p.1, p.2) a := hf.mono fun a h => h.elim
        (fun h => ⟨_, List.mem_cons_self, by rw [Memcpy.dst, hdi, hl] at h; exact h⟩)
        fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hz] at h; exact h⟩
      have h2 := frStepO hpre (by decide) hfr.1 hfr.2 hF
      have hk3 := keepFr hpre hF (o := 3008) (l := 232) (by decide) (by decide)
      have hw : ∀ o, o + 8 ≤ 232 → X86.word st2.data.dmem (S m + BitVec.ofNat 64 3008 + BitVec.ofNat 64 o) =
          X86.word st.data.dmem (S m + BitVec.ofNat 64 3008 + BitVec.ofNat 64 o) := fun o ho => by
        rw [SameOn.word hk3 (nwFr hpre (o := 3008) (l := 232) (by decide)) ho,
          SameOn.word hk1' (nwFr hpre (o := 3008) (l := 232) (by decide)) ho]
      refine ⟨h2.1, h2.2, ⟨fun j hj => (hw _ (by omega)).trans (hT.1 j hj), (hw 224 (by decide)).trans hT.2⟩, ?_⟩
      unfold Tpl lanesAt stT
      refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
      rw [Memcpy.dst, Memcpy.src, hdi, hsi, hl] at hby
      have hj := j.isLt
      rw [word_of_bytesOf hby (mapFr hpre hk2 (by decide) (by decide)) (mapFr hpre (hk2.trans hs.2.1) (by decide)
        (by decide)) (o := 8 * j.val) (by omega), ← add_ofNat_add, show 3032 + 8 * j.val = 3008 + (24 + 8 * j.val)
        by omega, add_ofNat_add, SameOn.word hk1' (nwFr hpre (o := 3008) (l := 232) (by decide)) (by omega)]
      exact hT.1 j.val hj)

end

end

end X86.Auto.GrindFrom
