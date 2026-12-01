module

public import X86.Pilot.RV2CallsC

/-!
# `whir::replay_whir`: a point through a callee that allocates

`after_alloc`: what a point keeps through a walk writing the frame and a callee writing in `XT`, a block fresh at its
call (`q`, `n` bytes) and the registry entry it adds: the frame's words, `Fr`, `Kept`, `Lv`, the configuration, the
block fresh since the entry and apart from the configuration. `qb_of`: the queries' block. Walks over the frame and
other regions (`walk_frameR`, `wwordR`).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)

@[expose] public section

variable [AllocModel] [XHostV]

omit [XHostV] in
theorem blk_keep2 {m : MachineData} {d1 d2 : DataMem} {p : BitVec 64} {cp : Nat} (hb : WdcModel.Blk m d1 p cp)
    (hl : live d2 p = live d1 p) (hk : Kept d1 d2) : WdcModel.Blk m d2 p cp :=
  ⟨hb.nz, hl.trans hb.live, hb.map.of_kept hk, hb.nw, hb.ag, hb.fr⟩

omit [XHostV] in
theorem blk_word2 {m : MachineData} {d1 d2 : DataMem} {p : BitVec 64} {cp : Nat} (hb : WdcModel.Blk m d1 p cp)
    (hK : ∀ a, (d1.get? a).isSome → m.dmem.get? a = none → ¬InRange base size a → d2.get? a = d1.get? a)
    {i : Nat} (hi : i < cp) :
    X86.word d2 (p + BitVec.ofNat 64 (8 * i)) = X86.word d1 (p + BitVec.ofNat 64 (8 * i)) :=
  word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hK _ (hb.map _ (by omega)) (hb.fr _ (by omega)) (nin0 hb.nw base_nw hb.ag (Nat.le_refl _) (by omega))

omit [XHostV] in
/-- **The configuration through a change** keeping every byte data at `d1` but not at the entry, outside the
registry, and both blocks' registry entries. -/
theorem CfgB.keep2 {m : MachineData} {c : Cfg} {d1 d2 : DataMem} (h : CfgB m c d1)
    (hK : ∀ a, (d1.get? a).isSome → m.dmem.get? a = none → ¬InRange base size a → d2.get? a = d1.get? a)
    (hlL : live d2 c.pL = live d1 c.pL) (hlF : live d2 c.pF = live d1 c.pF) (hk : Kept d1 d2) : CfgB m c d2 :=
  ⟨blk_keep2 h.bL hlL hk, blk_keep2 h.bF hlF hk, h.ap, h.hL, h.hF, h.clt,
    fun i hi => (blk_word2 h.bL hK (by have := h.hL; omega)).trans (h.vL i hi),
    fun i hi => (blk_word2 h.bF hK (by have := h.hF; omega)).trans (h.vF i hi)⟩

/-- Frame words through a callee writing in `XT`, a block not data at its call, and the registry. -/
theorem words_alloc {m : MachineData} (hpre : Pre m) {t : List (Nat × BitVec 64)} (hok : offOk t = true)
    {d1 d2 : DataMem} (hw : WordsAt d1 (B m) t) (hmap : Mapped d1 (B m) 280) {q : BitVec 64} {n : Nat}
    (hfr : ∀ i < n, d1.get? (q + BitVec.ofNat 64 i) = none)
    (hf2 : SameOutside d1 d2 (fun a => XT m a ∨ InRange q n a ∨ InRange base size a)) : WordsAt d2 (B m) t :=
  hw.keep hf2 fun p hp i hi hX => by
    have hpa := List.all_eq_true.mp hok p hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpa
    have e : B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i = B m + BitVec.ofNat 64 (p.1 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rcases hX with hX | hX | hX
    · exact words_XT hpre hok p hp i hi hX
    · obtain ⟨j, hj, he⟩ := in_split hX
      have h1 := hmap (p.1 + i) (by omega)
      rw [← e, he, hfr j hj] at h1
      exact absurd h1 (by decide)
    · rw [e] at hX
      exact nin0 (B_ok hpre (Kept.refl _)).2 base_nw (B_G hpre) (Nat.le_refl _) (by omega) hX

/-- **A point through a walk writing the frame and a callee that allocates.** -/
theorem after_alloc {m : MachineData} (hpre : Pre m) {c : Cfg} {st : MachineState} {d1 d2 : DataMem}
    (h : PtB m c st) (hf1 : SameOutside st.data.dmem d1 (InRange (B m) 272)) (hk1 : Kept st.data.dmem d1)
    (hw1 : WordsAt d1 (B m) (ws m c)) {q : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap q n)
    (hfr : ∀ i < n, d1.get? (q + BitVec.ofNat 64 i) = none)
    (hf2 : SameOutside d1 d2 (fun a => XT m a ∨ InRange q n a ∨ InRange base size a)) (hk2 : Kept d1 d2)
    (hl2 : ∀ p, p ≠ q → live d2 p = live d1 p) :
    WordsAt d2 (B m) (ws m c) ∧ SameOutside m.dmem d2 (Fr m) ∧ Kept m.dmem d2 ∧ Lv m d2 ∧ CfgB m c d2 ∧
      (∀ i < n, m.dmem.get? (q + BitVec.ofNat 64 i) = none) ∧ QA c q n := by
  obtain ⟨fr1, ko1, lv1, cf1⟩ := frame_keep hpre h hf1 hk1
  have hm0 : ∀ i < n, m.dmem.get? (q + BitVec.ofNat 64 i) = none := fun i hi => by
    cases h0 : m.dmem.get? (q + BitVec.ofNat 64 i) with
    | none => rfl
    | some v =>
      have := ko1 _ (by rw [h0]; rfl)
      rw [hfr i hi] at this
      exact absurd this (by decide)
  have hnq : ∀ a, (d1.get? a).isSome → ¬InRange q n a := fun a ha hin => by
    obtain ⟨j, hj, rfl⟩ := in_split hin
    rw [hfr j hj] at ha
    exact absurd ha (by decide)
  have hq0 : ∀ a, (d1.get? a).isSome → a ≠ q := fun a ha he => by
    subst he
    have := hfr 0 hn
    rw [add_ofNat_zero] at this
    rw [this] at ha
    exact absurd ha (by decide)
  have hL1 : 0 < c.cL * 8 := by have := cf1.hL; unfold LOf at this; omega
  have hF1 : 0 < c.cF * 8 := by have := cf1.hF; unfold LOf at this; omega
  refine ⟨words_alloc hpre (ws_off m c) hw1 (B_ok hpre ko1).1 hfr hf2, (fr1.trans hf2).mono fun a ha =>
    ha.elim id fun ha => ?_, ko1.trans hk2, fun a ha => ?_, cf1.keep2 (fun a ha hm hb => hf2 a fun hX => ?_)
    (hl2 _ (hq0 _ (by have := cf1.bL.map 0 hL1; rwa [add_ofNat_zero] at this)))
    (hl2 _ (hq0 _ (by have := cf1.bF.map 0 hF1; rwa [add_ofNat_zero] at this))) hk2, hm0,
    apart_fresh hn hL1 hnw hfr cf1.bL.map, apart_fresh hn hF1 hnw hfr cf1.bF.map⟩
  · rcases ha with ha | ha | ha
    · exact xt_fr hpre ha
    · obtain ⟨j, hj, rfl⟩ := in_split ha
      exact .inr (.inr (.inr (.inr (hm0 j hj))))
    · exact .inr (.inr (.inr (.inl ha)))
  · refine (hl2 a fun he => ?_).trans (lv1 a ha)
    subst he
    have := hm0 0 hn
    rw [add_ofNat_zero] at this
    rw [this] at ha
    exact absurd ha (by decide)
  · rcases hX with hX | hX | hX
    · have := (xt_data hpre hX).1
      rw [hm] at this
      exact absurd this (by decide)
    · exact hnq a ha hX
    · exact hb hX

/-! ## Walks over the frame and other regions -/

/-- A walk's writes in the frame, region 0 of its environment. -/
theorem walk_frameR {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    {R : List (BitVec 64 × Nat)} {ret : BitVec 64} (hR : R[0]? = some (B m, 280))
    (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF) {S : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine d R (fun _ => 0) ret) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 272)) = true) :
    SameOutside d.dmem st1.data.dmem (InRange (B m) 272) := by
  have hh := hm1.sameOutside_range hwf hww (r := 0) (sz := 280) (lo := 0) (hi := 272) hR
    ((B_ok hpre hk).2.mono (by decide)) hl
  simp only [BitVec.add_zero, Nat.sub_zero] at hh
  exact hh

omit [AllocModel] in
/-- A word a walk leaves in the frame, region 0 of its environment. -/
theorem wwordR {m : MachineData} {d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hR : R[0]? = some (B m, 280)) (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF) {S : SState}
    {st1 : MachineState} (hm1 : Match (Env.ofMachine d R (fun _ => 0) ret) S st1.data) {sz : Nat}
    (hrg : S.regions[0]? = some sz) {o : Nat} (ho : o + 8 ≤ sz) :
    X86.word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine d R (fun _ => 0) ret) :=
  hm1.word hwf hrg hR ho

end

end X86.Pilot.RV2
