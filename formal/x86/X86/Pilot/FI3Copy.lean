module

public import X86.Pilot.FI3Loop

/-!
# `Vec<Coord>::from_iter` over `&[C]` by `coord`, the copy

Back from turn `j`'s call (`AtC`), `wC` copies the `Coord` from the frame at 48 into the buffer's element `j` (region
1 of `EC`), then the head of turn `j + 1`, or, after the last, writes the `Vec` to `out` (region 2) and returns.
-/

namespace X86.Pilot.FI3

open X86.Sym X86.Code.F.From_iter_1798d114 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

variable [XHostV] [AllocModel]

/-- After the call: the frame (region 0), the buffer's element `j` (1), `out` (2). -/
noncomputable abbrev EC (m : MachineData) (pb : BitVec 64) (j : Nat) (st : MachineState) : Env :=
  Env.ofMachine st.data [(B m, 136), (pb + BitVec.ofNat 64 (32 * j), 32), (outOf m, 24)] (fun _ => 0) 0

/-- The element apart from the frame and `out`. -/
theorem atc_geo {m : MachineData} {pb : BitVec 64} {j : Nat} {st : MachineState} (hpre : Pre m)
    (hL : Loop m pb j st) :
    Apart (pb + BitVec.ofNat 64 (32 * j)) 32 (B m) 136 ∧ Apart (pb + BitVec.ofNat 64 (32 * j)) 32 (outOf m) 24 ∧
      (pb + BitVec.ofNat 64 (32 * j)).toNat = pb.toNat + 32 * j := by
  obtain ⟨g1, g2, g3⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dM m + stack + 272 := rfl
  have hj := hL.lt
  have hfn := hL.fnw
  unfold NoWrap at hfn
  have hpe : (pb + BitVec.ofNat 64 (32 * j)).toNat = pb.toNat + 32 * j := toNat_add_ofNat _ _ (by omega)
  refine ⟨LeafCoord.apart_of_notIn (by decide) (by decide) (hL.fnw.shift (by omega) (by decide)) fun i hi h => ?_,
    LeafCoord.apart_of_notIn (by decide) (by decide) (hL.fnw.shift (by omega) (by decide)) fun i hi h => ?_, hpe⟩
  · have hn := Coord.not_in_of_none hpre.kMap hpre.kNw (hL.fy (32 * j + i) (by omega)).1
    rw [← add_ofNat_add] at h
    rw [inRange_iff (by omega)] at h hn
    omega
  · have hn := Coord.not_in_of_none hpre.oMap hpre.oNw (hL.fy (32 * j + i) (by omega)).1
    rw [← add_ofNat_add] at h
    exact hn h

theorem ec_wf {m : MachineData} {pb : BitVec 64} {j : Nat} {st : MachineState} (hpre : Pre m)
    (hL : Loop m pb j st) : (EC m pb j st).WF := by
  obtain ⟨a1, a2, hpe⟩ := atc_geo hpre hL
  obtain ⟨g1, g2, g3⟩ := geo hpre
  have hk := hL.cf.kept
  have hkm := kmap hpre hk
  have hom := hpre.oMap.of_kept hk
  have hj := hL.lt
  have hfn := hL.fnw
  unfold NoWrap at hfn
  have hem : Mapped st.data.dmem (pb + BitVec.ofNat 64 (32 * j)) 32 := hL.fmap.shift (by omega)
  pre_facts hpre
  have hnF : nF m = 112 * dM m + stack + 272 := rfl
  have g6 := hpre.oF
  unfold Apart at a1 a2 g6
  have hb : (B m).toNat + 136 ≤ 2 ^ 64 := by omega
  have hbo : (outOf m).toNat + 24 ≤ (B m).toNat ∨ (B m).toNat + 136 ≤ (outOf m).toNat := by omega
  clear g6
  env_auto

theorem ec_match {m : MachineData} {pb : BitVec 64} {j : Nat} {st : MachineState} (hpre : Pre m)
    (hL : Loop m pb j st) : Match (EC m pb j st) SC st.data := by
  have h0 : Match (EC m pb j st) (init [136, 32, 24] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hL.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
      trivial
  refine (h0.withAlias ?_).withAlias ?_
  · show st.data.regs.get64 .r12 = (EC m pb j st).base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := pb + BitVec.ofNat 64 (32 * j)) (n := 32) rfl, hL.r12,
      show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  · show (EC m pb j st).load 0 16 8 = (EC m pb j st).base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, load_eq (r := 0) rfl (kmap hpre hL.cf.kept) (by decide), hL.w16,
      show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm

/-- The copy's words. -/
theorem ec_copy {m : MachineData} {pb : BitVec 64} {j : Nat} {st : MachineState} (hpre : Pre m)
    (hL : Loop m pb j st) {S : SState} {st' : MachineState}
    (hm' : Match (EC m pb j st) S st'.data) (hr : S.regions = [136, 32, 24])
    (hall : ((List.range 4).all fun i => loadSym S.mem 1 (8 * i) 8 == .load 0 (48 + 8 * i) 8) = true) :
    ∀ i < 4, word st'.data.dmem (pb + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (8 * i)) =
      word st.data.dmem (B m + BitVec.ofNat 64 48 + BitVec.ofNat 64 (8 * i)) := by
  intro i hi
  rw [hm'.word (ec_wf hpre hL) (r := 1) (sz := 32) (by rw [hr]; rfl) rfl (o := 8 * i) (by omega),
    beq_iff_eq.mp (List.all_eq_true.mp hall i (List.mem_range.mpr hi)), ← add_ofNat_add]
  exact load_eq (r := 0) rfl (kmap hpre hL.cf.kept) (by omega)

/-- The bytes `wC` may write: the frame's 8 at 40, the element, `out`. -/
def X1 (m : MachineData) (pb : BitVec 64) (j : Nat) (a : BitVec 64) : Prop :=
  InRange (B m + BitVec.ofNat 64 40) 8 a ∨ InRange (pb + BitVec.ofNat 64 (32 * j)) 32 a ∨ InRange (outOf m) 24 a

/-- The elements' buffers and the first `j` elements miss `wC`'s writes. -/
theorem ec_miss {m : MachineData} {pb : BitVec 64} {j : Nat} {st : MachineState} (hpre : Pre m)
    (hL : Loop m pb j st) :
    (∀ a, Coord.Yp m pb (32 * nOf m) a → ¬X1 m pb j a) ∧
      (∀ i < j, ∀ i' < 32, ¬X1 m pb j (pb + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 i')) := by
  obtain ⟨-, -, hpe⟩ := atc_geo hpre hL
  have hj := hL.lt
  have hfn := hL.fnw
  unfold NoWrap at hfn
  refine ⟨fun a ha h => ?_, fun i hi i' hi' h => ?_⟩
  · rcases h with h | h | h
    · exact Coord.not_in_of_none hpre.kMap hpre.kNw ha.1.1 ((inF hpre h (by decide) (by decide)).mono (by omega))
    · exact ha.2 (by rw [inRange_iff (by omega)] at h ⊢; omega)
    · exact Coord.not_in_of_none hpre.oMap hpre.oNw ha.1.1 h
  · rw [← add_ofNat_add] at h
    have hy := hL.fy (32 * i + i') (by omega)
    have hx : (pb + BitVec.ofNat 64 (32 * i + i')).toNat = pb.toNat + (32 * i + i') :=
      toNat_add_ofNat _ _ (by omega)
    rcases h with h | h | h
    · exact Coord.not_in_of_none hpre.kMap hpre.kNw hy.1 ((inF hpre h (by decide) (by decide)).mono (by omega))
    · rw [inRange_iff (by omega)] at h; omega
    · exact Coord.not_in_of_none hpre.oMap hpre.oNw hy.1 h

/-- A byte of the buffer was not data memory. -/
theorem ec_fresh {m : MachineData} {pb : BitVec 64} {j : Nat} {st : MachineState} (hpre : Pre m)
    (hL : Loop m pb j st) {a : BitVec 64} (h : InRange (pb + BitVec.ofNat 64 (32 * j)) 32 a) :
    m.dmem.get? a = none := by
  obtain ⟨-, -, hpe⟩ := atc_geo hpre hL
  have hj := hL.lt
  have hfn := hL.fnw
  unfold NoWrap at hfn
  rw [inRange_iff (by omega)] at h
  have := (hL.fy (a.toNat - pb.toNat) (by omega)).1
  rwa [show pb + BitVec.ofNat 64 (a.toNat - pb.toNat) = a by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

end

end X86.Pilot.FI3
