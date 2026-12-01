module

public import X86.Pilot.LeafCoordSpec
public import X86.Cfg.Tac

/-!
# `leaf::coord_at`, the entry: the dispatch, `Const`, `Col`, and `Sum`'s start

Every entry walk runs from the machine at the call over the frame (region 0), the `Coord`'s 32 bytes (1) and the jump
table (2) (`EE`), the tag and the table's entry known (`ee_match`).
-/

namespace X86.Pilot.LeafCoord

open X86.Sym X86.Code.F.Leaf_coord_at_a248cf66 X86.Pilot.CoordModel X86.Pilot.XmulXAt X86.Cfg

@[expose] public section

variable [XHostV]

/-- The places, as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) : (F m).toNat + nF m = (rspOf m).toNat ∧
    (B m).toNat = (F m).toNat + (64 * dOf m + 104) ∧ Apart (pOf m) 32 (F m) (nF m + 8) ∧ Apart (pOf m) 32 jtT 56 := by
  have h1 := f_nat hpre.kLo
  have kLo := hpre.kLo
  refine ⟨by omega, b_nat kLo, apart_of_notIn (by decide) (by omega) hpre.pNw fun i hi => (hpre.top i hi).1,
    apart_of_notIn (by decide) (by decide) hpre.pNw fun i hi => (hpre.top i hi).2.2⟩

/-- The entry's environment. -/
noncomputable abbrev EE (m : MachineData) (r : BitVec 64 := 0) : Env :=
  Env.ofMachine m [(B m, 72), (pOf m, 32), (jtT, 56)] (fun _ => 0) r

theorem kmap {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) : Mapped d (B m) 72 := by
  have h := hpre.kMap.shift (o := 64 * dOf m + 104) (n' := 72) (by unfold nF; omega)
  exact h.of_kept hk

theorem ee_wf {m : MachineData} (hpre : Pre m) {r : BitVec 64} : (EE m r).WF := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hkm := kmap hpre (Kept.refl _)
  have hpm := hpre.dec.mapped
  have hjm := hpre.jMap
  pre_facts hpre
  have hnF : nF m = 64 * dOf m + 168 := rfl
  unfold Apart at g3 g4
  have hb72 : (B m).toNat + 72 ≤ 2 ^ 64 := by omega
  have hbp : (pOf m).toNat + 32 ≤ (B m).toNat ∨ (B m).toNat + 72 ≤ (pOf m).toNat := by omega
  have hbj : jtT.toNat + 56 ≤ (B m).toNat ∨ (B m).toNat + 72 ≤ jtT.toNat := by
    have := hpre.jk; unfold Apart at this; omega
  clear g3 hpre_kNw
  env_auto

theorem ee_match {m : MachineData} (hpre : Pre m) {r : BitVec 64} {t : Nat} (ht : t < 7)
    (htag : TagAt m.dmem (pOf m) t) : Match (EE m r) (SE t (jtLab t)) m := by
  have h0 : Match (EE m r) (init [72, 32, 56] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)] [(jtL, 2)]) m := by
    exact match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 64).trans (bk m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  refine (h0.withKnownBytes fun i hi => ?_).withKnownBytes fun i hi => ?_
  · rw [Env.base_eq (b := pOf m) (n := 32) rfl, Nat.zero_add]; exact htag i hi
  · have hj8 : Mapped m.dmem (jtT + BitVec.ofNat 64 (8 * t)) 8 := hpre.jMap.shift (by omega)
    show m.dmem.get? _ = _
    rw [Env.base_eq (b := jtT) (n := 56) rfl, add_ofNat_add, get?_of_word hj8 hi, hpre.jt t ht]
    rfl

/-- A frame word after an entry walk that pushed. -/
theorem cf_entry {m : MachineData} (hpre : Pre m) {r : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (EE m r) S st.data)
    (hp : pushOk S = true) (hr : S.regions = [72, 32, 56]) : CallFrame m (B m) (ws m) st.data := by
  have hwf := ee_wf hpre (r := r)
  have hkm := kmap hpre (Kept.refl _)
  have hW : ∀ o, o + 8 ≤ 72 → word st.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (EE m r) :=
    fun o ho => hm.word hwf (r := 0) (sz := 72) (by rw [hr]; rfl) rfl ho
  simp only [pushOk, pushes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨h16, h24, h32, h40, h48, h56⟩, h64⟩ := hp
  refine ⟨fun p hp => ?_, hm.df, hm.kept hwf⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hW 16 (by decide), h16]; rfl
  · rw [hW 24 (by decide), h24]; rfl
  · rw [hW 32 (by decide), h32]; rfl
  · rw [hW 40 (by decide), h40]; rfl
  · rw [hW 48 (by decide), h48]; rfl
  · rw [hW 56 (by decide), h56]; rfl
  · rw [hW 64 (by decide), h64]
    show (EE m r).load 0 64 8 = _
    rw [load_eq (r := 0) rfl hkm (by decide), bk]

/-- An entry walk's return. -/
theorem exitE {m : MachineData} (hpre : Pre m) {R' : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hwf : (Env.ofMachine m ((B m, 72) :: R') (fun _ => 0) ret).WF) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine m ((B m, 72) :: R') (fun _ => 0) ret) S st.data)
    (hww : writesWithin S [(0, 8, 64)] = true) (hcs : csOk S = true) (hsp : S.reg .rsp = some (.ptr 0 72))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval (Env.ofMachine m ((B m, 72) :: R') (fun _ => 0) ret))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ SameOutside m.dmem st.data.dmem (InRange (F m) (nF m)) ∧
      Saved m st.data := by
  have hkm := kmap hpre (Kept.refl _)
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 64 * dOf m + 168 := rfl
  have hf := frR hm hwf hww (r := 0) rfl rfl
  refine ⟨exit_ret (r := 0) rfl hkm (o := 64) (by decide) (by rw [bk]) hpc,
    exit_rsp hm rfl hsp (k := 72) (by rw [← bk m, BitVec.add_assoc]; congr 1), ?_,
    hm.calleeSaved hcs, hm.kept hwf, hm.df⟩
  · refine hf.mono fun p ⟨q, hq, h1, h2⟩ => ?_
    simp only [List.mem_singleton] at hq
    subst hq
    simp only at h1 h2
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    unfold nF at *
    omega

end

end X86.Pilot.LeafCoord
