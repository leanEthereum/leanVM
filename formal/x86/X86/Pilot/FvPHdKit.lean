module

public import X86.Pilot.FvPHdModel
public import X86.Pilot.FvPNodeOwn
public import X86.Pilot.FvPNodeSep
public import X86.Pilot.ImageFacts

/-!
# `leanvm_fv_prove`'s guest: tools for 512's steps

`notIn_symm`: a range missing every byte of another misses none of its own in it (both not wrapping).
`Own.cons_last`: a last pending drop made first, given its blocks miss the others' bytes and blocks. `leafAtW`: a
walk's leaf at a cut writing frame bytes no pending drop and no kept word holds. `jt4_data`: `Drop4`'s jump table
is data memory where the image is loaded.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.DropKit
open X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

/-- **Missing is symmetric** for ranges that do not wrap. -/
theorem notIn_symm {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (h : ∀ i < k, ¬InRange a n (b + BitVec.ofNat 64 i)) : ∀ i < n, ¬InRange b k (a + BitVec.ofNat 64 i) := by
  intro i hi hin
  rw [NoWrap] at ha hb
  have hai : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), hai] at hin
  by_cases hab : b.toNat ≤ a.toNat
  · refine h (a.toNat - b.toNat) (by omega) ?_
    have e : (b + BitVec.ofNat 64 (a.toNat - b.toNat)).toNat = a.toNat := by
      rw [toNat_add_ofNat _ _ (by omega)]; omega
    rw [inRange_iff (by omega), e]
    omega
  · refine h 0 (by omega) ?_
    rw [BitVec.add_zero, inRange_iff (by omega)]
    omega

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHostV] in
/-- **The last pending drop made first.** -/
theorem Own.cons_last {d : MachineData} {L : List Pd} {q : Pd} (h : Own K m d (L ++ [q]))
    (hs : ∀ p ∈ L, PSep m d q p) : Own K m d (q :: L) := by
  refine ⟨fun p hp => h.ok p ?_, List.pairwise_cons.mpr ⟨hs, (List.pairwise_append.mp h.sep).1⟩⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact List.mem_append_right _ (List.mem_singleton_self _)
  · exact List.mem_append_left _ hp

/-- **A frame-writing cut leaf**: a walk's leaf at a cut, RSP at 16, writing only frame bytes `[o, o + w)` that no
pending drop (none owning frame bytes) and no kept word holds, is a point with the same drops. -/
theorem leafAtW {k j j' : Nat} (hpre : Pre K Kn M m) {ps : List Pd} {ws : List (Nat × BitVec 64)}
    {st st1 : MachineState} {ret : BitVec 64} (hT : TP k K m j ps ws st) {lf : Leaf}
    (hh : lf.Holds (E m st.data ret) k st1) (hst : lf.stop = .at j') (hsp : lf.S.reg .rsp = some (.ptr 0 16))
    {o w : Nat} (hww : writesWithin lf.S [(0, o + 16, o + 16 + w)] = true) (ho : 40 ≤ o) (hw : o + w ≤ 19608)
    (hps : ∀ p ∈ ps, p.n = 0) (hws : ∀ x ∈ ws, (x.1 + 8 ≤ o ∨ o + w ≤ x.1) ∧ x.1 + 8 ≤ frame) :
    TP k K m j' ps ws st1 ∧ SameOutside st.data.dmem st1.data.dmem (InRange (fa m o) w) := by
  obtain ⟨hm1, -, hpc1⟩ := hh
  rw [hst] at hpc1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hk0 := hT.bd.kept
  have hwf := E_wf hpre hk0 ret
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InRange (fa m o) w) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 19680) (lo := o + 16) (hi := o + 16 + w) rfl
      ((reg0 hpre hk0).2.mono (by omega)) (by simp)
    rw [show G m - 16#64 + BitVec.ofNat 64 (o + 16) = fa m o by unfold fa; bv_omega,
      show o + 16 + w - (o + 16) = w by omega] at h
    exact h
  have hfo : (fa m o).toNat = (rspOf m).toNat - 19656 + o := FvPNode.fa_nat hpre (by omega)
  have hin : ∀ q, InRange (fa m o) w q → (rspOf m).toNat - 19656 + o ≤ q.toNat ∧
      q.toNat < (rspOf m).toNat - 19656 + o + w := fun q hq => by
    rw [inRange_iff (by omega), hfo] at hq; exact hq
  have hdf : st1.data.df = st.data.df := hm1.df
  have hsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ hsp).trans ((E_base _ _ _ 16).trans (by bv_omega))
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans (hm1.kept hwf)
  refine ⟨⟨hpc1, ⟨hsp1, hT.bd.saves.keep hs1 fun x hx i hi hq => ?_, hdf.trans hT.bd.df,
    fun q hq => (hs1 q fun h => hq (.inl ⟨(W K m, stack + K), by simp [wrL], ?_⟩)).trans (hT.bd.fr q hq), hk1⟩,
    ?_, hT.ws.keep hs1 fun x hx i hi hq => ?_⟩, hs1⟩
  · have hx' : x.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    have hq' := hin _ hq
    have hsa : (SA m).toNat = (rspOf m).toNat - 48 := toNat_below (c := 48) (by omega)
    have h1 : (SA m + BitVec.ofNat 64 x.1).toNat = (rspOf m).toNat - 48 + x.1 :=
      (toNat_add_ofNat _ _ (by rw [hsa]; omega)).trans (by rw [hsa])
    have e : (SA m + BitVec.ofNat 64 x.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 48 + x.1 + i :=
      (toNat_add_ofNat _ _ (by rw [h1]; omega)).trans (by rw [h1])
    rw [e] at hq'
    omega
  · have hq' := hin _ h
    rw [inRange_iff (by rw [n4]; omega), n4]
    omega
  · refine hT.own.stable hpre (fun p hp x hx i hi => hs1 _ fun hq => ?_)
      (fun p _ b _ => congrFun (live_congr fun i hi => hs1 _ fun hq => ?_) b.1) hk1 hdf
    · have hsf := (hT.own.ok p hp).foot x hx i hi
      have hq' := hin _ hq
      have hdat : (m.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome := win_data hpre (by rw [n4]; omega)
      rcases hsf.1 with h | h | ⟨h, -⟩
      · rw [hps p hp] at h; exact absurd h (by simp [InRange])
      · rw [h] at hdat; cases hdat
      · exact h (by rw [inRange_iff (by rw [n4]; omega), n4]; omega)
    · have hq' := hin _ hq
      have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
      rw [e] at hq'
      omega
  · have hq' := hin _ hq
    have := hws x hx
    unfold frame at this
    have h1 : (G m + BitVec.ofNat 64 x.1).toNat = (rspOf m).toNat - 19656 + x.1 :=
      (toNat_add_ofNat _ _ (by rw [n5]; omega)).trans (by rw [n5])
    have e : (G m + BitVec.ofNat 64 x.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 19656 + x.1 + i :=
      (toNat_add_ofNat _ _ (by rw [h1]; omega)).trans (by rw [h1])
    rw [e] at hq'
    omega

end

/-! ## `Drop4`'s jump table -/

theorem words_mapped [Labels] {d : DataMem} : ∀ {ls : List Label} {a : Int64},
    DirsAt d a (ls.map fun l => .word 8 (.label l)) → Mapped d a.toBitVec (8 * ls.length)
  | [], _, _ => fun i hi => absurd hi (by simp)
  | l :: ls, a, ⟨h1, h2⟩ => by
    intro i hi
    by_cases h8 : i < 8
    · have := h1 i (by simp [leBytesOf]; exact h8)
      rw [this]; rfl
    · have := words_mapped h2 (i - 8) (by simp at hi; omega)
      rwa [toBitVec_add_ofNat, ← add_ofNat_add, show 8 + (i - 8) = i by omega] at this

/-- **`Drop4`'s jump table is data memory** where the image is loaded. -/
theorem jt4_data [XHostV] {m : MachineData} (h : ImageLoaded m) : Mapped m.dmem Drop4.jtT 128 := by
  have hd := Loaded.dirsAt h (l := Drop4.jtL)
    (ds := .label Drop4.jtL :: (List.range 16).map fun t => .word 8 (.label (Drop4.jtLab t))) (by decide +kernel)
  have := words_mapped (ls := (List.range 16).map Drop4.jtLab) (d := m.dmem) (by rw [List.map_map]; exact hd)
  simpa [Drop4.jtT] using this

end

end X86.Pilot.FvPHd
