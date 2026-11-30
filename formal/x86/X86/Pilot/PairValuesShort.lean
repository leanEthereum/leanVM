module

public import X86.Pilot.PairValuesKit

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): past `memset` and past `memcpy` to the tail

Past `memset` (`s155`) the values are zero; past `memcpy` (`s258`) they are the segment's padding values, copied from
the padding element at RBX.
-/

namespace X86.Pilot.PairValuesShort

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesCongr

@[expose] public section

variable [XHost]

theorem s155 {k : Nat} (hp : Placed code k) : S155 k := by
  intro m hpre st hB
  have hb := hB.base
  obtain ⟨m0, n0⟩ := f0_map hpre hb.fix.kept
  let E := Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664)]) hpre hb.rsp rfl
  have hm0 : Match E (init [5664] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hr0, trivial⟩ trivial trivial trivial
  have hm : Match E S155 st.data := hm0.withAlign hal
  ok_split w155_ok with hsp hbp h14 hww hrg h0 h32 hv
  refine walk_then hp w155 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hw := f0_same hpre hm' hwf rfl hww (by decide)
  have hxo : SameOutside st.data.dmem st'.data.dmem (Xo m) := hw.mono fun _ h => .inr (wl_wb hpre h)
  have hrg0 : w155.S0.regions[0]? = some 5664 := by rw [hrg]; rfl
  refine ⟨hpc', Base.step hpre hb (hw.mono fun _ h => .inl h) (rsp_fb hm' rfl hsp) (X86.Cfg.reg_of hm' hbp)
    (hm'.kept hwf) hm'.df (fwd_keep hm' hwf rfl m0 hrg0 (by decide) h0)
    (fwd_keep hm' hwf rfl m0 hrg0 (by decide) h32), (X86.Cfg.reg_of hm' h14).trans hB.r14,
    fun j hj c hc => ?_, ⟨fun ht => absurd ht hB.tab, fun _ _ i hi h hh => ?_, fun _ hs => absurd hB.le (by omega),
    fun _ hs => absurd hB.le (by omega)⟩⟩
  · have hx := beq_iff_eq.mp (List.all_eq_true.mp hv (2 * j + c) (List.mem_range.mpr (by omega)))
    rw [fwd_walk hm' hwf rfl hrg0 (by omega), show 32 + (96 + 16 * j + 8 * c) = 128 + 8 * (2 * j + c) by omega, hx]
    unfold V
    rw [ite_eq_right hB.tab, ite_eq_left hB.le]
    rfl
  · exact (rows_el hpre hxo (by omega)).trans (hB.rows i hi h hh)

/-- The segment's padding element: 56 bytes of the padding array. -/
theorem padE_ok {m : MachineData} (hpre : Pre m) (ht : ¬IsTab m) (hs : seg m < segs m) (hg : wrt m ≤ gI m)
    {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (padE m) 56 ∧ NoWrap (padE m) 56 ∧ Apart (F0 m) 5664 (padE m) 56 ∧
      (padE m).toNat = (padP m).toNat + 56 * seg m := by
  have hP := hpre.pad ht hs hg
  have hlt := hP.lt
  have nw := hP.arr.nw
  have ak := hP.arr.k
  obtain ⟨g1, -, -, g4, -⟩ := geo hpre
  have := hpre.sp
  unfold NoWrap at nw
  unfold Apart at ak
  have he : (padE m).toNat = (padP m).toNat + 56 * seg m := by
    unfold padE
    rw [toNat_add_ofNat _ _ (by omega)]
  refine ⟨?_, ?_, ?_, he⟩
  · unfold padE
    exact (hP.arr.map.shift (by omega)).of_kept hk
  · unfold NoWrap
    omega
  · unfold Apart
    omega

theorem s258 {k : Nat} (hp : Placed code k) : S258 k := by
  intro m hpre st hB
  have hb := hB.base
  obtain ⟨m0, n0⟩ := f0_map hpre hb.fix.kept
  obtain ⟨m1, n1, a01, he⟩ := padE_ok hpre hB.tab hB.lt hB.ge hb.fix.kept
  let E := Env.ofMachine st.data [(F0 m, 5664), (padE m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩ (List.pairwise_pair.mpr a01)
  obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664), (padE m, 56)]) hpre hb.rsp rfl
  have hm0 : Match E (init [5664, 56] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr0, trivial⟩ trivial trivial trivial
  have hm : Match E S258 st.data := by
    refine (hm0.withAlign hal).withAlias ?_
    show st.data.regs.get64 .rbx = E.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := padE m) (n := 56) rfl, hB.rbx]
    exact (BitVec.add_zero _).symm
  ok_split w258_ok with hsp hbp h14 hww hrg h0 h32 hv
  refine walk_then hp w258 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hw := f0_same hpre hm' hwf rfl hww (by decide)
  have hxo : SameOutside st.data.dmem st'.data.dmem (Xo m) := hw.mono fun _ h => .inr (wl_wb hpre h)
  have hrg0 : w258.S0.regions[0]? = some 5664 := by rw [hrg]; rfl
  refine ⟨hpc', Base.step hpre hb (hw.mono fun _ h => .inl h) (rsp_fb hm' rfl hsp) (X86.Cfg.reg_of hm' hbp)
    (hm'.kept hwf) hm'.df (fwd_keep hm' hwf rfl m0 hrg0 (by decide) h0)
    (fwd_keep hm' hwf rfl m0 hrg0 (by decide) h32), (X86.Cfg.reg_of hm' h14).trans hB.r14,
    fun j hj c hc => ?_, ⟨fun ht => absurd ht hB.tab, fun _ hs => absurd hB.lt (by omega),
    fun _ _ hg => absurd hB.ge (by omega), fun _ _ _ i hi h hh => ?_⟩⟩
  · have hx := beq_iff_eq.mp (List.all_eq_true.mp hv (2 * j + c) (List.mem_range.mpr (by omega)))
    rw [fwd_walk hm' hwf rfl hrg0 (by omega), show 32 + (96 + 16 * j + 8 * c) = 128 + 8 * (2 * j + c) by omega, hx]
    unfold V
    rw [ite_eq_right hB.tab, ite_eq_right (show ¬segs m ≤ seg m by have := hB.lt; omega),
      ite_eq_right (show ¬gI m < wrt m by have := hB.ge; omega)]
    have hP := hpre.pad hB.tab hB.lt hB.ge
    have hlt := hP.lt
    show E.load 1 (24 + 8 * (2 * j + c)) 8 = _
    rw [load_eq (r := 1) rfl m1 (by omega)]
    unfold padV padE
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      word_keepW hb.frame hpre hP.arr (by omega), show 24 + 8 * (2 * j + c) = 24 + 16 * j + 8 * c by omega]
  · exact (rows_el hpre hxo (by omega)).trans (hB.rows i hi h hh)

end

end X86.Pilot.PairValuesShort
