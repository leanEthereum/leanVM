module

public import X86.Pilot.RegVFI3A
public import X86.Pilot.RegVFI3B

/-!
# `Vec<Coord>::from_iter` over `&[C]` with the registry kept: the contract

`entryStepV` and `specV`: `from_iter` with `PostV`, every registry entry at an entry data byte kept, given
`coord`'s `PostV`.
-/

namespace X86.Pilot.FI3

open X86.Sym X86.Code.F.From_iter_1798d114 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

variable [XHostV] [AllocModel]

/-- **The entry**: the empty `Vec` returned, or the loop's first head. -/
theorem entryStepV {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => RetV m st ∨ ∃ pb, HeadV k m pb 0 st) ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (Kept.refl _) (Host.addrOf (k + 34)).toBitVec
  have hm := ee_match (m := m) (Host.addrOf (k + 34)).toBitVec
  have hx := lenS_ee hpre (Host.addrOf (k + 34)).toBitVec
  have hn32 := hpre.n32
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hn : nOf m = 0 := (eC_iff hx hc.1).mp rfl
    obtain ⟨g1, g2, g3⟩ := geo hpre
    pre_facts hpre
    have hnF : nF m = 112 * dM m + stack + 272 := rfl
    have hkm := kmap hpre (Kept.refl _)
    have hlen := hpre.len
    ok_split wE_ok with s0sp s0cs s00 s08 s016 s0ww s0r hdi1 hsi1 hbx1 h131 h141 hbp1 h151 hsp1 hpu1 hww1 hr1
    have hk := hm1.kept hwf
    have hw : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wE.S0.mem 2 o 8).eval (EE m (Host.addrOf (k + 34)).toBitVec) := fun o ho =>
      hm1.word hwf (r := 2) (sz := 24) (by rw [s0r]; rfl) rfl ho
    have hw0 : word st1.data.dmem (outOf m) = BitVec.ofNat 64 (nOf m) := by
      have h := hw 0 (by decide)
      rw [s00, add_ofNat_zero] at h
      rw [h, hn]
      rfl
    have hw8 : word st1.data.dmem (outOf m + 8#64) = 8#64 := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hw 8 (by decide), s08]
      rfl
    have hw16 : word st1.data.dmem (outOf m + 16#64) = BitVec.ofNat 64 (nOf m) := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hw 16 (by decide), s016, hn]
      rfl
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl hkm (o := 128) (by decide) (by rw [bk]) hpc1,
      exit_rsp hm1 rfl s0sp (k := 136) (by rw [← bk m, BitVec.add_assoc]; congr 1), ⟨hw0, hw16, ?_, ?_,
      hm1.calleeSaved s0cs, hk, hm1.df⟩, ?_⟩)
    · rw [hw8]
      refine ⟨fun _ => rfl, by rw [hn]; unfold NoWrap; decide, fun i hi => absurd hi (by omega),
        fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega)⟩
    · refine (hm1.sameOutside_within hwf s0ww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only at h1 h2
        refine .inr (.inl ?_)
        unfold InRange
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
        omega
      · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only at h1 h2
        refine .inl ?_
        unfold InRange
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
        omega
    · have hf : SameOutside m.dmem st1.data.dmem (fun a => InRange (F m) (nF m) a ∨ InRange (outOf m) 24 a) := by
        refine (hm1.sameOutside_within hwf s0ww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          simp only at h1 h2
          refine .inl ?_
          unfold InRange
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
          omega
        · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          simp only at h1 h2
          refine .inr ?_
          unfold InRange
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
          omega
      exact fun q _ => lvWalk hf (fun a h => h.elim (nbF hpre) (nbO hpre)) q
  · exfalso
    exact absurd ((eC_iff hx hc.1).mpr ((zC_iff hx hn32 hc.2.1).mp rfl)) (by decide)
  · have hn : nOf m ≠ 0 := fun h0 => absurd ((zC_iff hx hn32 hc.1).mpr h0) (by decide)
    exact Eventually.mono (allocStepV hp hra hpre hn hm1 hpc1) fun _ h => .inr h
  · exfalso
    have h' : ovfC.eval (EE m (Host.addrOf (k + 34)).toBitVec) = false := hc.1
    rw [ovf_true hx hn32] at h'
    exact absurd h' (by decide)

/-- **The contract with the registry kept** (`spec` with `PostV`), given `coord`'s `PostV`. -/
theorem specV {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hco : Spec (Labels.label coordL) Coord.Pre Coord.PostV) :
    Spec (Host.addrOf k) Pre PostV := by
  intro m hpre
  refine Eventually.bind (entryStepV hp hra hpre) fun st h => ?_
  rcases h with hr | ⟨pb, hH⟩
  · exact .done _ hr
  · exact Sym.loop (Q := RetV m)
      (fun n st => ∃ j, n = nOf m - j ∧ HeadV k m pb j st)
      (fun _ st ⟨j, hn, hH⟩ => Eventually.bind (callStepV hp hco hpre hH) fun _ hA =>
        Eventually.mono (copyStepV hp hpre hA) fun _ h => h.elim
          (fun hH' => .inr ⟨nOf m - (j + 1), by have := hH.1.2.lt; omega, j + 1, rfl, hH'⟩) .inl)
      ⟨0, rfl, hH⟩

end

end X86.Pilot.FI3
