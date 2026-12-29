module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Loop
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort.Call
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sorts

/-!
# `drift::sort`'s calls of `quicksort`

`drift::sort` sorts a window `Z` of `v` by `quicksort` with the whole scratch, no ancestor (R9 zero)
and the closure `e` as the stack argument, at the frame's word 8 (`qs_pre`; the slot's region is
`slot_regions`). `qs_at` takes such a call leaf to the cut after the call: `v` holds `Z` sorted in
its place, the frame as at the call.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ScratchSort (Base VS Hv Keeps BornApart RangeOk InVS Within FrameByte)

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- `quicksort`'s contract for every slice gives the one for slices of at most `N` words. -/
theorem QuicksortSpec.le [Host] {rt : Runtime} {S L : Nat} (h : QuicksortS Stp rt S L) (N : Nat) :
    QuicksortLeS Stp rt S L N := fun σ sizes xs e c sp m hpre => h σ sizes xs e c sp m hpre.1

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **The stack argument's slot**, the frame's word 8: a region of a callee entered at the frame's
base, apart from every range off the entry's stack. -/
theorem slot_regions (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) (hS : 816 ≤ S) {S' : Nat}
    (hS' : S' + 816 ≤ S) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 816) :
    Regions σ d S' [(rspOf d + 8#64, 8)] ∧
      ∀ x : BitVec 64 × Nat, OffStack m0 S x.1 x.2 → Apart x.1 x.2 (rspOf d + 8#64) 8 := by
  have hb := pre_base hpre
  obtain ⟨hS0, hS1⟩ := hb.stack
  have h816 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 816) (by omega)
  have h8 : (rspOf d + 8#64).toNat = (rspOf m0).toNat - 816 + 8 := by
    rw [hd, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      toNat_add_ofNat _ _ (by rw [h816]; omega), h816]
  have hsub : (rspOf d - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - 816 - S' := by
    rw [hd, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [h816]; omega), h816]
  refine ⟨⟨fun r hr => ?_, List.pairwise_singleton _ _⟩, fun x hx => ?_⟩
  · simp only [List.mem_singleton] at hr
    subst hr
    refine ⟨⟨by unfold NoWrap; simp only; omega, ?_⟩, fun i hi => ?_, fun l hl j hj hin => ?_⟩
    · unfold Apart
      simp only
      omega
    · have ht : (off (rspOf d + 8#64) i).toNat = (rspOf m0).toNat - 816 + 8 + i := by
        rw [off, toNat_add_ofNat _ _ (by simp only at hi; omega), h8]
      exact (hb.frame_ok hS (a := off (rspOf d + 8#64) i) (by omega) (by simp only at hi; omega)).2.2
    · simp only at hin
      rw [inRange_iff (by rw [h8]; omega), h8] at hin
      exact hpre.1.2.2.2.2.2 l hl j hj
        (hb.frame_ok hS (a := gotAddr l + BitVec.ofNat 64 j) (by omega) (by omega)).1
  · have hap := hx.2
    unfold Apart at hap ⊢
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
    rw [h8]
    omega

/-- **`quicksort`'s precondition** on the window `Z` of `v`, `v` holding `P ++ Z ++ R`: the whole
scratch, the limit `L`, no ancestor, `e` as the stack argument. -/
theorem qs_pre (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) (hS : 816 ≤ S) {S' L : Nat}
    (hS' : S' + 816 ≤ S) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 816)
    (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem) (hinv : rt.Inv σ d.dmem) (hdf : d.df = false)
    (hkeep : Keeps σ S m0 d.dmem) {P Z R : List Nat}
    (hv : UsizesAt d.dmem (reg m0 .rdi) (P ++ Z ++ R)) (hperm : (P ++ Z ++ R).Perm xs)
    (hrdi : reg d .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * P.length))
    (hrsi : reg d .rsi = BitVec.ofNat 64 Z.length) (hrdx : reg d .rdx = reg m0 .rdx)
    (hrcx : reg d .rcx = reg m0 .rcx) (hr8 : (reg d .r8).toNat % 2 ^ 32 ≤ L) (hr9 : reg d .r9 = 0)
    (he : UsizeAt d.dmem (rspOf d + 8#64) (reg m0 .r9).toNat) (hZk : Z.length ≤ (reg m0 .rcx).toNat) :
    QuicksortPre rt S' σ L sizes Z (reg m0 .r9) c sp d := by
  have hb := pre_base hpre
  obtain ⟨-, -, hn, hlt, hnd, hms, -, h48, -⟩ := id hpre
  have hlen : (P ++ Z ++ R).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hend := hb.v_end
  obtain ⟨hall, hpw⟩ := hb.regions
  have hw : Within (reg m0 .rdi + BitVec.ofNat 64 (8 * P.length), 8 * Z.length)
      (reg m0 .rdi, 8 * xs.length) := by
    unfold Within; simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hZ := ScratchSort.InVS.ok hb (.inl hw)
  -- The five ranges: the window, the scratch, `sizes`, `e`, `c`.
  have h5 : ∀ x ∈ [(reg m0 .rdi + BitVec.ofNat 64 (8 * P.length), 8 * Z.length),
      (reg m0 .rdx, 8 * (reg m0 .rcx).toNat), (sp, 8 * sizes.length), (reg m0 .r9, 8), (c, 16)],
      RangeOk σ S m0 x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx
    · exact hZ.1
    · exact hall x (by simp only [rsMine, List.mem_cons]; tauto)
  have hpw5 : [(reg m0 .rdi + BitVec.ofNat 64 (8 * P.length), 8 * Z.length),
      (reg m0 .rdx, 8 * (reg m0 .rcx).toNat), (sp, 8 * sizes.length), (reg m0 .r9, 8), (c, 16)].Pairwise
      fun x y => Apart x.1 x.2 y.1 y.2 := by
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, (List.pairwise_cons.mp hpw).2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hw.apart ⟨le_rfl, le_rfl⟩ (List.rel_of_pairwise_cons hpw (List.mem_cons_self ..))
    all_goals exact hZ.2.1 _ (by simp [rsMine])
  obtain ⟨hsl, hsap⟩ := slot_regions hpre hS hS' hd
  have hanc : ancRegion (0 : BitVec 64) = [] := by simp [ancRegion]
  unfold QuicksortPre
  simp only [hrdi, hrsi, hrdx, hrcx, hr9, hanc, List.append_nil]
  refine ⟨ScratchSort.callee_rtPre hb hS' hd hk hkeep hinv, (UsizesAt.split (UsizesAt.split hv).1).2, ?_,
    fun x hx => hlt x (hperm.subset (by simp [hx])), ?_, fun i hi =>
      hk.getRt ((hall _ (.tail _ (.head _))).2.1 i hi) (hms i hi), hZk, h48, hr8, he,
    clos_of hpre hkeep, .inl rfl, ?_, hdf, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · exact ((hperm.nodup_iff.mpr hnd).sublist (List.sublist_append_left _ _)).sublist
      (List.sublist_append_right _ _)
  · have hR := ScratchSort.callee_regions hb hS' hd h5 hpw5
    refine ⟨fun r hr => ?_, ?_⟩
    · have hr' : r ∈ [(reg m0 .rdi + BitVec.ofNat 64 (8 * P.length), 8 * Z.length),
          (reg m0 .rdx, 8 * (reg m0 .rcx).toNat), (sp, 8 * sizes.length), (reg m0 .r9, 8), (c, 16)] ++
          [(rspOf d + 8#64, 8)] := hr
      rcases List.mem_append.mp hr' with hr | hr
      · exact hR.1 r hr
      · exact hsl.1 r hr
    · have := List.pairwise_append.mpr ⟨hpw5, hsl.2, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hsap x (h5 x hx).1⟩
      exact this
  · rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- **A call of `quicksort`** on the window `Z` of `v` from a cut with no born region, to the cut
after the call: there `v` holds `Z` sorted in its place, the frame's bytes as at the call. -/
theorem qs_at (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) (hS : 816 ≤ S) {Sq L N : Nat}
    (hSq : Sq + 816 ≤ S) (hqs : QuicksortLeS Stp rt Sq L N)
    {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hcB : FrameCut B) (hdB : (0, 0, 816) ∈ B.dirty) (hbd : B.bounds = [])
    (hbn : A.born = []) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call quicksortLabel i)) (hi : B.i = i)
    {σ' : List (Nat × Sym)} {p : Nat}
    (hok : callOk2 σ' [] [] A B p Sy (writable A) [] [] = true)
    {P Z R : List Nat} (hv : UsizesAt st1.data.dmem (reg m0 .rdi) (P ++ Z ++ R))
    (hperm : (P ++ Z ++ R).Perm xs) (hN : Z.length ≤ N)
    (hrdi : reg st1.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * P.length))
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 Z.length) (hrdx : reg st1.data .rdx = reg m0 .rdx)
    (hrcx : reg st1.data .rcx = reg m0 .rcx) (hr8 : (reg st1.data .r8).toNat % 2 ^ 32 ≤ L)
    (hr9 : reg st1.data .r9 = 0)
    (he : UsizeAt st1.data.dmem (rspOf st1.data + 8#64) (reg m0 .r9).toNat)
    (hZk : Z.length ≤ (reg m0 .rcx).toNat)
    (hreg : RegsOk σ S m0 B (gOf σ' (A.envAt k g st.data)))
    (hba : BornApart B (gOf σ' (A.envAt k g st.data)))
    (hal : ∀ d2 : MachineData, Keeps σ S m0 d2.dmem → ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) d2) =
        (B.envAt k (gOf σ' (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ' : ∀ d2 : MachineData, UsizesAt d2.dmem (reg m0 .rdi) (P ++ keySort sizes Z ++ R) →
      (∀ a, FrameByte 816 m0 a → d2.dmem.get? a = st1.data.dmem.get? a) →
      Keeps σ S m0 d2.dmem → Q' (gOf σ' (A.envAt k g st.data)) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') g' st2 (rtRel σ.own)) ∨ Stp st2) st1 := by
  have hb := pre_base hpre
  obtain ⟨hdf, hinv, hregA, -, -⟩ := hA.p
  have hww := (ScratchSort.ww_of_callOk2 hok).1
  have hrsp1 := ScratchSort.rsp_at hA hcA hm hrsp
  have hk01 : KeptRel (rtRel σ.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hkeep1 := ScratchSort.keeps_leaf hb hS hA hcA hregA.bornVS hm hww
  have hinv1 := ScratchSort.inv_leaf hb hS hA hcA hregA.bornVS hm hww hinv
  have hdf1 := (Coarsen.df_leaf hm).trans hdf
  have hn := hb.2.2.1
  have hend := hb.v_end
  have hlen : (P ++ Z ++ R).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hnwv := hb.v_region.1.1
  have hnws := hb.s_region.1.1
  unfold NoWrap at hnwv hnws
  rw [hn] at hnwv
  have hap : Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..)
  have hpre' := qs_pre hpre hS hSq hrsp1 hk01 hinv1 hdf1 hkeep1 hv hperm hrdi hrsi hrdx hrcx hr8 hr9 he hZk
  -- `G`: the window and the scratch.
  have hG : ∀ a, (InRange (reg st1.data .rdi) (8 * Z.length) a ∨
      InRange (reg st1.data .rdx) (8 * (reg st1.data .rcx).toNat) a) → VS m0 a := fun a h => by
    rw [hrdi, hrdx, hrcx] at h
    rcases h with h | h
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      exact .inl (by rw [inRange_iff (by omega), hn]; omega)
    · exact .inr h
  refine ScratchSort.call_at hb hS hSq hA hcA hcB hdB hbd hm hrsp1 hpc
    (Pc := fun m ↦ QuicksortPre rt Sq σ L sizes Z (reg m0 .r9) c sp m ∧ Z.length ≤ N)
    (Qc := QuicksortPost rt Sq σ sizes Z)
    (fun m h => hqs σ sizes Z (reg m0 .r9) c sp m h) ⟨hpre', hN⟩ hi hok hG
    (fun r _ _ _ hr => by rw [hbn] at hr; cases hr) (fun a h => by cases h with | intro q hq => cases hq.1)
    (fun d2 h => ⟨h.1, h.2.2⟩) hreg hba hal fun d2 hq hkeep2 hso => hQ' d2 ?_ ?_ hkeep2
  · -- `v`: the window sorted, the rest kept
    have hks := hq.2.1
    rw [hrdi] at hks
    refine UsizesAt.splice hv hks (keySort_perm sizes Z).length_eq fun t ht hout => hso _ fun h => ?_
    simp only [List.length_append] at ht hout
    have hva : VS m0 (reg m0 .rdi + BitVec.ofNat 64 t) :=
      .inl (by rw [inRange_iff (by omega), hn, toNat_add_ofNat _ _ (by omega)]; omega)
    rcases h with h | h | h | h
    · exact (VS.ok (F := 816) hb hva).1 h
    · exact (VS.ok (F := 816) hb hva).2.1 (ScratchSort.callee_scratch hb hSq hrsp1 h).2.2
    · rw [hrdi, hrdx, hrcx] at h
      rcases h with h | h
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at h
        omega
      · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
        unfold Apart at hap
        omega
    · have := hk01.getRt (VS.ok (F := 816) hb hva).1 (VS.mapped hb hva)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · -- the frame
    intro a ha
    refine hso a fun h => ?_
    obtain ⟨-, hmap, hown, hout⟩ := ha.ok hb hS
    rcases h with h | h | h | h
    · exact hown h
    · have := (ScratchSort.callee_scratch hb hSq hrsp1 h).2.1
      have := ha.1
      omega
    · exact hout (.inr (.inr (hG a h)))
    · have := hk01.getRt hown hmap
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
