module

public import ProverAsm.Bus.X64.LayoutOf.Tail.End.Cuts
public import ProverAsm.Bus.X64.LayoutOf.Tail.End.Layout
import ProverAsm.Bus.X64.LayoutOf.Tail.SegJ
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1848 to the return

`step1848`: the result's 208 bytes and the free of the heights' buffer. `step1890`: the return, with `LayoutOfPost`.
`end_run`: both, from the state `P1848` with the lists of blocks of `EndP`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.End

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Model.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks Al8 heightsOf leafWord inRegions_one inRegions_nil inRegions_append
  inRegions_perm live_apart Taus)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k lb lm : Nat} {σ0 : RtState} {rows : Vector Nat 6}
  {m0 : MachineData} {hP hQ hC : List Blk} {g0 g : Nat → BitVec 64} {st : MachineState} {p : BitVec 64}

/-- **`EndP` reads only the ghosts from 42 on and its own blocks.** -/
theorem endP_keeps {hP hQ hC r : List Blk} : Keeps 42 (hP ++ hQ ++ hC ++ r) (EndP rows lb lm g0 hP hQ hC) :=
  fun g g' d d' hg hd ⟨h1, h2, h3, h4⟩ ↦ by
  have hs : ∀ j ∈ [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 70, 71, 72, 73, 74, 75], g' j = g j := fun j hj ↦ by
    have : ∀ j ∈ [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 70, 71, 72, 73, 74, 75], 42 ≤ j ∧ j < 90 := by decide
    exact hg j (this j hj).1 (this j hj).2
  refine ⟨kd_move h1 fun j hj ↦ hs j ?_, h2.move (hs 43 (by decide)) (hs 44 (by decide)) (hs 45 (by decide))
    (hd.sub fun b hb ↦ ?_), h3.move (hs 46 (by decide)) (hs 47 (by decide)) (hs 48 (by decide))
    (hd.sub fun b hb ↦ ?_), h4.move (hs 49 (by decide)) (hs 50 (by decide)) (hs 51 (by decide))
    (hd.sub fun b hb ↦ ?_)⟩
  · have : ∀ j ∈ [42, 70, 71, 72, 73, 74, 75], j ∈ [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 70, 71, 72, 73, 74,
        75] := by decide
    exact this j hj
  all_goals simp only [List.mem_append, hb, true_or, or_true]

/-- **1848 to 1890**: the result written, the heights' buffer free. -/
theorem step1848 (e : TailEnv Stp rt S Sc σ0 m0 k) (hfr : FreeSpec rt Sc)
    (hrows : Words6At m0.dmem (reg m0 .rcx) rows) (htau : Taus rows g0) (hk : KapOk (kapL rows lb lm))
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] c1848 (B1848 (hP ++ hQ ++ hC ++ [(g0 42, 48)]))
      (P1848 (EndP rows lb lm g0 hP hQ hC) (kapL rows lb lm)) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] e1890
      (fun _ ↦ (g' 97, 5040) :: (hP ++ hQ ++ hC)) (LayV rows lb lm hP hQ hC) g' st1) ∨ Stp st1) st := by
  have hA := hA.cst
  refine At2.walk e.hp hA (cuts := []) (jt := J) (shape1 sh1848) ⟨rfl, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  obtain ⟨k1, k2⟩ := bAnd ck1848
  obtain ⟨⟨hKD, -⟩, -⟩ := hA.facts
  have hpm : (B1848 (hP ++ hQ ++ hC ++ [(g0 42, 48)]) g).Perm
      ([(g0 42, 48)] ++ ((g 97, 5040) :: (hP ++ hQ ++ hC))) := List.perm_iff_count.mpr fun y ↦ by
    simp only [B1848, List.count_append, List.count_cons, List.count_nil]
    omega
  -- the row counts in the memory of the cut
  obtain ⟨-, σh, Hh⟩ := hA.p
  have hb2 : (c1848.envAt k g st.data).base 2 = reg m0 .rcx := by
    refine Env.base_eq (n := 48) ?_
    show (c1848.regions g)[2]? = _
    rw [Cut.regions_get]
    show some (g 2, 48) = _
    rw [show g 2 = reg m0 .rcx from hA.fixed.regs .rcx]
  have hld : ∀ i < 6, ((Sym.load 2 (8 * i) 8).eval (c1848.envAt k g st.data)).toNat = roT rows i := fun i hi ↦
    load_of hb2 (row_at e hrows hi Hh)
  refine (AtO.callK (B := e1890) (P' := fun came g' d ↦ (came = [] ∧ g' 97 = g 97) ∧ LayV rows lb lm hP hQ hC g' d)
    e.ok hA hm hpc (freeTo hfr (g0 42) 48) k1 k2 e.hS hpm (fun a h ↦ (inRegions_nil h).elim) (fun _ _ h ↦ nomatch h)
    .nil (fun a ha ↦ (inRegions_nil ha).elim) (fun a ⟨_, h, _⟩ ↦ nomatch h)
    (fun _ _ _ ↦ (hm.regs .rdi _ rg1848).trans hKD.1) fun σ came d2 H hq hs _ d' hd' ↦ ?_).mono fun st2 h ↦
      h.imp_left fun ⟨came, g', hB⟩ ↦ ?_
  · have hq : came = [] := hq
    subst hq
    obtain ⟨⟨h1, h2, h3, h4⟩, ⟨t1, t2⟩, h6⟩ := H.box _ fun _ _ _ ↦ rfl
    have hag : Agr ((g 97, 5040) :: (hP ++ hQ ++ hC)) st1.data.dmem d' := fun a ha ↦
      (hd' a ha inRegions_nil).trans (hs a ha)
    have hks : ∀ j ∈ [43, 44, 45, 46, 47, 48, 49, 50, 51, 70, 71, 72, 73, 74, 75, 97],
        gC σE [] [] (c1848.envAt k g st.data) d2 j = g j := fun j hj ↦ by
      have : ∀ j ∈ [43, 44, 45, 46, 47, 48, 49, 50, 51, 70, 71, 72, 73, 74, 75, 97], keepG σE [] [] j = true := by
        decide
      exact gC_other (this j hj)
    obtain ⟨f1, f2, -, -, f5, -, f7⟩ := stackRs_facts hk.1 hk.2
    rw [hk.1] at f5
    have f7' : max 16 (stackOffsetsRs (szOf (kapL rows lb lm))).2 ≤ 43 := by
      have : (stackRs (kapL rows lb lm)).2.1 = max 16 (stackOffsetsRs (szOf (kapL rows lb lm))).2 := by
        unfold stackRs szOf
        simp only [hk.1]
        rfl
      rwa [this] at f7
    have v94 : ((c1848.envAt k g st.data).vars 94).toNat ≤ 43 := by
      show (g 94).toNat ≤ 43
      rw [t1]
      omega
    have v95 : ((c1848.envAt k g st.data).vars 95).toNat ≤ 108 * 2 ^ 36 := by
      show (g 95).toNat ≤ _
      rw [t2]
      exact f5
    refine ⟨⟨rfl, hks 97 (by decide)⟩, h2.move (hks 43 (by decide)) (hks 44 (by decide)) (hks 45 (by decide))
      (hag.sub fun b hb ↦ ?_), h3.move (hks 46 (by decide)) (hks 47 (by decide)) (hks 48 (by decide))
      (hag.sub fun b hb ↦ ?_), h4.move (hks 49 (by decide)) (hks 50 (by decide)) (hks 51 (by decide))
      (hag.sub fun b hb ↦ ?_), ?_, fun j hj ↦ ?_, ?_, ?_, fun i hi ↦ ?_⟩
    · simp only [List.mem_cons, List.mem_append, hb, true_or, or_true]
    · simp only [List.mem_cons, List.mem_append, hb, true_or, or_true]
    · simp only [List.mem_cons, List.mem_append, hb, or_true]
    · have := plP_agr h6 (List.mem_cons_self (l := hP ++ hQ ++ hC)) hag
      unfold PlP at this ⊢
      rw [hks 97 (by decide)]
      exact this
    · have h70 : 70 + j ∈ [43, 44, 45, 46, 47, 48, 49, 50, 51, 70, 71, 72, 73, 74, 75, 97] := by
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hks _ h70, h1.2 j hj]
      exact htau j hj
    · refine (muE_val (env := c1848.envAt k g st.data)).trans ?_
      show max 16 (g 94).toNat = _
      rw [t1]
    · refine (laE_val (env := c1848.envAt k g st.data) v94 v95).trans ?_
      show divCeil (g 95).toNat (2 ^ (max 16 (g 94).toNat - 6)) = _
      rw [t1, t2]
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hld 0 (by decide), hld 1 (by decide), hld 2 (by decide), hld 3 (by decide), hld 4 (by decide),
        hld 5 (by decide)]
  · obtain ⟨⟨rfl, h97⟩, -⟩ := hB.facts
    refine ⟨g', ?_⟩
    rw [h97]
    exact weak hB fun _ h ↦ h.2

/-- **What `layout_of` leaves**, from what it did and the layout in memory. -/
theorem layout_post (C : (lz rt S σ0 m0).Ok) {σ : RtState} {d : MachineData} {bl op : List Blk} {Q : DataMem → Prop}
    (hE : Eff rt S σ0 σ (InRegions [(reg m0 .rdi, 208)]) [] bl m0 d) (H : HeldO (lz rt S σ0 m0) bl op Q σ d)
    {bs : List Blk} (hbs : bs.Perm bl) {L : LayoutRs}
    (hl : ∀ d' : DataMem, (∀ a, (InRange (reg m0 .rdi) 208 a ∨ InRegions bs a) → d'.get? a = d.dmem.get? a) →
      LayoutAt d' (reg m0 .rdi) L ∧ bs = ProverAsm.Contract.Bus.LayoutDrop.layoutBlocks L d' (reg m0 .rdi)) :
    ∃ σ' bs, RtPost rt S σ0 σ' (InRange (reg m0 .rdi) 208) m0 d ∧ NoGift σ0 σ' m0 ∧ KeepsLive σ0 σ' ∧
      (∀ b ∈ bs, Fresh S σ0 σ' m0 d b.1 b.2) ∧ LayoutLeft σ0 σ' m0 d (reg m0 .rdi) bs L := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hE.frame
  have hown : NoGift σ0 σ m0 := fun q hq ↦ (f5 q hq).imp_right fun h ↦ h.resolve_right inRegions_nil
  have hlv : ∀ {b}, b ∈ bl → b ∈ σ.live := fun hb ↦ H.block hb
  refine ⟨σ, bs, ⟨⟨hE.saved, fun q hq ↦ f1 q fun h ↦ hq (h.imp_right fun h ↦ (inRegions_nil h).elim)⟩, f2, f3,
    f4.mono fun a h ↦ ?_, fun q hq ↦ (hown q hq).imp_right .inl, f6, f7⟩, hown,
    fun b hb ↦ H.live.mem_iff.mpr (List.mem_append_right _ hb), fun b hb ↦ ?_,
    ⟨fun d' hd' ↦ hl d' hd', ?_, fun b hb ↦ ?_, hE.hole, hE.df⟩⟩
  · rcases h with h | (h | h) | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (inRegions_one.mp h)))
    · exact (inRegions_nil h).elim
    · exact .inr (.inr (.inr h))
  · have hb := hbs.mem_iff.mp hb
    obtain ⟨a1, a2, -, -, a5, -⟩ := f3.2.2 b (hlv hb)
    refine ⟨⟨a1, a2, fun i hi ↦ ?_⟩, hlv hb, fun h ↦ ?_⟩
    · have hsrc := H.new b hb _ (inRange_base hi)
      refine ⟨hsrc.imp_right fun h ↦ .inl (h.resolve_right inRegions_nil), f3.1 b (hlv hb) i hi, fun h ↦ ?_⟩
      exact (C.stack_byte h).2.1 hsrc
    · have hr : InRange b.1 b.2 b.1 := by
        have := inRange_base (a := b.1) a5
        rwa [show b.1 + BitVec.ofNat 64 0 = b.1 from BitVec.add_zero _] at this
      exact live_apart f3 (l := bl) (l' := σ0.live) (r := []) (by rw [List.append_nil]; exact H.live) ⟨b, hb, hr⟩
        ⟨b, h, hr⟩
  · refine hbs.nodup_iff.mpr ?_
    have hpw : bl.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := (List.pairwise_append.mp
      ((H.live.pairwise_iff fun h ↦ by unfold Apart at h ⊢; omega).mp f3.2.1)).1
    refine (List.Pairwise.and_mem.mp hpw).imp fun {b b'} ⟨h1, _, h3⟩ he ↦ ?_
    subst he
    obtain ⟨-, -, -, -, a5, -⟩ := f3.2.2 b (hlv h1)
    unfold Apart at h3
    omega
  · exact (List.mem_append.mp (H.live.mem_iff.mp hb)).symm.imp_right fun h ↦ hbs.mem_iff.mpr h

/-- **1890 to the return.** -/
theorem step1890 (e : TailEnv Stp rt S Sc σ0 m0 k) (hk : KapOk (kapL rows lb lm))
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] e1890 (fun _ ↦ (g 97, 5040) :: (hP ++ hQ ++ hC))
      (LayV rows lb lm hP hQ hC) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = retOf m0 ∧ rspOf st1.data = rspOf m0 + 8#64 ∧
      LayoutOfPost rt S σ0 lb lm rows m0 st1.data) st := by
  refine At2.walk e.hp hA (cuts := []) (jt := J) (shape1 sh1890) ⟨trivial, trivial⟩ ⟨fun st1 hh ↦ .done _ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  obtain ⟨a1, a2, σ, hE, H⟩ := AtO.ret e.ok hA hm hpc ck1890
  have hr1 : (e1890.regions g)[1]? = some (reg m0 .rdi, 208) := by
    rw [Cut.regions_get]
    show some (g 5, 208) = _
    rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  have hw : ∀ i (hi : i < 26), UsizeAt st1.data.dmem (off (reg m0 .rdi) (8 * i)) ((wdV g)[i]'hi) := fun i hi ↦ by
    have hwl : wsR.length = 26 := rfl
    have key : ∀ i (hi : i < 26), (wsR[i]'hi).r = 1 ∧ (wsR[i]'hi).off = 8 * i ∧ (wsR[i]'hi).n = 8 := by decide
    obtain ⟨k1, k2, k3⟩ := key i hi
    have h1 : wordOk [] [] e1890.toCut e1890.toCut (leafS r1890 0) (wsR[i]'hi) = true :=
      List.all_eq_true.mp wd1890 _ (List.getElem_mem _)
    have h2 := leafWord (r := 1) (o := 8 * i) (v := (wsR[i]'hi).v) hm (by
      have : wsR[i]'hi = ⟨1, 8 * i, 8, (wsR[i]'hi).v⟩ := by rw [← k1, ← k2, ← k3]
      rw [← this]
      exact h1) hr1
    convert h2 using 1
    interval_cases i <;> rfl
  refine ⟨a1, a2, layout_post e.ok hE H (bs := layB hP hQ hC (g 97)) (List.perm_iff_count.mpr fun y ↦ by
    simp only [layB, List.count_append, List.count_cons, List.count_nil]; omega) fun d' hd' ↦ ?_⟩
  have h97 : g 97 ≠ 0 := (H.apart.2.2 _ (H.block (List.mem_cons_self (l := hP ++ hQ ++ hC)))).2.2.1
  have hV : LayV rows lb lm hP hQ hC g d' := H.box d' fun a ha _ ↦ hd' a (.inr ((inRegions_perm (List.perm_iff_count.mpr
    fun y ↦ by simp only [layB, List.count_append, List.count_cons, List.count_nil]; omega)).mp ha))
  obtain ⟨b1, b2⟩ := layV_at (a := reg m0 .rdi) hV hk.1 h97 fun i hi ↦
    ProverAsm.Bus.X64.LayoutTables.UsizeAt.move (hw i hi) fun j hj ↦ hd' _ (.inl (by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_base (by omega)))
  exact ⟨b1, b2.symm⟩

/-- **1848 to the return.** -/
theorem end_run (e : TailEnv Stp rt S Sc σ0 m0 k) (hfr : FreeSpec rt Sc)
    (hrows : Words6At m0.dmem (reg m0 .rcx) rows) (htau : Taus rows g0) (hk : KapOk (kapL rows lb lm))
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] c1848 (B1848 (hP ++ hQ ++ hC ++ [(g0 42, 48)]))
      (P1848 (EndP rows lb lm g0 hP hQ hC) (kapL rows lb lm)) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (st1.pc = retOf m0 ∧ rspOf st1.data = rspOf m0 + 8#64 ∧
      LayoutOfPost rt S σ0 lb lm rows m0 st1.data) ∨ Stp st1) st := by
  refine Eventually.bind (step1848 e hfr hrows htau hk hA) fun st1 h1 ↦ ?_
  rcases h1 with ⟨g1, h1⟩ | h1
  · exact (step1890 e hk h1).mono fun _ h ↦ .inl h
  · exact .done _ (.inr h1)

end

#guard_axioms endP_keeps
#guard_axioms end_run

end ProverAsm.Bus.X64.LayoutOf.Tail.End
