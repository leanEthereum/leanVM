module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegE4
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Kit
import ProverAsm.Heavy

/-!
# `layout_of`, directives 715 to 741: the copies at the end of the sizes

- `HdE.next`: the state for the next table;
- `step715`: `memcpy`; `step722`: `free`; `step726`: the next table, or the end;
- `sizes_run`: the loop over the six tables.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Model.Layout
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks Al8 inRegions_one inRegions_nil inRegions_append inRegions_perm off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Runtime.X64.ReserveVerifier (ReserveAllocSpec)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The place of the copies. -/
def dsE (p : BitVec 64) (j : Nat) : Blk := (off p (8 * lnT j), 8 * wdT j)

/-- **After `memcpy`**: the copied words are the ghosts from 200 on, the memory is that of `d0` outside their place. -/
def CpE (rows : Vector Nat 6) (lb lm : Nat) (P : (Nat → BitVec 64) → DataMem → Prop) (hT : List Blk) (q : BitVec 64)
    (cT : Nat) (p : BitVec 64) (c j : Nat) (bl : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∃ d0, HdE rows lb lm P hT q cT p c j g d0 ∧ g 123 = off q (104 * j) ∧ g 130 = off p (8 * lnT j) ∧
    lnT (j + 1) ≤ c ∧ (∀ i < wdT j, (g (200 + i)).toNat = kaT rows j) ∧ AgrO (hdB hT q cT p c bl) [dsE p j] d0 d

end

public section

variable {rows : Vector Nat 6} {lb lm j c cT : Nat} {q p pv : BitVec 64} {bl hT : List Blk}
  {P : (Nat → BitVec 64) → DataMem → Prop} {g g' : Nat → BitVec 64} {d d0 : DataMem}

/-- A word copied. -/
theorem usize_copy {d d' : DataMem} {a a' : BitVec 64} {v : Nat} (h : UsizeAt d a v)
    (he : ∀ x < 8, d'.get? (off a' x) = d.get? (off a x)) : UsizeAt d' a' v := by
  have := ProverAsm.Bus.X64.usizeAt_of_bytes (d := d') (a := a') (x := BitVec.ofNat 64 v) fun x hx ↦
    (he x hx).trans (ProverAsm.Bus.X64.bytes_of_usizeAt h x hx)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1] at this

/-- The old sizes stay. -/
theorem arr_next (h : Arr8 d0 p (kpE rows lb lm j)) (hj : j < 6) (hr : lnT (j + 1) ≤ c) (hw : p.toNat + 8 * c ≤ 2 ^ 64)
    (hd : ∀ a, InRange p (8 * c) a → ¬ InRange (off p (8 * lnT j)) (8 * wdT j) a → d.get? a = d0.get? a) :
    Arr8 d p (kpE rows lb lm j) := fun i hi ↦ by
  obtain ⟨n1, n2, n3, n4⟩ := ln_succ j hj
  have hi' := hi
  rw [kpE_len (Nat.le_of_lt hj)] at hi'
  refine usize_copy (h i hi) fun x hx ↦ ?_
  have hx' : InRange (off p (8 * i)) 8 (off (off p (8 * i)) x) := inRange_base hx
  refine hd _ (part_in (o := 8 * i) (m := 8) hw (by omega) (Nat.succ_pos 7) hx') fun h' ↦ ?_
  exact part_off (o := 8 * i) (m := 8) (o' := 8 * lnT j) (m' := 8 * wdT j) hw (by omega) (Nat.succ_pos 7) (by omega)
    (by omega) (.inl (by omega)) hx' h'

theorem ds_range {a : BitVec 64} (h : InRegions [dsE p j] a) : InRange (off p (8 * lnT j)) (8 * wdT j) a := by
  obtain ⟨b, hb, hx⟩ := h
  rw [List.mem_singleton.mp hb] at hx
  exact hx

/-- **The next table.** -/
theorem HdE.next (hP : Keeps 42 bl P) (h : HdE rows lb lm P hT q cT p c j g d0) (hj : j < 6) (hr : lnT (j + 1) ≤ c)
    (hg : KG 42 g g') (hs : ∀ i ∈ gsE, g' i = g i) (hw : p.toNat + 8 * c ≤ 2 ^ 64)
    (ho : ∀ a, InRegions (hT ++ [(q, 104 * cT)] ++ bl) a → ¬ InRange p (8 * c) a)
    (hd : AgrO (hdB hT q cT p c bl) [dsE p j] d0 d)
    (hv : ∀ i < wdT j, UsizeAt d (off p (8 * (lnT j + i))) (kaT rows j)) :
    HdE rows lb lm P hT q cT p c (j + 1) g' d := by
  obtain ⟨n1, n2, n3, n4⟩ := ln_succ j hj
  have hin : ∀ a, InRegions [dsE p j] a → InRange p (8 * c) a := fun a ha ↦
    part_in (o := 8 * lnT j) (m := 8 * wdT j) hw (by omega) (by omega) (ds_range ha)
  have hmem : ∀ b ∈ hT ++ [(q, 104 * cT)] ++ bl, b ∈ hdB hT q cT p c bl := fun b hb ↦ by
    unfold hdB
    rcases List.mem_append.mp hb with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  have hag : Agr (hT ++ [(q, 104 * cT)] ++ bl) d0 d := fun a ha ↦
    hd a (let ⟨b, hb, hx⟩ := ha; ⟨b, hmem b hb, hx⟩) fun h' ↦ ho a ha (hin a h')
  have harr : Arr8 d p (kpE rows lb lm (j + 1)) := by
    rw [kpE_succ]
    have hold : Arr8 d p (kpE rows lb lm j) := arr_next h.arr hj hr hw fun a h1 h2 ↦
      hd a ⟨(p, 8 * c), by simp [hdB], h1⟩ fun h' ↦ h2 (ds_range h')
    refine arr8_app hold fun i hi ↦ ?_
    rw [kpE_len (Nat.le_of_lt hj)]
    exact hv i hi
  have htab := arr_agr tableE_movable h.tab (c := cT) h.hok.1 (hag.sub fun b hb ↦ List.mem_append_left _ hb)
  have hk := hP g g' d0 d hg (hag.sub fun b hb ↦ List.mem_append_right _ hb) h.keep
  exact ⟨hk, (congrArg BitVec.toNat (hs 90 (by decide))).trans h.g90, (hs 91 (by decide)).trans h.g91,
    (congrArg BitVec.toNat (hs 124 (by decide))).trans h.g124, (hs 125 (by decide)).trans h.g125,
    (hs 126 (by decide)).trans h.g126, htab, h.hok, harr, hr, h.al⟩

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ0 : RtState} {m0 : MachineData}
  {st : MachineState}

theorem rs715 : ∀ j < 6, rsOk 912 8 (o715 j) = true ∧ limF.all (limOk 912 8 [1] (o715 j)) = true := by decide +kernel
theorem cpR_find : ∀ j < 6, ∀ i < wdT j, (cpR j).find? (fun q ↦ q.2.2 == 200 + i) = some (8, 8 * i, 200 + i) := by
  decide +kernel
theorem keepK : ∀ j < 6, ∀ i ∈ gsE ++ [123, 127, 130], keepG [] [] (cpR j) i = true := by decide +kernel
theorem newK : ∀ j < 6, newG [] [] (cpR j) = true := by decide +kernel

/-- **The copy.** -/
theorem step715 (e : TailEnv Stp rt S Sc σ0 m0 k) (hcp : MemcpySpec Sc) (hP : Keeps 42 bl P) (hj : j < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (e715 j) (fun _ ↦ [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl)
      (fun g d ↦ lnT (j + 1) ≤ c ∧ RdE rows lb lm P hT q cT p c j pv g d) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e722 j)
      (fun _ ↦ [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl) (fun g d ↦ CpE rows lb lm P hT q cT p c j bl g d ∧ g 127 = pv)
        g' st1) ∨ Stp st1) st := by
  obtain ⟨n1, n2, n3, n4⟩ := ln_succ j hj
  obtain ⟨hr, hF, h123, h127, hv⟩ := hA.facts
  obtain ⟨-, σh, Hh⟩ := hA.p
  have hpm : (p, 8 * c) ∈ [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl := by simp [hdB]
  have hw := Hh.wrap hpm
  have hdin : ∀ a, InRange (off p (8 * lnT j)) (8 * wdT j) a → InRange p (8 * c) a := fun a ha ↦
    part_in hw (by omega) (by omega) ha
  have hdw : NoWrap (off p (8 * lnT j)) (8 * wdT j) := part_wrap hw (by omega) (by omega)
  have g130 : gOf (σKo j) ((e715 j).envAt k g st.data) 130 = off p (8 * lnT j) := by
    show BinOp.apply .add .W64 (g 125) (BitVec.ofNat 64 (8 * lnT j)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hF.g125]
  have hks : ∀ i ∈ gsE ++ [123, 127], gOf (σKo j) ((e715 j).envAt k g st.data) i = g i := fun i hi ↦ by
    have : ∀ i ∈ gsE ++ [123, 127], i ≠ 130 := by decide
    have h := this i hi
    exact gOf_other (by simp only [keepG, σKo, List.all_cons, List.all_nil, Bool.and_true, bne_iff_ne, ne_eq]; omega)
  have hkg : KG 42 g (gOf (σKo j) ((e715 j).envAt k g st.data)) := fun i _ hi ↦
    gOf_other (by simp only [keepG, σKo, List.all_cons, List.all_nil, Bool.and_true, bne_iff_ne, ne_eq]; omega)
  have hB := edgeN (B := o715 j) (op' := [dsE p j]) (P' := fun G d ↦ G 130 = off p (8 * lnT j) ∧ ∃ d1,
    RdE rows lb lm P hT q cT p c j pv G d1 ∧ AgrO ([(pv, 8 * wdT j)] ++ hdB hT q cT p c bl) [dsE p j] d1 d) e.ok rfl hA
      hA.m hA.pc (vKo j hj) .rfl (by
        show [(gOf (σKo j) ((e715 j).envAt k g st.data) 130, 8 * wdT j)] = _
        rw [g130]
        rfl) fun σ H ↦ ⟨⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, fun d hd ↦ ⟨g130, st.data.dmem, ?_, hd⟩⟩
  rotate_left
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨by show 0 < 8 * wdT j; omega, hdw, fun a ha ↦ ⟨_, hpm, hdin a ha⟩⟩
  · exact ⟨hF.move hP (Nat.le_of_lt hj) hkg (fun i hi ↦ hks i (List.mem_append_left _ hi)) fun _ _ ↦ rfl,
      (hks 123 (by decide)).trans h123, (hks 127 (by decide)).trans h127, hv⟩
  generalize gOf (σKo j) ((e715 j).envAt k g st.data) = g1 at hB
  have hb8 : ((o715 j).envAt k g1 st.data).base 8 = g1 130 :=
    Env.base_eq (env := (o715 j).envAt k g1 st.data) (n := 8 * wdT j) rfl
  have hr8 : ((o715 j).envAt k g1 st.data).regions[8]? = some (g1 130, 8 * wdT j) := rfl
  obtain ⟨g130', d1, ⟨hF1, h123', h127', hv'⟩, hag1⟩ := hB.facts
  refine At2.walk e.hp hB (cuts := []) (jt := J) (shape1 (uK j hj)) ⟨rfl, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  obtain ⟨k1, k2⟩ := bAnd (vK j hj)
  obtain ⟨σ1, H1⟩ := leaf_held e hB (rs715 j hj).1 (rs715 j hj).2 (vK j hj) hm
  have rdi : reg st1.data .rdi = off p (8 * lnT j) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (regs_get (yK j hj) (q := (.rdi, .bin .add .W64 (.var 125)
      (.lit (8 * lnT j)))) (by simp))]
    show BinOp.apply .add .W64 (g1 125) (BitVec.ofNat 64 (8 * lnT j)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hF1.g125]
  have rsi : reg st1.data .rsi = pv := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (regs_get (yK j hj) (q := (.rsi, .var 127)) (by simp))]
    exact h127'
  have hvm : (pv, 8 * wdT j) ∈ [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl := List.mem_append_left _
      (List.mem_singleton_self _)
  have hvo : ∀ a, InRange pv (8 * wdT j) a → ¬ InRange p (8 * c) a := fun a ha h ↦
    Hh.off_other (l := [(pv, 8 * wdT j)]) (r := hdB hT q cT p c bl) .rfl (inRegions_one.mpr ha)
      ⟨(p, 8 * c), by simp [hdB], h⟩
  have hvw : NoWrap pv (8 * wdT j) := (Hh.apart.2.2 _ (Hh.block hvm)).2.1
  refine (AtO.callC (B := e722 j) (gv := []) (rest := [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl)
    (bl' := fun came _ ↦ came ++ ([(pv, 8 * wdT j)] ++ hdB hT q cT p c bl)) (P' := fun came G d ↦ came = [] ∧
      CpE rows lb lm P hT q cT p c j bl G d ∧ G 127 = pv) e.ok hB hm hpc
    (Tree.copyTo hcp (n := 8 * wdT j) (by omega)) k1 k2 e.hS .rfl (fun a h ↦ H1.op_byte h) (fun hsp b hb ↦ ?_)
    (List.pairwise_singleton _ _) (fun a ha ↦ ?_) (fun σ H hsp ↦ ⟨?_, by omega, ?_, ?_, ?_⟩)
    fun σ came d2 H h1 ↦ ⟨.rfl, fun hs d' hd' ↦ ?_⟩).mono fun st2 h ↦ h.imp_left fun ⟨came, g', hC⟩ ↦ ?_
  · obtain rfl := List.mem_singleton.mp hb
    simp only [rdi]
    refine ⟨by omega, hdw, fun a ha ↦ ⟨.inr ⟨_, hpm, hdin a ha⟩, (H1.quiet e.ok hsp e.hS ⟨_, hpm, hdin a ha⟩).1⟩⟩
  · have ha := inRegions_one.mp ha
    simp only [rdi] at ha
    refine ⟨_, List.mem_singleton_self _, g1 130, 8 * wdT j, hr8, ?_, ?_⟩ <;> rw [g130'] <;>
      have := (ProverX64V3Clmul.Runtime.inRange_iff hdw).mp ha <;> simp only <;> omega
  · rw [show reg st1.data .rdx = _ from hm.regs .rdx _ (regs_get (yK j hj) (q := (.rdx, .lit (8 * wdT j))) (by simp))]
    rfl
  · intro i hi
    rw [rsi]
    exact (H.block_byte ⟨_, hvm, inRange_base hi⟩).1
  · rw [rsi]
    exact hvw
  · rw [rdi, rsi]
    exact apart_of_disjoint hdw hvw (by omega) (by omega) fun a h1 h2 ↦
      hvo a h2 (hdin a h1)
  · obtain ⟨rfl, hby⟩ := h1
    rw [rdi, rsi] at hby
    obtain ⟨-, d2', ⟨hF2, -, -, hv2⟩, hag2⟩ := H.box _ fun _ _ _ ↦ rfl
    have hlim : ∀ a, InLim ((o715 j).envAt k g1 st.data) [(8, 0, 8 * wdT j)] a → InRegions [dsE p j] a := by
      rintro a ⟨x, hx, b, sz, hb', h1, h2⟩
      obtain rfl := List.mem_singleton.mp hx
      rw [hr8] at hb'
      cases hb'
      rw [g130'] at h1 h2
      exact inRegions_one.mpr ((ProverX64V3Clmul.Runtime.inRange_iff hdw).mpr (by simp only at h1 h2 ⊢; omega))
    have hopn : blks (nbT []) (o715 j) g1 = [dsE p j] := by
      show [(g1 130, 8 * wdT j)] = _
      rw [g130']
      rfl
    refine ⟨rfl, ⟨d2', hF2.move hP (Nat.le_of_lt hj) (fun i _ hi ↦ gC_low (newK j hj) hi) (fun i hi ↦
      gC_other (keepK j hj i (List.mem_append_left _ hi))) fun _ _ ↦ rfl, (gC_other (keepK j hj 123 (by decide))).trans
        h123', (gC_other (keepK j hj 130 (by decide))).trans g130', hr, fun i hi ↦ ?_, fun a ha hn ↦ ?_⟩,
      (gC_other (keepK j hj 127 (by decide))).trans h127'⟩
    · have he : gC [] [] (cpR j) ((o715 j).envAt k g1 st.data) d2 (200 + i) =
          word d2.dmem (((o715 j).envAt k g1 st.data).base 8 + BitVec.ofNat 64 (8 * i)) := by
        unfold gC
        rw [List.find?_nil, cpR_find j hj i hi]
      rw [he, hb8, g130']
      refine word_of (usize_copy (hv2 i hi) fun x hx ↦ ?_)
      show d2.dmem.get? (off (off (off p (8 * lnT j)) (8 * i)) x) = d2'.get? (off (off pv (8 * i)) x)
      rw [off_off (off p (8 * lnT j)), off_off pv]
      have hin : InRange pv (8 * wdT j) (off pv (8 * i + x)) := inRange_base (by omega)
      exact (hby (8 * i + x) (by omega)).trans (hag2 _ ⟨_, hvm, hin⟩ fun h ↦ hvo _ hin (hdin _ (inRegions_one.mp h)))
    · have ha' : InRegions ([(pv, 8 * wdT j)] ++ hdB hT q cT p c bl) a := inRegions_append.mpr (.inr ha)
      rw [hopn] at hd'
      exact ((hd' a (inRegions_append.mpr (.inr ha')) hn).trans (hs a ha' fun h ↦ hn (hlim a h))).trans (hag2 a ha' hn)
  · obtain ⟨rfl, -⟩ := hC.facts
    exact ⟨g', weak hC fun d hd ↦ hd.2⟩

/-- **The free of the copies' block.** -/
theorem step722 (e : TailEnv Stp rt S Sc σ0 m0 k) (hfr : FreeSpec rt Sc) (hj : j < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (e722 j) (fun _ ↦ [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl)
      (fun g d ↦ CpE rows lb lm P hT q cT p c j bl g d ∧ g 127 = pv) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e726 j)
      (fun _ ↦ hdB hT q cT p c bl) (CpE rows lb lm P hT q cT p c j bl) g' st1) ∨ Stp st1) st := by
  obtain ⟨⟨d0, -, -, h130, hr, -⟩, h127⟩ := hA.facts
  obtain ⟨n1, n2, n3, n4⟩ := ln_succ j hj
  obtain ⟨-, σh, Hh⟩ := hA.p
  have hw := Hh.wrap (b := (p, 8 * c)) (by simp [hdB])
  have hopn : blks (nbT []) (e722 j) g = [dsE p j] := by
    show [(g 130, 8 * wdT j)] = _
    rw [h130]
    rfl
  obtain ⟨k1, k2⟩ := bAnd (vL j hj)
  refine At2.walk e.hp hA (cuts := []) (jt := J) (shape1 (uL j hj)) ⟨rfl, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  refine (AtO.callH (B := e726 j) (P' := fun came g d ↦ came = [] ∧ CpE rows lb lm P hT q cT p c j bl g d) e.ok hA hm
    hpc (freeTo hfr pv (8 * wdT j)) k1 k2 e.hS (rest := hdB hT q cT p c bl) .rfl (fun a h ↦ ?_)
    (fun _ _ _ _ hb ↦ nomatch hb) .nil (fun a ha ↦ (inRegions_nil ha).elim) (fun a ⟨_, h, _⟩ ↦ nomatch h)
    (fun _ _ _ ↦ ?_) fun σ came d2 H h1 hs _ d' hd' ↦ ⟨h1, ?_⟩).mono fun st2 h ↦ h.imp_left fun ⟨came, g', hC⟩ ↦ ?_
  · rw [hopn] at h
    exact ⟨(p, 8 * c), by simp [hdB], part_in hw (o := 8 * lnT j) (m := 8 * wdT j) (by omega) (by omega)
        (inRegions_one.mp h)⟩
  · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (regs_get (yL j hj) (q := (.rdi, .var 127)) (by simp))]
    exact h127
  · rw [gC_nil]
    obtain ⟨⟨d1, h2, h3, h4, h5, h6, h7⟩, -⟩ := H.box _ fun _ _ _ ↦ rfl
    rw [hopn] at hd'
    exact ⟨d1, h2, h3, h4, h5, h6, fun a ha hn ↦ ((hd' a (inRegions_append.mpr (.inr ha)) hn).trans (hs a ha)).trans
      (h7 a ha hn)⟩
  · obtain ⟨rfl, -⟩ := hC.facts
    exact ⟨g', weak hC fun d hd ↦ hd.2⟩

/-- The test for more tables. -/
theorem loop_test {env : Env} {b : Bool} (h : cLpE.eval env = b) (hj : j < 6) (h1 : env.vars 123 = off q (104 * j))
    (h2 : env.vars 126 = off q 624) : j < 5 ↔ b = true := by
  have e1 : BitVec.ofNat 64 104 + env.vars 123 = off q (104 * (j + 1)) := by
    rw [h1, BitVec.add_comm]
    show off (off q (104 * j)) 104 = _
    rw [off_off, Nat.mul_succ]
  rw [← h]
  simp only [cLpE, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq, e1, h2]
  constructor
  · intro h3 h4
    have h5 := congrArg BitVec.toNat ((BitVec.add_right_inj q).mp h4)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h5
    omega
  · intro h3
    by_contra h4
    exact h3 (by rw [show 104 * (j + 1) = 624 by omega])

/-- **The next table, or the end.** -/
theorem step726 (e : TailEnv Stp rt S Sc σ0 m0 k) (hP : Keeps 42 bl P) (hj : j < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (e726 j) (fun _ ↦ hdB hT q cT p c bl)
      (CpE rows lb lm P hT q cT p c j bl) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦
      (j < 5 ∧ ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e622 (j + 1)) (fun _ ↦ hdB hT q cT p c bl)
        (fun g d ↦ HdE rows lb lm P hT q cT p c (j + 1) g d ∧ g 123 = off q (104 * (j + 1))) g' st1) ∨
      (j = 5 ∧ ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] e741 (fun _ ↦ hdB hT q cT p c bl)
        (HdE rows lb lm P hT q cT p c 6) g' st1)) st := by
  obtain ⟨d0, hF, h123, h130, hr, -⟩ := hA.facts
  obtain ⟨n1, n2, n3, n4⟩ := ln_succ j hj
  obtain ⟨-, σh, Hh⟩ := hA.p
  have hpm : (p, 8 * c) ∈ hdB hT q cT p c bl := by simp [hdB]
  have hw := Hh.wrap hpm
  have hopn : blks (nbT []) (e726 j) g = [dsE p j] := by
    show [(g 130, 8 * wdT j)] = _
    rw [h130]
    rfl
  have hr8 : ((e726 j).regions g)[8]? = some (off p (8 * lnT j), 8 * wdT j) := by
    show some (g 130, 8 * wdT j) = _
    rw [h130]
  have hoff : ∀ a, InRegions (hT ++ [(q, 104 * cT)] ++ bl) a → ¬ InRange p (8 * c) a := fun a ha h ↦
    Hh.off_other (l := hT ++ [(q, 104 * cT)] ++ bl) (r := [(p, 8 * c)]) (List.perm_iff_count.mpr fun y ↦ by
      simp only [hdB, List.count_append]; omega) ha (inRegions_one.mpr h)
  have key : ∀ {st1 : MachineState} {Sy : SState} {σ : RtState} {g' : Nat → BitVec 64} {d : DataMem},
      Match ((e726 j).envAt k g st.data) Sy st1.data →
      (cpW j).all (wordOk [] [] (e726 j).toCut (e726 j).toCut Sy) = true →
      HeldO (lz rt S σ0 m0) (hdB hT q cT p c bl) (blks (nbT []) (e726 j) g) (CpE rows lb lm P hT q cT p c j bl g) σ
        st1.data → AgrO (hdB hT q cT p c bl) [] st1.data.dmem d → KG 42 g g' → (∀ i ∈ gsE, g' i = g i) →
      HdE rows lb lm P hT q cT p c (j + 1) g' d := by
    intro st1 Sy σ g' d hm hwd H hd hg hs
    obtain ⟨d1, h1, -, -, -, h5, h6⟩ := H.box _ fun _ _ _ ↦ rfl
    have hd1 : Agr (hdB hT q cT p c bl) st1.data.dmem d := fun a ha ↦ hd a ha fun h ↦ (inRegions_nil h).elim
    refine h1.next hP hj hr hg hs hw hoff (fun a ha hn ↦ (hd1 a ha).trans (h6 a ha hn)) fun i hi ↦ ?_
    have := openWord (v := .var (200 + i)) (o := 8 * i) hm hwd hr8 (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      (by omega) (d := d) fun a ha ↦ hd1 a ⟨_, hpm, part_in hw (o := 8 * lnT j) (m := 8 * wdT j) (by omega) (by omega)
          (inRegions_one.mp ha)⟩
    rw [off_off, ← Nat.mul_add] at this
    rwa [show ((Sym.var (200 + i)).eval ((e726 j).envAt k g st.data)).toNat = kaT rows j from h5 i hi] at this
  obtain ⟨w1, w2⟩ := wdM j hj
  refine At2.walk e.hp hA (cuts := [622, 741]) (jt := J) (shape2 (uM j hj)) ⟨trivial, trivial, trivial⟩
    ⟨fun st1 hh ↦ ?_, fun st1 hh ↦ ?_, trivial⟩
  · have hlt := (loop_test hh.2.1.1 hj h123 hF.g126).mpr rfl
    obtain ⟨hm, hpc⟩ := holds_get hh
    refine .done _ (.inl ⟨hlt, _, edgeN (B := e622 (j + 1)) (op' := []) e.ok rfl hA hm hpc (vM j hlt) .rfl rfl
      fun σ H ↦ ⟨opIn_nil, fun d hd ↦ ⟨key hm w1 H hd (gOf_kg (by decide)) fun i hi ↦ ?_, ?_⟩⟩⟩)
    · have : ∀ i ∈ gsE, keepG σM [] [] i = true := by decide
      exact gOf_other (this i hi)
    · show BinOp.apply .add .W64 (g 123) (BitVec.ofNat 64 104) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h123]
      show off (off q (104 * j)) 104 = _
      rw [off_off, Nat.mul_succ]
  · have hlast : ¬ j < 5 := fun h ↦ Bool.noConfusion ((loop_test hh.2.1.1 hj h123 hF.g126).mp h)
    obtain rfl : j = 5 := by omega
    obtain ⟨hm, hpc⟩ := holds_get hh
    refine .done _ (.inr ⟨rfl, _, edgeN (B := e741) (op' := []) e.ok rfl hA hm hpc vM5 .rfl rfl
      fun σ H ↦ ⟨opIn_nil, fun d hd ↦ ?_⟩⟩)
    rw [gOf_nil]
    exact key hm w2 H hd (fun _ _ _ ↦ rfl) fun _ _ ↦ rfl

/-- What the loop calls. -/
structure CalE (Stp : MachineState → Prop) (rt : Runtime) (Sc : Nat) : Prop where
  mal : MallocSpec rt Sc
  cal : CallocSpec rt Sc
  res : ReserveAllocSpec rt Sc 8
  cpy : MemcpySpec Sc
  free : FreeSpec rt Sc
  tab : TabTo Stp rt Sc
  drop : DropTablesTo Stp rt Sc

/-- **One table.** -/
theorem sizes_step (e : TailEnv Stp rt S Sc σ0 m0 k) (C : CalE Stp rt Sc) (hP : Keeps 42 bl P)
    (htau : ∀ g d, P g d → ∀ i < 6, (g (70 + i)).toNat = kaT rows i) (hj : j < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (e622 j) (fun _ ↦ hdB hT q cT p c bl)
      (fun g d ↦ HdE rows lb lm P hT q cT p c j g d ∧ g 123 = off q (104 * j)) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ p c, (j < 5 ∧ ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e622 (j + 1))
        (fun _ ↦ hdB hT q cT p c bl)
        (fun g d ↦ HdE rows lb lm P hT q cT p c (j + 1) g d ∧ g 123 = off q (104 * (j + 1))) g' st1) ∨
      (j = 5 ∧ ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] e741 (fun _ ↦ hdB hT q cT p c bl)
        (HdE rows lb lm P hT q cT p c 6) g' st1)) ∨ Stp st1) st := by
  refine Eventually.bind (fill_run e C.mal C.cal hP htau hj hA) fun st1 h1 ↦ ?_
  rcases h1 with ⟨pv, g1, h1⟩ | h1
  swap
  · exact .done _ (.inr h1)
  refine Eventually.bind (step710 e C.res hP hj h1) fun st2 h2 ↦ ?_
  rcases h2 with ⟨p', c', g2, h2⟩ | h2
  swap
  · exact .done _ (.inr h2)
  refine Eventually.bind (step715 e C.cpy hP hj h2) fun st3 h3 ↦ ?_
  rcases h3 with ⟨g3, h3⟩ | h3
  swap
  · exact .done _ (.inr h3)
  refine Eventually.bind (step722 e C.free hj h3) fun st4 h4 ↦ ?_
  rcases h4 with ⟨g4, h4⟩ | h4
  swap
  · exact .done _ (.inr h4)
  exact (step726 e hP hj h4).mono fun st5 h5 ↦ .inl ⟨p', c', h5⟩

/-- **All tables.** -/
theorem sizes_run (e : TailEnv Stp rt S Sc σ0 m0 k) (C : CalE Stp rt Sc) (hP : Keeps 42 bl P)
    (htau : ∀ g d, P g d → ∀ i < 6, (g (70 + i)).toNat = kaT rows i) :
    ∀ (x j : Nat) (p : BitVec 64) (c : Nat) (g : Nat → BitVec 64) (st : MachineState), j + x = 5 →
      AtO (lz rt S σ0 m0) k (nbT []) [1] (e622 j) (fun _ ↦ hdB hT q cT p c bl)
        (fun g d ↦ HdE rows lb lm P hT q cT p c j g d ∧ g 123 = off q (104 * j)) g st →
      Eventually (step1 Host.exe) (fun st1 ↦ (∃ p c g', AtO (lz rt S σ0 m0) k (nbT []) [1] e741
        (fun _ ↦ hdB hT q cT p c bl) (HdE rows lb lm P hT q cT p c 6) g' st1) ∨ Stp st1) st := by
  intro x
  induction x with
  | zero =>
    intro j p c g st hx hA
    refine (sizes_step e C hP htau (by omega) hA).mono fun st1 h1 ↦ h1.imp_left fun ⟨p, c, h2⟩ ↦ ?_
    rcases h2 with ⟨h3, -⟩ | ⟨-, g', h3⟩
    · omega
    · exact ⟨p, c, g', h3⟩
  | succ x ih =>
    intro j p c g st hx hA
    refine Eventually.bind (sizes_step e C hP htau (by omega) hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨p, c, ⟨-, g', h3⟩ | ⟨h3, -⟩⟩ | h1
    · exact ih (j + 1) p c g' st1 (by omega) h3
    · omega
    · exact .done _ (.inr h1)

end

#guard_axioms sizes_run

end ProverAsm.Bus.X64.LayoutOf.Tail
