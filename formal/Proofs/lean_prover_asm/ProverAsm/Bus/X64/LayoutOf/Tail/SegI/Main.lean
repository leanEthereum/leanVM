module

public import Elf.X64.Sym.Cfg.Div
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegI.Cuts
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Main
import ProverAsm.Bus.X64.LayoutOf.Tail.SegI.ChkA
import ProverAsm.Bus.X64.LayoutOf.Tail.SegI.ChkB
import ProverAsm.Bus.X64.LayoutOf.Tail.SegI.ChkC
import ProverAsm.Bus.X64.LayoutOf.Tail.SegI.ChkD
import ProverAsm.Bus.X64.LayoutOf.Tail.SegI.ChkE
import ProverAsm.Bus.X64.LayoutOf.Tail.SegI.ChkF
import ProverAsm.Bus.X64.LayoutOf.Tail.SegI.ChkG
import ProverAsm.Bus.X64.LayoutOf.Tail.SegI.ChkH
import ProverAsm.Bus.X64.LayoutOf.Tail.Drift.Kit
import ProverAsm.Bus.X64.LayoutOf.Tail.SegJ
import ProverAsm.Bus.X64.LayoutOf.Tail.Env
import Elf.X64.Sym.ReplaceLow
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1479 to 1840: the placements of the columns

`segI`: the block of the 210 placements, each one the pair that the search in the tree finds, or none.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Search

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.LayoutOf.Body (Al8 Blk Eff blks Same mal mal_ne null_test inRegions_one
  inRegions_nil inRegions_append inRegions_perm off_off allocStop_of live_apart)
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree
open ProverAsm.Bus.X64 (bytes_of_usizeAt usizeAt_of_bytes byteOf_ofNat)

set_option linter.unusedSectionVars false

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ0 : RtState} {m0 : MachineData}
  {bl L : List Blk} {Q : DataMem → Prop} {A B : Cut2} {g : Nat → BitVec 64} {st : MachineState} {kap : List Nat}
  {P : (Nat → BitVec 64) → DataMem → Prop} {z : Pm} {nb c : Nat} {wr : List Nat}

/-! ## The model -/

/-- The table of the columns. -/
theorem ix_eq (h : c < 210) : ix c = if c ∈ stackedBlocksRs 210 then some ((stackedBlocksRs 210).idxOf c) else none :=
  of_decide_eq_true (List.all_eq_true.mp ckIx c (List.mem_range.mpr h))

theorem pl_eq (h : c < 210) : plOf kap c = (ix c).map fun i ↦
    { variableCount := kap.getD c 0, index := (kvOf kap i).2 } := by
  unfold plOf
  have hl : (stackedBlocksRs 210).length ≤ (stackOffsetsRs (szOf kap)).1.length := by
    rw [stackOffsetsRs_eq, length_stackOffsets, szOf, List.length_map]
  rw [lookup_zip _ _ hl, ix_eq h]
  split <;> rfl

theorem ix_lt {i : Nat} (h : c < 210) (hi : ix c = some i) : i < 108 := by
  unfold ix at hi
  split at hi
  · cases hi; omega
  split at hi
  · cases hi
  split at hi
  · cases hi; omega
  split at hi <;> cases hi
  omega

/-! ## The words -/

/-- Bytes of the memory `d`, in the regions of the open cuts. -/
def Kw (W : List Write) (k : Nat) (g : Nat → BitVec 64) (m : MachineData) (d : DataMem) : Prop :=
  ∀ w ∈ W, ∀ i < w.n, d.get? (((pC (hd 0) []).envAt k g m).base w.r + BitVec.ofNat 64 (w.off + i)) =
    some (Sym.byteOf (w.v.eval ((pC (hd 0) []).envAt k g m)) i)

/-- Simple values do not depend on the registers. -/
theorem kw_env {W : List Write} {m m' : MachineData} {d : DataMem} (hW : (W.all fun w ↦ simple w.v) = true)
    (h : Kw W k g m d) : Kw W k g m' d := fun w hw i hi ↦ by
  have h1 := h w hw i hi
  have hs := List.all_eq_true.mp hW w hw
  unfold simple at hs
  split at hs
  iterate 4
    · rename_i v hv
      rw [hv] at h1 ⊢
      exact h1
  · cases hs

/-- **Other words at a cut**, all known in the memory. -/
theorem withWords {bl : (Nat → BitVec 64) → List Blk} (hA : AtO z k nb wr A bl P g st) (ws : List Write)
    (hws : ∀ w ∈ ws, ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i)) : AtO z k nb wr { A with words := ws } bl P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, { hA.m with known := hws }, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- A word of a block. -/
theorem word_kw {d : DataMem} {b x : BitVec 64} {o v n : Nat} (h : ProverAsm.Runtime.WordAt d (off b o) n v)
    (hn : n ≤ 8) (hx : x = BitVec.ofNat 64 v) : ∀ i < n, d.get? (b + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf x i) :=
    fun i hi ↦ by
  have hv : v < 2 ^ 64 := by
    rw [← h.2]
    exact Nat.lt_of_lt_of_le (wordOf_lt_pow d _ n)
      ((Nat.pow_le_pow_right (by decide) hn).trans (show 256 ^ 8 ≤ 2 ^ 64 by decide))
  rw [hx, byteOf_ofNat hv, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact ProverAsm.Runtime.WordAt.get? h hi

theorem base_kw {m : MachineData} {r n : Nat} {b : BitVec 64} (h : ((pC (hd 0) []).regions g)[r]? = some (b, n)) :
    ((pC (hd 0) []).envAt k g m).base r = b := Env.base_eq (env := (pC (hd 0) []).envAt k g m) h

theorem leaf_get (j : Nat) (h : j < 10) : ((pC (hd 0) []).regions g)[9 + j]? = some (lfG g j, 192) := by
  interval_cases j <;> rfl

/-- The values of the search: the offsets from 200 on, the sizes from 400 on. -/
def Vals (kap : List Nat) (g : Nat → BitVec 64) : Prop :=
  (∀ i < 108, g (200 + i) = BitVec.ofNat 64 (kvOf kap i).2) ∧ ∀ c < 210, g (400 + c) = BitVec.ofNat 64 (kap.getD c 0)

/-- **What a round reads.** -/
theorem need_kw {m : MachineData} {d : DataMem} (hT : TreeAt d (g 96) (lfG g) (kvOf kap)) (hK : Arr8 d (g 90) kap)
    (hk : kap.length = 210) (hv : Vals kap g) (hc : c < 210) : Kw (need c) k g m d := by
  have b8 : ((pC (hd 0) []).envAt k g m).base 8 = g 96 := base_kw (n := 288) rfl
  have b19 : ((pC (hd 0) []).envAt k g m).base 19 = g 90 := base_kw (n := 1680) rfl
  have bl : ∀ j < 10, ((pC (hd 0) []).envAt k g m).base (9 + j) = lfG g j := fun j hj ↦ base_kw (leaf_get j hj)
  have U : ∀ {a : BitVec 64} {v : Nat}, UsizeAt d a v → ProverAsm.Runtime.WordAt d a 8 v :=
    ProverAsm.Bus.X64.wordAt_of_usizeAt
  have hl : lfOf c < 10 := by
    unfold lfOf
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (by rw [List.length_range]))
  have h108 : ∀ j < 10, ∀ i < leafLen j, leafAt j + i < 108 := fun j hj i hi ↦ by
    unfold leafLen at hi
    unfold leafAt
    split at hi <;> [skip; split at hi] <;> split <;> omega
  have hrt : ∀ i < 9, rootAt i < 108 := fun i hi ↦ by unfold rootAt; split <;> omega
  intro w hw
  unfold need at hw
  rcases List.mem_append.mp hw with hw | hw
  · rcases List.mem_cons.mp hw with rfl | hw
    · unfold kapW
      simp only [b19]
      refine word_kw (o := 8 * c) (U (hK c (by omega))) (by decide) ?_
      show g (400 + c) = _
      rw [hv.2 c hc, List.getD_eq_getElem _ _ (by omega)]
    unfold rootWs at hw
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hw
    rcases hw with rfl | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩ <;> simp only [b8]
    · exact word_kw (o := 186) hT.len (by decide) rfl
    · refine word_kw (o := 8 + 8 * i) (U (hT.pairs i hi).1) (by decide) ?_
      rw [ky_kv (hrt i hi)]
      rfl
    · exact word_kw (o := 96 + 8 * i) (U (hT.pairs i hi).2) (by decide) (hv.1 _ (hrt i hi))
    · refine word_kw (o := 192 + 8 * j) (U (hT.edges j hj)) (by decide) ?_
      show ((pC (hd 0) []).envAt k g m).base (9 + j) + BitVec.ofInt 64 0 = _
      rw [bl j hj, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact BitVec.add_zero _
  · unfold leafWs at hw
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hw
    rcases hw with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> simp only [bl _ hl]
    · exact word_kw (o := 186) (hT.leafParent _ hl).2.2 (by decide) rfl
    · refine word_kw (o := 8 + 8 * i) (U (hT.leafPairs _ hl i hi).1) (by decide) ?_
      show _ = BitVec.ofNat 64 (kvOf kap (leafAt (lfOf c) + i)).1
      rw [ky_kv (h108 _ hl i hi)]
      rfl
    · exact word_kw (o := 96 + 8 * i) (U (hT.leafPairs _ hl i hi).2) (by decide) (hv.1 _ (h108 _ hl i hi))

/-! ## A round -/

/-- The memory outside the placements is that of `d`. -/
def Out0 (g : Nat → BitVec 64) (d d' : DataMem) : Prop := SameOutside d d' (InRange (g 97) 5040)

/-- **At the place `p` in the round of column `c`.** -/
structure Lp (z : Pm) (k : Nat) (L : List Blk) (Q : DataMem → Prop) (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem)
    (c : Nat) (p : Pt) (st : MachineState) : Prop where
  at0 : AtO z k 8 [1] (pC p []) (fun _ ↦ L) (fun _ ↦ Q) g st
  same : Out0 g d st.data.dmem
  pl : ∀ c' < c, OptPlacementAt st.data.dmem (off (g 97) (24 * c')) (plOf kap c')

theorem pC_len : (pC (hd 0) []).rs.length = 21 := by decide +kernel

/-- Words of other regions stay. -/
theorem kw_same {W : List Write} {m : MachineData} {d d' : DataMem} {p : Pt}
    (hw : ((pC p []).envAt k g m).WFRo) (h : Kw W k g m d)
    (hW : W.all low = true)
    (hs : Out0 g d d') : Kw W k g m d' := fun w hm i hi ↦ by
  refine (hs _ fun hin ↦ ?_).trans (h w hm i hi)
  obtain ⟨h1, h2⟩ := of_decide_eq_true (List.all_eq_true.mp hW w hm)
  obtain ⟨b, n, hb⟩ : ∃ b n, ((pC (hd 0) []).regions g)[w.r]? = some (b, n) := by
    refine ⟨_, _, List.getElem?_eq_getElem ?_⟩
    unfold Cut.regions
    rw [List.length_map]
    have := pC_len
    omega
  rw [sizeAt_of hb] at h2
  rw [base_kw hb] at hin
  have h20 : ((pC (hd 0) []).regions g)[20]? = some (g 97, 5040) := rfl
  have n1 : b.toNat + n ≤ 2 ^ 64 := hw.noWrap w.r b n hb
  have n2 : (g 97).toNat + 5040 ≤ 2 ^ 64 := hw.noWrap 20 _ _ h20
  have hd : (g 97).toNat + 5040 ≤ b.toNat ∨ b.toNat + n ≤ (g 97).toNat :=
    hw.disjointOf 20 w.r _ _ _ _ (show 20 ∉ (pC (hd 0) []).ro by decide +kernel) (by omega) h20 hb
  rw [NativeRustcX64.Sym.inRange_iff n2, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at hin
  omega

theorem need_in (hc : c < 210) : (need c).all low = true :=
  List.all_eq_true.mp ckNeed c (List.mem_range.mpr hc)

omit [Host] in
theorem ckR (c : Nat) (hc : c < 210) : roundCk c = true := by
  have h : ∀ {a : Nat}, ((List.range 30).all fun i ↦ roundCk (a + i)) = true → a ≤ c → c < a + 30 → roundCk c = true :=
    fun {a} h h1 h2 ↦ by
      have := List.all_eq_true.mp h (c - a) (List.mem_range.mpr (by omega))
      rwa [Nat.add_sub_cancel' h1] at this
  rcases (by omega : c < 30 ∨ 30 ≤ c ∧ c < 60 ∨ 60 ≤ c ∧ c < 90 ∨ 90 ≤ c ∧ c < 120 ∨ 120 ≤ c ∧ c < 150 ∨
    150 ≤ c ∧ c < 180 ∨ 180 ≤ c) with h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact h ckRB (Nat.zero_le c) h1
  · exact h ckRC h1.1 h1.2
  · exact h ckRD h1.1 h1.2
  · exact h ckRE h1.1 h1.2
  · exact h ckRF h1.1 h1.2
  · exact h ckRG h1.1 h1.2
  · exact h ckRH h1 hc

/-- The low byte. -/
theorem lo8_ok {env : Env} (e : Sym) : ∀ {v : BitVec 8}, lo8 e = some v → (e.eval env).setWidth 8 = v := by
  fun_induction lo8 e with
  | case1 n =>
    intro v h
    cases h
    exact BitVec.setWidth_ofNat_of_le (by decide) n
  | case2 a b ih =>
    intro v h
    exact (setWidth_replaceLow _ _).trans (ih h)
  | case3 a b iha ihb =>
    intro v h
    unfold sub8 at h
    split at h
    · rename_i x y hx hy
      cases h
      show ((((a.eval env).setWidth 8 - (b.eval env).setWidth 8).setWidth 64)).setWidth 8 = _
      rw [iha hx, ihb hy, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    · cases h
  | case4 =>
    intro v h
    cases h

omit [Host] in
theorem test8 : ∀ x : BitVec 8,
    ((((x.setWidth 32).setWidth 64).setWidth 32 &&&
      ((x.setWidth 32).setWidth 64).setWidth 32).setWidth 64).setWidth 32 =
      (0#64).setWidth 32 ↔ x = 0 := by decide +kernel

/-- A false side. -/
theorem dead_false {env : Env} {c : SBool × Bool} (hc : c.1.eval env = c.2) (h : dead c = true) : False := by
  unfold dead at h
  split at h
  · rename_i a b v
    split at h
    · rename_i x y hx hy
      have : ((a.eval env).setWidth 8 == (b.eval env).setWidth 8) = v := hc
      rw [lo8_ok a hx, lo8_ok b hy] at this
      rw [this, bne_self_eq_false] at h
      cases h
    · cases h
  · rename_i a b v
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i x hx
      have : (((((((a.eval env).setWidth 8).setWidth 32).setWidth 64).setWidth 32 &&&
        ((((a.eval env).setWidth 8).setWidth 32).setWidth 64).setWidth 32).setWidth 64).setWidth 32 ==
          (0#64).setWidth 32) = v := hc
      rw [lo8_ok a hx] at this
      have he : (x == 0) = v := by
        rw [← this, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact (test8 x).symm
      rw [he, bne_self_eq_false] at h
      cases h
    · cases h
  · cases h

/-- **A step of the round of column `c`**, to the place `q`, where the words `ws` are written. -/
theorem step (hp : Placed code k) (C : z.Ok) (hz : z.F = 912) {d : DataMem} (hT : TreeAt d (g 96) (lfG g) (kvOf kap))
    (hK : Arr8 d (g 90) kap) (hk : KapOk kap) (hv : Vals kap g) (hc : c < 210) {p q : Pt} {ws : List Write}
    (hck : stepCk c p q ws = true) (h : Lp z k L Q kap g d c p st) :
    Eventually (step1 Host.exe) (fun st1 ↦ Lp z k L Q kap g d c q st1 ∧
      AtO z k 8 [1] (pC q ws) (fun _ ↦ L) (fun _ ↦ Q) g st1) st := by
  unfold stepCk at hck
  split at hck
  swap
  · cases hck
  rename_i lv hw
  have hck := List.all_eq_true.mp hck
  have hn : Kw (need c) k g st.data st.data.dmem := kw_same h.at0.wf (need_kw hT hK hk.1 hv hc) (need_in hc) h.same
  have hA : AtO z k 8 [1] (pC p (need c)) (fun _ ↦ L) (fun _ ↦ Q) g st := withWords h.at0 (need c) hn
  refine At2.walk hp hA (cuts := [1740, 1731, 1840]) (jt := jI) hw (allOf_of_forall fun lf hl ↦ ?_)
    (allOf_of_forall fun lf hl st1 ⟨hm, hcs, hpc⟩ ↦ ?_) <;> have hh := hck lf hl <;> unfold leafS at hh <;>
      split at hh
  · rename_i e
    rw [e]
    trivial
  · cases hh
  swap
  · cases hh
  rename_i i e
  rw [e] at hpc
  rcases Bool.or_eq_true_iff.mp hh with hh | hh
  · obtain ⟨c, hc, hn⟩ := List.any_eq_true.mp hh
    exact (dead_false (mem_of_allOf hcs hc) hn).elim
  simp only [Bool.and_eq_true, decide_eq_true_eq, eF] at hh
  obtain ⟨rfl, ok, ck⟩ := hh
  have ok := edgeOk2_of_edgeOkF ok
  have hB : AtO z k 8 [1] (pC q ws) (fun _ ↦ L) (fun _ ↦ Q) g st1 :=
    AtO.edge (B := pC q ws) (σs := []) (bl' := fun _ ↦ L) (P' := fun _ ↦ Q) C hA hm hpc ok (by rw [hz]; exact ck)
      fun σ' H ↦ H.move .rfl H.opn H.box
  have hwr : writesWithin lf.S (limC c) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at ok
    exact ok.1.1.2
  have h20 : ((pC (hd 0) []).regions g)[20]? = some (g 97, 5040) := rfl
  have n2 : (g 97).toNat + 5040 ≤ 2 ^ 64 := h.at0.wf.noWrap 20 _ _ h20
  have hs : ∀ a, ¬ ((g 97).toNat + 24 * c ≤ a.toNat ∧ a.toNat < (g 97).toNat + (24 * c + 24)) →
      st1.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ by
    refine hm.sameOutside_within hA.wf hwr a fun ⟨x, hx, b, sz, hb, h1, h2⟩ ↦ ha ?_
    obtain rfl := List.mem_singleton.mp hx
    rw [show ((pC p (need c)).envAt k g st.data).regions[20]? = some (g 97, 5040) from h20] at hb
    cases hb
    exact ⟨h1, h2⟩
  refine .done _ ⟨⟨withWords hB [] (fun _ h ↦ nomatch h), fun a ha ↦ (hs a fun hin ↦ ha ?_).trans (h.same a ha),
    fun c' hc' ↦ ?_⟩, hB⟩
  · rw [NativeRustcX64.Sym.inRange_iff n2]
    omega
  · have := h.pl c' hc'
    have hs' : Same st.data.dmem st1.data.dmem (off (g 97) (24 * c')) (off (g 97) (24 * c')) 24 := fun i hi ↦ hs _ (by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega)
    revert this
    cases plOf kap c' with
    | none => exact fun h ↦ hs'.usize (by decide) h
    | some q => exact fun h ↦ ⟨hs'.usize (by decide) h.1,
        (hs'.shift (o := 8) (m := 8) (by decide)).usize (by decide) h.2.1,
        (hs'.shift (o := 16) (m := 8) (by decide)).usize (by decide) h.2.2⟩

/-- **The placement of column `c`** from its words. -/
theorem pl_new (hk : KapOk kap) (hv : Vals kap g) (hlt : ∀ i < 108, (kvOf kap i).2 < 2 ^ 64) (hc : c < 210) {q : Pt}
    (hB : AtO z k 8 [1] (pC q (plW c)) (fun _ ↦ L) (fun _ ↦ Q) g st) :
    OptPlacementAt st.data.dmem (off (g 97) (24 * c)) (plOf kap c) := by
  have b20 : ((pC q (plW c)).envAt k g st.data).base 20 = g 97 :=
    base_kw (m := st.data) (show ((pC (hd 0) []).regions g)[20]? = some (g 97, 5040) from rfl)
  have W : ∀ {o v : Nat} {x : Sym}, (⟨20, o, 8, x⟩ : Write) ∈ plW c →
      x.eval ((pC q (plW c)).envAt k g st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 →
      UsizeAt st.data.dmem (off (g 97) o) v := fun {o v x} hx he hv' ↦ by
    have := usizeAt_of_bytes (d := st.data.dmem) (a := off (g 97) o) (x := BitVec.ofNat 64 v) fun i hi ↦ by
      have := hB.m.known _ hx i hi
      simp only at this
      rwa [b20, he, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv'] at this
  rw [pl_eq hc]
  have hp : plW c = match ix c with
    | some i => [⟨20, 24 * c, 8, .lit 1⟩, ⟨20, 24 * c + 8, 8, .var (400 + c)⟩, ⟨20, 24 * c + 16, 8, .var (200 + i)⟩]
    | none => [⟨20, 24 * c, 8, .lit 0⟩] := rfl
  cases hi : ix c with
  | none =>
    rw [hi] at hp
    exact W (x := .lit 0) (by rw [hp]; exact .head _) rfl (by decide)
  | some i =>
    rw [hi] at hp
    refine ⟨W (x := .lit 1) (by rw [hp]; exact .head _) rfl (by decide), ?_, ?_⟩
    · rw [off_off]
      refine W (x := .var (400 + c)) (by rw [hp]; exact .tail _ (.head _)) (hv.2 c hc) ?_
      show kap.getD c 0 < 2 ^ 64
      have h1 := hk.1
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact Nat.lt_of_le_of_lt (hk.2 _ (List.getElem_mem _)) (by decide)
    · rw [off_off]
      exact W (x := .var (200 + i)) (by rw [hp]; exact .tail _ (.tail _ (.head _))) (hv.1 i (ix_lt hc hi))
        (hlt i (ix_lt hc hi))

/-- **The rest of a round.** -/
theorem chain (hp : Placed code k) (C : z.Ok) (hz : z.F = 912) {d : DataMem} (hT : TreeAt d (g 96) (lfG g) (kvOf kap))
    (hK : Arr8 d (g 90) kap) (hk : KapOk kap) (hv : Vals kap g) (hlt : ∀ i < 108, (kvOf kap i).2 < 2 ^ 64)
    (hc : c < 210) : ∀ (l : List Pt) (p : Pt) (st : MachineState), chainCk c p l = true → Lp z k L Q kap g d c p st →
      Eventually (step1 Host.exe) (Lp z k L Q kap g d (c + 1) (hd (c + 1))) st
  | [], p, st, hck, h => (step hp C hz hT hK hk hv hc hck h).mono fun st1 ⟨h1, h2⟩ ↦ ⟨h1.at0, h1.same, fun c' hc' ↦ by
      by_cases e : c' = c
      · subst e
        exact pl_new hk hv hlt hc h2
      · exact h1.pl c' (by omega)⟩
  | q :: l, p, st, hck, h => by
    obtain ⟨h1, h2⟩ := bAnd hck
    exact Eventually.bind (step hp C hz hT hK hk hv hc h1 h) fun st1 h3 ↦
      chain hp C hz hT hK hk hv hlt hc l q st1 h2 h3.1

/-- **All the rounds.** -/
theorem rounds (hp : Placed code k) (C : z.Ok) (hz : z.F = 912) {d : DataMem} (hT : TreeAt d (g 96) (lfG g) (kvOf kap))
    (hK : Arr8 d (g 90) kap) (hk : KapOk kap) (hv : Vals kap g) (hlt : ∀ i < 108, (kvOf kap i).2 < 2 ^ 64) :
    ∀ (n c : Nat) (st : MachineState), c + n = 210 → Lp z k L Q kap g d c (hd c) st →
      Eventually (step1 Host.exe) (Lp z k L Q kap g d 210 (hd 210)) st
  | 0, c, st, hn, h => .done _ (by rwa [show c = 210 from hn] at h)
  | n + 1, c, st, hn, h => Eventually.bind (chain hp C hz hT hK hk hv hlt (by omega) (path c) (hd c) st
      (ckR c (by omega)) h) fun st1 h1 ↦ rounds hp C hz hT hK hk hv hlt n (c + 1) st1 (by omega) h1

/-! ## The start and the end -/

theorem kv_lt {d : DataMem} {r : BitVec 64} {l : Nat → BitVec 64} (h : TreeAt d r l (kvOf kap)) (i : Nat)
    (hi : i < 108) : (kvOf kap i).2 < 2 ^ 64 := by
  have hl : ∀ j < 10, ∀ t < leafLen j, (kvOf kap (leafAt j + t)).2 < 2 ^ 64 := fun j hj t ht ↦
    (h.leafPairs j hj t ht).2.1
  have hr : ∀ j < 9, (kvOf kap (rootAt j)).2 < 2 ^ 64 := fun j hj ↦ (h.pairs j hj).2.1
  by_cases h1 : i < 96
  · by_cases h2 : i % 12 = 11
    · have := hr (i / 12) (by omega)
      rwa [rootAt, ite_eq_left (by omega), show 12 * (i / 12) + 11 = i by omega] at this
    · have := hl (i / 12) (by omega) (i % 12) (by unfold leafLen; rw [ite_eq_left (by omega)]; omega)
      rwa [leafAt, ite_eq_left (by omega), show 12 * (i / 12) + i % 12 = i by omega] at this
  · by_cases h2 : i < 102
    · have := hl 8 (by decide) (i - 96) (by show i - 96 < 6; omega)
      rwa [show leafAt 8 + (i - 96) = i by show 96 + (i - 96) = i; omega] at this
    · by_cases h3 : i = 102
      · subst h3
        exact hr 8 (by decide)
      · have := hl 9 (by decide) (i - 103) (by show i - 103 < 5; omega)
        rwa [show leafAt 9 + (i - 103) = i by show 103 + (i - 103) = i; omega] at this

section
variable {T bl' op : List Blk} {p q : BitVec 64} {n m n' : Nat} {R : DataMem → Prop} {σ : RtState} {d : MachineData}

omit [Host] in
theorem open_perm : ((q, m) :: (T ++ (p, n) :: bl')).Perm ((T ++ [(p, n), (q, m)]) ++ bl') := by
  have h := (List.perm_middle (l₁ := T ++ [(p, n)]) (l₂ := bl') (a := (q, m))).symm
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

/-- The blocks `T` and `q`, and a part of the block at `p`, are open ranges. -/
theorem open_ok (H : HeldO z ((q, m) :: (T ++ (p, n) :: bl')) op R σ d) (hn : n' ≤ n) (h0 : 0 < n') :
    OpIn ((q, m) :: (T ++ (p, n) :: bl')) (T ++ [(p, n'), (q, m)]) := by
  have hin : ∀ b ∈ T ++ [(p, n), (q, m)], b ∈ (q, m) :: (T ++ (p, n) :: bl') := fun b hb ↦
    open_perm.mem_iff.mpr (List.mem_append_left _ hb)
  have hw : ∀ b ∈ T ++ [(p, n), (q, m)], 0 < b.2 ∧ NoWrap b.1 b.2 := fun b hb ↦ by
    obtain ⟨-, h1, -, -, h2, -⟩ := H.apart.2.2 b (H.block (hin b hb))
    exact ⟨h2, h1⟩
  have hp : (T ++ [(p, n), (q, m)]).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
    have := ((H.live.trans (open_perm.append_right _)).pairwise_iff fun {b b'} h ↦ by unfold Apart at h ⊢; omega).mp
      H.apart.2.1
    exact (List.pairwise_append.mp (List.pairwise_append.mp this).1).1
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.mp hp
  have hpq := List.rel_of_pairwise_cons h2 (List.mem_singleton_self _)
  have hwp := (hw (p, n) (List.mem_append_right _ (.head _))).2
  refine ⟨fun b hb ↦ ?_, List.pairwise_append.mpr ⟨h1, ?_, fun b hb b' hb' ↦ ?_⟩⟩
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨a1, a2⟩ := hw b (List.mem_append_left _ hb)
      exact ⟨a1, a2, fun a ha ↦ ⟨b, hin b (List.mem_append_left _ hb), ha⟩⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨h0, by unfold NoWrap at hwp ⊢; simp only at hwp ⊢; omega, fun a ha ↦
          ⟨(p, n), hin _ (List.mem_append_right _ (.head _)), Nat.lt_of_lt_of_le ha hn⟩⟩
      · obtain ⟨a1, a2⟩ := hw b (List.mem_append_right _ (.tail _ hb))
        exact ⟨a1, a2, fun a ha ↦ ⟨b, hin b (List.mem_append_right _ (.tail _ hb)), ha⟩⟩
  · refine List.pairwise_pair.mpr ?_
    unfold Apart at hpq ⊢
    simp only at hpq ⊢
    omega
  · rcases List.mem_cons.mp hb' with rfl | hb'
    · have := h3 b hb (p, n) (.head _)
      unfold Apart at this ⊢
      simp only at this ⊢
      omega
    · exact h3 b hb b' (.tail _ hb')

/-- The other blocks are off the open ranges. -/
theorem off_op (H : HeldO z ((q, m) :: (T ++ (p, n) :: bl')) op R σ d) (hn : n' ≤ n) {a : BitVec 64}
    (ha : InRegions bl' a) : ¬ InRegions (T ++ [(p, n'), (q, m)]) a := fun h ↦ by
  refine live_apart (l := T ++ [(p, n), (q, m)]) (l' := bl') H.apart (H.live.trans (open_perm.append_right _)) ?_ ha
  obtain ⟨b, hb, hb'⟩ := h
  rcases List.mem_append.mp hb with hb | hb
  · exact ⟨b, List.mem_append_left _ hb, hb'⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨(p, n), List.mem_append_right _ (.head _), Nat.lt_of_lt_of_le hb' hn⟩
    · exact ⟨b, List.mem_append_right _ (.tail _ hb), hb'⟩

end

/-- The values of the free ghosts. -/
def valI (kap : List Nat) (j : Nat) : BitVec 64 :=
  if j < 400 then BitVec.ofNat 64 (kvOf kap (j - 200)).2 else BitVec.ofNat 64 (kap.getD (j - 400) 0)

/-- **1479 to 1840.** -/
theorem segI (e : TailEnv Stp rt S Sc σ0 m0 k) (hmal : MallocSpec rt Sc) : SegI Stp rt S σ0 m0 k := by
  intro kap bl P hk hP g st hA
  -- the ghosts of the values
  have hfr : ∀ j ∈ gsI, 18 ≤ j ∧ (∀ p ∈ c1479.rs, p.1 ≠ j) ∧ stFree (some j) c1479.S = true := fun j hj ↦ by
    have := List.all_eq_true.mp ckGh j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, fun p hp ↦ of_decide_eq_true (List.all_eq_true.mp this.1.2 p hp), this.2⟩
  obtain ⟨g', hB, h1, h2⟩ := setGs (f := valI kap) (weak hA.cst (P' := fun _ ↦ P1479 P kap g) fun _ h ↦ h)
    (by decide +kernel) _ hfr
  have hlow : ∀ j < 200, g' j = g j := fun j hj ↦ h2 j fun h ↦ by
    have := of_decide_eq_true (List.all_eq_true.mp ckHi j h)
    omega
  have hv : Vals kap g' := by
    refine ⟨fun i hi ↦ ?_, fun c hc ↦ ?_⟩
    · rw [h1 (200 + i) (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)), valI,
        ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [h1 (400 + c) (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)), valI,
        ite_eq_right (by omega), Nat.add_sub_cancel_left]
  obtain ⟨-, σ1, H1⟩ := hB.p
  -- the block of the placements
  refine Eventually.bind (p := fun st1 ↦ ∃ g1, AtO (lz rt S σ0 m0) k 8 [1] a0
    (fun g1 ↦ mal (g1 97) 5040 ++ B1479 bl g) (fun g1 d ↦ (∀ i, i ≠ 97 → g1 i = g' i) ∧ (g1 97 ≠ 0 → Al8 (g1 97)) ∧
      P1479 P kap g d) g1 st1) ?_ fun st1 ⟨g1, hC⟩ ↦ ?_
  · have hck := ckMal
    unfold toMal at hck
    split at hck
    swap
    · cases hck
    rename_i cs Sy l i hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨rfl, rfl, hr, hrdi⟩, hkf⟩ := hck
    obtain ⟨ok, ck⟩ := bAnd hkf
    refine At2.walk e.hp hB (cuts := []) (jt := jI) hw ⟨by
      show (Host.addrOf (k + c1479.ret)).toBitVec = _
      rw [hr], trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    have ok := callOk2_of_callOkX ok
    have hgi : ∀ d2 i, i ≠ 97 → gC [] [(.rax, 97)] [] (c1479.envAt k g' st.data) d2 i = g' i := fun d2 i hi ↦ by
      unfold gC
      rw [List.find?_cons_of_neg (by simpa only [beq_iff_eq] using fun h : 97 = i ↦ hi h.symm), List.find?_nil]
      rfl
    refine AtO.alloc (B := a0) (j := 97) (sz := 5040) e.ok hB hm hpc hmal e.hS ok ck ?_ (by decide) (fun d2 ↦ rfl)
      fun d2 d ha hq ↦ ⟨hgi d2, ha, hq⟩
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    rfl
  have hck := ckNew
  unfold toNewI at hck
  split at hck
  swap
  · cases hck
  rename_i lv hw
  have hck := List.all_eq_true.mp hck
  refine Eventually.bind (p := fun st2 ↦ (g1 97 ≠ 0 ∧ AtO (lz rt S σ0 m0) k 8 [1] a1
    (fun _ ↦ (g1 97, 5040) :: B1479 bl g) (fun _ d ↦ (∀ i, i ≠ 97 → g1 i = g' i) ∧ (g1 97 ≠ 0 → Al8 (g1 97)) ∧
      P1479 P kap g d) g1 st2) ∨ Stp st2) ?_
      fun st2 h ↦ h.elim (fun ⟨hne, hD⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  · refine At2.walk e.hp hC (cuts := [1507]) (jt := jI) hw (allOf_of_forall fun lf hl ↦ ?_)
      (allOf_of_forall fun lf hl st2 ⟨hm, hcs, hpc⟩ ↦ ?_) <;> have h := hck lf hl <;> unfold newI at h <;> split at h
    · rename_i e'
      obtain ⟨-, rfl, -⟩ := of_decide_eq_true h
      rw [e']
      rfl
    · rename_i e'
      rw [e']
      trivial
    · cases h
    · rename_i e'
      obtain ⟨hl', -, hr⟩ := of_decide_eq_true h
      rw [e'] at hpc
      exact .done _ (.inr (e.stop _ (allocStop_of hm hpc (.inr ⟨hl', hr⟩))))
    · rename_i i e'
      rw [e'] at hpc
      simp only [Bool.and_eq_true, decide_eq_true_eq, eF] at h
      obtain ⟨⟨rfl, hc⟩, ok, ck⟩ := h
      obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hc
      obtain rfl := of_decide_eq_true hc2
      have hne : g1 97 ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var 97) (mem_of_allOf hcs hc1)).mp h)
      refine .done _ (.inl ⟨hne, AtO.edge (B := a1) (σs := []) (bl' := fun _ ↦ (g1 97, 5040) :: B1479 bl g)
        (P' := fun _ d ↦ (∀ i, i ≠ 97 → g1 i = g' i) ∧ (g1 97 ≠ 0 → Al8 (g1 97)) ∧ P1479 P kap g d) e.ok hC hm hpc
          (edgeOk2_of_edgeOkF ok) ck fun σ' H ↦ ?_⟩)
      rw [mal_ne hne] at H
      exact H
    · cases h
  obtain ⟨-, σ2, H2⟩ := hD.p
  obtain ⟨hg1, hal, hp0, hk0, ht0, hT0⟩ := H2.box _ fun _ _ _ ↦ rfl
  have hg : ∀ j < 200, j ≠ 97 → g1 j = g j := fun j h1 h2 ↦ (hg1 j h2).trans (hlow j h1)
  have hv : Vals kap g1 := ⟨fun i hi ↦ (hg1 _ (by omega)).trans (hv.1 i hi),
    fun c hc ↦ (hg1 _ (by omega)).trans (hv.2 c hc)⟩
  have hlf : ∀ j < 10, lfG g1 j = lfG g j := fun j hj ↦ hg _ (by omega) (by omega)
  have hT : TreeAt st2.data.dmem (g1 96) (lfG g1) (kvOf kap) := by
    rw [hg 96 (by decide) (by decide)]
    exact ⟨hT0.parent, hT0.len, hT0.pairs, fun j hj ↦ by rw [hlf j hj]; exact hT0.edges j hj,
      fun j hj ↦ by rw [hlf j hj]; exact hT0.leafParent j hj, fun j hj ↦ by rw [hlf j hj]; exact hT0.leafPairs j hj⟩
  have hK : Arr8 st2.data.dmem (g1 90) kap := by
    rw [hg 90 (by decide) (by decide)]
    exact hk0.1
  have hlt : ∀ i < 108, (kvOf kap i).2 < 2 ^ 64 := fun i hi ↦ kv_lt hT0 i hi
  have h210 := hk0.2.1
  -- the tree, the sizes and the placements open
  have hbl : (g1 97, 5040) :: B1479 bl g = (g1 97, 5040) :: (treeBlocks (g1 96) (lfG g1) ++ kapB g1 :: bl) := by
    unfold B1479 kapB treeBlocks
    rw [hg 96 (by decide) (by decide), hg 90 (by decide) (by decide), hg 91 (by decide) (by decide),
      List.map_congr_left (f := fun j ↦ (lfG g1 j, 192)) (g := fun j ↦ (lfG g j, 192)) fun j hj ↦ by
        rw [hlf j (List.mem_range.mp hj)]]
  rw [hbl] at hD H2
  have hkap : 1680 ≤ (kapB g1).2 := by
    show 1680 ≤ 8 * (g1 91).toNat
    rw [hg 91 (by decide) (by decide)]
    omega
  obtain ⟨ok, ck⟩ := bAnd ckOp
  have hO : AtO (lz rt S σ0 m0) k 8 [1] a2' (fun _ ↦ (g1 97, 5040) :: (treeBlocks (g1 96) (lfG g1) ++ kapB g1 :: bl))
      (fun _ d ↦ P g1 d ∧ TotP kap g1) g1 st2 := by
    refine AtO.edge (B := a2') (σs := [])
      (bl' := fun _ ↦ (g1 97, 5040) :: (treeBlocks (g1 96) (lfG g1) ++ kapB g1 :: bl))
      (P' := fun _ d ↦ P g1 d ∧ TotP kap g1) e.ok hD hD.m hD.pc (edgeOk2_of_edgeOkF ok) ck fun σ' H ↦ ?_
    show HeldO _ _ (treeBlocks (g1 96) (lfG g1) ++ [(g1 90, 1680), (g1 97, 5040)]) _ σ' _
    refine H.move .rfl (open_ok H hkap (by decide)) fun d hd ↦ ⟨?_, ?_⟩
    · refine hP g g1 st2.data.dmem d (fun j _ hj ↦ hg j (by omega) (by omega))
        (fun a ha ↦ hd a ?_ (off_op H hkap ha)) hp0
      obtain ⟨b, hb, h⟩ := ha
      exact ⟨b, .tail _ (List.mem_append_right _ (.tail _ hb)), h⟩
    · unfold TotP
      rw [hg 94 (by decide) (by decide), hg 95 (by decide) (by decide)]
      exact ht0
  have hF : Kw a2.words k g1 st2.data st2.data.dmem := fun w hw i hi ↦ by
    rcases List.mem_append.mp hw with hw | hw
    · have h1 := hO.m.known w hw i hi
      have hs := List.all_eq_true.mp ckS2 w hw
      unfold simple at hs
      split at hs
      · rename_i v hv'
        rw [hv'] at h1 ⊢
        exact h1
      · rename_i v hv'
        rw [hv'] at h1 ⊢
        exact h1
      · rename_i v hv'
        rw [hv'] at h1 ⊢
        exact h1
      · rename_i v hv'
        rw [hv'] at h1 ⊢
        exact h1
      · cases hs
    · have h1 := hD.m.known (sp 16 (.var 96)) (List.contains_iff_mem.mp ckP1)
      have h2 := hD.m.known (sp 672 (.var 96)) (List.contains_iff_mem.mp ckP2)
      have h3 := hD.m.known (sp 8 (.var 90)) (List.contains_iff_mem.mp ckP3)
      have h8 : (Sym.ptr 8 0).eval ((pC (hd 0) []).envAt k g1 st2.data) = g1 96 := by
        show ((pC (hd 0) []).envAt k g1 st2.data).base 8 + BitVec.ofInt 64 0 = _
        rw [base_kw (b := g1 96) (n := 288) rfl]
        exact BitVec.add_zero _
      have h19 : (Sym.ptr 19 0).eval ((pC (hd 0) []).envAt k g1 st2.data) = g1 90 := by
        show ((pC (hd 0) []).envAt k g1 st2.data).base 19 + BitVec.ofInt 64 0 = _
        rw [base_kw (b := g1 90) (n := 1680) rfl]
        exact BitVec.add_zero _
      simp only [ptrW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · show _ = some (Sym.byteOf ((Sym.ptr 8 0).eval _) i)
        rw [h8]
        exact h1 i hi
      · show _ = some (Sym.byteOf ((Sym.ptr 8 0).eval _) i)
        rw [h8]
        exact h2 i hi
      · show _ = some (Sym.byteOf ((Sym.ptr 19 0).eval _) i)
        rw [h19]
        exact h3 i hi
  have r19 : (Sym.ptr 19 0).eval (a2'.envAt k g1 st2.data) = g1 90 := by
    show (a2'.envAt k g1 st2.data).base 19 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := a2'.envAt k g1 st2.data) (b := g1 90) (n := 1680) rfl]
    exact BitVec.add_zero _
  have r20 : (Sym.ptr 20 0).eval (a2'.envAt k g1 st2.data) = g1 97 := by
    show (a2'.envAt k g1 st2.data).base 20 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := a2'.envAt k g1 st2.data) (b := g1 97) (n := 5040) rfl]
    exact BitVec.add_zero _
  have hR := Drift.AtO.learnReg (Drift.AtO.learnReg hO (r := .r12) (v := .ptr 19 0)
    ((hD.m.regs .r12 _ ckR1).trans r19.symm))
    (r := .rbx) (v := .ptr 20 0) ((hD.m.regs .rbx _ ckR2).trans r20.symm)
  have hE : AtO (lz rt S σ0 m0) k 8 [1] a2 (fun _ ↦ (g1 97, 5040) :: (treeBlocks (g1 96) (lfG g1) ++ kapB g1 :: bl))
      (fun _ d ↦ P g1 d ∧ TotP kap g1) g1 st2 := withWords hR a2.words hF
  -- to the loop
  have hck := ckLoop
  unfold toLoop at hck
  split at hck
  swap
  · cases hck
  rename_i lv hw
  have hck := List.all_eq_true.mp hck
  have hnz : g1 96 ≠ 0 := fun h ↦ by
    have := (H2.apart.2.2 _ (H2.block (b := (g1 96, 288)) (.tail _ (.head _)))).2.2.1
    exact this h
  refine Eventually.bind (p := Lp (lz rt S σ0 m0) k ((g1 97, 5040) :: (treeBlocks (g1 96) (lfG g1) ++ kapB g1 :: bl))
    (fun d ↦ P g1 d ∧ TotP kap g1) kap g1 st2.data.dmem 0 (hd 0)) ?_ fun st3 h3 ↦ ?_
  · refine At2.walk e.hp hE (cuts := [1731, 1787]) (jt := jI) hw (allOf_of_forall fun lf hl ↦ ?_)
      (allOf_of_forall fun lf hl st3 ⟨hm, hcs, hpc⟩ ↦ ?_) <;> have h := hck lf hl <;> unfold loopS at h <;> split at h
    · rename_i e'
      rw [e']
      trivial
    · cases h
    swap
    · cases h
    rename_i i e'
    rw [e'] at hpc
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp h
      obtain rfl := of_decide_eq_true hc2
      refine absurd ((null_test (.ptr 8 0) (mem_of_allOf hcs hc1)).mpr rfl) ?_
      show (a2.envAt k g1 st2.data).base 8 + BitVec.ofInt 64 0 ≠ 0
      rw [Env.base_eq (env := a2.envAt k g1 st2.data) (b := g1 96) (n := 288) rfl]
      exact fun h ↦ hnz ((BitVec.add_zero _).symm.trans h)
    simp only [Bool.and_eq_true, decide_eq_true_eq, eF] at h
    obtain ⟨rfl, ok, ck⟩ := h
    have ok := edgeOk2_of_edgeOkF ok
    have hwr : writesWithin lf.S [] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at ok
      exact ok.1.1.2
    exact .done _ ⟨AtO.edge (B := pC (hd 0) []) (σs := []) (bl' := fun _ ↦ _)
      (P' := fun _ d ↦ P g1 d ∧ TotP kap g1) e.ok hE hm hpc ok ck fun σ' H ↦ H.move .rfl H.opn H.box,
      (fun a _ ↦ hm.sameOutside_within hE.wf hwr a fun ⟨_, h, _⟩ ↦ nomatch h),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  refine Eventually.bind (rounds e.hp e.ok rfl hT hK hk hv hlt 210 0 st3 rfl h3) fun st4 h4 ↦ ?_
  -- all closed
  have hZ : AtO (lz rt S σ0 m0) k 8 [1] (pC (hd 210) a2.words)
      (fun _ ↦ (g1 97, 5040) :: (treeBlocks (g1 96) (lfG g1) ++ kapB g1 :: bl))
      (fun _ d ↦ P g1 d ∧ TotP kap g1) g1 st4 :=
    withWords h4.at0 a2.words (kw_same h4.at0.wf (kw_env ckS3 hF) ckW2 h4.same)
  obtain ⟨hc, hk1⟩ := bAnd ckEnd
  obtain ⟨ok, ck⟩ := bAnd hk1
  have hs : gOf (shut treeI) ((pC (hd 210) a2.words).envAt k g1 st4.data) = g1 := gOf_shut hc
  have hoff : ∀ a, InRegions (treeBlocks (g1 96) (lfG g1) ++ kapB g1 :: bl) a → ¬ InRange (g1 97) 5040 a := fun a ha h ↦
    live_apart (l := [(g1 97, 5040)]) (l' := treeBlocks (g1 96) (lfG g1) ++ kapB g1 :: bl) H2.apart H2.live
      (inRegions_one.mpr h) ha
  have h9 := AtO.edge (B := c1840) (σs := shut treeI)
    (bl' := fun _ ↦ (g1 97, 5040) :: (treeBlocks (g1 96) (lfG g1) ++ kapB g1 :: bl))
    (P' := fun _ ↦ P1840 P kap g1) e.ok hZ hZ.m hZ.pc (edgeOk2_of_edgeOkF ok) ck fun σ' H ↦ by
        refine H.move .rfl opIn_nil fun d hd ↦ ?_
        have hd : Agr ((g1 97, 5040) :: (treeBlocks (g1 96) (lfG g1) ++ kapB g1 :: bl)) st4.data.dmem d := fun a ha ↦
          hd a ha inRegions_nil
        have hd2 : Agr (treeBlocks (g1 96) (lfG g1) ++ kapB g1 :: bl) st2.data.dmem d := fun a ⟨b, hb, ha⟩ ↦
          (hd a ⟨b, .tail _ hb, ha⟩).trans (h4.same a (hoff a ⟨b, hb, ha⟩))
        obtain ⟨p1, p2⟩ := H.box d fun a ha _ ↦ hd a ha
        have hk1 : KapP kap g1 st2.data.dmem := ⟨hK, by rw [hg 91 (by decide) (by decide)]; exact h210, by
          rw [hg 90 (by decide) (by decide)]; exact hk0.2.2⟩
        exact ⟨p1, kapP_agr hk1 hk.1 (List.mem_append_right _ (.head _)) hd2, p2,
          tree_agr hT (fun b hb ↦ List.mem_append_left _ hb) hd2, plP_agr ⟨hal hne, h4.pl⟩ (.head _) hd⟩
  rw [hs] at h9
  obtain ⟨hw9, σ9, H9⟩ := h9.p
  exact .done _ (.inl ⟨g1, h9.pc, h9.fixed, h9.wf, h9.m, h9.kept, h9.frame, h9.outer, h9.born, hw9, σ9, H9⟩)

end

#guard_axioms segI

end ProverAsm.Bus.X64.LayoutOf.Tail.Search
