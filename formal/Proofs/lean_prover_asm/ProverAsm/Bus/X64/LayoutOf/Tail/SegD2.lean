module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegD1
public import ProverAsm.Bus.X64.LayoutOf.Tail.NoGhost
public import ProverAsm.Bus.X64.LayoutOf.Fn.Vec
import ProverAsm.Heavy

/-!
# `layout_of`, directives 442 to 503: a table's pushes and pulls

`TblP`: the state of the loop over the tables. `step442`: from the loop's head to the call through the vtable.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Model.Layout
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks BlkAt Same Al8 leafWord inRegions_one inRegions_nil inRegions_append
  inRegions_perm off_off Taus)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts that stay from 305 to the end: the heights' buffer and `taus`. -/
def KD (g0 g : Nat → BitVec 64) : Prop := g 42 = g0 42 ∧ ∀ j < 6, g (70 + j) = g0 (70 + j)

/-- **The loop over the tables**: `n` tables in `push` and `pull`, `n'` in `count`, the pairs from `n` on. -/
structure TblP (rows : Vector Nat 6) (lb lm : Nat) (q : BitVec 64) (n n' : Nat) (g0 : Nat → BitVec 64)
    (hP hQ hC hR : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  kd : KD g0 g
  push : VgB 43 (accD rows lb lm n).1 hP g d
  pull : VgB 46 (accD rows lb lm n).2.1 hQ g d
  count : VgB 49 (accD rows lb lm n').2.2 hC g d
  prs : ArrAt PairE 48 d (g 94) (prs.drop n) hR
  g94 : g 94 = off q (48 * n)
  g95 : g 95 = off q 288
  g93 : g 93 = q

/-- Its ghosts. -/
def tblG : List Nat := [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 70, 71, 72, 73, 74, 75, 93, 94, 95]

/-- The blocks of the state. -/
def tblB (q : BitVec 64) (hP hQ hC hR : List Blk) : List Blk := hP ++ hQ ++ hC ++ hR ++ [(q, 288)]

/-- The loop's head with the base known. -/
def h442 (t : Nat) : Cut2 := mkT csD bdA 442 481 [] (c442 t).regs.tail [] (wsI ++ [sp 608 (.var 50),
  sp 416 (.lit (16 * t)), ⟨8, 8 * t, 8, .lit (baseT t)⟩])

theorem rb442 : ∀ t < 6, rebOk (c442 t) csD bdA (c442 t).regs.tail (wsI ++ [sp 608 (.var 50),
    sp 416 (.lit (16 * t))]) = true := by decide +kernel
theorem rs442 : ∀ t < 6, rsOk 912 9 (p442 t) = true ∧ rsOk 912 9 (c481 t) = true ∧ (p442 t).rs[2]? = some (2, 48) ∧
    (c481 t).rs[2]? = some (2, 48) := by decide +kernel
theorem wd442 : ∀ t < 6, ∀ w ∈ (h442 t).words, w ∈ (mkT csD bdA 442 481 [] (c442 t).regs.tail [] (wsI ++
    [sp 608 (.var 50), sp 416 (.lit (16 * t))])).words ∨ w = ⟨8, 8 * t, 8, .lit (baseT t)⟩ := by decide +kernel
theorem wp442 : ∀ t < 6, ∀ w ∈ (p442 t).words, w ∈ (o442 t).words ∨ w ∈ prW := by decide +kernel

end

public section

variable {rows : Vector Nat 6} {lb lm n n' t : Nat} {q : BitVec 64} {g0 g g' : Nat → BitVec 64}
  {hP hQ hC hR bl : List Blk} {d d' : DataMem}

theorem VgB.move {j : Nat} {bs : List Block} {hb : List Blk} (h : VgB j bs hb g d) (h0 : g' j = g j)
    (h1 : g' (j + 1) = g (j + 1)) (h2 : g' (j + 2) = g (j + 2)) (hd : Agr hb d d') : VgB j bs hb g' d' := by
  obtain ⟨a, b, c⟩ := h
  unfold VgB
  rw [h0, h1, h2]
  exact ⟨a, b.move blkE_movable hd, c⟩

theorem TblP.move (h : TblP rows lb lm q n n' g0 hP hQ hC hR g d) (hg : ∀ j ∈ tblG, g' j = g j)
    (hd : Agr (tblB q hP hQ hC hR) d d') : TblP rows lb lm q n n' g0 hP hQ hC hR g' d' := by
  have s : ∀ b ∈ tblB q hP hQ hC hR, b ∈ tblB q hP hQ hC hR := fun _ h ↦ h
  have hs : ∀ {l : List Blk}, (∀ b ∈ l, b ∈ tblB q hP hQ hC hR) → Agr l d d' := fun h ↦ hd.sub h
  refine ⟨⟨(hg 42 (by decide)).trans h.kd.1, fun j hj ↦ (hg (70 + j) ?_).trans (h.kd.2 j hj)⟩,
    h.push.move (hg 43 (by decide)) (hg 44 (by decide)) (hg 45 (by decide)) (hs fun b hb ↦ ?_),
    h.pull.move (hg 46 (by decide)) (hg 47 (by decide)) (hg 48 (by decide)) (hs fun b hb ↦ ?_),
    h.count.move (hg 49 (by decide)) (hg 50 (by decide)) (hg 51 (by decide)) (hs fun b hb ↦ ?_), ?_,
    (hg 94 (by decide)).trans h.g94, (hg 95 (by decide)).trans h.g95, (hg 93 (by decide)).trans h.g93⟩
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [tblB, List.mem_append, hb, true_or]
  · simp only [tblB, List.mem_append, hb, true_or, or_true]
  · simp only [tblB, List.mem_append, hb, true_or, or_true]
  · rw [hg 94 (by decide)]
    refine h.prs.move pairE_movable (fun i hi ↦ hd _ ⟨(q, 288), List.mem_append_right _ (List.mem_singleton_self _),
        ?_⟩)
      fun y hy ↦ hd y ?_
    · rw [List.length_drop, prs_len] at hi
      show InRange q 288 (off (g 94) i)
      rw [h.g94, off_off]
      exact inRange_base (by omega)
    · obtain ⟨b, hb, hx⟩ := hy
      exact ⟨b, by simp only [tblB, List.mem_append, hb, true_or, or_true], hx⟩

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k nb : Nat} {σ0 : RtState} {m0 : MachineData}
  {st st' : MachineState}

/-- **An edge**, the open ranges and the facts of the new cut from the state at the old one. -/
theorem edgeN {z : Pm} (C : z.Ok) (hF : z.F = 912) {A B : Cut2} {bl bl' op' : List Blk}
    {P P' : (Nat → BitVec 64) → DataMem → Prop} {Sy : SState} {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hA : AtO z k nb [1] A (fun _ ↦ bl) P g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hck : eN nb σs A B Sy lim = true) (hp : bl'.Perm bl)
    (h1 : blks nb B (gOf σs (A.envAt k g st.data)) = op')
    (hP : ∀ σ, HeldO z bl (blks nb A g) (P g) σ st'.data → OpIn bl' op' ∧ ∀ d : DataMem,
      AgrO bl' op' st'.data.dmem d → P' (gOf σs (A.envAt k g st.data)) d) :
    AtO z k nb [1] B (fun _ ↦ bl') P' (gOf σs (A.envAt k g st.data)) st' := by
  have hk := bAnd hck
  refine AtO.edge (B := B) C hA hm hpc hk.1 (by rw [hF]; exact hk.2) fun σ H ↦ ?_
  obtain ⟨h2, h3⟩ := hP σ H
  rw [h1]
  exact H.move hp h2 h3

/-- **The bytes of the image** at a state: the entry's, and no byte that `layout_of` may write. -/
theorem TailEnv.img_same (e : TailEnv Stp rt S Sc σ0 m0 k) {bl op : List Blk} {Q : DataMem → Prop} {σ : RtState}
    {d : MachineData} (H : HeldO (lz rt S σ0 m0) bl op Q σ d) {r : Blk} (hr : r ∈ layoutImage.fixed) {a : BitVec 64}
    (ha : InRange r.1 r.2 a) : d.dmem.get? a = m0.dmem.get? a ∧ ¬ (lz rt S σ0 m0).Src a ∧ ¬ scratchRet m0 S a ∧
      ¬ InRange (reg m0 .rdi) 208 a := by
  obtain ⟨h1, h2, h3⟩ := e.img.off r hr a ha
  have h4 : (m0.dmem.get? a).isSome := by
    obtain ⟨i, hi, rfl⟩ := range_offset ha
    exact e.img.map r hr i hi
  have h5 : ¬ (lz rt S σ0 m0).Src a := by
    rintro (h | h | h)
    · exact h1 h
    · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome h4 h
    · exact inRegions_nil h
  have h6 : ¬ InRange (reg m0 .rdi) 208 a := fun h ↦ h3 ⟨_, List.mem_cons_self, h⟩
  refine ⟨H.same h5 ?_, h5, h2, h6⟩
  rintro (h | h)
  · exact h2 (ProverAsm.Bus.X64.LayoutOf.Body.scratchRet_of_scratch h)
  · exact h6 (inRegions_one.mp h)

/-- **The head's pair open**, its words the ghosts 100 to 105. -/
theorem open442 (e : TailEnv Stp rt S Sc σ0 m0 k) (ht : t < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (c442 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
      (TblP rows lb lm q t t g0 hP hQ hC hR) g st) {c1 c2 : Nat} {p1 p2 : BitVec 64} {n1 n2 : Nat}
    (hd1 : HdrAt st.data.dmem (g 94) c1 p1 n1) (hd2 : HdrAt st.data.dmem (off (g 94) 24) c2 p2 n2) :
    ∃ g1, (∀ j, 40 ≤ j → j < 100 → g1 j = g j) ∧ (g1 100).toNat = c1 ∧ g1 101 = p1 ∧ (g1 102).toNat = n1 ∧
      (g1 103).toNat = c2 ∧ g1 104 = p2 ∧ (g1 105).toNat = n2 ∧
      AtO (lz rt S σ0 m0) k 9 [1] (p442 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
        (fun _ d ↦ AgrO (tblB q hP hQ hC hR ++ bl) [(g 94, 48)] st.data.dmem d) g1 st := by
  have hF := hA.facts
  have hq : (q, 288) ∈ tblB q hP hQ hC hR ++ bl := List.mem_append_left _ (List.mem_append_right _
    (List.mem_singleton_self _))
  have hfix : (addrOf ".Lanon.fa7bb112913a791c48da4d7d7df50f96.222",
      48) ∈ layoutImage.fixed := mem_fixed_table base_image
  obtain ⟨g1, kg, kh, hA1⟩ := e.toCs (cs := csD) (ret := 481) (regs := (c442 t).regs.tail)
    (ws := wsI ++ [sp 608 (.var 50), sp 416 (.lit (16 * t))]) hA rfl (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨Nat.succ_pos 47, hfix⟩) (by decide) (rb442 t ht)
  have hj : ∀ j, 40 ≤ j → g1 j = g j := fun j h1 ↦ by
    by_cases h2 : j < 90
    · exact kg j h1 h2
    · exact kh j (by omega)
  -- the base
  have hb8 : (((mkT csD bdA 442 481 [] (c442 t).regs.tail [] (wsI ++ [sp 608 (.var 50), sp 416 (.lit (16 * t))]))).envAt
      k g1 st.data).base 8 = addrOf ".Lanon.fa7bb112913a791c48da4d7d7df50f96.222" := hA1.m.labels _ 8 rfl
  have hA2 : AtO (lz rt S σ0 m0) k 9 [1] (h442 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl) (fun _ d ↦
      TblP rows lb lm q t t g0 hP hQ hC hR g d) g1 st := by
    refine AtO.reword hA1 (h442 t).words fun w hw ↦ (wd442 t ht w hw).imp_right fun h ↦ ?_
    subst h
    refine ⟨rfl, ?_⟩
    refine (congrArg (fun x ↦ UsizeAt st.data.dmem (off x (8 * t)) (BitVec.ofNat 64 (baseT t)).toNat) hb8).mpr ?_
    obtain ⟨-, σ, H⟩ := hA.p
    have h1 := usizes_word (e.img.file.table _ base_image).1 (fun w hw ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      have := (cnt_image i (List.mem_range.mp hi)).2.2.2
      omega) t (by simpa using ht)
    rw [List.getElem_map, List.getElem_range] at h1
    rw [ofNat_toNat' h1.1]
    refine ProverAsm.Bus.X64.UsizeAt.of_eq h1 fun i hi ↦ (e.img_same H hfix ?_).1
    show InRange _ _ (off (off _ _) i)
    rw [off_off]
    exact inRange_base (by omega)
  -- the pair opens
  have hw0 : q.toNat + 288 ≤ 2 ^ 64 := by
    obtain ⟨-, σ, H⟩ := hA.p
    exact H.wrap hq
  have hop : OpIn (tblB q hP hQ hC hR ++ bl) [(g 94, 48)] := by
    refine ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr
    rw [hF.g94]
    exact ⟨Nat.succ_pos 47, part_wrap hw0 (by omega) (Nat.succ_pos 47), fun a ha ↦ ⟨_, hq, part_in hw0 (by omega)
        (Nat.succ_pos 47)
      ha⟩⟩
  have hA3 := edgeN (B := o442 t) (P' := fun _ d ↦ AgrO (tblB q hP hQ hC hR ++ bl) [(g 94, 48)] st.data.dmem d) e.ok
    rfl hA2 hA2.m hA2.pc (kAo t ht) .rfl (op' := [(g 94, 48)]) (by
      show [(g1 94, 48)] = _
      rw [hj 94 (by decide)]) fun σ H ↦ ⟨hop, fun d hd ↦ hd⟩
  rw [gOf_nil] at hA3
  replace hA3 : AtO (lz rt S σ0 m0) k 9 [1] (o442 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
    (fun _ d ↦ AgrO (tblB q hP hQ hC hR ++ bl) [(g 94, 48)] st.data.dmem d) g1 st := hA3
  have hA4 := edgeN (B := o442 t) (P' := fun _ d ↦ AgrO (tblB q hP hQ hC hR ++ bl) [(g 94, 48)] st.data.dmem d) e.ok
    rfl hA3 hA3.m hA3.pc (kAp t ht) .rfl (op' := [(g 94, 48)]) (by
      show [(g1 94, 48)] = _
      rw [hj 94 (by decide)]) fun σ H ↦ ⟨hop, fun d hd ↦ hd⟩
  have hb9 : ((o442 t).envAt k g1 st.data).base 9 = g 94 :=
    (Env.base_eq (env := (o442 t).envAt k g1 st.data) (n := 48) rfl).trans (hj 94 (by decide))
  have l0 : UsizeAt st.data.dmem (off (g 94) 0) c1 := by
    rw [show ∀ a : BitVec 64, off a 0 = a from BitVec.add_zero]
    exact hd1.1
  obtain ⟨l3, l4, l5⟩ := hd2
  rw [off_off] at l4 l5
  have m0' := load_of (env := (o442 t).envAt k g1 st.data) hb9 l0
  have m1 := load_of (env := (o442 t).envAt k g1 st.data) hb9 hd1.2.1
  have m2 := load_of (env := (o442 t).envAt k g1 st.data) hb9 hd1.2.2
  have m3 := load_of (env := (o442 t).envAt k g1 st.data) hb9 l3
  have m4 := load_of (env := (o442 t).envAt k g1 st.data) hb9 l4
  have m5 := load_of (env := (o442 t).envAt k g1 st.data) hb9 l5
  have hlow : ∀ j < 100, gOf σp ((o442 t).envAt k g1 st.data) j = g1 j := fun j hj' ↦ by
    unfold gOf sv
    rw [show σp.lookup j = none from List.lookup_eq_none_iff.mpr fun p hp ↦ by
      simp only [σp, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [bne_iff_ne, ne_eq] <;> omega]
    rfl
  have hgg : (gOf σp ((o442 t).envAt k g1 st.data) 100).toNat = c1 ∧ gOf σp ((o442 t).envAt k g1 st.data) 101 = p1 ∧
      (gOf σp ((o442 t).envAt k g1 st.data) 102).toNat = n1 ∧ (gOf σp ((o442 t).envAt k g1 st.data) 103).toNat = c2 ∧
      gOf σp ((o442 t).envAt k g1 st.data) 104 = p2 ∧ (gOf σp ((o442 t).envAt k g1 st.data) 105).toNat = n2 :=
    ⟨m0', BitVec.eq_of_toNat_eq m1, m2, m3, BitVec.eq_of_toNat_eq m4, m5⟩
  generalize gOf σp ((o442 t).envAt k g1 st.data) = g2 at hA4 hlow hgg
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hgg
  have hb9' : ((o442 t).envAt k g2 st.data).base 9 = g 94 :=
    (Env.base_eq (env := (o442 t).envAt k g2 st.data) (n := 48) rfl).trans ((hlow 94 (by decide)).trans (hj 94
        (by decide)))
  refine ⟨g2, fun j h1 h2 ↦ (hlow j h2).trans (hj j h1), v0, v1, v2, v3, v4, v5, ?_⟩
  refine AtO.reword hA4 (p442 t).words fun w hw ↦ (wp442 t ht w hw).imp_right fun h ↦ ?_
  simp only [prW, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> simp only [hb9']
  · exact v0.symm ▸ l0
  · exact (congrArg BitVec.toNat v1).symm ▸ hd1.2.1
  · exact v2.symm ▸ hd1.2.2
  · exact v3.symm ▸ l3
  · exact (congrArg BitVec.toNat v4).symm ▸ l4
  · exact v5.symm ▸ l5

/-- **The loop's facts but `push` and `pull`, the pair of table `t` open.** -/
structure RstP (rows : Vector Nat 6) (lb lm : Nat) (q : BitVec 64) (t : Nat) (g0 : Nat → BitVec 64)
    (hC hR : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  kd : KD g0 g
  count : VgB 49 (accD rows lb lm t).2.2 hC g d
  prs : ArrAt PairE 48 d (off (off q (48 * t)) 48) (prs.drop (t + 1)) hR
  g94 : g 94 = off q (48 * t)
  g95 : g 95 = off q 288
  g93 : g 93 = q

/-- Its ghosts. -/
def rstG : List Nat := [42, 49, 50, 51, 70, 71, 72, 73, 74, 75, 93, 94, 95]

theorem kd_move (h : KD g0 g) (hg : ∀ j ∈ [42, 70, 71, 72, 73, 74, 75], g' j = g j) : KD g0 g' :=
  ⟨(hg 42 (by decide)).trans h.1, fun j hj ↦ (hg (70 + j) (by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (h.2 j hj)⟩

theorem RstP.move (h : RstP rows lb lm q t g0 hC hR g d) (hw : q.toNat + 288 ≤ 2 ^ 64) (ht : t < 6)
    (hg : ∀ j ∈ rstG, g' j = g j) (hd : Agr (hC ++ hR) d d')
    (hq : ∀ y, InRange q 288 y → ¬ InRange (off q (48 * t)) 48 y → d'.get? y = d.get? y) :
    RstP rows lb lm q t g0 hC hR g' d' := by
  refine ⟨kd_move h.kd fun j hj ↦ hg j ?_, h.count.move (hg 49 (by decide)) (hg 50 (by decide)) (hg 51 (by decide))
    (hd.sub fun b hb ↦ List.mem_append_left _ hb), ?_, (hg 94 (by decide)).trans h.g94, (hg 95 (by decide)).trans h.g95,
      (hg 93 (by decide)).trans h.g93⟩
  · have : ∀ j ∈ [42, 70, 71, 72, 73, 74, 75], j ∈ rstG := by decide
    exact this j hj
  · refine h.prs.move pairE_movable (fun i hi ↦ ?_) fun y hy ↦ hd y (inRegions_append.mpr (.inr hy))
    rw [List.length_drop, prs_len] at hi
    rw [off_off]
    show d'.get? (off (off q (48 * t + 48)) i) = d.get? (off (off q (48 * t + 48)) i)
    have hx : InRange (off q (48 * t + 48)) (48 * (6 - (t + 1))) (off (off q (48 * t + 48)) i) := inRange_base hi
    refine hq _ (part_in hw (by omega) (by omega) hx) ?_
    exact part_off hw (by omega) (by omega) (by omega) (Nat.succ_pos 47) (.inr (by omega)) hx

/-- Blocks apart from the pairs' buffer, in a state with the pair open. -/
theorem open_off {op R : List Blk} {Q : DataMem → Prop} {σ : RtState} {dm : MachineData}
    (H : HeldO (lz rt S σ0 m0) R op Q σ dm) {l r : List Blk} (hp : R.Perm (l ++ ([(q, 288)] ++ r))) {y : BitVec 64}
    (hy : InRegions l y) (hin : ∀ x, InRange (off q (48 * t)) 48 x → InRange q 288 x) :
    ¬ InRegions [(off q (48 * t), 48)] y := fun h ↦
  H.off_other hp hy (inRegions_append.mpr (.inl (inRegions_one.mpr (hin y (inRegions_one.mp h)))))

/-- After the pushes. -/
def PuP (rows : Vector Nat 6) (lb lm : Nat) (q : BitVec 64) (t : Nat) (ht : t < prs.length) (g0 : Nat → BitVec 64)
    (hP hQ hC a hR : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  RstP rows lb lm q t g0 hC hR g d ∧ VgB 43 (accD rows lb lm (t + 1)).1 hP g d ∧
    VgB 46 (accD rows lb lm t).2.1 hQ g d ∧ BufAt TupE 24 d (g 103).toNat (g 104) prs[t].2 a ∧
    (g 105).toNat = prs[t].2.length

/-- After the pulls. -/
def QuP (rows : Vector Nat 6) (lb lm : Nat) (q : BitVec 64) (t : Nat) (g0 : Nat → BitVec 64)
    (hP hQ hC hR : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  RstP rows lb lm q t g0 hC hR g d ∧ VgB 43 (accD rows lb lm (t + 1)).1 hP g d ∧
    VgB 46 (accD rows lb lm (t + 1)).2.1 hQ g d

theorem prs_get (ht : t < prs.length) : prs[t] = flushesRs.getD t ([], []) := by
  rw [List.getD_eq_getElem?_getD, ← prs_flushes, List.getElem?_eq_getElem ht]
  rfl

theorem taus_kd (htau : Taus rows g0) (h : KD g0 g) {j : Nat} (hj : j < 6) : (g (70 + j)).toNat = kaT rows j := by
  rw [h.2 j hj]
  exact htau j hj

theorem wA (ht : t < 6) : run code J [571, 573] (p442 t).i (p442 t).S = some [⟨[(cEnd, true)], leafS (rA t) 0, .at 571⟩,
    ⟨[(cNil, true), (cEnd, false)], leafS (rA t) 1, .at 573⟩,
    ⟨[(cNil, false), (cEnd, false)], leafS (rA t) 2, .call extLabel 481⟩] := shape3 (shA t ht)
theorem wB (ht : t < 6) : run code J [] (c481 t).i (c481 t).S = some [⟨[], leafS (rB t) 0, .call extLabel 500⟩] :=
  shape1 (shB t ht)

/-- The test on the end of the pairs, before it. -/
theorem end_dead (hw : q.toNat + 288 ≤ 2 ^ 64) (h0 : 0 < q.toNat) (ht : t < 6) {env : Env}
    (h9 : env.base 9 = off q (48 * t)) (h95 : env.vars 95 = off q 288) : cEnd.eval env ≠ true := fun h ↦ by
  simp only [cEnd, SBool.eval, CmpOp.apply, Sym.eval, low_W64, beq_iff_eq] at h
  rw [h9, h95] at h
  have h := congrArg BitVec.toNat h
  rw [show off q (48 * t) + BitVec.ofInt 64 0 = off q (48 * t) from BitVec.add_zero _] at h
  unfold off at h
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

/-- The test on the capacity: no `None`. -/
theorem nil_dead {env : Env} (h : (env.vars 100).toNat < 2 ^ 63) : cNil.eval env ≠ true := fun h' ↦ by
  simp only [cNil, SBool.eval, CmpOp.apply, Sym.eval, low_W64, beq_iff_eq] at h'
  rw [h'] at h
  exact absurd h (by decide)

theorem holds_get {c : List (SBool × Bool)} {S : SState} {s : Stop} {env : Env} {st : MachineState}
    (h : Leaf.Holds env k ⟨c, S, s⟩ st) : Match env S st.data ∧ Stop.Ok env k st s := ⟨h.1, h.2.2⟩

/-- **The call for the pushes**, with the pair open. -/
theorem push_call (e : TailEnv Stp rt S Sc σ0 m0 k) (hrows : Words6At m0.dmem (reg m0 .rcx) rows)
    (hE : ExtTo Stp rt Sc) (ht : t < 6) {a1 R : List Blk} {bs : List Block} {css : Css}
    {PA : (Nat → BitVec 64) → DataMem → Prop} (hw0 : q.toNat + 288 ≤ 2 ^ 64) (h0 : 0 < q.toNat)
    (h94 : g 94 = off q (48 * t)) (h95 : g 95 = off q 288)
    (hA : AtO (lz rt S σ0 m0) k 9 [1] (p442 t) (fun _ ↦ hP ++ a1 ++ R) PA g st) (htau : (g (70 + t)).toNat = kaT rows t)
    (hv0 : VgB 43 bs hP g st.data.dmem) (hi0 : BufAt TupE 24 st.data.dmem (g 100).toNat (g 101) css a1)
    (hn : (g 102).toNat = css.length) (hcs : css = (flushesRs.getD t ([], [])).1) (hroom : bs.length + css.length ≤ 512)
    (hR : ∀ x, InRange (off q (48 * t)) 48 x → InRegions R x) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ came g', AtO (lz rt S σ0 m0) k 9 [1] (c481 t) (fun _ ↦ came ++ R)
      (fun G d ↦ (∀ i, i ≠ 43 → i ≠ 44 → i ≠ 45 → G i = g i) ∧ AgrO R [(off q (48 * t), 48)] st.data.dmem d ∧
        VgB 43 (bs ++ tabBlocks t (kaT rows t) (roT rows t) css) came G d) g' st2) ∨ Stp st2) st := by
  obtain ⟨r1, -, r3, -⟩ := rs442 t ht
  have hop : blks 9 (p442 t) g = [(off q (48 * t), 48)] := by
    show [(g 94, 48)] = _
    rw [h94]
  have hb9 : ((p442 t).envAt k g st.data).base 9 = off q (48 * t) :=
    (Env.base_eq (env := (p442 t).envAt k g st.data) (n := 48) rfl).trans h94
  refine At2.walk e.hp hA (cuts := [571, 573]) (jt := J) (wA ht) ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st1 ⟨_, hc, _⟩ ↦ (end_dead hw0 h0 ht hb9 h95 hc.1).elim,
      fun st1 ⟨_, hc, _⟩ ↦ (nil_dead (env := (p442 t).envAt k g st.data) hi0.1.2.1 hc.1).elim,
      fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm', hpc'⟩ := holds_get hh
  exact ext_call (A := p442 t) (B := c481 t) (Sy := leafS (rA t) 2) (o := 136) (j := 43) (cp := 100) (pp := 101)
    (np := 102) (hv := hP) (hi := a1) (R := R) e hrows hE hA hop hm' hpc' r1 r3 (kA t ht) (by decide) (by decide) ht
    (gA t ht) (xA t ht) htau hv0 hi0 hn (.inl hcs) hroom .rfl fun x hx ↦ hR x (inRegions_one.mp hx)

/-- **The call for the pulls.** -/
theorem pull_call (e : TailEnv Stp rt S Sc σ0 m0 k) (hrows : Words6At m0.dmem (reg m0 .rcx) rows)
    (hE : ExtTo Stp rt Sc) (ht : t < 6) {a BL R : List Blk} {bs : List Block} {css : Css}
    {PA : (Nat → BitVec 64) → DataMem → Prop} (h94 : g 94 = off q (48 * t))
    (hA : AtO (lz rt S σ0 m0) k 9 [1] (c481 t) (fun _ ↦ BL) PA g st) (htau : (g (70 + t)).toNat = kaT rows t)
    (hv0 : VgB 46 bs hQ g st.data.dmem) (hi0 : BufAt TupE 24 st.data.dmem (g 103).toNat (g 104) css a)
    (hn : (g 105).toNat = css.length) (hcs : css = (flushesRs.getD t ([], [])).2) (hroom : bs.length + css.length ≤ 512)
    (hp : BL.Perm (hQ ++ a ++ R)) (hR : ∀ x, InRange (off q (48 * t)) 48 x → InRegions R x) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ came g', AtO (lz rt S σ0 m0) k 9 [1] (c500 t) (fun _ ↦ came ++ R)
      (fun G d ↦ (∀ i, i ≠ 46 → i ≠ 47 → i ≠ 48 → G i = g i) ∧ AgrO R [(off q (48 * t), 48)] st.data.dmem d ∧
        VgB 46 (bs ++ tabBlocks t (kaT rows t) (roT rows t) css) came G d) g' st2) ∨ Stp st2) st := by
  obtain ⟨-, r2, -, r4⟩ := rs442 t ht
  have hop : blks 9 (c481 t) g = [(off q (48 * t), 48)] := by
    show [(g 94, 48)] = _
    rw [h94]
  refine At2.walk e.hp hA (cuts := []) (jt := J) (wB ht) ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact ext_call (A := c481 t) (B := c500 t) (Sy := leafS (rB t) 0) (o := 160) (j := 46) (cp := 103) (pp := 104)
    (np := 105) (hv := hQ) (hi := a) (R := R) e hrows hE hA hop hm hpc r2 r4 (kB t ht) (by decide) (by decide) ht
    (gB t ht) (xB t ht) htau hv0 hi0 hn (.inr hcs) hroom hp fun x hx ↦ hR x (inRegions_one.mp hx)

/-- **442 to 481**: the table's pushes are added. -/
theorem step442 (e : TailEnv Stp rt S Sc σ0 m0 k) (hrows : Words6At m0.dmem (reg m0 .rcx) rows) (hE : ExtTo Stp rt Sc)
    (htau : Taus rows g0) (ht : t < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (c442 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
      (TblP rows lb lm q t t g0 hP hQ hC hR) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ hP' a hR' g', AtO (lz rt S σ0 m0) k 9 [1] (c481 t)
      (fun _ ↦ hP' ++ (hQ ++ hC ++ a ++ hR' ++ [(q, 288)] ++ bl)) (PuP rows lb lm q t ht g0 hP' hQ hC a hR') g' st1) ∨
        Stp st1) st := by
  have hF := hA.facts
  obtain ⟨-, σh, Hh⟩ := hA.p
  have hq : (q, 288) ∈ tblB q hP hQ hC hR ++ bl := List.mem_append_left _ (List.mem_append_right _
    (List.mem_singleton_self _))
  have hw0 : q.toNat + 288 ≤ 2 ^ 64 := Hh.wrap hq
  have h0 : 0 < q.toNat := by
    have := (Hh.apart.2.2 _ (Hh.block hq)).2.2.1
    exact Nat.pos_of_ne_zero fun h ↦ this (BitVec.eq_of_toNat_eq h)
  have ht' : t < prs.length := ht
  have hpr := hF.prs
  rw [List.drop_eq_getElem_cons ht'] at hpr
  obtain ⟨hx, hr, rfl, ⟨a1, a2, rfl, ⟨c1, p1, hd1, bf1⟩, c2, p2, hd2, bf2⟩, hrest⟩ := hpr
  have hget := prs_get ht'
  obtain ⟨g1, j1, v0, v1, v2, v3, v4, v5, hA1⟩ := open442 e ht hA hd1 hd2
  rw [hF.g94] at hrest
  have h94 : g1 94 = off q (48 * t) := (j1 94 (by decide) (by decide)).trans hF.g94
  have hR0 : RstP rows lb lm q t g0 hC hr g1 st.data.dmem := by
    refine ⟨kd_move hF.kd fun j hj ↦ ?_, hF.count.move (j1 49 (by decide) (by decide)) (j1 50 (by decide) (by
      decide)) (j1 51 (by decide) (by decide)) fun _ _ ↦ rfl, hrest, h94, (j1 95 (by decide) (by decide)).trans hF.g95,
        (j1 93 (by decide) (by decide)).trans hF.g93⟩
    have : ∀ j ∈ [42, 70, 71, 72, 73, 74, 75], 40 ≤ j ∧ j < 100 := by decide
    exact j1 j (this j hj).1 (this j hj).2
  have hroom := (accD_room (rows := rows) (lb := lb) (lm := lm) ht).1
  have pq : ∀ x, InRange (off q (48 * t)) 48 x → InRange q 288 x := fun x hx ↦
    part_in hw0 (by omega) (Nat.succ_pos 47) hx
  rw [← hget] at hroom
  have hpm : (hP ++ a1 ++ (hQ ++ hC ++ a2 ++ hr ++ [(q, 288)] ++ bl)).Perm (tblB q hP hQ hC (a1 ++ a2 ++ hr) ++ bl) :=
    List.perm_iff_count.mpr fun y ↦ by simp only [tblB, List.count_append]; omega
  have hA2 : AtO (lz rt S σ0 m0) k 9 [1] (p442 t) (fun _ ↦ hP ++ a1 ++ (hQ ++ hC ++ a2 ++ hr ++ [(q, 288)] ++ bl))
      (fun _ _ ↦ True) g1 st := by
    obtain ⟨w, σ, H⟩ := hA1.p
    refine ⟨hA1.pc, hA1.fixed, hA1.wf, hA1.m, hA1.kept, hA1.frame, hA1.outer, hA1.born, w, σ, H.move hpm
        ⟨fun r hr' ↦ ?_,
      H.opn.2⟩ fun _ _ ↦ trivial⟩
    obtain ⟨o1, o2, o3⟩ := H.opn.1 r hr'
    exact ⟨o1, o2, fun a ha ↦ (inRegions_perm hpm).mpr (o3 a ha)⟩
  refine (push_call e hrows hE ht hw0 h0 h94 hR0.g95 hA2 (taus_kd htau hR0.kd ht) (hF.push.move (j1 43 (by decide)
    (by decide)) (j1 44 (by decide) (by decide)) (j1 45 (by decide) (by decide)) fun _ _ ↦ rfl)
    (v0.symm ▸ v1.symm ▸ bf1)
      v2 (by rw [hget]) hroom fun x hx ↦ inRegions_append.mpr (.inl (inRegions_append.mpr (.inr (inRegions_one.mpr
        (pq x hx)))))).mono
          fun st2 h ↦ h.imp_left fun ⟨b1, g2, hB⟩ ↦ ⟨b1, a2, hr, g2, weak hB fun d ⟨h1, h2, h3⟩ ↦ ?_⟩
  have hoff : ∀ {l : List Blk}, l ⊆ hQ ++ hC ++ a2 ++ hr → Agr l st.data.dmem d := fun {l} hl y ⟨b, hb, hy⟩ ↦ by
    have hy' : InRegions (hQ ++ hC ++ a2 ++ hr) y := ⟨b, hl hb, hy⟩
    refine h2 y (inRegions_append.mpr (.inl (inRegions_append.mpr (.inl hy')))) (open_off Hh (r := hP ++ a1 ++ bl)
      (List.perm_iff_count.mpr fun y ↦ by simp only [tblB, List.count_append]; omega) hy' pq)
  refine ⟨hR0.move hw0 ht (fun j hj ↦ ?_) (hoff fun b hb ↦ ?_) fun y hy hn ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have : ∀ j ∈ rstG, j ≠ 43 ∧ j ≠ 44 ∧ j ≠ 45 := by decide
    exact h1 j (this j hj).1 (this j hj).2.1 (this j hj).2.2
  · simp only [List.mem_append] at hb ⊢
    tauto
  · exact h2 y (inRegions_append.mpr (.inl (inRegions_append.mpr (.inr (inRegions_one.mpr hy)))))
      fun h ↦ hn (inRegions_one.mp h)
  · rw [accD_succ ht, ← hget]
    exact h3
  · refine hF.pull.move ?_ ?_ ?_ (hoff fun b hb ↦ ?_)
    · exact (h1 46 (by decide) (by decide) (by decide)).trans (j1 46 (by decide) (by decide))
    · exact (h1 47 (by decide) (by decide) (by decide)).trans (j1 47 (by decide) (by decide))
    · exact (h1 48 (by decide) (by decide) (by decide)).trans (j1 48 (by decide) (by decide))
    · simp only [List.mem_append, hb, true_or]
  · rw [h1 103 (by decide) (by decide) (by decide), h1 104 (by decide) (by decide) (by decide), v3, v4]
    exact bf2.move tupE_movable (hoff fun b hb ↦ by simp only [List.mem_append, hb, true_or, or_true])
  · rw [h1 105 (by decide) (by decide) (by decide)]
    exact v5

/-- **481 to 500**: the pulls are added. -/
theorem step481 (e : TailEnv Stp rt S Sc σ0 m0 k) (hrows : Words6At m0.dmem (reg m0 .rcx) rows) (hE : ExtTo Stp rt Sc)
    (htau : Taus rows g0) (ht : t < 6) {a : List Blk}
    (hA : AtO (lz rt S σ0 m0) k 9 [1] (c481 t) (fun _ ↦ hP ++ (hQ ++ hC ++ a ++ hR ++ [(q, 288)] ++ bl))
      (PuP rows lb lm q t ht g0 hP hQ hC a hR) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ hQ' g', AtO (lz rt S σ0 m0) k 9 [1] (c500 t)
      (fun _ ↦ hQ' ++ (hP ++ hC ++ hR ++ [(q, 288)] ++ bl)) (QuP rows lb lm q t g0 hP hQ' hC hR) g' st1) ∨ Stp st1)
        st := by
  obtain ⟨hRs, hv1, hv2, hbf, hn⟩ := hA.facts
  obtain ⟨-, σh, Hh⟩ := hA.p
  have hq : (q, 288) ∈ hP ++ (hQ ++ hC ++ a ++ hR ++ [(q, 288)] ++ bl) := List.mem_append_right _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hw0 : q.toNat + 288 ≤ 2 ^ 64 := Hh.wrap hq
  have hget := prs_get ht
  have hroom := (accD_room (rows := rows) (lb := lb) (lm := lm) ht).2.1
  rw [← hget] at hroom
  have pq : ∀ x, InRange (off q (48 * t)) 48 x → InRange q 288 x := fun x hx ↦
    part_in hw0 (by omega) (Nat.succ_pos 47) hx
  refine (pull_call (R := hP ++ hC ++ hR ++ [(q, 288)] ++ bl) e hrows hE ht hRs.g94 hA (taus_kd htau hRs.kd ht) hv2 hbf
    hn (by rw [hget]) hroom (List.perm_iff_count.mpr fun y ↦ by simp only [List.count_append]; omega) fun x hx ↦
      inRegions_append.mpr (.inl (inRegions_append.mpr (.inr (inRegions_one.mpr (pq x hx)))))).mono
        fun st3 h ↦ h.imp_left fun ⟨b2, g3, hB⟩ ↦ ⟨b2, g3, weak hB fun d ⟨h1, h2, h3⟩ ↦ ?_⟩
  have hoff : ∀ {l : List Blk}, l ⊆ hP ++ hC ++ hR → Agr l st.data.dmem d := fun {l} hl y ⟨b, hb, hy⟩ ↦ by
    have hy' : InRegions (hP ++ hC ++ hR) y := ⟨b, hl hb, hy⟩
    refine h2 y (inRegions_append.mpr (.inl (inRegions_append.mpr (.inl hy')))) (open_off Hh (r := hQ ++ a ++ bl)
      (List.perm_iff_count.mpr fun y ↦ by simp only [List.count_append]; omega) hy' pq)
  refine ⟨hRs.move hw0 ht (fun j hj ↦ ?_) (hoff fun b hb ↦ ?_) fun y hy hn ↦ ?_, hv1.move
    (h1 43 (by decide) (by decide) (by decide)) (h1 44 (by decide) (by decide) (by decide)) (h1 45 (by decide)
      (by decide) (by decide)) (hoff fun b hb ↦ by simp only [List.mem_append, hb, true_or]), ?_⟩
  · have : ∀ j ∈ rstG, j ≠ 46 ∧ j ≠ 47 ∧ j ≠ 48 := by decide
    exact h1 j (this j hj).1 (this j hj).2.1 (this j hj).2.2
  · simp only [List.mem_append] at hb ⊢
    tauto
  · exact h2 y (inRegions_append.mpr (.inl (inRegions_append.mpr (.inr (inRegions_one.mpr hy)))))
      fun h ↦ hn (inRegions_one.mp h)
  · rw [accD_succ ht, ← hget]
    exact h3

/-- **500 to 503**: the pair closed. Ghost 110 is the vtable's slot 32. -/
theorem step500 (e : TailEnv Stp rt S Sc σ0 m0 k) (ht : t < 6)
    (hA : AtO (lz rt S σ0 m0) k 9 [1] (c500 t) (fun _ ↦ hQ ++ (hP ++ hC ++ hR ++ [(q, 288)] ++ bl))
      (QuP rows lb lm q t g0 hP hQ hC hR) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ ∃ g', g' 110 = off (addrOf (vtT t)) 32 ∧
      AtO (lz rt S σ0 m0) k 9 [1] (c503 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
        (TblP rows lb lm q (t + 1) t g0 hP hQ hC hR) g' st1) st := by
  obtain ⟨hRs, -, -⟩ := hA.facts
  refine At2.walk e.hp hA (cuts := [503]) (jt := J) (shape1 (shC t ht)) ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_,
    trivial⟩
  have hb9 : ((c500 t).envAt k g st.data).base 9 = g 94 :=
    Env.base_eq (env := (c500 t).envAt k g st.data) (n := 48) rfl
  have hop : blks 9 (c500 t) g = [(off q (48 * t), 48)] := by
    show [(g 94, 48)] = _
    rw [hRs.g94]
  have hp : (tblB q hP hQ hC hR ++ bl).Perm (hQ ++ (hP ++ hC ++ hR ++ [(q, 288)] ++ bl)) :=
    List.perm_iff_count.mpr fun y ↦ by simp only [tblB, List.count_append]; omega
  refine .done _ ⟨_, ?_, edgeN (B := c503 t) (op' := []) e.ok rfl hA hm hpc (kC t ht) hp rfl fun σ H ↦
    ⟨opIn_nil, fun d hd ↦ ?_⟩⟩
  · rfl
  · rw [hop] at H
    obtain ⟨u1, u2, u3⟩ := H.box d fun y hy _ ↦ hd y ((inRegions_perm hp).mpr hy) fun h ↦ (inRegions_nil h).elim
    have g94' : gOf [(94, .ptr 9 48), (110, .bin .add .W64 (.label (vtT t)) (.lit 32))]
        ((c500 t).envAt k g st.data) 94 = off q (48 * (t + 1)) := by
      show ((c500 t).envAt k g st.data).base 9 + BitVec.ofInt 64 48 = _
      rw [hb9, hRs.g94, Nat.mul_succ, ← off_off]
      rfl
    refine ⟨kd_move u1.kd fun j hj ↦ ?_, u2.move rfl rfl rfl fun _ _ ↦ rfl, u3.move rfl rfl rfl fun _ _ ↦ rfl,
      u1.count.move rfl rfl rfl fun _ _ ↦ rfl, ?_, g94', u1.g95, u1.g93⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [g94', Nat.mul_succ, ← off_off]
      exact u1.prs

end

#guard_axioms step442
#guard_axioms step481
#guard_axioms step500
#guard_axioms open442

end ProverAsm.Bus.X64.LayoutOf.Tail
