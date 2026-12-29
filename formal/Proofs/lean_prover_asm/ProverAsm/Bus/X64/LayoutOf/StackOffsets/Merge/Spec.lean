module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.Loop

/-!
# `bidirectional_merge`'s contract

At the loop's end the two ends meet (`meet`): for an even `len` the destination is written; for an
odd one the middle word is the front's next (`front_next`), `*left` if the left run is not done,
else `*right`. Either way `left` reaches the left run's end and `right` the right one's, so
`panic_on_ord_violation` is not called. `merge_spec`: the contract (`MergeSpec`), with `72` bytes of
stack.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- The facts at an odd `len`'s middle word: `len / 2` steps made, RDI, RBX `left`, `right`
(regions 1, 2), R10, R11 the runs' ends `left_end`, `right_end` (ghosts 21, 22), RDX the middle
word (region 3). -/
def PO [Kraken.Labels] (rt : Runtime) (σ : RtState) (sizes l r : List Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (l ++ r).length % 2 = 1 ∧ d.df = false ∧ rt.Inv σ d.dmem ∧ ∃ a b a' b',
    Front sizes l r l.length a b ∧ Back sizes l r l.length a' b' ∧
    g 19 = off (reg m0 .rdi) (8 * a) ∧ g 20 = off (reg m0 .rdi) (8 * (l.length + b)) ∧
    g 21 = off (reg m0 .rdi) (8 * a') ∧ g 22 = off (reg m0 .rdi) (8 * (l.length + b')) ∧
    g 23 = off (reg m0 .rdx) (8 * l.length) ∧
    Written d.dmem (reg m0 .rdx) (mergeM sizes l r) l.length

/-- Where a run of `bidirectional_merge` ends: its return with `MergePost`, or `Stp`. -/
def Done [Kraken.Labels] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (sizes l r : List Nat)
    (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ MergePost rt S σ sizes l r m0 st.data) ∨
    Stp st

theorem low8_merge (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
  change (decide (i < 8) && (decide (i < 64) && ((x.drop 8) ++ y).getLsbD i)) = _
  rw [BitVec.getLsbD_append]
  simp [hi8, show i < 64 by omega]

/-- `test %al, %al` of a bit set into AL. -/
theorem tst_merge (x : BitVec 64) (c : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (BinOp.apply .merge .W8 x (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 x (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = !c := by
  simp only [CmpOp.apply, BinOp.apply, low8_merge]
  cases c <;> decide

/-- A bit set into a cleared register. -/
theorem merge_bit (c : Bool) :
    BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 c.toNat := by
  cases c <;> decide

/-- `len`'s parity, as `test $1` of its low byte. -/
theorem parity (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.bytes 0 1) .W64 x) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = decide (x.toNat % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, Sym.bytesOf]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.and_one_is_mod]
  omega

theorem frameCut_x : FrameCut x := ⟨rfl, fun q hq => by simpa [x] using hq⟩
theorem frameCut_o : FrameCut o := ⟨rfl, fun q hq => by simpa [o] using hq⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes l r : List Nat} {sp : BitVec 64}
  {m0 : MachineData} {k : Nat}

omit [Host] in
/-- Two words of `v`, compared as addresses. -/
theorem off_lt [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {j j' : Nat} (hj : j < (l ++ r).length)
    (hj' : j' < (l ++ r).length) :
    CmpOp.apply .ult .W64 (off (reg m0 .rdi) (8 * j)) (off (reg m0 .rdi) (8 * j')) = decide (j < j') := by
  have hnw := (pre_parts hpre).2.1.1
  unfold NoWrap at hnw
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult]
  rw [off, off, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  exact decide_eq_decide.mpr (by omega)

/-- **A return** from a cut that dirties the frame only, its leaf's writes the destination's, every
word of the destination written: `MergePost`. -/
theorem ret_post (hpre : MergePre rt S σ sizes l r sp m0) (hS : 72 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) c P g st)
    (hc : FrameCut c) (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    {lim : List (Nat × Nat × Nat)} (hok : exitOk 72 c.toCut Sy (.var 16) lim = true)
    (hlim : ∀ a, InLim (c.envAt k g st.data) lim a → InRange (reg m0 .rdx) (8 * (l ++ r).length) a)
    (hinv : rt.Inv σ st'.data.dmem) (hdf : st'.data.df = false)
    (hw : ∀ j < (l ++ r).length,
      UsizeAt st'.data.dmem (off (reg m0 .rdx) (8 * j)) ((mergeM sizes l r).getD j 0)) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ MergePost rt S σ sizes l r m0 st'.data := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  have hnw := (dst_ok hpre).1.1
  refine ⟨e1, e2, LibcWitness.rtPost_frame hpre.1 e3 (hA.kept.trans (hm.kept_ro hA.wf)) hinv
    (e4.mono fun a h => ?_) (fun l hl i hi h =>
      ((pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2.1.1 _ (List.mem_cons_self ..)).2.2 l hl i hi h),
    ⟨?_, fun j hj => ?_⟩, hdf⟩
  · rcases h with h | h | h | h
    · rcases inLim_append.mp h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
      · obtain rfl := hc.2 q hq
        obtain ⟨-, h3, h4⟩ := frame_region' hA hc.1 hb h1 h2
        dsimp only at h3 h4
        refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
        omega
      · exact .inr (.inr (.inl (hlim a h)))
    · exact .inr (.inr (.inl h))
    · rcases h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h ⊢
        omega
    · exact .inr (.inr (.inr h))
  · rw [mergeM_length]; exact hnw
  · rw [List.getElem_eq_getD 0]
    exact hw j (by rwa [mergeM_length] at hj)

omit [Host] in
/-- **The middle word's regions**: the frame, `left` and `right` (read only), the middle word. -/
theorem o_regions [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {g : Nat → BitVec 64} {a b : Nat}
    (ha : a < (l ++ r).length) (hb : l.length + b < (l ++ r).length)
    (hh : l.length < (l ++ r).length) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 72)
    (e19 : g 19 = off (reg m0 .rdi) (8 * a)) (e20 : g 20 = off (reg m0 .rdi) (8 * (l.length + b)))
    (e23 : g 23 = off (reg m0 .rdx) (8 * l.length)) :
    (∀ (q : Nat) bb n, (o.regions g)[q]? = some (bb, n) →
      RegionOk σ S m0 (l ++ r).length o q bb n) ∧
    (∀ (q q2 : Nat) bb b2, q ≠ q2 → (o.regions g)[q]? = some (bb, 8) →
      (o.regions g)[q2]? = some (b2, 8) → q ∉ o.ro → q2 ∉ o.ro →
      DstWord m0 (l ++ r).length bb → DstWord m0 (l ++ r).length b2 → Apart bb 8 b2 8) := by
  have hv : ∀ j, j < (l ++ r).length → ∀ bb n, (bb, n) = (off (reg m0 .rdi) (8 * j), 8) →
      ∀ q ∈ o.ro, RegionOk σ S m0 (l ++ r).length o q bb n := fun j hj bb n he q hq => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact .inl ⟨hq, by decide, (vword_mine hpre hj).1, (vword_mine hpre hj).2⟩
  refine ⟨fun q bb n hq => ?_, fun q q2 bb b2 hne hq hq2 hro hro2 _ _ => ?_⟩
  · rw [Cut.regions_get] at hq
    match q, hq with
    | 0, hq =>
      refine .inr ⟨by decide, .inl ⟨rfl, ?_⟩⟩
      rw [← Option.some.inj hq]; exact congrArg (·, 80) e17
    | 1, hq => exact hv a ha bb n (by rw [← e19]; exact (Option.some.inj hq).symm) 1 (by decide)
    | 2, hq => exact hv _ hb bb n (by rw [← e20]; exact (Option.some.inj hq).symm) 2 (by decide)
    | 3, hq =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq).symm
      exact .inr ⟨by decide, .inr ⟨rfl, l.length, hh, e23⟩⟩
    | q + 4, hq => cases hq
  · -- one word of the destination
    have h3 : ∀ {q} {bb : BitVec 64}, (o.regions g)[q]? = some (bb, 8) → q ∉ o.ro → q = 3 :=
      fun {q} {bb} hq hro => by
        rw [Cut.regions_get] at hq
        match q, hq, hro with
        | 0, hq, _ => cases hq
        | 1, _, hro => exact absurd (by decide) hro
        | 2, _, hro => exact absurd (by decide) hro
        | 3, _, _ => rfl
        | q + 4, hq, _ => cases hq
    exact absurd ((h3 hq hro).trans (h3 hq2 hro2).symm) hne

/-- **The loop's end**: for an even `len` the ends meet and the function returns; for an odd one,
to the middle word. -/
theorem x_step (hp : Placed code k) (hS : 72 ≤ S) (hpre : MergePre rt S σ sizes l r sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) x (PX rt σ sizes l r m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done Stp rt S σ sizes l r m0 st' ∨
      ∃ g', At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) o (PO rt σ sizes l r m0) g' st') st := by
  obtain ⟨a, b, a', b', hdf, hinv, hF, hB, e19, e20, e21, e22, e23, hW⟩ := hA.p
  obtain ⟨ha, hb, hab, hFM⟩ := id hF
  obtain ⟨ha', hb', hab', hBM⟩ := id hB
  obtain ⟨-, -, hrsi, hh, hn2, -, -, hnd, -⟩ := pre_parts hpre
  have hn : (l ++ r).length = l.length + r.length := List.length_append
  have e4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 72 := by rw [← hA.fixed.base]; simp
  let E := x.envAt k g st.data
  have hpar : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.bytes 0 1) .W64 (g 4))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide ((l ++ r).length % 2 = 0) := by
    rw [parity, e4, hrsi]
  -- for an even `len`, the two ends meet
  have hmeet : (l ++ r).length % 2 = 0 → a = a' ∧ b = b' := fun hev => by
    refine meet sizes (List.merge_perm_append _) hnd ?_ hFM ha ha' hb hb'
    rw [← show (l ++ r).length - l.length = l.length by omega]; exact hBM
  have hnone : ∀ a, ¬InLim E [] a := fun a ⟨q, hq, _⟩ => by cases hq
  have leaf : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data → writesWithin Sy [] = true →
      rt.Inv σ st'.data.dmem ∧ ∀ j < (l ++ r).length, (j < l.length ∨ (l ++ r).length - l.length ≤ j) →
        UsizeAt st'.data.dmem (off (reg m0 .rdx) (8 * j)) ((mergeM sizes l r).getD j 0) :=
    fun {st'} {Sy} hm hw => by
      have hso := hm.sameOutside_within hA.wf hw
      refine ⟨inv_leaf hpre hS hinv hso (fun a h => (hnone a h).elim), fun j hj hjj => ?_⟩
      exact ProverAsm.Bus.X64.UsizeAt.of_eq (hW j (by rw [mergeM_length]; exact hj)
        (by rw [mergeM_length]; exact hjj)) fun t ht => hso _ (hnone _)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- an odd `len`: the middle word
    have hodd : (l ++ r).length % 2 = 1 := by
      have h := hc.1
      change (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.bytes 0 1) .W64 (g 4))
        (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = true at h
      rw [hpar] at h
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
      omega
    obtain ⟨hinv', hW'⟩ := leaf hm wwX0
    set g' := gOf σXO E with hg'
    obtain ⟨hall, hww⟩ := o_regions hpre (g := g') (a := a) (b := b) (by omega) (by omega) (by omega)
      e17 e19 e20 e23
    refine .done _ (.inr ⟨_, hA.nextF (B := o) hm hpc (k0 := 18) (σ := σXO) (p := 1) (lim := [])
      okXO (fresh_of hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl (by decide) hall hww)
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨hodd, (Coarsen.df_leaf hm).trans hdf, hinv', a, b, a', b', hF, hB, e19, e20, ?_, ?_, e23,
        fun j hj hjj => hW' j (by rwa [mergeM_length] at hj) (by rwa [mergeM_length] at hjj)⟩⟩)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 21) = _
      rw [add64, BitVec.add_comm, e21]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 22) = _
      rw [add64, BitVec.add_comm, e22]
  · -- an even `len`: the return
    have hev : (l ++ r).length % 2 = 0 := by
      have h := hc.2.2.1
      change (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.bytes 0 1) .W64 (g 4))
        (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = false at h
      rw [hpar] at h
      simpa using h
    obtain ⟨hinv', hW'⟩ := leaf hm wwX1
    exact .done _ (.inl (.inl (ret_post hpre hS hA frameCut_x hm hpc okX1 (fun a h => (hnone a h).elim)
      hinv' ((Coarsen.df_leaf hm).trans hdf) fun j hj => hW' j hj (by omega))))
  · -- `left` short of the left run's end: refuted
    have hev : (l ++ r).length % 2 = 0 := by
      have h := hc.2.2.1
      change (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.bytes 0 1) .W64 (g 4))
        (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = false at h
      rw [hpar] at h
      simpa using h
    have h := hc.2.1
    change (!(CmpOp.apply .eq .W64 (g 19) (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 21)))) = true at h
    rw [eq64, add64, BitVec.add_comm, e21, e19, (hmeet hev).1] at h
    simp at h
  · -- `right` short of the right run's end: refuted
    have hev : (l ++ r).length % 2 = 0 := by
      have h := hc.2.2.1
      change (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.bytes 0 1) .W64 (g 4))
        (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = false at h
      rw [hpar] at h
      simpa using h
    have h := hc.1
    change (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (BinOp.apply .merge .W8 (E.regs .rax) (if (!(CmpOp.apply .eq .W64 (g 20)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 22)))) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (E.regs .rax) (if (!(CmpOp.apply .eq .W64 (g 20)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 22)))) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0))) = true at h
    rw [tst_merge, eq64, add64, BitVec.add_comm, e22, e20, (hmeet hev).2] at h
    simp at h
  · -- an even `len`: the return
    have hev : (l ++ r).length % 2 = 0 := by
      have h := hc.2.2.1
      change (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.bytes 0 1) .W64 (g 4))
        (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = false at h
      rw [hpar] at h
      simpa using h
    obtain ⟨hinv', hW'⟩ := leaf hm wwX4
    exact .done _ (.inl (.inl (ret_post hpre hS hA frameCut_x hm hpc okX4 (fun a h => (hnone a h).elim)
      hinv' ((Coarsen.df_leaf hm).trans hdf) fun j hj => hW' j hj (by omega))))

omit [Host] in
/-- `test %al, %al` after `movb $1, %al`. -/
theorem tst_one (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1))
      (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0) = false := by
  simp only [CmpOp.apply, BinOp.apply, low8_merge]
  decide

/-- **The middle word**: an odd `len`'s, the front's next; then the ends meet and the function
returns. -/
theorem o_step (hp : Placed code k) (hS : 72 ≤ S) (hpre : MergePre rt S σ sizes l r sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) o (PO rt σ sizes l r m0) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ sizes l r m0) st := by
  obtain ⟨hodd, hdf, hinv, a, b, a', b', hF, hB, e19, e20, e21, e22, e23, hW⟩ := hA.p
  obtain ⟨ha, hb, hab, hFM⟩ := id hF
  obtain ⟨ha', hb', hab', hBM⟩ := id hB
  obtain ⟨-, -, hrsi, hh, hn2, -, -, hnd, -⟩ := pre_parts hpre
  have hn : (l ++ r).length = l.length + r.length := List.length_append
  have hM := mergeM_length (sizes := sizes) (l := l) (r := r)
  have hk := keeps_at hpre hS hA frameCut_o
  set E := o.envAt k g st.data with hE
  have z0 : ∀ y : BitVec 64, y + BitVec.ofInt 64 0 = y := fun y => BitVec.add_zero y
  have B1 : E.base 1 = g 19 := Env.base_eq (show E.regions[1]? = some (g 19, 8) from rfl)
  have B2 : E.base 2 = g 20 := Env.base_eq (show E.regions[2]? = some (g 20, 8) from rfl)
  -- the middle word, the front's next
  have hnext := front_next sizes hFM (by omega : l.length < (mergeM sizes l r).length)
  have hT : (mergeM sizes l r).take (l.length + 1) = List.merge (l.take a') (r.take b') (keyLeB sizes) := by
    rw [show l.length + 1 = (l ++ r).length - l.length by omega]; exact hBM
  have hlr : (l ++ r).length < 2 ^ 64 := hrsi ▸ (reg m0 .rsi).isLt
  obtain ⟨ca, hca, hmid⟩ : ∃ ca : Bool, (a < a' ↔ ca = true) ∧
      (if ca then a + 1 = a' ∧ b = b' ∧ (mergeM sizes l r).getD l.length 0 = l.getD a 0
        else a = a' ∧ b + 1 = b' ∧ (mergeM sizes l r).getD l.length 0 = r.getD b 0) := by
    rcases hnext with ⟨ha1, hm1, hd1⟩ | ⟨hb1, hm1, hd1⟩
    · obtain ⟨e1, e2⟩ := meet sizes (List.merge_perm_append _) hnd hT hd1 (by omega) ha' hb hb'
      refine ⟨true, by simp only [iff_true]; omega, e1, e2, ?_⟩
      rw [gd (by omega), hm1, gd ha1]
    · obtain ⟨e1, e2⟩ := meet sizes (List.merge_perm_append _) hnd hT hd1 ha ha' (by omega) hb'
      refine ⟨false, by simp only [Bool.false_eq_true, iff_false]; omega, e1, e2, ?_⟩
      rw [gd (by omega), hm1, gd hb1]
  have hcl : CmpOp.apply .ult .W64 (E.base 1 + BitVec.ofInt 64 0) (E.vars 21) = ca := by
    show CmpOp.apply .ult .W64 (E.base 1 + BitVec.ofInt 64 0) (g 21) = ca
    rw [z0, B1, e19, e21, off_lt hpre (by omega) (by omega)]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact hca)
  have hL : BinOp.apply .add .W64 (E.base 1 + BitVec.ofInt 64 0) (BinOp.apply .mul .W64
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if ca = true then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0)) (BitVec.ofNat 64 8)) = E.vars 21 := by
    show _ = g 21
    rw [z0, B1, merge_bit, mul64, Sort4.ofNat_mul8, add64, e19, e21, off_add]
    cases ca <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.toNat_true, Bool.toNat_false] at hmid ⊢ <;>
      congr 2 <;> omega
  have hR : BinOp.apply .add .W64 (E.base 2 + BitVec.ofInt 64 0) (BinOp.apply .mul .W64
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if (!ca) = true then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0)) (BitVec.ofNat 64 8)) = E.vars 22 := by
    show _ = g 22
    rw [z0, B2, merge_bit, mul64, Sort4.ofNat_mul8, add64, e20, e22, off_add]
    cases ca <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.toNat_true, Bool.toNat_false,
      Bool.not_true, Bool.not_false] at hmid ⊢ <;> congr 2 <;> omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wO
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `right` short of the right run's end: refuted
    have h1 := hc.1
    simp only [SBool.eval, Sym.eval] at h1
    rw [← hE] at h1
    simp only [hcl, hR, tst_merge, eq64, beq_self_eq_true, Bool.not_true, Bool.not_false] at h1
    exact absurd h1 (by decide)
  · -- the return
    have hb1 : b < r.length := by
      cases ca <;> simp only [↓reduceIte, Bool.false_eq_true] at hmid <;> omega
    have hlim : ∀ q ∈ [(3, 0, 8)], ∃ bb, (o.regions g)[q.1]? = some (bb, 8) ∧
        DstWord m0 (l ++ r).length bb ∧ q.2.2 ≤ 8 := fun q hq => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨g 23, rfl, ⟨l.length, by omega, e23⟩, le_refl _⟩
    have hd : ∀ a, InLim E [(3, 0, 8)] a → InRange (reg m0 .rdx) (8 * (l ++ r).length) a :=
      fun a h => lim_dst hpre hlim h
    have hso := hm.sameOutside_within hA.wf wwO1
    have W3 := Coarsen.usize_leaf (off := 0) (v := midW) hm
      (show E.regions[3]? = some (g 23, 8) from rfl) (by decide) wrO1
    rw [show g 23 + BitVec.ofNat 64 0 = g 23 by simp, e23] at W3
    have V3 : (midW.eval E).toNat = (mergeM sizes l r).getD l.length 0 := by
      show (if CmpOp.apply .ult .W64 (E.base 1 + BitVec.ofInt 64 0) (E.vars 21) = true
        then E.load 1 0 8 else E.load 2 0 8).toNat = _
      rw [hcl]
      cases ca
      · simp only [↓reduceIte, Bool.false_eq_true] at hmid ⊢
        rw [load_v hpre (j := l.length + b)
          (show E.regions[2]? = some (off (reg m0 .rdi) (8 * (l.length + b)), 8) by rw [← e20]; rfl)
          (by omega) hk,
          getD_right, hmid.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        have := word_lt hpre (j := l.length + b) (by omega)
        rw [getD_right] at this; have := slen_lt hpre; omega
      · simp only [↓reduceIte] at hmid ⊢
        have hal : a < l.length := by omega
        rw [load_v hpre (j := a)
          (show E.regions[1]? = some (off (reg m0 .rdi) (8 * a), 8) by rw [← e19]; rfl) (by omega) hk,
          getD_left hal, hmid.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        have := word_lt hpre (j := a) (by omega)
        rw [getD_left hal] at this; have := slen_lt hpre; omega
    rw [V3] at W3
    refine .done _ (.inl (ret_post hpre hS hA frameCut_o hm hpc okO1 hd
      (inv_leaf hpre hS hinv hso fun a h => .inr (hd a h)) ((Coarsen.df_leaf hm).trans hdf)
      fun j hj => ?_))
    by_cases hjl : j = l.length
    · subst hjl; exact W3
    refine dst_kept hpre hso (js := [l.length]) (fun a ⟨q, hq, bb', sz, hbb, h1, h2⟩ => ?_) hj
      (by simp only [List.mem_singleton]; exact hjl)
      (hW j (by rw [hM]; exact hj) (by rw [hM]; omega))
    simp only [List.mem_singleton] at hq
    subst hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb.symm)
    exact ⟨l.length, by simp, by omega, by rw [← e23]; omega, by rw [← e23]; omega⟩
  · -- `movb $1, %al` then `test`: refuted
    have h1 := hc.1
    simp only [SBool.eval, Sym.eval, tst_one] at h1
    exact absurd h1 (by decide)
  · -- `left` short of the left run's end: refuted
    have h2 := hc.2.1
    simp only [SBool.eval, Sym.eval] at h2
    rw [← hE] at h2
    simp only [hcl, hL, eq64, beq_self_eq_true] at h2
    exact absurd h2 (by decide)

/-- **The loop**, from its head after `i` steps to its exit. -/
theorem loop_step (hp : Placed code k) (hS : 72 ≤ S) (hpre : MergePre rt S σ sizes l r sp m0) :
    ∀ d i g st, l.length - i = d →
      At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) lh (PL rt σ sizes l r m0 i) g st →
      Eventually (step1 Host.exe) (fun st' =>
        ∃ g', At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) x (PX rt σ sizes l r m0) g' st') st
  | d, i, g, st, hd, hA => by
    refine Eventually.bind (lh_step hp hS hpre hA) fun st1 ⟨_, hB⟩ => ?_
    refine Eventually.bind (lb_step hp hS hpre hB) fun st2 h => ?_
    rcases h with ⟨_, hA'⟩ | h
    · have hi := hA.p.1
      match d, hd with
      | d + 1, hd => exact loop_step hp hS hpre d (i + 1) _ st2 (by omega) hA'
      | 0, hd => omega
    · exact .done _ h

/-- **`bidirectional_merge` meets its contract**, with `72` bytes of stack. -/
theorem merge_to (hp : Placed code k) (hS : 72 ≤ S) : MergeS Stp rt S := by
  intro σ sizes l r sp m0 hpre
  have hlab : Kraken.label! mergeLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hlab, Nat.add_zero]
  refine Eventually.bind (entry_step hp hS hpre) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (loop_step hp hS hpre _ 0 _ _ rfl hA) fun _ ⟨_, hX⟩ => ?_
  refine Eventually.bind (x_step (Stp := Stp) hp hS hpre hX) fun st h => ?_
  rcases h with h | ⟨_, hO⟩
  · exact .done _ h
  · exact o_step hp hS hpre hO

/-- `merge_to` for a run that ends at its return or at a stop of the program. -/
theorem merge_spec (hp : Placed code k) (hS : 72 ≤ S) : MergeSpec rt S :=
  merge_to (Stp := AtStop) hp hS

end

end

/-- info: 'ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.merge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms merge_spec

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge
