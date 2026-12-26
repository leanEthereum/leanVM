module

public import ProverAsm.Commit.X64.Finish.Nodes
public import ProverAsm.Commit.X64.Finish.DropSpec
public import ProverAsm.Contract.Commit.MerkleFlags

/-!
# `MerkleBuilder::finish`: what its entry state gives

From `FinishPre`: the builder's regions (`fRs`: the result, the builder, its buffers), apart, off the
stack and none of the runtime's; the bytes `finish` only reads (`MineF`, with `X` the nodes' buffer
`finish` hands to `realloc`); the builder's words; the nodes' count `lenOf`, at least one.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Bus.X64 (bytes_of_usizeAt)

set_option Elab.async false

@[expose] public section

/-- The length of the nodes' `Vec`. -/
abbrev lenOf (st : Builder) : Nat := (2 * st.numLeaves) >>> st.cut - 1

/-- The regions of `finish`'s entry state: the result, then the builder's. -/
abbrev fRs (m : MachineData) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  (reg m .rdi, cutTreeBytes) :: builderRegions (reg m .rsi) np up ups fp st

/-- The nonempty regions of `finish`'s entry state, which its GOT slots are apart from. -/
abbrev fRsP (m : MachineData) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  (fRs m st np up ups fp).filter fun r => 0 < r.2

/-- The functions `finish` and its tail callee `drop_in_place::<Progress>` call through the GOT. -/
def finishGot : List Label := ["realloc", "free"]

/-- The nodes' buffer, which `finish` hands to `realloc`. -/
abbrev Xf (st : Builder) (np : BitVec 64) : BitVec 64 → Prop := InRange np (32 * lenOf st)

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {m0 : MachineData}

theorem fpre_rt (h : FinishPre rt S lanes σ0 st np up ups fp m0) : RtPre rt S σ0 m0 := h.1
theorem fpre_df (h : FinishPre rt S lanes σ0 st np up ups fp m0) : m0.df = false := h.2.1
theorem fpre_b (h : FinishPre rt S lanes σ0 st np up ups fp m0) :
    BuilderAt m0.dmem (reg m0 .rsi) lanes st np up ups fp := h.2.2.1
theorem fpre_pmap (h : FinishPre rt S lanes σ0 st np up ups fp m0) :
    Mapped m0.dmem (reg m0 .rsi) builderBytes := h.2.2.2.1
theorem fpre_qmap (h : FinishPre rt S lanes σ0 st np up ups fp m0) :
    Mapped m0.dmem (reg m0 .rdi) cutTreeBytes := h.2.2.2.2.1
theorem fpre_regions (h : FinishPre rt S lanes σ0 st np up ups fp m0) :
    Regions σ0 m0 S (fRs m0 st np up ups fp) := h.2.2.2.2.2.1
theorem fpre_live (h : FinishPre rt S lanes σ0 st np up ups fp m0) :
    ∀ r ∈ (builderRegions (reg m0 .rsi) np up ups fp st).tail, 0 < r.2 → r ∈ σ0.live :=
  h.2.2.2.2.2.2.1

/-- The GOT slots of `finishGot` (`gotAt_of_regions`). -/
theorem fpre_got (h : FinishPre rt S lanes σ0 st np up ups fp m0) :
    GotAt m0 S (fRsP m0 st np up ups fp) finishGot ∧
      ∀ l ∈ finishGot, ∀ i < 8, ¬σ0.own (off (gotAddr l) i) :=
  ProverAsm.Bus.X64.gotAt_of_regions (fpre_rt h) (fpre_regions h) (by simp [finishGot, runtimeSyms])

/-- **Every flag set: the model's `finish` gives a tree** (`flagsAt_finish`), for a batch width between
`1` and `512`. -/
theorem fpre_flags (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hl0 : 0 < lanes) (hl : lanes ≤ 512) :
    ∀ f n, fp = some (f, n) → (∀ i < n, m0.dmem.get? (off f i) ≠ some 0) → st.finish.isSome := by
  obtain ⟨done, hf⟩ := h.2.2.2.2.2.2.2
  obtain ⟨hla, ⟨k, hk, -⟩, -⟩ := fpre_b h
  exact flagsAt_finish hf hk (by rw [hla]; exact hl0) (by rw [hla]; exact hl)

omit [Host] in
/-- A nonempty region of `fRs` is one of `fRsP`. -/
theorem mem_fRsP {r : BitVec 64 × Nat} (hr : r ∈ fRs m0 st np up ups fp) (hpos : 0 < r.2) :
    r ∈ fRsP m0 st np up ups fp :=
  List.mem_filter.mpr ⟨hr, decide_eq_true hpos⟩

omit [Host] in
/-- At least one node. -/
theorem lenOf_pos {d : DataMem} {p : BitVec 64} (hB : BuilderAt d p lanes st np up ups fp) :
    1 ≤ lenOf st ∧ lenOf st < 2 ^ 63 := by
  obtain ⟨-, ⟨k, hN, hk⟩, hc, -, ⟨cap, -, -, -, hle, hcap, -⟩, -⟩ := hB
  have hle' : lenOf st ≤ cap := hle
  have hlog : Nat.log2 st.numLeaves = k := by rw [hN, Nat.log2_two_pow]
  rw [hlog] at hc
  have h2N : (2 * st.numLeaves) >>> st.cut = 2 ^ (k + 1 - st.cut) := by
    rw [hN, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega, shift_pow (by omega)]
  refine ⟨?_, by omega⟩
  show 1 ≤ (2 * st.numLeaves) >>> st.cut - 1
  rw [h2N]
  have : 2 ≤ 2 ^ (k + 1 - st.cut) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Each region is off the stack and none of the runtime's. -/
theorem fRs_off (h : FinishPre rt S lanes σ0 st np up ups fp m0) {r : BitVec 64 × Nat}
    (hr : r ∈ fRs m0 st np up ups fp) : OffStack m0 S r.1 r.2 ∧ ∀ i < r.2, ¬ σ0.own (off r.1 i) :=
  let h' := (fpre_regions h).1 r hr
  ⟨h'.1, h'.2.1⟩

/-- No byte of the runtime's GOT slots is in ranges of a cut's frame (region 0) or result (region 1). -/
theorem got_not_res (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hS : 64 ≤ S) {k : Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 64 Out H c P g s rel) (hrs0 : c.rs[0]? = some (17, 72)) (hrs1 : c.rs[1]? = some (5, 40))
    {l : List (Nat × Nat × Nat)}
    (hl : l.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ 64)) || (q.1 == 1 && decide (q.2.2 ≤ 40))) = true) :
    ∀ x ∈ runtimeSyms, ∀ i < 8, ¬InLim (c.envAt k g s.data) l (gotAddr x + BitVec.ofNat 64 i) := by
  intro x hx i hi ⟨q, hq, b, sz, hb, h1, h2⟩
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  rcases hl q hq with ⟨h0, hsz⟩ | ⟨h01, hsz⟩
  · exact got_not_frame (fpre_rt h) hS hA hrs0 (l := [q]) (by simp [h0, hsz]) x hx i hi
      ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
  · have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
    rw [h01, Cut.regions_get, hrs1] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    obtain ⟨⟨hnw, -⟩, -, hga⟩ := (fpre_regions h).1 _ List.mem_cons_self
    refine hga x hx i hi ?_
    rw [h5] at h1 h2
    unfold NoWrap at hnw
    rw [inRange_iff hnw]
    simp only [cutTreeBytes] at hnw h2 ⊢
    omega

/-- The nodes' buffer is off the stack. -/
theorem xf_off (h : FinishPre rt S lanes σ0 st np up ups fp m0) {a : BitVec 64} (ha : Xf st np a) :
    ¬scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts (fpre_rt h)
  obtain ⟨⟨hnw, hap⟩, -⟩ := fRs_off h (r := (np, 32 * lenOf st)) (by simp [builderRegions])
  intro hs
  unfold scratchRet at hs
  unfold NoWrap at hnw
  unfold Apart at hap
  dsimp only at hnw hap
  unfold Xf at ha
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at hs
  rw [inRange_iff hnw] at ha
  rw [toNat_sub_ofNat hS0] at hap
  omega

omit [Host] in
/-- A byte of the `n` bytes from `b` apart from the `n'` bytes from `b'`, none wrapping, is not
one of them. -/
theorem not_inRange_of_apart {b b' : BitVec 64} {n n' : Nat} (hnw : NoWrap b n) (hnw' : NoWrap b' n')
    (hap : Apart b n b' n') {i : Nat} (hi : i < n) : ¬InRange b' n' (b + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw hnw'
  unfold Apart at hap
  rw [inRange_iff hnw', toNat_add_ofNat _ _ (by omega)]
  omega

/-- A region of `fRs` apart from the nodes' buffer is the function's to read. -/
theorem fmine (h : FinishPre rt S lanes σ0 st np up ups fp m0) {r : BitVec 64 × Nat}
    (hr : r ∈ fRs m0 st np up ups fp) (hmap : Mapped m0.dmem r.1 r.2)
    (hap : Apart r.1 r.2 np (32 * lenOf st)) {i : Nat} (hi : i < r.2) :
    MineF σ0 S m0 (Xf st np) (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hoff, hown⟩ := fRs_off h hr
  obtain ⟨⟨hnwX, -⟩, -⟩ := fRs_off h (r := (np, 32 * lenOf st)) (by simp [builderRegions])
  exact mineF_of_region (fpre_rt h) hmap hoff hown
    (fun j hj => not_inRange_of_apart hoff.1 hnwX hap hj) hi

/-- The pairwise facts of `fRs`. -/
theorem fRs_pw (h : FinishPre rt S lanes σ0 st np up ups fp m0) :
    (∀ x ∈ builderRegions (reg m0 .rsi) np up ups fp st,
        Apart (reg m0 .rdi) cutTreeBytes x.1 x.2) ∧
      (∀ x ∈ (np, 32 * lenOf st) :: (up, 16 * ups.length) ::
          ((List.range ups.length).map fun j ↦ (ups.getD j 0, 8 * unitCount st j)) ++ fp.toList,
        Apart (reg m0 .rsi) builderBytes x.1 x.2) ∧
      (∀ x ∈ (up, 16 * ups.length) ::
          ((List.range ups.length).map fun j ↦ (ups.getD j 0, 8 * unitCount st j)) ++ fp.toList,
        Apart np (32 * lenOf st) x.1 x.2) ∧
      ((up, 16 * ups.length) ::
          ((List.range ups.length).map fun j ↦ (ups.getD j 0, 8 * unitCount st j)) ++ fp.toList).Pairwise
        (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) := by
  have hpw := (fpre_regions h).2
  simp only [fRs, builderRegions, List.cons_append, List.pairwise_cons] at hpw
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpw
  simp only [builderRegions, List.cons_append, List.pairwise_cons]
  exact ⟨h1, h2, h3, h4, h5⟩

omit [Host] in
theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢; omega

/-- The builder's bytes are the function's to read. -/
theorem p_mine (h : FinishPre rt S lanes σ0 st np up ups fp m0) {i : Nat} (hi : i < 328) :
    MineF σ0 S m0 (Xf st np) (reg m0 .rsi + BitVec.ofNat 64 i) :=
  fmine h (r := (reg m0 .rsi, builderBytes)) (by simp [builderRegions]) (fpre_pmap h)
    ((fRs_pw h).2.1 _ List.mem_cons_self) hi

/-- The result's bytes are the function's to read. -/
theorem q_mineF (h : FinishPre rt S lanes σ0 st np up ups fp m0) {i : Nat} (hi : i < 40) :
    MineF σ0 S m0 (Xf st np) (reg m0 .rdi + BitVec.ofNat 64 i) :=
  fmine h (r := (reg m0 .rdi, cutTreeBytes)) List.mem_cons_self (fpre_qmap h)
    ((fRs_pw h).1 (np, 32 * lenOf st) (by simp [builderRegions])) hi

/-- The flags' bytes are the function's to read. -/
theorem f_mine (h : FinishPre rt S lanes σ0 st np up ups fp m0) {f : BitVec 64} {nf : Nat}
    (hfp : fp = some (f, nf)) (hmap : Mapped m0.dmem f nf) {i : Nat} (hi : i < nf) :
    MineF σ0 S m0 (Xf st np) (f + BitVec.ofNat 64 i) := by
  subst hfp
  exact fmine h (r := (f, nf)) (by simp [builderRegions]) hmap
    (apart_symm ((fRs_pw h).2.2.1 _ (by simp))) hi

/-- The counters' outer box's bytes are the function's to read. -/
theorem up_mine (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hmap : Mapped m0.dmem up (16 * ups.length))
    {i : Nat} (hi : i < 16 * ups.length) : MineF σ0 S m0 (Xf st np) (up + BitVec.ofNat 64 i) :=
  fmine h (r := (up, 16 * ups.length)) (by simp [builderRegions]) hmap
    (apart_symm ((fRs_pw h).2.2.1 _ List.mem_cons_self)) hi

/-- A GOT slot of `finishGot` is the function's to read. -/
theorem got_mineF (h : FinishPre rt S lanes σ0 st np up ups fp m0) {l : Label} (hl : l ∈ finishGot)
    {i : Nat} (hi : i < 8) : MineF σ0 S m0 (Xf st np) (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hgot, hown⟩ := fpre_got h
  obtain ⟨-, hnw, hap, hareas⟩ := hgot.1 l hl
  obtain ⟨⟨hnwX, -⟩, -⟩ := fRs_off h (r := (np, 32 * lenOf st)) (by simp [builderRegions])
  exact mineF_of_region (fpre_rt h) (GotAt.mapped hgot hl) ⟨hnw, hap⟩ (hown l hl)
    (fun j hj => not_inRange_of_apart hnw hnwX (hareas _ (mem_fRsP (by simp [builderRegions])
      (by have := (lenOf_pos (fpre_b h)).1; simp only; omega))) hj) hi

/-- The bytes of a word of the builder. -/
theorem p_mine8 (h : FinishPre rt S lanes σ0 st np up ups fp m0) {o : Nat} (ho : o + 8 ≤ 328) :
    ∀ i < 8, MineF σ0 S m0 (Xf st np) (reg m0 .rsi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
  fun i hi => by rw [addr_add]; exact p_mine h (by omega)

end

end

end ProverAsm.Commit.X64.Finish
