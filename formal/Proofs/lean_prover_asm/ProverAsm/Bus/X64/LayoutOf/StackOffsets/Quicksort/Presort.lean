module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Head

/-!
# `quicksort`'s small sort: the presort's calls

The presort's calls, between cuts with the regions `rs0`: `sort4_kstep` sorts the four words of `xs`
from the `o`th into the scratch's word `j`; `merge_kstep` merges the scratch's two sorted runs of four
words at `a` into its word `b`. Both keep the small sort's facts and every piece of the scratch apart
from the words they write.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

/-! ## Lists -/

/-- `keySort` sees only the words. -/
theorem keySort_congr (sizes : List Nat) {ys zs : List Nat} (h : ys.Perm zs) :
    keySort sizes ys = keySort sizes zs :=
  eq_keySort sizes ((keySort_perm sizes ys).trans h) (keySort_sorted sizes ys)

/-- Two adjacent windows of `xs`. -/
theorem W_add (xs : List Nat) (o m m' : Nat) : W xs o (m + m') = W xs o m ++ W xs (o + m) m' := by
  rw [W, W, W, List.take_add, List.drop_drop]

/-- **The merge of the sorts of two adjacent windows** is the sort of their union. -/
theorem merge_windows (sizes xs : List Nat) (o m m' : Nat) :
    List.merge (keySort sizes (W xs o m)) (keySort sizes (W xs (o + m) m')) (keyLeB sizes) =
      keySort sizes (W xs o (m + m')) := by
  rw [merge_eq_keySort sizes (keySort_sorted _ _) (keySort_sorted _ _), W_add]
  exact keySort_congr sizes ((keySort_perm _ _).append (keySort_perm _ _))

/-- The sorts of two adjacent windows of a list with no repeated word repeat no word. -/
theorem nodup_windows {sizes xs : List Nat} (hnd : xs.Nodup) (o m m' : Nat) :
    (keySort sizes (W xs o m) ++ keySort sizes (W xs (o + m) m')).Nodup := by
  refine ((keySort_perm _ _).append (keySort_perm _ _)).nodup_iff.mpr ?_
  rw [← W_add]
  exact ((List.take_sublist _ _).trans (List.drop_sublist _ _)).nodup hnd

/-- A word of the sort of a window of `xs` is a word of `xs`. -/
theorem mem_of_keySort_W {sizes xs : List Nat} {o m x : Nat} (h : x ∈ keySort sizes (W xs o m)) :
    x ∈ xs :=
  List.mem_of_mem_drop (List.mem_of_mem_take ((keySort_perm sizes _).mem_iff.mp h))

theorem length_keySort_W (sizes xs : List Nat) {o m : Nat} (h : o + m ≤ xs.length) :
    (keySort sizes (W xs o m)).length = m := by
  rw [(keySort_perm sizes _).length_eq]; simp; omega

/-- `usize`s side by side. -/
theorem UsizesAt.append {d : DataMem} {b : BitVec 64} {l r : List Nat} (hl : UsizesAt d b l)
    (hr : UsizesAt d (b + BitVec.ofNat 64 (8 * l.length)) r) (hnw : NoWrap b (8 * (l ++ r).length)) :
    UsizesAt d b (l ++ r) := by
  refine ⟨hnw, fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases h : i < l.length
  · rw [List.getElem_append_left h]; exact hl.2 i h
  · rw [List.getElem_append_right (by omega)]
    have := hr.2 (i - l.length) (by omega)
    rwa [off, addr_add, show 8 * l.length + 8 * (i - l.length) = 8 * i by omega] at this

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **A piece of the scratch across a leaf** from a cut with no born region. -/
theorem piece_leaf (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A P g st (rtRel σ.own)) (hc : FrameCut A)
    (hb : A.born = []) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (writable A) = true) {o : Nat} {ys : List Nat}
    (h : o + ys.length ≤ (reg m0 .rcx).toNat) (hp : Piece m0 st.data o ys) : Piece m0 st'.data o ys :=
  StackOffsets.UsizesAt.of_eq hp fun _ hi => vs_leaf hpre hS hA hc hb hm hw (piece_vs hpre h hi)

/-- The facts a leaf from a presort cut keeps. -/
theorem sf_leaf (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hc : FrameCut A) (hb : A.born = []) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (writable A) = true) (hsf : SF m0 xs e c g st.data) :
    st'.data.df = false ∧ rt.Inv σ st'.data.dmem ∧ Keeps σ S m0 st'.data.dmem ∧
      SF m0 xs e c g st'.data ∧ KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := by
  obtain ⟨hdf, hinv, hreg, -, -⟩ := hA.p
  obtain ⟨h1, h2, h3, h4, h5, hv⟩ := hsf
  exact ⟨(Coarsen.df_leaf hm).trans hdf, inv_leaf hpre hS hA hc hreg.bornVS hm hw hinv,
    keeps_leaf hpre hS hA hc hreg.bornVS hm hw,
    ⟨h1, h2, h3, h4, h5, v_leaf hpre hS hA hc hb hm hw hv⟩, hA.kept.trans (hm.kept_ro hA.wf)⟩

/-- The scratch has room for the presort's pieces: `n + 16` words. -/
theorem room (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (h : xs.length ≤ 32) :
    xs.length + 16 ≤ (reg m0 .rcx).toNat := by
  have := (pre_parts hpre).2.2.2.2.2.2.2.1; omega

/-- The call leaf's RSP: the frame's base. -/
theorem rsp_call {A : Cut2} (hAs : A.rs = rs0) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A P g st (rtRel σ.own)) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128 := by
  rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [base_of (B := A) (j := 17) (n := 136) (by rw [hAs]; rfl), base17 hA]
  exact BitVec.add_zero _

/-- **A `sort4_stable` of the presort**: the four words of `xs` from the `o`th into the scratch's
word `j`. -/
theorem sort4_kstep (hS : 200 ≤ S) (h4 : Sort4Spec rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {A B : Cut2} (hAs : A.rs = rs0) (hAb : A.born = []) (hAd : A.dirty = [(0, 0, 128)])
    (hBs : B.rs = rs0) (hBro : B.ro = ro0) (hBb : B.born = []) (hBd : B.dirty = [(0, 0, 128)])
    (hBa : B.aliases = clos2) (hBbd : B.bounds = []) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hsf : SF m0 xs e c g st.data) (hm : Match (A.envAt k g st.data) Sy st1.data) {rdi rsi : Sym}
    (hargs : Args Sy rdi rsi spL slenL) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call sort4Label i)) (hi : B.i = i)
    (hok : callOk2 [] [] [] A B 5 Sy (writable A) [] [] = true) {o j : Nat}
    (ho : o + 4 ≤ xs.length) (hj : j + 4 ≤ xs.length + 16)
    (hrdi : rdi.eval (A.envAt k g st.data) = reg m0 .rdi + BitVec.ofNat 64 (8 * o))
    (hrsi : rsi.eval (A.envAt k g st.data) = reg m0 .rdx + BitVec.ofNat 64 (8 * j))
    (hQ' : ∀ d2 : MachineData, SF m0 xs e c g d2 → Piece m0 d2 j (keySort sizes (W xs o 4)) →
      (∀ o' ys, 0 < ys.length → o' + ys.length ≤ xs.length + 16 →
        (j + 4 ≤ o' ∨ o' + ys.length ≤ j) → Piece m0 st.data o' ys → Piece m0 d2 o' ys) →
      Q' g d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') g' st2 (rtRel σ.own)) ∨ AtStop st2) st1 := by
  have hS128 : 128 ≤ S := by omega
  have hS' : S - 128 + 128 ≤ S := by omega
  have hcA : FrameCut A := ⟨by rw [hAs]; rfl, fun q hq => by rw [hAd] at hq; simpa using hq⟩
  obtain ⟨hww, -⟩ := ww_of_callOk2 hok
  have hkeep := keeps_at hpre hS128 hA hcA
  obtain ⟨hdf1, hinv1, hk1, hsf1, hkm1⟩ := sf_leaf hpre hS128 hA hcA hAb hm hww hsf
  obtain ⟨hclo, -, -, -, hN, hv1⟩ := hsf1
  have hroom := room hpre hN
  obtain ⟨a1, a2, a3, a4, a5⟩ := hargs
  have hrsp1 := rsp_call hAs hA hm a1
  have hrsi1 : reg st1.data .rsi = reg m0 .rdx + BitVec.ofNat 64 (8 * j) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ a3, hrsi]
  have hG : ∀ a, InRange (reg st1.data .rsi) 32 a → VS m0 a := fun a ha =>
    inRange_piece hpre (o := j) (m := 4) (by decide) (by omega) (by rw [← hrsi1]; exact ha)
  refine kcall hpre hS128 hS' hAs hAb hAd hBs hBro hBb hBd hBa hBbd hA hm a1 hpc
    (h4 σ sizes (W xs o 4))
    (sort4_pre hpre hS' hrsp1 hkm1 hinv1 hdf1 hk1 hv1 ho (by omega)
      (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ a2, hrdi])
      hrsi1 (by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ a4]
                exact load_sp hpre (B := A) (by rw [hAs]; rfl) hclo.2.2.2.1 hkeep)
      (by rw [show reg st1.data .rcx = _ from hm.regs .rcx _ a5]
          exact load_slen hpre (B := A) (by rw [hAs]; rfl) hclo.2.2.2.1 hkeep))
    hi hok hclo hG (fun d2 h => ⟨h.1, h.2.2⟩) fun d2 h _ hso => ?_
  obtain ⟨-, h22, h23, h2, -, -⟩ := hsf
  refine hQ' d2 ⟨hclo, h22, h23, h2, hN, vs_keep hpre hS' hrsp1 hkm1 hso hv1
    (fun i hi => v_vs hpre hi) fun i hi => ?_⟩ (by have := h.2.1; rwa [hrsi1] at this)
    fun o' ys hys hle hap hp => ?_
  · rw [hrsi1]; exact v_not_piece hpre (o' := j) (m' := 4) (by decide) (by omega) hi
  · refine vs_keep hpre hS' hrsp1 hkm1 hso (piece_leaf hpre hS128 hA hcA hAb hm hww (by omega) hp)
      (fun i hi => piece_vs hpre (by omega) hi) fun i hi => ?_
    rw [hrsi1]
    exact piece_apart hpre (o' := j) (m' := 4) (by decide) (by omega) (by omega) (by omega) hi

/-- **A `bidirectional_merge` of the presort**: the scratch's sorted runs `l` and `r` of four words
at `a` into its word `b`. -/
theorem merge_kstep (hS : 200 ≤ S) (hmg : MergeSpec rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {A B : Cut2} (hAs : A.rs = rs0) (hAb : A.born = []) (hAd : A.dirty = [(0, 0, 128)])
    (hBs : B.rs = rs0) (hBro : B.ro = ro0) (hBb : B.born = []) (hBd : B.dirty = [(0, 0, 128)])
    (hBa : B.aliases = clos2) (hBbd : B.bounds = []) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hsf : SF m0 xs e c g st.data) (hm : Match (A.envAt k g st.data) Sy st1.data) {rdi rdx : Sym}
    (hargs : Args Sy rdi (.lit 8) rdx cAddr) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call mergeLabel i)) (hi : B.i = i)
    (hok : callOk2 [] [] [] A B 5 Sy (writable A) [] [] = true) {a b : Nat} {l r : List Nat}
    (hl : l.length = 4) (hr : r.length = 4) (ha : a + 8 ≤ xs.length + 16)
    (hb : b + 8 ≤ xs.length + 16) (hab : a + 8 ≤ b ∨ b + 8 ≤ a)
    (hpl : Piece m0 st.data a l) (hpr : Piece m0 st.data (a + 4) r)
    (hls : l.Pairwise (KeyLe sizes)) (hrs : r.Pairwise (KeyLe sizes)) (hnd : (l ++ r).Nodup)
    (hlt : ∀ x ∈ l ++ r, x < sizes.length)
    (hrdi : rdi.eval (A.envAt k g st.data) = reg m0 .rdx + BitVec.ofNat 64 (8 * a))
    (hrdx : rdx.eval (A.envAt k g st.data) = reg m0 .rdx + BitVec.ofNat 64 (8 * b))
    (hQ' : ∀ d2 : MachineData, SF m0 xs e c g d2 → Piece m0 d2 b (List.merge l r (keyLeB sizes)) →
      (∀ o' ys, 0 < ys.length → o' + ys.length ≤ xs.length + 16 →
        (b + 8 ≤ o' ∨ o' + ys.length ≤ b) → Piece m0 st.data o' ys → Piece m0 d2 o' ys) →
      Q' g d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') g' st2 (rtRel σ.own)) ∨ AtStop st2) st1 := by
  have hS128 : 128 ≤ S := by omega
  have hS' : S - 128 + 128 ≤ S := by omega
  have hcA : FrameCut A := ⟨by rw [hAs]; rfl, fun q hq => by rw [hAd] at hq; simpa using hq⟩
  obtain ⟨hww, -⟩ := ww_of_callOk2 hok
  obtain ⟨hdf1, hinv1, hk1, hsf1, hkm1⟩ := sf_leaf hpre hS128 hA hcA hAb hm hww hsf
  obtain ⟨hclo, -, -, -, hN, hv1⟩ := hsf1
  have hroom := room hpre hN
  have hnws := (s_region hpre).1.1
  unfold NoWrap at hnws
  obtain ⟨a1, a2, a3, a4, a5⟩ := hargs
  have hrsp1 := rsp_call hAs hA hm a1
  have hrdi1 : reg st1.data .rdi = reg m0 .rdx + BitVec.ofNat 64 (8 * a) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ a2, hrdi]
  have hrdx1 : reg st1.data .rdx = reg m0 .rdx + BitVec.ofNat 64 (8 * b) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ a4, hrdx]
  have hn8 : (l ++ r).length = 8 := by simp [hl, hr]
  have hG : ∀ q, InRange (reg st1.data .rdx) (8 * (l ++ r).length) q → VS m0 q := fun q hq => by
    rw [hn8, hrdx1] at hq
    exact inRange_piece hpre (o := b) (m := 8) (by decide) (by omega) hq
  have hsrc : UsizesAt st1.data.dmem (reg st1.data .rdi) (l ++ r) := by
    rw [hrdi1]
    refine UsizesAt.append (piece_leaf hpre hS128 hA hcA hAb hm hww (by omega) hpl) ?_ ?_
    · rw [addr_add, hl, ← Nat.mul_add]
      exact piece_leaf hpre hS128 hA hcA hAb hm hww (by omega) hpr
    · unfold NoWrap; rw [hn8, toNat_add_ofNat _ _ (by omega)]; omega
  have hwin : ∀ o, o + 8 ≤ xs.length + 16 →
      InVS m0 xs (reg m0 .rdx + BitVec.ofNat 64 (8 * o), 8 * (l ++ r).length) := fun o ho => by
    refine .inr ⟨?_, ?_⟩ <;> simp only <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega
  refine kcall hpre hS128 hS' hAs hAb hAd hBs hBro hBb hBd hBa hBbd hA hm a1 hpc
    (hmg σ sizes l r sp)
    (merge_pre hpre hS' hrsp1 hkm1 hinv1 hdf1 hk1 hsrc
      (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ a3, hn8]; rfl)
      (by rw [hl, hn8]) (by omega) hls hrs hnd hlt
      (by rw [show reg st1.data .rcx = _ from hm.regs .rcx _ a5]; exact hclo.2.2.2.2)
      (by rw [hrdi1]; exact hwin a ha) (by rw [hrdx1]; exact hwin b hb)
      (by rw [hrdi1, hrdx1, hn8]; unfold Apart
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega))
    hi hok hclo hG (fun d2 h => ⟨h.1, h.2.2⟩) fun d2 h _ hso => ?_
  obtain ⟨-, h22, h23, h2, -, -⟩ := hsf
  refine hQ' d2 ⟨hclo, h22, h23, h2, hN, vs_keep hpre hS' hrsp1 hkm1 hso hv1
    (fun i hi => v_vs hpre hi) fun i hi => ?_⟩ (by have := h.2.1; rwa [hrdx1] at this)
    fun o' ys hys hle hap hp => ?_
  · rw [hrdx1, hn8]; exact v_not_piece hpre (o' := b) (m' := 8) (by decide) (by omega) hi
  · refine vs_keep hpre hS' hrsp1 hkm1 hso (piece_leaf hpre hS128 hA hcA hAb hm hww (by omega) hp)
      (fun i hi => piece_vs hpre (by omega) hi) fun i hi => ?_
    rw [hrdx1, hn8]
    exact piece_apart hpre (o' := b) (m' := 8) (by decide) (by omega) (by omega) (by omega) hi

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
