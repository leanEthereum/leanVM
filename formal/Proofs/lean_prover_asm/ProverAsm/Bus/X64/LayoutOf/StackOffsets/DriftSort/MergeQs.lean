module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Merge
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Find

/-!
# `drift::sort`'s merges: the runs sorted

`qa_step`, `qb_step`: the `quicksort` of a merge's unsorted left run (`qa`) or right run (`qb`), only
in lazy mode (`qs_at`), to the cut after the call (`ql`, `qr`) with the run sorted in its place.
`ql_step`, `qr_step`: from there, the right run's `quicksort`, the physical merge (`cp`) or, one run
empty, the merge done (`Mrg.done`, `done_ps`, `done_mh`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)
open ScratchSort (Hv BornApart)

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- A merge's state with a weaker fact about its runs. -/
theorem Mrg.imp {m0 : MachineData} {sizes xs : List Nat} {eager : Bool} {g : Nat → BitVec 64} {d : DataMem}
    {H H' : List Nat → List Nat → List Nat → Prop} (h : Mrg m0 sizes xs eager g d H)
    (hH : ∀ W X Y, H W X Y → (g 53).toNat = Y.length → H' W X Y) : Mrg m0 sizes xs eager g d H' := by
  obtain ⟨W, X, Y, N, R, rs, ds, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h53, h14, hH'⟩ := h
  exact ⟨W, X, Y, N, R, rs, ds, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h53, h14, hH W X Y hH' h53⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **A merge's state across a leaf** that writes neither `v` nor the run stack. -/
theorem mrg_leaf (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st
        (rtRel σ.own)) (hcA : FrameCut A) (hbn : A.born = [])
    (hm : Match (A.envAt k g st.data) Sy s.data) {σ' : List (Nat × Sym)} {B : Cut2} {p : Nat}
    (hok : edgeOkF 18 σ' A B p Sy (writable A) = true) (hs : StackKept Sy = true)
    {H : List Nat → List Nat → List Nat → Prop} (h : Mrg m0 sizes xs eager g st.data.dmem H) :
    Mrg m0 sizes xs eager g s.data.dmem H := by
  have hb := pre_base hpre
  have hr0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [regions_of (B := A) (r := 0) (j := 17) (n := 824) hcA.1, ScratchSort.base17 hA]
  obtain ⟨W, X, Y, N, R, rs, ds, hv, hperm, hW, hhd, hst, hds, h7, h8, h9, h10, h11, h12, h13, h14, hH⟩ := h
  have hlen := hperm.length_eq
  exact ⟨W, X, Y, N, R, rs, ds, ScratchSort.v_leaf hb hS hA hcA hbn hm (ScratchSort.ww_of_edgeOkF hok).1 hlen hv,
    hperm, hW, hhd, stackAt_leaf hm hr0 hs hst hds, hds, h7, h8, h9, h10, h11, h12, h13, h14, hH⟩

/-- **From `qa`**: the left run's `quicksort`, to `ql` with the left run sorted. -/
theorem qa_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {Sq : Nat} (hSq : Sq + 816 ≤ S) (hqs : eager = false → QuicksortS Stp rt Sq 126)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) qa (Pq rt σ S m0 qa (PQa m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ql (Pq rt σ S m0 ql (PQl m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        KeepM g g') ∨
      Stp st) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, hclo, hmg, h49, hlazy, W, X, Y, N, R, rs, ds, hv, hperm, hW, hhd, hst, hds, hN, hNR,
    hN49, h23, h50, h52, h53, h54, hXk, hY, h55⟩ := hA.p
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have e17 := ScratchSort.base17 hA
  have hr0 : (qa.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← e17]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQa ⟨rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, s11, -⟩ := wMerge_stack
  obtain ⟨hslot, hrsp, hr8, hrdi, hrsi, hrdx, hrcx, hr9⟩ := wQa_call
  have hv' := ScratchSort.v_leaf hb hS hA frameCut_qa rfl hm (ScratchSort.ww_of_callOk2 okQaQl).1
    (by simp only [List.length_append]; omega) hv
  have hrsp1 := ScratchSort.rsp_at hA frameCut_qa hm hrsp
  have he := Coarsen.usize_leaf (off := 8) hm hr0 (by decide) hslot
  rw [← hrsp1] at he
  have hst1 := stackAt_leaf hm hr0 s11 hst hds
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := ql) (g := gOf [] (qa.envAt k g st.data)) rfl (by decide) rfl e17
    hclo
  have hp2 : (W ++ (keySort sizes X ++ (Y ++ (N ++ R)))).Perm xs :=
    (((keySort_perm sizes X).append_right _).append_left W).trans (by simpa only [List.append_assoc] using hperm)
  refine (qs_at (Q' := fun g' d => PQl m0 sizes xs eager c g' d ∧ KeepM g g') hpre hS hSq (QuicksortSpec.le
      (hqs hlazy) X.length) hA
    frameCut_qa frameCut_ql (by decide) rfl rfl hm hrsp hpc rfl okQaQl (P := W) (Z := X) (R := Y ++ N ++ R)
    (by simpa only [List.append_assoc] using hv') (by simpa only [List.append_assoc] using hperm) le_rfl
    (by show s.data.regs.get64 .rdi = _; rw [hm.regs .rdi _ hrdi]; exact h55)
    (by show s.data.regs.get64 .rsi = _; rw [hm.regs .rsi _ hrsi]; exact ofNat_of_toNat h52)
    (by show s.data.regs.get64 .rdx = _; rw [hm.regs .rdx _ hrdx]; exact hA.fixed.regs .rdx)
    (by show s.data.regs.get64 .rcx = _; rw [hm.regs .rcx _ hrcx]; exact hA.fixed.regs .rcx)
    (by show (s.data.regs.get64 .r8).toNat % 2 ^ 32 ≤ 126; rw [hm.regs .r8 _ hr8]; exact limS_le 52 _)
    (by show s.data.regs.get64 .r9 = _; rw [hm.regs .r9 _ hr9]; rfl)
    (by rw [show (reg m0 .r9) = g 9 from (hA.fixed.regs .r9).symm]; exact he) hXk hreg hba
    (fun d2 hk2 => by
      rw [show ql.aliases = clos from rfl]
      exact clos_al hpre rfl hclo hk2 (hA.fixed.regs .r9))
    fun d2 hv2 hfr _ => ⟨⟨hclo, hmg, h49, W, keySort sizes X, Y, N, R, rs, ds,
      by simpa only [List.append_assoc] using hv2, by simpa only [List.append_assoc] using hp2, hW, hhd,
      stackAt_frame hst1 hds (by have := hb.stack.1; omega) hfr, hds, hN, hNR, hN49,
      by rw [length_keySort]; exact h23, h50, by rw [length_keySort]; exact h52, h53,
      by rw [length_keySort]; exact h54, keySort_sorted sizes X, hY, h55⟩,
      gOf_none (by decide), gOf_none (by decide)⟩).mono fun _ h => h.imp (fun ⟨g', h⟩ => ⟨g', at2_and h⟩) id

/-- **From `qb`**: the right run's `quicksort`, to `qr` with both runs sorted. -/
theorem qb_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {Sq : Nat} (hSq : Sq + 816 ≤ S) (hqs : eager = false → QuicksortS Stp rt Sq 126)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) qb (Pq rt σ S m0 qb (PQb m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) qr (Pq rt σ S m0 qr (PQr m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        KeepM g g') ∨
      Stp st) st := by
  have hb := pre_base hpre
  have hend := hb.v_end
  obtain ⟨-, -, -, -, hclo, hmg, h49, hlazy, W, X, Y, N, R, rs, ds, hv, hperm, hW, hhd, hst, hds, hN, hNR,
    hN49, h23, h50, h52, h53, h54, hX, hYk, h55⟩ := hA.p
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have e17 := ScratchSort.base17 hA
  have hr0 : (qb.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← e17]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQb ⟨rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, s12, -⟩ := wMerge_stack
  obtain ⟨hslot, hrsp, hr8, hrdi, hrsi, hrdx, hrcx, hr9⟩ := wQb_call
  have hv' := ScratchSort.v_leaf hb hS hA frameCut_qb rfl hm (ScratchSort.ww_of_callOk2 okQbQr).1
    (by simp only [List.length_append]; omega) hv
  have hrsp1 := ScratchSort.rsp_at hA frameCut_qb hm hrsp
  have he := Coarsen.usize_leaf (off := 8) hm hr0 (by decide) hslot
  rw [← hrsp1] at he
  have hst1 := stackAt_leaf hm hr0 s12 hst hds
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := qr) (g := gOf [] (qb.envAt k g st.data)) rfl (by decide) rfl e17
    hclo
  have hp2 : ((W ++ X) ++ (keySort sizes Y ++ (N ++ R))).Perm xs :=
    (((keySort_perm sizes Y).append_right _).append_left (W ++ X)).trans
      (by simpa only [List.append_assoc] using hperm)
  have hrdi' : (add64 (.var 55) (.bin .mul .W64 (.var 52) (.lit 8))).eval (qb.envAt k g st.data) =
      reg m0 .rdi + BitVec.ofNat 64 (8 * (W ++ X).length) :=
    (addr_eval (E := qb.envAt k g st.data) (a := .var 55) (i := .var 52) h55 (ofNat_of_toNat h52)).trans
      (by rw [off_add, List.length_append, Nat.mul_add])
  refine (qs_at (Q' := fun g' d => PQr m0 sizes xs eager c g' d ∧ KeepM g g') hpre hS hSq (QuicksortSpec.le
      (hqs hlazy) Y.length) hA
    frameCut_qb frameCut_qr (by decide) rfl rfl hm hrsp hpc rfl okQbQr (P := W ++ X) (Z := Y) (R := N ++ R)
    (by simpa only [List.append_assoc] using hv') (by simpa only [List.append_assoc] using hperm) le_rfl
    (by show s.data.regs.get64 .rdi = _; rw [hm.regs .rdi _ hrdi]; exact hrdi')
    (by show s.data.regs.get64 .rsi = _; rw [hm.regs .rsi _ hrsi]; exact ofNat_of_toNat h53)
    (by show s.data.regs.get64 .rdx = _; rw [hm.regs .rdx _ hrdx]; exact hA.fixed.regs .rdx)
    (by show s.data.regs.get64 .rcx = _; rw [hm.regs .rcx _ hrcx]; exact hA.fixed.regs .rcx)
    (by show (s.data.regs.get64 .r8).toNat % 2 ^ 32 ≤ 126; rw [hm.regs .r8 _ hr8]; exact limS_le 53 _)
    (by show s.data.regs.get64 .r9 = _; rw [hm.regs .r9 _ hr9]; rfl)
    (by rw [show (reg m0 .r9) = g 9 from (hA.fixed.regs .r9).symm]; exact he) hYk hreg hba
    (fun d2 hk2 => by
      rw [show qr.aliases = clos from rfl]
      exact clos_al hpre rfl hclo hk2 (hA.fixed.regs .r9))
    fun d2 hv2 hfr _ => ⟨⟨hclo, hmg, h49, W, X, keySort sizes Y, N, R, rs, ds,
      by simpa only [List.append_assoc] using hv2, by simpa only [List.append_assoc] using hp2, hW, hhd,
      stackAt_frame hst1 hds (by have := hb.stack.1; omega) hfr, hds, hN, hNR, hN49,
      by rw [length_keySort]; exact h23, h50, h52, by rw [length_keySort]; exact h53,
      by rw [length_keySort]; exact h54, hX, keySort_sorted sizes Y, h55⟩,
      gOf_none (by decide), gOf_none (by decide)⟩).mono fun _ h => h.imp (fun ⟨g', h⟩ => ⟨g', at2_and h⟩) id

/-- **From `ql`**, the left run sorted: the right run's `quicksort` (`qb`) when it is unsorted; else
the physical merge (`cp`), or, the right run empty, the merge done. -/
theorem ql_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) ql (Pq rt σ S m0 ql (PQl m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        KeepM g g') ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) qb (Pq rt σ S m0 qb (PQb m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        KeepM g g') ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        ToMh g g') ∨
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, hclo, hmg, h49, hM⟩ := hA.p
  have e17 := ScratchSort.base17 hA
  have hr0 : (ql.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← e17]; rfl
  have hal : ∀ {B : Cut2} {Sy : SState} {s : MachineState}, B.rs.take 4 = rs0 →
      Match (ql.envAt k g st.data) Sy s.data → edgeOkF 18 [] ql B 4 Sy (writable ql) = true →
      ∀ q ∈ clos, q.1.eval (B.envAt k (gOf [] (ql.envAt k g st.data)) s.data) =
        (B.envAt k (gOf [] (ql.envAt k g st.data)) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    fun hrs hm hok => clos_al hpre hrs hclo (ScratchSort.keeps_leaf hb hS hA frameCut_ql
      (fun r hr => by cases hr) hm (ScratchSort.ww_of_edgeOkF hok).1) (hA.fixed.regs .r9)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, s13, s14, s15, s16, -⟩ := wMerge_stack
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQl ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf [] (ql.envAt k g st.data), ?_, ⟨gOf_none (by decide), gOf_none
        (by decide)⟩⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inr ⟨gOf (σMerged (.lit 1)) (ql.envAt k g st.data), ?_, gOf_none
          (by decide)⟩))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inl ⟨gOf (σMerged (.var 50)) (ql.envAt k g st.data), ?_, ⟨gOf_none
          (by decide), rfl⟩⟩))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨gOf [] (ql.envAt k g st.data), ?_, ⟨gOf_none (by decide), gOf_none
          (by decide)⟩⟩)), trivial⟩
  · -- the right run sorted and not empty: the physical merge
    have h0 : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 53) (g 53)) (BitVec.ofNat 64 0))) = true := hc.1
    have h1 : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 25) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) =
      true := hc.2.1
    rw [and_self_eq0, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    rw [and1_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := cp) (g := gOf [] (ql.envAt k g st.data)) rfl (by decide) rfl e17
      hclo
    exact ScratchSort.next_at hb hS hA frameCut_ql frameCut_cp (by decide) hm hpc okQlCp hreg hba
      (fun q hq => hal rfl hm okQlCp q hq) (fun q hq => by cases hq)
      ⟨hclo, hmg, h49, (mrg_leaf hS hpre hA frameCut_ql rfl hm okQlCp s13 hM).imp
        fun _ _ Y ⟨hX, hY, h55⟩ h53 => ⟨hX, hY.2.1 (by omega), by omega, h55⟩⟩
  all_goals first
    | (have h1 : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 25) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)))
          = false := hc.1
       rw [and1_eq, Bool.not_eq_false', decide_eq_true_eq] at h1
       -- the right run unsorted: its `quicksort`, the sort lazy
       obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := qb) (g := gOf [] (ql.envAt k g st.data)) rfl (by decide) rfl
         e17 hclo
       have hlazy : eager = false := by
         obtain ⟨_, _, Y, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hY, -⟩ := hM
         exact (hY.2.2 h1).2
       exact ScratchSort.next_at hb hS hA frameCut_ql frameCut_qb (by decide) hm hpc okQlQb hreg hba
         (fun q hq => hal rfl hm okQlQb q hq) (fun q hq => by cases hq)
         ⟨hclo, hmg, h49, hlazy, (mrg_leaf hS hpre hA frameCut_ql rfl hm okQlQb s16 hM).imp
           fun _ _ _ ⟨hX, hY, h55⟩ _ => ⟨hX, (hY.2.2 h1).1, h55⟩⟩)
    | (have h0 : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 53) (g 53)) (BitVec.ofNat 64 0))) = false :=
         hc.2.1
       have h1 : (CmpOp.apply .ult .W64 (g 50) (BitVec.ofNat 64 1) ||
         CmpOp.apply .eq .W64 (g 50) (BitVec.ofNat 64 1)) = _ := hc.1
       rw [and_self_eq0, Bool.not_eq_false', decide_eq_true_eq] at h0
       rw [ult_toNat, eq_toNat, BitVec.toNat_ofNat] at h1
       have hD : Done m0 sizes xs eager g st.data.dmem := hM.done fun _ X Y ⟨hX, _⟩ _ h53 => by
         rw [List.eq_nil_of_length_eq_zero (by omega : Y.length = 0), List.append_nil]
         exact hX
       first
         | exact done_ps hpre hS hA frameCut_ql rfl hr0 hclo hmg h49 hD hm hpc okQlPs s14 (by
             simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega)
         | exact done_mh hpre hS hA frameCut_ql rfl hr0 hclo hmg h49 hD hm hpc okQlMh s15 (by
             simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1; omega))

/-- **From `qr`**, both runs sorted: the physical merge (`cp`) or, the right run empty, the merge
done. -/
theorem qr_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) qr (Pq rt σ S m0 qr (PQr m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        KeepM g g') ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        ToMh g g') ∨
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, hclo, hmg, h49, hM⟩ := hA.p
  have e17 := ScratchSort.base17 hA
  have hr0 : (qr.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← e17]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s17, s18, s19, -⟩ := wMerge_stack
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQr ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr ⟨gOf (σMerged (.lit 1)) (qr.envAt k g st.data), ?_, gOf_none
        (by decide)⟩)),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨gOf (σMerged (.var 50)) (qr.envAt k g st.data), ?_, ⟨gOf_none
          (by decide), rfl⟩⟩)),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf [] (qr.envAt k g st.data), ?_,
          ⟨gOf_none (by decide), gOf_none (by decide)⟩⟩), trivial⟩
  rotate_left 2
  · -- the right run not empty: the physical merge
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 53) (g 53)) (BitVec.ofNat 64 0) = false := hc.1
    rw [and_self_eq0, decide_eq_false_iff_not] at h0
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := cp) (g := gOf [] (qr.envAt k g st.data)) rfl (by decide) rfl e17
      hclo
    exact ScratchSort.next_at hb hS hA frameCut_qr frameCut_cp (by decide) hm hpc okQrCp hreg hba
      (fun q hq => clos_al hpre rfl hclo (ScratchSort.keeps_leaf hb hS hA frameCut_qr (fun r hr => by cases hr) hm
        (ScratchSort.ww_of_edgeOkF okQrCp).1) (hA.fixed.regs .r9) q hq) (fun q hq => by cases hq)
      ⟨hclo, hmg, h49, (mrg_leaf hS hpre hA frameCut_qr rfl hm okQrCp s19 hM).imp
        fun _ _ _ ⟨hX, hY, h55⟩ h53 => ⟨hX, hY, by omega, h55⟩⟩
  all_goals
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 53) (g 53)) (BitVec.ofNat 64 0) = true := hc.2.1
    have h1 : (CmpOp.apply .ult .W64 (g 50) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (g 50) (BitVec.ofNat 64 1)) = _ := hc.1
    rw [and_self_eq0, decide_eq_true_eq] at h0
    rw [ult_toNat, eq_toNat, BitVec.toNat_ofNat] at h1
    have hD : Done m0 sizes xs eager g st.data.dmem := hM.done fun _ X Y ⟨hX, _⟩ _ h53 => by
      rw [List.eq_nil_of_length_eq_zero (by omega : Y.length = 0), List.append_nil]
      exact hX
  · exact done_ps hpre hS hA frameCut_qr rfl hr0 hclo hmg h49 hD hm hpc okQrPs s17 (by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega)
  · exact done_mh hpre hS hA frameCut_qr rfl hr0 hclo hmg h49 hD hm hpc okQrMh s18 (by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1; omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
