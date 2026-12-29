module

public import ProverX64V3Clmul.Pool.FinishCall.CallSite
import all ProverX64V3Clmul.Trace.Append.Tasks

/-!
# `RowSet::append`'s precondition at its call in `finish`, from both passes (x86-64)

`append_call_of_passes`: from the machine at `L731`, where `finish`'s fixups and counts have both joined, `segments::run`
runs to `RowSet::append`'s entry, or to a stop, and `RowSet::append`'s precondition `AppendCallPre` holds there for the
rows and the offsets that the passes left. It holds for any count `L` of outputs.

The passes' posts are its hypotheses (`FixOut`, `CntOut`), as is what holds at `finish`'s start (`FinPre`). It is
CONDITIONAL on `SrcPcs`, the bound on the rows' pcs, which nothing on this base gives.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Trace.Append (Tbl CallG AppendCallPre AppendCallSite rowSetAppendSym InLive Parts PartsAt PartsFit
  centry SrcRow srcRow_of)

public section

/-- `RowSet::append`'s stack below its frame (`R - 224`) is the frame's stack. -/
theorem got_frame {R x : BitVec 64} {S Sap : Nat} (hsap : Sap + 232 ≤ S) (hlo : S + 8 ≤ R.toNat)
    (hhi : R.toNat + 2448 ≤ 2 ^ 64) (h : InRange (R - 224#64 - BitVec.ofNat 64 (Sap + 8)) (Sap + 184) x) :
    stk R S x := by
  have eF : (R - 224#64).toNat = R.toNat - 224 := KeccakGkr.toNat_sub_of_le (S := 224) (by omega)
  have e1 : (R - 224#64 - BitVec.ofNat 64 (Sap + 8)).toNat = R.toNat - 224 - (Sap + 8) := by
    rw [KeccakGkr.toNat_sub_of_le (by rw [eF]; omega), eF]
  have e2 : (R - BitVec.ofNat 64 (S + 8)).toNat = R.toNat - (S + 8) := KeccakGkr.toNat_sub_of_le hlo
  have := x.isLt
  unfold stk InRange at *
  rw [BitVec.toNat_sub, e1] at h
  rw [BitVec.toNat_sub, e2]
  omega

theorem inBlock_size {b : BitVec 64 × Nat} {a : BitVec 64} {n : Nat} (h : InBlock b a n) : n ≤ b.2 := by
  unfold InBlock at h; omega

theorem mem_pp {A : ASrc} {pp : BitVec 64} {L : Nat} {b : BitVec 64 × Nat}
    (hb : b ∈ A.sfBlks ++ A.Bp pp L) : b ∈ A.sfBlks ++ A.Bs ∨ (L ≠ 0 ∧ b = (pp, 24 * L)) := by
  unfold ASrc.Bp at hb
  rcases List.mem_append.mp hb with h | h
  · exact .inl (List.mem_append_left _ h)
  · rcases List.mem_append.mp h with h | h
    · by_cases hL : L = 0
      · simp [hL] at h
      · simp only [hL, ↓reduceIte, List.mem_singleton] at h
        exact .inr ⟨hL, h⟩
    · exact .inl (List.mem_append_right _ h)

/-- The word that memory has at mapped bytes. -/
theorem wordAt_self {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) : WordAt d a n (wordOf d a n) := ⟨h, rfl⟩

theorem inRange_word {a : BitVec 64} {N o i : Nat} (hN : N < 2 ^ 64) (h : o + i < N) :
    InRange a N (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [add_ofNat_add_ofNat]; exact inRange_add hN h

namespace FinG

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {σ2 σ' : RtState} {l2 : Nat → BitVec 64 × Nat} {m2 d1 dS : DataMem}
  {hh : VecHdr} {pp : BitVec 64} {m1 : MachineData}

section
variable (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m1)
include H

omit H in
/-- A block that `RowSet::append` gives back or reads, but the parts' array, is `Old`. -/
theorem FinPre.app_blk (h : F.FinPre rt) {b : BitVec 64 × Nat} (hb : b ∈ F.A.sfBlks ++ F.A.Bs) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : F.Old q :=
  h.blk_old (h.blks.live b hb) (h.blks.lines b hb) (h.blks.steps b hb) hq

omit H in
theorem FinPre.app_pos (h : F.FinPre rt) {b : BitVec 64 × Nat} (hb : b ∈ F.A.sfBlks ++ F.A.Bs) : 0 < b.2 ∧ b.2 < 2 ^ 63 :=
  have := h.live.2.2 b (h.blks.live b hb)
  ⟨this.2.2.2.2.1, this.2.2.2.1⟩

/-- The parts' array is none of the caller's blocks. -/
theorem Here.pp_ne (hL : F.L ≠ 0) {b : BitVec 64 × Nat} (hb : b ∈ F.A.sfBlks ++ F.A.Bs) : b ≠ (pp, 24 * F.L) := fun e ↦ by
  have hq : InRange pp (24 * F.L) pp := inRange_first (b := (pp, 24 * F.L)) (by show 0 < 24 * F.L; omega)
  exact H.not_born (H.pre.app_blk hb (q := pp) (by rw [e]; exact hq)) (H.pp_born hL hq)

/-- **A block made since `L731` is no scratch's line**: a line at `L731` is live there. -/
theorem Here.born_line {b : BitVec 64 × Nat} (hpos : 0 < b.2)
    (hb : ∀ q, InRange b.1 b.2 q → ((F.C σ2 m2).at d1).Born q) {i : Nat} (hi : i < F.T) : lineBlock (l2 i) ≠ b := fun e ↦ by
  have hq : InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 b.1 := by rw [e]; exact inRange_first hpos
  have hl := (H.after.tls i hi).2.1 (linePos hq)
  have hA := H.after.rt.2.1
  rcases hb _ (inRange_first hpos) with h | h | ⟨s, hs, h⟩
  · exact Trace.Append.not_own_of_live hA hl hq h
  · have := H.k1 _ (live_mapped hA hl hq)
    have h' : (d1.get? b.1).isNone := h
    rw [Option.isNone_iff_eq_none.mp h'] at this
    exact absurd this (by simp)
  · have hs2 := H.after.reach.keep s (H.pre.steps.blk s hs).1 (H.pre.steps.blk s hs).2
    exact H.line_not_steps hi (linePos hq) (live_eq hA hs2 hl h hq ▸ hs)

/-- The parts' array is no scratch's line: a line at `L731` is live there, the array is new. -/
theorem Here.pp_line (hL : F.L ≠ 0) {i : Nat} (hi : i < F.T) : lineBlock (l2 i) ≠ (pp, 24 * F.L) :=
  H.born_line (b := (pp, 24 * F.L)) (by show 0 < 24 * F.L; omega) (fun _ hq ↦ H.pp_born hL hq) hi

/-- A word of the parts' array, from the call site's memory. -/
theorem Here.ppW (hL : F.L ≠ 0) {o v : Nat} (ho : o + 8 ≤ 24 * F.L) (hw : WordAt dS (pp + BitVec.ofNat 64 o) 8 v) :
    WordAt m1.dmem (pp + BitVec.ofNat 64 o) 8 v := hw.of_agree fun i hi ↦ by
  rw [add_ofNat_add_ofNat]
  refine H.cm.same _ fun hr ↦ H.fix.lowOk _ (H.ret_stk hr) ((H.cm.parts hL).born _ ?_)
  show o + i < 24 * F.L
  omega

/-- A word of an output. -/
theorem Here.outW {j o v : Nat} (hj : j < F.L) (ho : o + 8 ≤ 584)
    (hw : WordAt F.d (outA F.base j + BitVec.ofNat 64 o) 8 v) :
    WordAt m1.dmem (outA F.base j + BitVec.ofNat 64 o) 8 v :=
  H.word (fun i hi ↦ H.pre.out (H.pre.out_in hj (show o + i < 584 by omega))) hw

/-- An output's word in the parts' array. -/
theorem Here.part {j o v : Nat} (hj : j < F.L) (ho : o + 8 ≤ 584)
    (hw : WordAt F.d (outA F.base j + BitVec.ofNat 64 o) 8 v) : wordOf d1 (outA F.base j + BitVec.ofNat 64 o) 8 = v := by
  refine (hw.of_agree fun i hi ↦ ?_).2
  have h := H.pre.out (H.pre.out_in hj (show o + i < 584 by omega))
  exact (H.s1 _ h.1.it).trans (H.after.same _ h.1.toStill h.2)

omit H in
/-- A word of the `RowSet` that `RowSet::append` appends to. -/
theorem FinPre.rows_firm (h : F.FinPre rt) {q : BitVec 64} (hq : InRange F.rows 192 q) : F.Firm q ∧ ¬ F.PassW q :=
  h.bytes.reads q (.inl hq)

theorem Here.rowsW {o v : Nat} (ho : o + 8 ≤ 192) (hw : WordAt F.d (F.rows + BitVec.ofNat 64 o) 8 v) :
    WordAt m1.dmem (F.rows + BitVec.ofNat 64 o) 8 v :=
  H.word (fun i hi ↦ H.pre.rows_firm (inRange_word (by decide) (by omega))) hw

omit H in
theorem FinPre.vec_firm (h : F.FinPre rt) {tb : Tbl} {j c : Nat} (hj : j < F.L) (hc : c < F.A.nc tb j) {q : BitVec 64}
    (hq : InRange ((F.A.Q F.base F.L 0 tb).vec j c + 8#64) 16 q) : F.Firm q ∧ ¬ F.PassW q :=
  h.bytes.reads q (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨tb, j, hj, c, hc, hq⟩)))))))

/-- **The parts in memory at the call.** -/
theorem Here.parts (tb : Tbl) : PartsAt tb.H ((F.callG m2 l2 σ' pp).Q tb) m1.dmem := by
  have h := H.pre
  have hR := h.rows
  have hH := tb.H_le
  have hok : ∀ {j}, j < F.L → F.L ≠ 0 ∧ _ := fun {j} hj ↦
    have hL : F.L ≠ 0 := by omega
    ⟨hL, (H.cm.parts hL).ok j hj⟩
  exact
  { rs := fun j hj ↦ by
      have hj' : j < F.L := hj
      exact H.ppW (hok hj').1 (o := 24 * j) (by omega) (hok hj').2.1
    op := fun j hj ↦ by
      have hj' : j < F.L := hj
      have hw := (hok hj').2.2.1
      rw [show wordOf ((F.C σ2 m2).at d1).d0 (outA ((F.C σ2 m2).at d1).base j + 32#64) 8 = (F.A.op j).toNat from
        H.part (o := 32) hj' (by decide) (hR.op j hj')] at hw
      show WordAt m1.dmem (pp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 8) 8 (F.A.op j).toNat
      rw [add_ofNat_add_ofNat]
      exact H.ppW (hok hj').1 (by omega) hw
    ol := fun j hj ↦ by
      have hj' : j < F.L := hj
      have hw := (hok hj').2.2.2
      rw [show wordOf ((F.C σ2 m2).at d1).d0 (outA ((F.C σ2 m2).at d1).base j + 40#64) 8 = F.A.ol j from
        H.part (o := 40) hj' (by decide) (hR.ol j hj')] at hw
      show WordAt m1.dmem (pp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 16) 8 (F.A.ol j)
      rw [add_ofNat_add_ofNat]
      exact H.ppW (hok hj').1 (by omega) hw
    cp := fun j hj ↦ by
      have hw := hR.cp tb j hj
      show WordAt m1.dmem (outA F.base j + BitVec.ofNat 64 48 + BitVec.ofNat 64 (tb.H + 8)) 8 (F.A.cp tb j).toNat
      change WordAt F.d (outA F.base j + BitVec.ofNat 64 48 + BitVec.ofNat 64 (tb.H + 8)) 8 _ at hw
      rw [add_ofNat_add_ofNat] at hw ⊢
      exact H.outW hj (by omega) hw
    nc := fun j hj ↦ by
      have hw := hR.nc tb j hj
      show WordAt m1.dmem (outA F.base j + BitVec.ofNat 64 48 + BitVec.ofNat 64 (tb.H + 16)) 8 (F.A.nc tb j)
      change WordAt F.d (outA F.base j + BitVec.ofNat 64 48 + BitVec.ofNat 64 (tb.H + 16)) 8 _ at hw
      rw [add_ofNat_add_ofNat] at hw ⊢
      exact H.outW hj (by omega) hw
    cl := fun j hj c hc ↦ H.word (fun i hi ↦ h.vec_firm hj hc (by
      have e : (F.A.Q F.base F.L 0 tb).vec j c + 16#64 = (F.A.Q F.base F.L 0 tb).vec j c + 8#64 + BitVec.ofNat 64 8 := by
        rw [BitVec.add_assoc]; rfl
      show InRange _ 16 ((F.A.Q F.base F.L 0 tb).vec j c + 16#64 + BitVec.ofNat 64 i)
      rw [e]
      exact inRange_word (by decide) (by omega))) (hR.cl tb j hj c hc) }

omit H in
theorem FinPre.src_in (h : F.FinPre rt) {tb : Tbl} {j c i b : Nat} (hj : j < F.L) (hc : c < F.A.nc tb j)
    (hi : i < F.A.cl tb j c) (hb : b < tb.kind.size) :
    F.Firm (F.A.src tb j c + BitVec.ofNat 64 (tb.kind.size * i) + BitVec.ofNat 64 b) := by
  obtain ⟨bs, hbs, hin⟩ := h.blks.srcB tb j hj c hc
  have h63 := (h.app_pos (List.mem_append_right _ hbs)).2
  have hsz := inBlock_size hin
  refine h.bytes.srcs _ ⟨tb, j, hj, c, hc, .inl (inRange_word (by omega) ?_)⟩
  have : tb.kind.size * i + tb.kind.size ≤ tb.kind.size * F.A.cl tb j c := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  omega

omit H in
theorem FinPre.off_in (h : F.FinPre rt) {tb : Tbl} {j c pc b : Nat} (hj : j < F.L) (hc : c < F.A.nc tb j)
    (hp : pc < F.A.ol j) (hb : b < 4) : F.Firm (F.A.op j + BitVec.ofNat 64 (4 * pc) + BitVec.ofNat 64 b) := by
  obtain ⟨bs, hbs, hin⟩ := h.blks.offsB tb j hj c hc
  have h63 := (h.app_pos (List.mem_append_right _ hbs)).2
  have hsz := inBlock_size hin
  exact h.bytes.srcs _ ⟨tb, j, hj, c, hc, .inr (inRange_word (by omega) (by omega))⟩

/-- **The rows at the call**, for the bytes read after the passes. -/
theorem Here.rows (hpcs : F.SrcPcs) (tb : Tbl) {j c i : Nat} (hj : j < F.L) (hc : c < F.A.nc tb j)
    (hi : i < F.A.cl tb j c) : SrcRow tb.kind ((F.callG m2 l2 σ' pp).Q tb) (F.A.start tb) (F.A.src tb)
      ((F.callG m2 l2 σ' pp).bytes tb) m1.dmem j c i := by
  have h := H.pre
  obtain ⟨pc, hlt, hpc⟩ := hpcs tb j hj c hc i hi
  have hs : tb.kind.pcOff + 4 ≤ tb.kind.size ∧ tb.kind.brOff + 4 ≤ tb.kind.size := by cases tb.kind <;> decide
  have row : ∀ {b}, b < tb.kind.size → _ := fun {b} hb ↦ h.src_in hj hc hi hb
  refine srcRow_of (M := m2) (hpc.of_agree fun b hb ↦ H.firm0 ⟨?_, h.bytes.pcKeep tb j hj c hc i hi b hb⟩)
    (wordAt_self fun b hb ↦ ?_) hlt (wordAt_self fun b hb ↦ ?_) (fun b hb ↦ (H.firm2 (row hb)).symm)
    (fun b hb ↦ (H.firm2 (h.off_in hj hc hlt hb)).symm) fun b _ ↦ Parts.byRow_eq _ _ _ hj hc hi b
  · rw [add_ofNat_add_ofNat]
    exact row (by omega)
  · refine H.mapped (Firm.old ?_)
    rw [add_ofNat_add_ofNat]
    exact row (by omega)
  · exact H.mapped (h.off_in hj hc hlt hb).old

/-- The bytes of no live block that `RowSet::append` takes. -/
theorem Here.fixed {q : BitVec 64} (hq : (F.callG m2 l2 σ' pp).Fixed m1.dmem q) :
    F.Old q ∧ ¬ InLive F.σ q ∧ ¬ stk F.R F.S q ∧ OffRt F.σ F.T F.tbs F.off F.lines q := by
  have h := H.pre
  have firm : ∀ {q}, F.Firm q → ¬ InLive F.σ q → F.Old q ∧ ¬ InLive F.σ q ∧ ¬ stk F.R F.S q ∧
      OffRt F.σ F.T F.tbs F.off F.lines q := fun f hl ↦ ⟨f.old, hl, f.stk, f.off⟩
  rcases hq with ⟨tb, hq | hq⟩ | hq | hq | hq | hq
  · have hq := tb.hdr_rows h.rows.sfNw hq
    exact firm (h.rows_firm hq).1 (h.bytes.noLive q (.inl hq))
  · exact firm (h.vt_firm tb hq).1 (h.bytes.noLive q (.inr (.inl ⟨tb, hq⟩)))
  · exact firm (h.stat (.inl hq)).1 (h.bytes.noLive q (.inr (.inr (.inl hq))))
  · have hl := h.bytes.noLive q (.inr (.inr (.inr (.inl hq))))
    obtain rfl : q = F.it := BarFix.one hq
    exact ⟨⟨h.it_notRt, h.it_steps⟩, hl, h.it_stk, h.pool.itOff⟩
  · exact firm (h.stat (.inr hq)).1 (h.bytes.noLive q (.inr (.inr (.inr (.inr (.inl hq))))))
  · exact firm (h.bytes.reads q (.inr (.inr (.inr (.inl hq))))).1 (h.bytes.noLive q (.inr (.inr (.inr (.inr (.inr hq))))))

/-- `IN_TASK` is clear at the call. -/
theorem Here.itW : WordAt m1.dmem F.it 1 0 := H.z1.of_agree fun i hi ↦ by
  obtain rfl : i = 0 := by omega
  rw [BitVec.add_zero]
  exact H.same ⟨H.pre.it_notRt, H.pre.it_steps⟩ (fun hv ↦ (H.pre.steps.svOff _ hv).1.it (BarFix.self _)) H.pre.it_stk

/-- **This thread at the call.** -/
theorem Here.pub : PubPre F.T F.it F.cell 0 σ' m1.dmem := by
  have h := H.pre.pool.pub
  exact ⟨TopologyAt.of_agree h.topo fun i hi ↦ H.firm0 (H.pre.stat (.inl (.inl (inRange_add (by decide) hi)))), H.itW,
    H.word (fun i hi ↦ H.pre.stat (.inr (inRange_add (by decide) hi))) h.cellW, h.w0, h.topoNw, h.poolNw, h.panicNw,
    h.itStatics, h.itCell, H.not_own ⟨H.pre.it_notRt, H.pre.it_steps⟩, h.itGot⟩

/-- **What `RowSet::append` reads is in no GOT slot.** -/
theorem Here.fpGot (tb : Tbl) {q : BitVec 64} (hq : (F.callG m2 l2 σ' pp).FP tb q) : GotApart q 1 := by
  have h := H.pre
  have hH := tb.H_le
  have firm : ∀ {q}, F.Firm q ∧ ¬ F.PassW q → GotApart q 1 := fun f ↦ f.1.off.2.1
  rcases hq with (⟨j, hj, hin⟩ | ⟨j, hj, hin⟩ | ⟨j, hj, c, hc, hin⟩) | hq | ⟨c, hc, i, hi, rfl⟩ | ⟨j, hj, c, hc, hq⟩ | hq | hq | hq
  · have hj' : j < F.L := hj
    have hL : F.L ≠ 0 := by omega
    intro l hl i hi hq1
    refine H.rtPre.2.2.2.2.1.2.1 _ (H.cm.parts hL).live l hl i hi ?_
    rw [BarFix.one hq1]
    exact inRange_sub (a := pp) (m := 24 * j) (n := 24) hin (by show 24 * j + 24 ≤ 24 * F.L; omega)
      (Nat.lt_trans (H.cm.sm.rt.2.1.2.2 _ (H.cm.parts hL).live).2.2.2.1 (by decide))
  · refine firm (h.out ?_)
    have hlt : (q - (outA F.base j + BitVec.ofNat 64 48 + BitVec.ofNat 64 (tb.H + 8))).toNat < 16 := hin
    have := h.out_in hj (o := 48 + (tb.H + 8))
      (i := (q - (outA F.base j + BitVec.ofNat 64 48 + BitVec.ofNat 64 (tb.H + 8))).toNat) (by omega)
    rwa [← add_ofNat_add_ofNat, addr_of_sub'] at this
  · have hin' : InRange ((F.A.Q F.base F.L 0 tb).vec j c + 8#64 + BitVec.ofNat 64 8) 8 q := by
      rw [BitVec.add_assoc]; exact hin
    exact firm (h.vec_firm hj hc (inRange_sub hin' (by decide) (by decide)))
  · exact firm (h.rows_firm (tb.hdr_rows h.rows.sfNw hq))
  · exact firm (h.bytes.reads _ (.inr (.inl ⟨tb, c, hc, inRange_add (by decide) hi⟩)))
  · rcases hq with hq | hq | hq
    · exact firm (h.vec_firm hj hc hq)
    · exact (h.bytes.srcs q ⟨tb, j, hj, c, hc, .inl hq⟩).off.2.1
    · exact (h.bytes.srcs q ⟨tb, j, hj, c, hc, .inr hq⟩).off.2.1
  · exact firm (h.stat (.inl hq))
  · exact firm (h.stat (.inr hq))
  · exact firm (h.vt_firm tb hq)

/-- **The pool's memory at the call is off what `RowSet::append` writes, gives back or reads of its own**: the pool is in
its own live blocks, and the regions are apart from it (`EntryOk`). -/
theorem Here.pool_off (hT : 2 ≤ F.T) {q : BitVec 64} (hq : PoolMem F.p F.wp F.T m1.dmem q) :
    ¬ ProverAsm.Statement.Commit.X64.InRegions
      (ProverAsm.Statement.Commit.X64.Scratches.regions ⟨F.tbs, F.off, l2⟩ F.T ++ (F.callG m2 l2 σ' pp).regs) q :=
  ((H.entry hT .xor).shared.2.2.2.1 q (.inl (.inl hq))).2.2.2

theorem Here.pool_blk (hT : 2 ≤ F.T) {q : BitVec 64} (hq : PoolMem F.p F.wp F.T m1.dmem q) :
    ∃ b ∈ σ'.live, InRange b.1 b.2 q ∧ b ∉ F.A.sfBlks ++ F.A.Bp pp F.L := by
  obtain ⟨l1, l2', l3, -⟩ := (H.entry hT .xor).ready.1.2.2.2.2.2.2.1 hT
  have key : ∀ {b : BitVec 64 × Nat}, b ∈ σ'.live → InRange b.1 b.2 q →
      ∃ b ∈ σ'.live, InRange b.1 b.2 q ∧ b ∉ F.A.sfBlks ++ F.A.Bp pp F.L := fun {b} hb hin ↦
    ⟨b, hb, hin, fun hm ↦ H.pool_off hT hq ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)),
      hin⟩⟩
  obtain ⟨-, hp | hp | ⟨i, hi, ho, hp⟩⟩ := hq
  · exact key l1 hp
  · exact key l2' hp
  · exact key (l3 i hi ho).1 (BarFix.sub hp (show threadParker + 4 ≤ threadBytes by decide)
      (show threadBytes ≤ 2 ^ 32 by decide))

/-- **`RowSet::append`'s precondition at its call**, and the pool ready for each of its dispatches. -/
theorem Here.callSite (hpcs : F.SrcPcs) : AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m1 := by
  have h := H.pre
  have hS := h.stack
  have hR := h.rows
  have hB := h.blks
  have hY := h.bytes
  have hlo := hS.frame.lo
  have hhi := hS.frame.hi
  have hsap := hS.sap
  have hL55 := hS.L55
  have eF : (F.R - 224#64).toNat = F.R.toNat - 224 := KeccakGkr.toNat_sub_of_le (S := 224) (by omega)
  have hrows8 : ∀ (tb : Tbl) {k v : Nat}, k + 8 ≤ 32 →
      WordAt F.d (F.rows + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 k) 8 v →
      WordAt m1.dmem (F.rows + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 k) 8 v := fun tb k v hk hw ↦ by
    rw [add_ofNat_add_ofNat] at hw ⊢
    exact H.rowsW (by have := tb.H_le; omega) hw
  have notScr : ∀ {q}, ¬ stk F.R F.S q → ¬ scratchRet m1 (F.Sap + 224) q := fun hs hq ↦ hs (H.scr_stk hq)
  have scrOff : ∀ {q i}, i < F.T → InScratch (scratchCell (F.tbs i) F.off) (l2 i) q →
      F.Old q → OffRt F.σ F.T F.tbs F.off F.lines q → False := fun {q i} hi hs ho hr ↦
    hs.elim (fun hs ↦ hr.2.2 i hi (.inl hs)) fun hs ↦ ho.1 (H.line_rt hi hs)
  refine { toAppendCallPre := ?_, entry := fun hT tb ↦ H.entry hT tb, tb0 := fun _ ↦ rfl,
           lateVt := fun hT tb i hi hl ↦ ?_, lateTls := fun hT i hi hl ↦ ?_ }
  rotate_left
  · exact ((h.vt_firm tb (inRange_add (by decide) hi)).1.pool hT).2 (lateMem_same H.threads hl)
  · exact ((hY.reads _ (.inr (.inr (.inr (.inl (inRange_add (by decide) hi)))))).1.pool hT).2 (lateMem_same H.threads hl)
  exact
  { rsp := by
      rw [H.cm.rsp]
      show F.R - 8#64 = F.R - 224#64 + BitVec.ofNat 64 216
      apply BitVec.eq_of_toNat_eq
      rw [KeccakGkr.toNat_add_of_lt (by rw [eF]; omega), eF, KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
      omega
    rdi := H.cm.rdi
    rsi := H.cm.rsi
    rdx := H.cm.rdx
    df := H.cm.df
    P64 := show F.L < 2 ^ 64 by omega
    frameLo := by show F.Sap + 8 ≤ (F.R - 224#64).toNat; rw [eF]; omega
    frameHi := by show (F.R - 224#64).toNat + 224 ≤ 2 ^ 64; rw [eF]; omega
    align := by show (F.R - 224#64).toNat % 16 = 0; rw [eF]; have := hS.align; omega
    got := fun l hl i hi hin ↦ (h.stk_off (got_frame hsap hlo hhi hin)).2.2.1 l hl i hi (BarFix.self _)
    sw := hS.sw
    sd := hS.sd
    pre := H.rtPre
    stackLive := fun q hq ↦ H.cm.live q (H.scr_stk hq)
    sfNw := hR.sfNw
    vec := fun tb ↦ ⟨H.rowsW (by have := tb.H_le; omega) (hR.vec tb).1, hrows8 tb (k := 8) (by decide) (hR.vec tb).2⟩
    clen := fun tb ↦ hrows8 tb (k := 16) (by decide) (hR.clen tb)
    len := fun tb ↦ H.rowsW (o := tb.H + 24) (by have := tb.H_le; omega) (hR.len tb)
    c0cap := hR.c0cap
    cap63 := hR.cap63
    c0le := hR.c0le
    ptrs := fun tb c hc ↦ H.word (fun i hi ↦ hY.reads _ (.inr (.inl ⟨tb, c, hc, inRange_add (by decide) hi⟩)))
      (hR.ptrs tb c hc)
    parts := H.parts
    fit := fun tb ↦
      { ent := by
          show NoWrap pp (24 * F.L + 8)
          by_cases hL : F.L = 0
          · rw [H.cm.none hL, hL]; unfold NoWrap; simp
          · exact (H.cm.parts hL).nw8
        rs := hB.rsNw tb
        vec := hB.vecNw tb
        tasks := hR.tasks tb
        rows := Nat.lt_trans (hR.rowsLt tb) (by decide) }
    rowsLt := hR.rowsLt
    srcW := fun tb j hj c hc ↦ H.word (fun i hi ↦ h.vec_firm hj hc (inRange_add (by decide) (by omega))) (hR.srcW tb j hj c hc)
    rows := fun tb j hj c hc i hi ↦ H.rows hpcs tb hj hc hi
    live := fun b hb ↦ by
      rcases mem_pp hb with hb | ⟨hL, rfl⟩
      · exact ⟨H.blk_live (hB.live b hb) (hB.lines b hb) (hB.steps b hb), (h.app_pos hb).1⟩
      · exact ⟨(H.cm.parts hL).live, by show 0 < 24 * F.L; omega⟩
    sfApart := hB.sfApart
    chunkNe := hB.chunkNe
    bpOther := fun b hb hm ↦ by
      have hb' : b ∈ F.A.Bp pp F.L := hb
      unfold ASrc.Bp at hb'
      rcases List.mem_append.mp hb' with h' | h'
      · by_cases hL : F.L = 0
        · simp [hL] at h'
        · simp only [hL, ↓reduceIte, List.mem_singleton] at h'
          exact H.pp_ne hL (List.mem_append_left _ hm) h'
      · exact hB.bsOther b h' hm
    entB := fun hP ↦ ⟨(pp, 24 * F.L), by
      have hL : F.L ≠ 0 := Nat.pos_iff_ne_zero.mp hP
      show (pp, 24 * F.L) ∈ F.A.Bp pp F.L
      simp [ASrc.Bp, hL], le_rfl, le_rfl⟩
    rsB := fun tb j hj ↦ (hB.rsB tb j hj).imp fun b hb ↦ ⟨List.mem_append_right _ hb.1, hb.2⟩
    vecB := fun tb j hj c hc ↦ (hB.vecB tb j hj c hc).imp fun b hb ↦ ⟨List.mem_append_right _ hb.1, hb.2⟩
    srcB := fun tb j hj c hc ↦ (hB.srcB tb j hj c hc).imp fun b hb ↦ ⟨List.mem_append_right _ hb.1, hb.2⟩
    offsB := fun tb j hj c hc ↦ (hB.offsB tb j hj c hc).imp fun b hb ↦ ⟨List.mem_append_right _ hb.1, hb.2⟩
    fixed := fun q hq ↦ by
      rcases hq with hq | ⟨hT, i, hi, hq⟩
      · obtain ⟨ho, hl, hs, hr⟩ := H.fixed hq
        exact ⟨H.mapped ho, H.not_own ho, H.not_live ho hl, notScr hs, hr.2.1⟩
      · have ho := h.cell_old hi hq
        refine ⟨H.mapped ho, H.not_own ho, H.not_live ho fun ⟨b, hb, hin⟩ ↦ (h.tls i hi).2.2.2.2.2.2 q (.inl hq) b hb hin,
          notScr (h.cell_stk hi hq), fun l hl k hk hin ↦ ?_⟩
        refine ((h.pool.entry .xor).ready.2.1 i hi).1 l hl k hk ?_
        rw [BarFix.one hin]
        exact hq
    hdrApart := fun tb q hq ↦ by
      have hq := tb.hdr_rows hR.sfNw hq
      obtain ⟨h1, h2, h3, h4⟩ := hY.hdrApart q hq
      exact ⟨h1, h2, (h.rows_firm hq).1.it, h3, h4, fun ⟨hT, hp⟩ ↦
        H.pool_off hT hp ⟨_, List.mem_append_right _ List.mem_cons_self, hq⟩⟩
    scrApart := fun q ⟨_, i, hi, hs⟩ hx ↦ by
      obtain ⟨ho, -, -, hr⟩ := H.fixed hx
      exact scrOff hi hs ho hr
    scrPool := fun q ⟨_, i, hi, hs⟩ ⟨hT, hp⟩ ↦ by
      obtain ⟨r, hr, hin⟩ := inScratch_regions (sc := ⟨F.tbs, F.off, l2⟩) hi hs
      exact H.pool_off hT hp ⟨r, List.mem_append_left _ hr, hin⟩
    linesB := fun _ i hi hm ↦ by
      rcases mem_pp hm with hb | ⟨hL, e⟩
      · have hq := inRange_first (h.app_pos hb).1
        exact (h.app_blk hb hq).1 (H.line_rt hi hq)
      · exact H.pp_line hL hi e
    pub := H.pub
    tlt := h.pool.tlt
    vt := fun tb ↦ H.word (fun i hi ↦ h.vt_firm tb (inRange_add (by decide) hi)) (hY.vt tb)
    vtNw := hY.vtNw
    vtIt := fun tb i hi ↦ (h.vt_firm tb (inRange_add (by decide) hi)).1.it
    xtlsNw := hY.xtlsNw
    xtlsOff := H.word (fun i hi ↦ hY.reads _ (.inr (.inr (.inr (.inl
      (inRange_word (o := 8) (by decide) (by omega))))))) hY.xtlsOff
    pool := fun hT ↦ (H.entry hT .xor).ready.1.2.1 hT
    poolVt := fun hT tb i hi hp ↦ by
      have hf := (h.vt_firm tb (inRange_add (by decide) hi)).1.pool hT
      exact (poolMem_since (sc := F.sc) (m := F.m0) hT (H.since hT) hp).elim hf.1 fun h ↦ hf.2 (.inl h)
    poolBlk := fun hT q hq ↦ H.pool_blk hT hq
    scratch := fun _ ↦ H.tls
    fpGot := fun tb q hq ↦ H.fpGot tb hq
    chunkInj := hB.chunkInj }

end

end FinG

@[expose] public section

/-- **`RowSet::append` was called from directive `4663`** with the machine `m`: it returns to `4669`, and `m` is what the way from
`L731`'s memory `m2` left (`Here`), so `finish` finds its own frame and the parts again after the call. -/
structure FinG.Called [Host] (F : FinG) (k : Nat) (rt : Runtime) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem)
    (σ' : RtState) (pp : BitVec 64) (m : MachineData) : Prop where
  ret : retOf m = Host.addrOf (k + 4669)
  here : ∃ (d1 dS : DataMem) (hh : VecHdr), F.Here rt σ2 l2 m2 d1 dS σ' hh pp m

end

section
variable [Host] {k : Nat} {rt : Runtime} {F : FinG} {σ1 σ2 : RtState} {l1 l2 : Nat → BitVec 64 × Nat} {m1 m2 : DataMem}
  {b : BitVec 64}

/-- **`RowSet::append` is called with its precondition after both passes of `finish`** (x86-64), CONDITIONAL on
`FinG.SrcPcs`. `segments::run`'s code is placed at `k`. At `L731` (directive `4567`) the machine has the memory `m2` that
the two passes left: `h1` is the fixups' post, from `L567`'s memory `F.d` to `m1`, and `h2` the count pass's, from `m1` to
`m2`. Then the code reaches a stop entry (`AtStop`; nothing is said of why), or `RowSet::append`'s entry, called from `4663`, where
`AppendCallPre` holds for the caller's values `F.callG m2 l2 σ' pp`, and with it, for two threads or more, `EntryOk` for
each table's dispatch (`AppendCallSite`). The rows' bytes in these values are read in `m2`: each row's `bytecode_read`
with its fixups, increased by the serial count of its pc.

Its premises, and who supplies each:
- `hp`, `hdk`: hypotheses on the host: it places the pinned code, and no step of it changes the direction flag;
- `hres`, `halloc`: the contracts of `do_reserve_and_handle` and `__rust_alloc`, which `Reserve.reserve_core_spec` and
  `rust_alloc_spec` prove from the C library's; `hcpy`: `memcpy`'s, which is assumed of the C library;
- `h`: what holds at `L567` (`FinPre`; each part's docstring names its supplier);
- `hpcs`: each source row's pc is below its output's offsets' count. NOTHING ON THIS BASE SUPPLIES IT; its producer is
  the segments' run, whose rows clause is a saved repair that is not ported (`FinG.SrcPcs`);
- `h1`, `h2`: the passes' posts, at the end of each site's wait. No contract of the pool's `drain` is assumed here.

`RowSet::append`'s own code is not claimed to be placed: the entry is its label. -/
theorem append_call_of_passes (hp : Placed code k) (hdk : DfKept)
    (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (h : F.FinPre rt) (hpcs : F.SrcPcs) (h1 : F.FixOut rt σ1 l1 m1) (h2 : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 4567)) (hrsp : reg st.data .rsp = F.R)
    (hrax : reg st.data .rax = F.it) (hdf : st.data.df = false) (hd : st.data.dmem = m2) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Kraken.label! rowSetAppendSym ∧
      ∃ (σ' : RtState) (pp : BitVec 64), F.Called k rt σ2 l2 m2 σ' pp st'.data ∧
        AppendCallPre rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data ∧
        AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data)) st := by
  have A := FinG.After.of_passes h h1 h2
  refine (to_call hp hdk A.restPre hres hcpy halloc hpc hrsp hrax hdf hd).mono fun st' hs ↦ hs.imp id ?_
  rintro ⟨g1, g2, d1, σ', hh, pp, dS, hk1, hs1, hz1, hcm⟩
  have H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp st'.data := ⟨A, hk1, hs1, hz1, hcm⟩
  exact ⟨g1, σ', pp, ⟨g2, d1, dS, hh, H⟩, (H.callSite hpcs).toAppendCallPre, H.callSite hpcs⟩

end

#guard_axioms append_call_of_passes

end

end ProverX64V3Clmul.Pool.FinishCall
