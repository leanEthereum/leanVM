module

public import ProverAsm.Bus.X64.LayoutTables.Counted.Built

/-!
# `counted`'s closure: a pass

Before pass `j` (`Inv`): the direction flag clear, the counter's tree as at the entry, the ghosts at their values
(`fix`), the runtime at some `σ` and the result's `Vec` on the frame at offset 16 holding the first `j` slices'
forms (`Built`). The `Vec` and its blocks survive a leaf that writes neither (`Built.frame`). At the call of
`spec_extend`, its precondition (`pass_pre`): the stack below the frame, the `Vec`, the slice (its forms, trees
and heights, the caller's), all apart: the frame and the stack data memory at the entry and none of the
runtime's, the `Vec`'s blocks handed out during the call, the trees off the stack.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Counted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The frame's byte at offset `o`. -/
abbrev frAt (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o

/-- The slices the closure concatenates: the prefix, the counter, the suffix. -/
def slices (pre suf : List FormRs) (fc : FormRs) : List (List FormRs) := [pre, [fc], suf]

/-- The forms of the first `j` slices. -/
def done (pre suf : List FormRs) (fc : FormRs) (j : Nat) : List FormRs := ((slices pre suf fc).take j).flatten

section
variable [Kraken.Labels]

/-- **Before a pass**, the forms `fs` in the result: the direction flag clear, the counter's tree as at the entry,
the ghosts `fx` at their values, the runtime at some `σ`, the `Vec` at the frame's offset 16 (`Built`). -/
def Inv (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (tc : Option Node) (fx : List (Nat × BitVec 64))
    (fs : List FormRs) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ KeptXs (formBlocks tc) m0 d ∧ (∀ q ∈ fx, g q.1 = q.2) ∧
    ∃ σ sh, RtOk rt σ0 m0 σ d ∧ Built σ0 m0 σ d (frAt m0 16) fs sh

end

section
variable {σ0 σ : RtState} {m0 d d' : MachineData} {a : BitVec 64} {fs : List FormRs} {sh : FormsShape}

/-- **The result across writes** that miss the `Vec` and its blocks and keep data memory. -/
theorem Built.frame (hB : Built σ0 m0 σ d a fs sh) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (ha : ∀ i < 24, ¬R (a + BitVec.ofNat 64 i))
    (hb : ∀ x ∈ sh.blocks, ∀ i < x.2, ¬R (x.1 + BitVec.ofNat 64 i)) : Built σ0 m0 σ d' a fs sh :=
  ⟨hB.1.move (fun i hi => hs _ (ha i hi)) (fun p hp => by
      obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases hp
      exact hs _ (hb x hx i hi)),
    hB.2.1, hB.2.2.1, fun x hx => (hB.2.2.2.1 x hx).kept hk, hB.2.2.2.2⟩

end

section
variable [Host] {rt : Runtime} {S S' H : Nat} {σ0 σ : RtState} {tc : Option Node} {m0 d1 : MachineData}
  {fs fs2 : List FormRs} {ts2 : List (Option Node)} {hs : List Nat} {sh : FormsShape}

/-- A range off the entry's stack is off a callee's below the frame. -/
theorem apart_callee (hC : Ctx 144 S (formBlocks tc) σ0 m0) (hSr : S' + 144 ≤ S) {b : BitVec 64} {n : Nat}
    (h : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 144 - BitVec.ofNat 64 S') (S' + 8) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  unfold Apart at h ⊢
  rw [rsp_sub hS0] at h
  rw [rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
  omega

/-- A range off the entry's stack is apart from the `Vec` on the frame. -/
theorem apart_vec (hC : Ctx 144 S (formBlocks tc) σ0 m0) {b : BitVec 64} {n : Nat}
    (h : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) : Apart (frAt m0 16) 24 b n := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  unfold Apart at h ⊢
  rw [rsp_sub hS0] at h
  rw [frame_toNat hC (by omega)]
  omega

/-- A frame byte: on the stack, data memory at the entry and none of the runtime's. -/
theorem frame_byte (hC : Ctx 144 S (formBlocks tc) σ0 m0) {o i : Nat} (h : o + i < 152) :
    scratchRet m0 S (frAt m0 o + BitVec.ofNat 64 i) ∧
      (m0.dmem.get? (frAt m0 o + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (frAt m0 o + BitVec.ofNat 64 i) := by
  rw [frAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hin := frame_in hC (j := o + i) (by omega)
  exact ⟨frame_stack hC hin.1 hin.2, (frame_ok hC hin.1 hin.2).1, (frame_ok hC hin.1 hin.2).2.1⟩

/-- A frame range's address. -/
theorem frAt_toNat (hC : Ctx 144 S (formBlocks tc) σ0 m0) {o : Nat} (h : o < 152) :
    (frAt m0 o).toNat = (rspOf m0).toNat - 144 + o :=
  frame_toNat hC h

/-- **A callee's stack byte**, entered at the frame's base: on the entry's stack, data memory then and none of
the runtime's. -/
theorem callee_byte (hC : Ctx 144 S (formBlocks tc) σ0 m0) (hSr : S' + 144 ≤ S)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 144) {i : Nat} (hi : i < S' + 8) :
    (m0.dmem.get? (rspOf d1 - BitVec.ofNat 64 S' + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (rspOf d1 - BitVec.ofNat 64 S' + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  refine stack_ok hC (callee_stack hC hSr hrsp ?_).1
  unfold scratchRet InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **`spec_extend`'s precondition at a pass**: RSP the frame's base, RDI the `Vec`, RSI and RDX the slice's ends;
the slice's forms `fs2`, their trees `ts2` (live at the entry, off its stack, pairwise apart) and heights `hs`;
a nonempty slice data memory at the entry, none of the runtime's, apart from the `Vec`, the callee's stack and
the trees. -/
theorem pass_pre (hC : Ctx 144 S (formBlocks tc) σ0 m0) (hL : LiveApart σ0 m0.dmem) (hSr : S' + 144 ≤ S)
    (h16 : (rspOf m0).toNat % 16 = 8) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 144)
    (hk0 : Kept m0.dmem d1.dmem) (hrt1 : RtOk rt σ0 m0 σ d1) (hdf : d1.df = false)
    (hB : Built σ0 m0 σ d1 (frAt m0 16) fs sh) (hrdi : reg d1 .rdi = frAt m0 16)
    (hrdx : reg d1 .rdx = off (reg d1 .rsi) (24 * fs2.length)) (hsl : FormSliceAt d1.dmem (reg d1 .rsi) fs2 ts2)
    (hhs : hs.length = fs2.length)
    (hhs' : ∀ i (h : i < hs.length), UsizeAt d1.dmem (off (reg d1 .rsi) (24 * i + 8)) hs[i] ∧ hs[i] ≤ H)
    (hq : fs2 ≠ [] → NoWrap (reg d1 .rsi) (24 * fs2.length) ∧
      (∀ i < 24 * fs2.length, (m0.dmem.get? (reg d1 .rsi + BitVec.ofNat 64 i)).isSome ∧
        ¬σ0.own (reg d1 .rsi + BitVec.ofNat 64 i)) ∧
      Apart (frAt m0 16) 24 (reg d1 .rsi) (24 * fs2.length) ∧
      Apart (reg d1 .rsi) (24 * fs2.length) (rspOf m0 - BitVec.ofNat 64 144 - BitVec.ofNat 64 S') (S' + 8) ∧
      ∀ x ∈ ts2.flatMap formBlocks, Apart (reg d1 .rsi) (24 * fs2.length) x.1 x.2)
    (htsL : ∀ x ∈ ts2.flatMap formBlocks, x ∈ σ0.live)
    (htsS : ∀ x ∈ ts2.flatMap formBlocks, Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
    (htspw : (ts2.flatMap formBlocks).Pairwise (fun x y => Apart x.1 x.2 y.1 y.2)) :
    SpecExtendPre rt S' H σ sh.buf fs.length fs2 ts2 hs d1 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  obtain ⟨⟨hvec, hlen, -⟩, hcap, hsw, hnb, hpw⟩ := hB
  have hlo := rsp_sub (x := rspOf m0) (n := 144) (by omega)
  -- the trees: live at the entry, so data memory then, none of the runtime's
  have htsM : ∀ x ∈ ts2.flatMap formBlocks, Mapped m0.dmem x.1 x.2 ∧ NoWrap x.1 x.2 :=
    fun x hx => ⟨(hL.2.2 x (htsL x hx)).1, (hL.2.2 x (htsL x hx)).2.1⟩
  have htsF : ∀ x ∈ ts2.flatMap formBlocks, ∀ i < x.2, (m0.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (x.1 + BitVec.ofNat 64 i) := fun x hx i hi => ⟨(htsM x hx).1 i hi, hL.1 x (htsL x hx) i hi⟩
  have htsP : ∀ x ∈ ts2.flatMap formBlocks, 0 < x.2 := fun x hx => by
    obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
    exact formBlocks_pos x ht
  have hbuf : ∀ x ∈ sh.buf.block 24, x ∈ sh.blocks := fun x hx => List.mem_append_left _ hx
  have hbufP : ∀ x ∈ sh.buf.block 24, 0 < x.2 := Buf.block_pos (by decide)
  -- the callee's stack
  have hstk : (rspOf d1 - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - 144 - S' := by
    rw [hrsp, rsp_sub (by rw [hlo]; omega), hlo]
  have hfr16 := frAt_toNat hC (o := 16) (by omega)
  -- a block handed out during the call is apart from a range of data memory at the entry none of the runtime's
  have hnew : ∀ x ∈ sh.buf.block 24, ∀ {b : BitVec 64} {n : Nat}, 0 < n →
      (∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i)) →
      Apart x.1 x.2 b n := fun x hx _ _ hn he =>
    LayoutTables.apart_of_new (hbufP x hx) (fun i hi => ((hnb x (hbuf x hx)).2.2 i hi).1) hn he
  -- the base: the callee's stack, the buffer, the trees
  have hD0 : Statement.TranscriptTier.Disjoint
      (stackRegion d1 S' :: (sh.buf.block 24 ++ ts2.flatMap formBlocks)) := by
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · show (rspOf d1 - BitVec.ofNat 64 S').toNat + (S' + 8) ≤ 2 ^ 64
        rw [hstk]
        omega
      · rcases List.mem_append.mp hr with hr | hr
        · exact (hnb r (hbuf r hr)).2.1
        · exact (htsM r hr).2
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_append.mpr ⟨?_, htspw, fun x hx y hy => ?_⟩⟩
      · rcases List.mem_append.mp hy with hy | hy
        · exact Or.symm (hnew y hy (show 0 < S' + 8 by omega) fun i hi => callee_byte hC hSr hrsp hi)
        · have := htsS y hy
          unfold Apart at this ⊢
          simp only [stackRegion]
          rw [hstk]
          rw [rsp_sub hS0] at this
          omega
      · exact (List.pairwise_append.mp hpw).1
      · exact hnew x hx (htsP y hy) (htsF y hy)
  -- the `Vec` on the frame
  have hvF : ∀ i < 24, scratchRet m0 S (frAt m0 16 + BitVec.ofNat 64 i) ∧
      (m0.dmem.get? (frAt m0 16 + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (frAt m0 16 + BitVec.ofNat 64 i) :=
    fun i hi => frame_byte hC (by omega)
  have hvS : Apart (frAt m0 16) 24 (rspOf d1 - BitVec.ofNat 64 S') (S' + 8) := by
    unfold Apart
    rw [hfr16, hstk]
    omega
  have hvT : ∀ x ∈ ts2.flatMap formBlocks, Apart (frAt m0 16) 24 x.1 x.2 := fun x hx => by
    have := htsS x hx
    unfold Apart at this ⊢
    rw [rsp_sub hS0] at this
    rw [hfr16]
    omega
  have hvB : ∀ x ∈ sh.buf.block 24, Apart (frAt m0 16) 24 x.1 x.2 := fun x hx =>
    Or.symm (hnew x hx (by omega) fun i hi => (hvF i hi).2)
  have hvnw : NoWrap (frAt m0 16) 24 := by unfold NoWrap; rw [hfr16]; omega
  refine ⟨callee_rtPre hC (by omega) hrsp hk0 hrt1, hdf, by rw [hrsp, hlo]; omega, by rw [hrdi]; exact hvec,
    hcap, hrdx, hsl, hhs, hhs', fun x hx => ?_, ?_, ?_, ?_⟩
  · -- the blocks are live
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨hsw.mem_iff.mpr (List.mem_append_left _ (hbuf x hx)), (hnb x (hbuf x hx)).1, (hnb x (hbuf x hx)).2.1⟩
    · exact ⟨hsw.mem_iff.mpr (List.mem_append_right _ (htsL x hx)), fun i hi => hk0 _ ((htsM x hx).1 i hi), (htsM x hx).2⟩
  · -- none of the runtime's
    intro a ha
    obtain ⟨r, hr, i, hi, rfl⟩ := InRegions.cases ha
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [hrdi]
      exact fun ho => (hrt1.2 _ ho).elim (hvF i hi).2.2 fun hu => by
        have := (hvF i hi).2.1
        unfold Unm at hu
        rw [Option.isNone_iff_eq_none.mp hu] at this
        cases this
    · split at hr
      · cases hr
      · rename_i hne
        simp only [List.mem_singleton] at hr
        subst hr
        have hf := (hq hne).2.1 i hi
        exact fun ho => (hrt1.2 _ ho).elim hf.2 fun hu => by
          have := hf.1
          unfold Unm at hu
          rw [Option.isNone_iff_eq_none.mp hu] at this
          cases this
  · -- the `Vec` is none of the GOT slots
    intro l hl i hi hin
    rw [hrdi, inRange_iff hvnw, hfr16] at hin
    exact hC.got l hl i hi (frame_stack hC (by omega) (by omega))
  · -- pairwise apart
    rw [hrdi]
    by_cases hne : fs2 = []
    · simp only [hne, ↓reduceIte]
      show Statement.TranscriptTier.Disjoint
        ((frAt m0 16, 24) :: stackRegion d1 S' :: (sh.buf.block 24 ++ ts2.flatMap formBlocks))
      refine ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, hD0.2⟩⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hvnw
        · exact hD0.1 r hr
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hvS
        · rcases List.mem_append.mp hy with hy | hy
          · exact hvB y hy
          · exact hvT y hy
    · obtain ⟨hqnw, hqF, hqv, hqS, hqT⟩ := hq hne
      have hqP : 0 < 24 * fs2.length := by
        have := List.length_pos_of_ne_nil hne
        omega
      simp only [hne, ↓reduceIte]
      show Statement.TranscriptTier.Disjoint ((frAt m0 16, 24) :: (reg d1 .rsi, 24 * fs2.length) ::
        stackRegion d1 S' :: (sh.buf.block 24 ++ ts2.flatMap formBlocks))
      refine ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_cons.mpr
        ⟨fun y hy => ?_, hD0.2⟩⟩⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hvnw
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hqnw
        · exact hD0.1 r hr
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hqv
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hvS
        · rcases List.mem_append.mp hy with hy | hy
          · exact hvB y hy
          · exact hvT y hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · show Apart _ _ (rspOf d1 - BitVec.ofNat 64 S') (S' + 8)
          rw [hrsp]
          exact hqS
        · rcases List.mem_append.mp hy with hy | hy
          · exact Or.symm (hnew y hy hqP hqF)
          · exact hqT y hy

end

end

end ProverAsm.Bus.X64.LayoutTables.Counted
