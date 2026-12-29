module

public import ProverAsm.Bus.X64.LayoutTables.Counted.Built

/-!
# A `Vec<Form>` on a frame, extended by `spec_extend`

A function with a frame of `F` bytes below its return address builds a `Vec<Form>` at the frame's offset `o`
(`vecAt`) and extends it by `spec_extend` from a leaf whose RSP is the frame's base. `spec_extend`'s
precondition there (`ext_pre`), and its effect on the cut's regions (`ext_eff_rt`): it writes the `Vec`, the old
buffer, the runtime's memory, its stack and what was unmapped. `counted`'s closure and `concat` are instances.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Term

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Counted
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The frame's byte at offset `o`, the frame `F` bytes below the entry's RSP. -/
abbrev vecAt (m0 : MachineData) (F o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o

section
variable [Host] {k : Nat} {rt : Runtime} {S S' H F N o : Nat} {W : List Nat} {xs : List (BitVec 64 × Nat)}
  {σ0 σ : RtState} {m0 d1 : MachineData} {fs fs2 : List FormRs} {ts2 : List (Option Node)} {hs : List Nat}
  {sh : FormsShape}

/-- A frame byte: on the stack, data memory at the entry and none of the runtime's. -/
theorem frame_byte' (hC : Ctx F S xs σ0 m0) {o i : Nat} (h : o + i < F + 8) :
    scratchRet m0 S (vecAt m0 F o + BitVec.ofNat 64 i) ∧
      (m0.dmem.get? (vecAt m0 F o + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (vecAt m0 F o + BitVec.ofNat 64 i) := by
  rw [vecAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hin := frame_in hC (j := o + i) h
  exact ⟨frame_stack hC hin.1 hin.2, (frame_ok hC hin.1 hin.2).1, (frame_ok hC hin.1 hin.2).2.1⟩

/-- A byte of the `Vec` on the frame. -/
theorem vec_byte' (hC : Ctx F S xs σ0 m0) (ho : o + 24 ≤ F + 8) {a : BitVec 64} (h : InRange (vecAt m0 F o) 24 a) :
    scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  have hfr := frame_toNat hC (F := F) (j := o) (by omega)
  rw [inRange_iff (by rw [hfr]; omega), hfr] at h
  have hin := frame_in hC (j := 0) (by omega)
  refine ⟨frame_stack hC (by omega) (by omega), (frame_ok hC (by omega) (by omega)).1,
    (frame_ok hC (by omega) (by omega)).2.1⟩

/-- **A callee's stack byte**, entered at the frame's base: on the entry's stack, data memory then and none of
the runtime's. -/
theorem callee_byte' (hC : Ctx F S xs σ0 m0) (hSr : S' + F ≤ S)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) {i : Nat} (hi : i < S' + 8) :
    (m0.dmem.get? (rspOf d1 - BitVec.ofNat 64 S' + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (rspOf d1 - BitVec.ofNat 64 S' + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  refine stack_ok hC (callee_stack hC hSr hrsp ?_).1
  unfold scratchRet InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **`spec_extend`'s precondition**, from what its callee needs (`hcall`) and the bytes kept (`hkeep`), entered at
the frame's base: RDI the `Vec` at the frame's offset `o`
(`Built`), RSI and RDX the slice's ends; the slice's forms `fs2`, their trees `ts2` (live at the entry, off its
stack, pairwise apart) and heights `hs`; a nonempty slice data memory at the entry, none of the runtime's, apart
from the `Vec`, the callee's stack and the trees. -/
theorem ext_pre_of (hC : Ctx F S xs σ0 m0) (hL : LiveApart σ0 m0.dmem) (hSr : S' + F ≤ S) (h8 : 8 ≤ o)
    (ho : o + 24 ≤ F) (h16 : (rspOf m0).toNat % 16 = 8) (hF16 : F % 16 = 0)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    (hcall : RtPre rt S' σ d1) (hkeep : ∀ a, (m0.dmem.get? a).isSome → ¬σ0.own a → (d1.dmem.get? a).isSome)
    (hrt1 : RtOk rt σ0 m0 σ d1) (hdf : d1.df = false)
    (hB : Built σ0 m0 σ d1 (vecAt m0 F o) fs sh) (hrdi : reg d1 .rdi = vecAt m0 F o)
    (hrdx : reg d1 .rdx = off (reg d1 .rsi) (24 * fs2.length)) (hsl : FormSliceAt d1.dmem (reg d1 .rsi) fs2 ts2)
    (hhs : hs.length = fs2.length)
    (hhs' : ∀ i (h : i < hs.length), UsizeAt d1.dmem (off (reg d1 .rsi) (24 * i + 8)) hs[i] ∧ hs[i] ≤ H)
    (hq : fs2 ≠ [] → NoWrap (reg d1 .rsi) (24 * fs2.length) ∧
      (∀ i < 24 * fs2.length, (m0.dmem.get? (reg d1 .rsi + BitVec.ofNat 64 i)).isSome ∧
        ¬σ0.own (reg d1 .rsi + BitVec.ofNat 64 i)) ∧
      Apart (vecAt m0 F o) 24 (reg d1 .rsi) (24 * fs2.length) ∧
      Apart (reg d1 .rsi) (24 * fs2.length) (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 S') (S' + 8) ∧
      ∀ x ∈ ts2.flatMap formBlocks, Apart (reg d1 .rsi) (24 * fs2.length) x.1 x.2)
    (htsL : ∀ x ∈ ts2.flatMap formBlocks, x ∈ σ0.live)
    (htsS : ∀ x ∈ ts2.flatMap formBlocks, Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
    (htspw : (ts2.flatMap formBlocks).Pairwise (fun x y => Apart x.1 x.2 y.1 y.2)) :
    SpecExtendPre rt S' H σ sh.buf fs.length fs2 ts2 hs d1 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  obtain ⟨⟨hvec, hlen, -⟩, hcap, hsw, hnb, hpw⟩ := hB
  have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have htsM : ∀ x ∈ ts2.flatMap formBlocks, Mapped m0.dmem x.1 x.2 ∧ NoWrap x.1 x.2 :=
    fun x hx => ⟨(hL.2.2 x (htsL x hx)).1, (hL.2.2 x (htsL x hx)).2.1⟩
  have htsF : ∀ x ∈ ts2.flatMap formBlocks, ∀ i < x.2, (m0.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (x.1 + BitVec.ofNat 64 i) := fun x hx i hi => ⟨(htsM x hx).1 i hi, hL.1 x (htsL x hx) i hi⟩
  have htsP : ∀ x ∈ ts2.flatMap formBlocks, 0 < x.2 := fun x hx => by
    obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
    exact formBlocks_pos x ht
  have hbuf : ∀ x ∈ sh.buf.block 24, x ∈ sh.blocks := fun x hx => List.mem_append_left _ hx
  have hbufP : ∀ x ∈ sh.buf.block 24, 0 < x.2 := Buf.block_pos (by decide)
  have hstk : (rspOf d1 - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - F - S' := by
    rw [hrsp, rsp_sub (by rw [hlo]; omega), hlo]
  have hfrO : (vecAt m0 F o).toNat = (rspOf m0).toNat - F + o := frame_toNat hC (by omega)
  have hnew : ∀ x ∈ sh.buf.block 24, ∀ {b : BitVec 64} {n : Nat}, 0 < n →
      (∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i)) →
      Apart x.1 x.2 b n := fun x hx _ _ hn he =>
    LayoutTables.apart_of_new (hbufP x hx) (fun i hi => ((hnb x (hbuf x hx)).2.2 i hi).1) hn he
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
        · exact Or.symm (hnew y hy (show 0 < S' + 8 by omega) fun i hi => callee_byte' hC hSr hrsp hi)
        · have := htsS y hy
          unfold Apart at this ⊢
          simp only [stackRegion]
          rw [hstk]
          rw [rsp_sub hS0] at this
          omega
      · exact (List.pairwise_append.mp hpw).1
      · exact hnew x hx (htsP y hy) (htsF y hy)
  have hvF : ∀ i < 24, scratchRet m0 S (vecAt m0 F o + BitVec.ofNat 64 i) ∧
      (m0.dmem.get? (vecAt m0 F o + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (vecAt m0 F o + BitVec.ofNat 64 i) :=
    fun i hi => frame_byte' hC (by omega)
  have hvS : Apart (vecAt m0 F o) 24 (rspOf d1 - BitVec.ofNat 64 S') (S' + 8) := by
    unfold Apart
    rw [hfrO, hstk]
    omega
  have hvT : ∀ x ∈ ts2.flatMap formBlocks, Apart (vecAt m0 F o) 24 x.1 x.2 := fun x hx => by
    have := htsS x hx
    unfold Apart at this ⊢
    rw [rsp_sub hS0] at this
    rw [hfrO]
    omega
  have hvB : ∀ x ∈ sh.buf.block 24, Apart (vecAt m0 F o) 24 x.1 x.2 := fun x hx =>
    Or.symm (hnew x hx (by omega) fun i hi => (hvF i hi).2)
  have hvnw : NoWrap (vecAt m0 F o) 24 := by unfold NoWrap; rw [hfrO]; omega
  refine ⟨hcall, hdf, by rw [hrsp, hlo]; omega, by rw [hrdi]; exact hvec,
    hcap, hrdx, hsl, hhs, hhs', fun x hx => ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact ⟨hsw.mem_iff.mpr (List.mem_append_left _ (hbuf x hx)), (hnb x (hbuf x hx)).1, (hnb x (hbuf x hx)).2.1⟩
    · exact ⟨hsw.mem_iff.mpr (List.mem_append_right _ (htsL x hx)), fun i hi => hkeep _ ((htsM x hx).1 i hi)
          (hL.1 x (htsL x hx) i hi),
        (htsM x hx).2⟩
  · intro a ha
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
  · intro l hl i hi hin
    rw [hrdi, inRange_iff hvnw, hfrO] at hin
    exact hC.got l hl i hi (frame_stack hC (by omega) (by omega))
  · rw [hrdi]
    by_cases hne : fs2 = []
    · simp only [hne, ↓reduceIte]
      show Statement.TranscriptTier.Disjoint
        ((vecAt m0 F o, 24) :: stackRegion d1 S' :: (sh.buf.block 24 ++ ts2.flatMap formBlocks))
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
      show Statement.TranscriptTier.Disjoint ((vecAt m0 F o, 24) :: (reg d1 .rsi, 24 * fs2.length) ::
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

/-- **`spec_extend`'s precondition**, entered at the frame's base: RDI the `Vec` at the frame's offset `o`
(`Built`), RSI and RDX the slice's ends; the slice's forms `fs2`, their trees `ts2` (live at the entry, off its
stack, pairwise apart) and heights `hs`; a nonempty slice data memory at the entry, none of the runtime's, apart
from the `Vec`, the callee's stack and the trees. -/
theorem ext_pre (hC : Ctx F S xs σ0 m0) (hL : LiveApart σ0 m0.dmem) (hSr : S' + F ≤ S) (h8 : 8 ≤ o)
    (ho : o + 24 ≤ F) (h16 : (rspOf m0).toNat % 16 = 8) (hF16 : F % 16 = 0)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    (hk0 : Kept m0.dmem d1.dmem) (hrt1 : RtOk rt σ0 m0 σ d1) (hdf : d1.df = false)
    (hB : Built σ0 m0 σ d1 (vecAt m0 F o) fs sh) (hrdi : reg d1 .rdi = vecAt m0 F o)
    (hrdx : reg d1 .rdx = off (reg d1 .rsi) (24 * fs2.length)) (hsl : FormSliceAt d1.dmem (reg d1 .rsi) fs2 ts2)
    (hhs : hs.length = fs2.length)
    (hhs' : ∀ i (h : i < hs.length), UsizeAt d1.dmem (off (reg d1 .rsi) (24 * i + 8)) hs[i] ∧ hs[i] ≤ H)
    (hq : fs2 ≠ [] → NoWrap (reg d1 .rsi) (24 * fs2.length) ∧
      (∀ i < 24 * fs2.length, (m0.dmem.get? (reg d1 .rsi + BitVec.ofNat 64 i)).isSome ∧
        ¬σ0.own (reg d1 .rsi + BitVec.ofNat 64 i)) ∧
      Apart (vecAt m0 F o) 24 (reg d1 .rsi) (24 * fs2.length) ∧
      Apart (reg d1 .rsi) (24 * fs2.length) (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 S') (S' + 8) ∧
      ∀ x ∈ ts2.flatMap formBlocks, Apart (reg d1 .rsi) (24 * fs2.length) x.1 x.2)
    (htsL : ∀ x ∈ ts2.flatMap formBlocks, x ∈ σ0.live)
    (htsS : ∀ x ∈ ts2.flatMap formBlocks, Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
    (htspw : (ts2.flatMap formBlocks).Pairwise (fun x y => Apart x.1 x.2 y.1 y.2)) :
    SpecExtendPre rt S' H σ sh.buf fs.length fs2 ts2 hs d1 :=
  ext_pre_of hC hL hSr h8 ho h16 hF16 hrsp (callee_rtPre hC (by omega) hrsp hk0 hrt1)
      (fun a h _ => hk0 a h) hrt1 hdf hB hrdi hrdx hsl hhs hhs' hq htsL htsS htspw

/-- `ext_pre` in a function that states what it keeps with `rtRel`.

**`spec_extend`'s precondition**, entered at the frame's base: RDI the `Vec` at the frame's offset `o`
(`Built`), RSI and RDX the slice's ends; the slice's forms `fs2`, their trees `ts2` (live at the entry, off its
stack, pairwise apart) and heights `hs`; a nonempty slice data memory at the entry, none of the runtime's, apart
from the `Vec`, the callee's stack and the trees. -/
theorem ext_pre_rt (hC : Ctx F S xs σ0 m0) (hL : LiveApart σ0 m0.dmem) (hSr : S' + F ≤ S) (h8 : 8 ≤ o)
    (ho : o + 24 ≤ F) (h16 : (rspOf m0).toNat % 16 = 8) (hF16 : F % 16 = 0)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt1 : RtOk rt σ0 m0 σ d1) (hdf : d1.df = false)
    (hB : Built σ0 m0 σ d1 (vecAt m0 F o) fs sh) (hrdi : reg d1 .rdi = vecAt m0 F o)
    (hrdx : reg d1 .rdx = off (reg d1 .rsi) (24 * fs2.length)) (hsl : FormSliceAt d1.dmem (reg d1 .rsi) fs2 ts2)
    (hhs : hs.length = fs2.length)
    (hhs' : ∀ i (h : i < hs.length), UsizeAt d1.dmem (off (reg d1 .rsi) (24 * i + 8)) hs[i] ∧ hs[i] ≤ H)
    (hq : fs2 ≠ [] → NoWrap (reg d1 .rsi) (24 * fs2.length) ∧
      (∀ i < 24 * fs2.length, (m0.dmem.get? (reg d1 .rsi + BitVec.ofNat 64 i)).isSome ∧
        ¬σ0.own (reg d1 .rsi + BitVec.ofNat 64 i)) ∧
      Apart (vecAt m0 F o) 24 (reg d1 .rsi) (24 * fs2.length) ∧
      Apart (reg d1 .rsi) (24 * fs2.length) (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 S') (S' + 8) ∧
      ∀ x ∈ ts2.flatMap formBlocks, Apart (reg d1 .rsi) (24 * fs2.length) x.1 x.2)
    (htsL : ∀ x ∈ ts2.flatMap formBlocks, x ∈ σ0.live)
    (htsS : ∀ x ∈ ts2.flatMap formBlocks, Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
    (htspw : (ts2.flatMap formBlocks).Pairwise (fun x y => Apart x.1 x.2 y.1 y.2)) :
    SpecExtendPre rt S' H σ sh.buf fs.length fs2 ts2 hs d1 :=
  ext_pre_of hC hL hSr h8 ho h16 hF16 hrsp (callee_rtPre_rt hC (by omega) hrsp hk0 hrt1)
      (fun a h hn => hk0.getRt hn h) hrt1 hdf hB hrdi hrdx hsl hhs hhs' hq htsL htsS htspw

/-- **The effect of the call of `spec_extend`** on the cut's regions, in a function that states what it keeps with
`rtRel Rel` (`Rel` holds the runtime's memory at the
entry, `hRl0`, and lies in the outer memory, `hR`). -/
theorem ext_eff_rt {Rel : BitVec 64 → Prop} (hRl0 : ∀ a, σ0.own a → Rel a)
    (hR : ∀ a, Rel a → Out F xs σ0 S m0 a ∨ Unm m0 a) (hC : Ctx F S xs σ0 m0) (hSr : S' + F ≤ S) (ho : o + 24 ≤ F + 8)
        {c B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st (rtRel Rel)) (hstd : StdCut F N W xs σ0 S m0 c g)
    (hnoN : ∀ r, N ≤ r → (c.regions g)[r]? = none)
    {d1 d2 : MachineData} (hk1 : Kept st.data.dmem d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    {σ σ' : RtState} (hrt1 : RtOk rt σ0 m0 σ d1)
    (hnb : ∀ x ∈ sh.buf.block 24, NewBlk σ0 m0 σ d1 x.1 x.2)
    (hpost : RtPostGive rt S' σ σ' (fun a => InRange (vecAt m0 F o) 24 a ∨ InRegions (sh.buf.block 24) a)
      (InRegions (sh.buf.block 24)) d1 d2)
    {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (c.envAt k g st.data) (Out F xs σ0 S m0) m0 B g' p [(0, o, o + 24)]
      (fun a => σ.own a ∨ scratch d1 S' a ∨ InRegions (sh.buf.block 24) a ∨ (d1.dmem.get? a).isNone) d1 d2
      (rtRel Rel) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  refine CallEff.of_rt_give hpost (hA.kept.trans hk1) (fun a h => (hrt1.2 a h).imp_left (hRl0 a)) hR
    (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => ?_) (fun a h => ?_)
    (fun a h => ⟨h, ?_⟩)
    (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) fun r b n hr i hi h => ?_
  · rcases h with h | h
    · have hlo := rsp_sub (x := rspOf m0) (n := F) (by have := hC.hS; omega)
      have hfr := frame_toNat hC (F := F) (j := o) (by omega)
      rw [inRange_iff (by rw [hfr]; have := hC.hS; omega), hfr] at h
      exact .inl ⟨(0, o, o + 24), List.mem_singleton_self _, _, _, hstd.frame', by simp only [hlo]; omega,
        by simp only [hlo]; omega⟩
    · exact .inr h
  · obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases h
    exact ((hnb x hx).2.2 i hi).1.imp_left .inl
  · obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases h
    exact ((hnb x hx).2.2 i hi).1.imp_left (hRl0 _)
  · have hN : r < N := Classical.byContradiction fun hN => by
      have hr' : (c.regions g)[r]? = some (b, n) := hr
      rw [hnoN r (by omega)] at hr'
      cases hr'
    rcases h with h | h | h
    · exact reg0_not_own hC hstd hrt1 hN hr hi h
    · exact scratch_miss hC hSr hstd hrsp (fun r hN b n hr => by
        have hr' : (c.regions g)[r]? = some (b, n) := hr
        rw [hnoN r hN] at hr'
        cases hr') hr hi h
    · obtain ⟨x, hx, j, hj, he⟩ := InRegions.cases h
      obtain ⟨hm, hno⟩ := (reg0_ok hC hstd hN hr).2 i hi
      rw [he] at hm hno
      rcases ((hnb x hx).2.2 j hj).1 with h' | h'
      · exact hno h'
      · unfold Unm at h'
        rw [Option.isNone_iff_eq_none.mp h'] at hm
        cases hm

end

end

end ProverAsm.Bus.X64.LayoutTables.Term
