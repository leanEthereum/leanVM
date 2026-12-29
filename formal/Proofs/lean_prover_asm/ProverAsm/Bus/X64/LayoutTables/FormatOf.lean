module

public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Runtime.X64.Fmt.Spec
import ProverAsm.Bus.X64.Kit
import ProverAsm.Model.Shim.Basic
import Common.ByteArray
import ProverAsm.Heavy

/-!
# The `format!` calls of `tables`, from the contract of `format_inner`

`formatSpecI_of_inner`: `FormatSpecI` is an instance of `FormatInnerSpec`, the contract of `format_inner` for each
template without options. `formatSpecI_spec`: `FormatSpecI` from the placed code of `format_inner` and its callees.
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open ProverAsm.Model.Layout.Verifier (displayUsize)

public section

/-- The byte `q` of a range, as its base and an offset. -/
private theorem range_offset {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-! ## The strings -/

theorem utf8_append (a b : String) : (a ++ b).toUTF8.toList = a.toUTF8.toList ++ b.toUTF8.toList := by
  simp only [ProverAsm.Model.Shim.ByteArray.toList_eq, String.toUTF8_eq_toByteArray, String.toByteArray_append,
    ByteArray.data_append, Array.toList_append]

theorem utf8_length (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := String.length_toList_toUTF8 s

theorem utf8_line : "_".toUTF8.toList = [0x5f] := by decide +kernel

/-! ## The template and the arguments -/

/-- The pieces of a shape's template. -/
@[expose] def FmtShape.pieces : FmtShape → List FmtPiece
  | .pair _ => [.arg, .lit [0x5f], .arg]
  | .lit p => [.lit p.toUTF8.toList, .arg]

/-- The texts of a shape's arguments. -/
@[expose] def FmtShape.texts (n : Nat) : FmtShape → List (List UInt8)
  | .pair s => [s.toUTF8.toList, (displayUsize n).toUTF8.toList]
  | .lit _ => [(displayUsize n).toUTF8.toList]

theorem pieces_ok {sh : FmtShape} (h : sh.Ok) : ∀ p ∈ sh.pieces, p.ok = true := by
  cases sh with
  | pair s => simp [FmtShape.pieces, FmtPiece.ok]
  | lit p =>
    obtain ⟨h1, h2⟩ := h
    intro q hq
    simp only [FmtShape.pieces, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp only [FmtPiece.ok, utf8_length, decide_eq_true_eq]
      omega
    · rfl

theorem template_eq (sh : FmtShape) : fmtTemplate sh.pieces = sh.template := by
  cases sh with
  | pair s => rfl
  | lit p =>
    simp only [FmtShape.pieces, fmtTemplate, FmtShape.template, utf8_length]
    rfl

theorem template_short {sh : FmtShape} (h : sh.Ok) : sh.template.length < 2 ^ 62 := by
  cases sh with
  | pair s => exact (by decide : fmtPairTemplate.length < 2 ^ 62)
  | lit p =>
    have := h.2
    simp only [FmtShape.template, List.cons_append, List.length_cons, List.length_append, utf8_length, List.length_nil]
    omega

theorem text_eq (sh : FmtShape) (n : Nat) : fmtText sh.pieces (sh.texts n) = (sh.result n).toUTF8.toList := by
  cases sh with
  | pair s =>
    simp only [FmtShape.pieces, FmtShape.texts, fmtText, FmtShape.result, utf8_append, utf8_line, List.append_nil,
      List.append_assoc]
  | lit p => simp only [FmtShape.pieces, FmtShape.texts, fmtText, FmtShape.result, utf8_append, List.append_nil]

/-! ## The regions -/

/-- What the code reads of `r`: data memory, none of the runtime's, off the stack and not the result's. -/
theorem reads_ok {σ : RtState} {m : MachineData} {S : Nat} {r : BitVec 64 × Nat} (hS : StackOk m S)
    (ho : NoWrap (reg m .rdi) 24) (hm : Mapped m.dmem r.1 r.2) (h : OffStack m S r.1 r.2 ∧
      (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ Apart (reg m .rdi) 24 r.1 r.2) :
    Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ InRange (reg m .rdi) 24 (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hw, hs⟩, hown, ha⟩ := h
  have h1 := hS.1
  have h2 := hS.2.1
  have e : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
    have := (rspOf m).isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨hm, hw, fun i hi ↦ ⟨hown i hi, fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  all_goals
    have hb := (NativeRustcX64.Sym.inRange_iff hw).mp (NativeRustcX64.Sym.Cfg.inRange_base_add hi)
    unfold Apart at hs ha
    unfold NoWrap at ho
  · unfold scratchRet at hx
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
    omega
  · rw [NativeRustcX64.Sym.inRange_iff ho] at hx
    omega

theorem mapped_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) : Mapped d a bs.length :=
  fun i hi ↦ by rw [h i hi]; rfl

/-! ## The contract -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sh : FmtShape} {n : Nat} {m : MachineData}

/-- **The precondition of a call of `tables`** is one of `format_inner`. -/
theorem formatInnerPre_of_shape (h : FormatPreI rt S σ sh n m) :
    ∃ args, FormatInnerPre rt S σ sh.pieces args (sh.texts n) m := by
  obtain ⟨reads, hok, hrt, hdf, ht, ha, hmo, ⟨hreg, -⟩, hr, hev, hc, hcr⟩ := h
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := hreg _ (List.mem_singleton_self _)
  have hout : Mapped m.dmem (reg m .rdi) 24 ∧ NoWrap (reg m .rdi) 24 ∧
      (∀ p, InRange (reg m .rdi) 24 p → ¬ σ.own p) ∧ GotApart (reg m .rdi) 24 ∧
      Apart (reg m .rdi) 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) := ⟨hmo, o1, fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hp
    exact o3 i hi, o4, o2⟩
  have rd := fun {r : BitVec 64 × Nat} hm h ↦ reads_ok (σ := σ) (r := r) hrt.1 o1 hm h
  have hcs : ∀ r ∈ fmtConstRegions, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2,
      ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧
        ¬ InRange (reg m .rdi) 24 (r.1 + BitVec.ofNat 64 i) := fun r h ↦ rd (hcr r h).1 (hcr r h).2
  have htp := rd (mapped_bytes ht) (hr _ List.mem_cons_self)
  have uw : ∀ {a : BitVec 64} {x : Nat}, UsizeAt m.dmem a x → ProverAsm.Runtime.WordAt m.dmem a 8 x := wordAt_of_usizeAt
  have two : ∀ {a : BitVec 64} {k : Nat}, Mapped m.dmem a k → Mapped m.dmem (off a k) 8 → Mapped m.dmem a (k + 8) :=
    fun {a k} h1 h2 i hi ↦ by
      by_cases hk : i < k
      · exact h1 i hk
      · have := h2 (i - k) (by omega)
        rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show k + (i - k) = i by omega] at this
  have nv : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  cases sh with
  | pair s =>
    obtain ⟨ps, q, pn, rfl, a0, a1, a2, a3, p0, p1, hq, hn⟩ := ha
    refine ⟨[.str ps.toNat q.toNat s.utf8ByteSize, .usize pn.toNat], hrt, hdf, hev, pieces_ok hok,
      by rw [template_eq]; exact template_short hok, rfl, by rw [template_eq]; exact ht,
      ⟨uw a0, ⟨_, List.mem_cons_self, uw a1⟩, ⟨by rw [nv]; exact uw p0, by rw [nv]; exact uw p1, utf8_length s,
        by rw [nv]; exact hq⟩, uw a2, ⟨_, List.mem_cons_self, ?_⟩, ⟨n, by rw [nv]; exact uw hn, rfl⟩, trivial⟩, hc,
        hout,
      fun r hm ↦ ?_⟩
    · have := uw a3
      rwa [show reg m .rdx + 16#64 + 8#64 = off (reg m .rdx) 24 by rw [BitVec.add_assoc]; rfl]
    · rw [template_eq] at hm
      simp only [List.flatMap_cons, List.flatMap_nil, FmtArg.reads, nv, List.mem_cons, List.mem_append,
          List.not_mem_nil,
        or_false, List.length_cons, List.length_nil] at hm
      rcases hm with rfl | rfl | ((rfl | rfl) | rfl) | hm
      · exact htp
      · exact rd (two (k := 24) (two (k := 16) (two (k := 8) (uw a0).1 (uw a1).1) (uw a2).1) (uw a3).1)
          (hr _ (by simp))
      · exact rd (two (k := 8) (uw p0).1 (uw p1).1) (hr _ (by simp))
      · exact rd (by have := mapped_bytes hq; rwa [utf8_length] at this) (hr _ (by simp))
      · exact rd (uw hn).1 (hr _ (by simp))
      · exact hcs r hm
  | lit p =>
    obtain ⟨pn, rfl, a0, a1, hn⟩ := ha
    refine ⟨[.usize pn.toNat], hrt, hdf, hev, pieces_ok hok, by rw [template_eq]; exact template_short hok, rfl,
      by rw [template_eq]; exact ht,
      ⟨uw a0, ⟨_, List.mem_cons_self, uw a1⟩, ⟨n, by rw [nv]; exact uw hn, rfl⟩, trivial⟩, hc, hout, fun r hm ↦ ?_⟩
    rw [template_eq] at hm
    simp only [List.flatMap_cons, List.flatMap_nil, FmtArg.reads, nv, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false, List.length_cons, List.length_nil] at hm
    rcases hm with rfl | rfl | rfl | hm
    · exact htp
    · exact rd (two (k := 8) (uw a0).1 (uw a1).1) (hr _ (by simp))
    · exact rd (uw hn).1 (hr _ (by simp))
    · exact hcs r hm

/-- **The postcondition**, the hole left alone among it. -/
theorem formatPostI_of_inner {m' : MachineData} (h : FormatInnerPost rt S σ (fmtText sh.pieces (sh.texts n)) m m') :
    FormatPostI rt S σ sh n m m' := by
  obtain ⟨hdf, σ', eb, cap, ptr, hpost, hno, ⟨c0, c8, c16, hle, h63, hp0, hb⟩, heb, hl, hh, hk⟩ := h
  rw [text_eq] at c16 hle hb
  rw [utf8_length] at c16 hle
  have hblk : (Buf.mk cap ptr).block 1 = eb := by
    rcases heb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [Buf.block, h1, h2]
    · simp [Buf.block, h1, h2]
  have u0 : UsizeAt m'.dmem (reg m .rdi) cap := usizeAt_of_wordAt c0 (by omega)
  have u16 : UsizeAt m'.dmem (off (reg m .rdi) 16) (sh.result n).utf8ByteSize := usizeAt_of_wordAt c16 (by omega)
  refine ⟨σ', ⟨cap, ptr⟩, hpost, ⟨u0, usizeAt_of_wordAt c8 ptr.isLt, u16, hle, h63, hp0, hb⟩, ?_, fun p ⟨r, hr,
      hp⟩ ↦ ?_, hdf, hk⟩
  · rw [hblk]
    refine ⟨hh, ?_, by rw [hl]⟩
    rcases heb with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .nil
    · exact List.pairwise_singleton _ _
  · obtain rfl := List.mem_singleton.mp hr
    exact hno p hp

end

section
variable [Host] {rt : Runtime} {S S0 Sr : Nat}

/-- **`FormatSpecI`** from the contract of `format_inner`. -/
theorem formatSpecI_of_inner (h : FormatInnerSpec rt S0) (hle : S0 ≤ S) : FormatSpecI rt S := fun σ sh n m hm ↦ by
  obtain ⟨args, hp⟩ := formatInnerPre_of_shape hm
  exact (h.up hle σ _ args _ m hp).mono fun _ hs ↦ hs.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, formatPostI_of_inner h3⟩)
    ProverX64V3Clmul.Shim.atStop_of_atAllocFailure

/-- **`FormatSpecI` from the code.** Open: the placement of `format_inner` and its callees (`FmtPlaced`), the contracts
of `malloc`, `realloc` and `memcpy`, and the stack. -/
theorem formatSpecI_spec (hp : ProverAsm.Runtime.X64.Fmt.FmtPlaced) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hcpy : MemcpySpec Sr) (hS : Sr + 400 ≤ S) (hS' : 416 ≤ S) : FormatSpecI rt S :=
  formatSpecI_of_inner (ProverAsm.Runtime.X64.Fmt.formatInner_spec hp hmal hre hcpy hS hS') (Nat.le_refl _)

end

end

#guard_axioms formatSpecI_of_inner
#guard_axioms formatSpecI_spec

end ProverAsm.Bus.X64.LayoutTables
