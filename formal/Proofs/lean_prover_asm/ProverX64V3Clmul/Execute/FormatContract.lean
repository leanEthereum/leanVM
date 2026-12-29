module

public import ProverX64V3Clmul.Shim.Spec
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Model.Layout.Verifier.Tables
import ProverAsm.Heavy

/-!
# `alloc::fmt::format::format_inner`: the one contract of `format!`

`format_inner(out, template, args)` (RDI, RSI, RDX) is the standard library's `format!`. Its contract
`FormatInnerSpec rt S` covers every template that the pinned compiler encodes without options (no width,
precision, flag or explicit index) over arguments of the types `&str`, `String`, `u32` and `usize`, which are
the ones that the prover's proofs meet: the call returns a new `String` holding the text (`fmtText`), or stops.

**Proved from the pinned code**, not assumed of the runtime: no conjunct of `ProverAsm.Runtime.Contracts` states it;
`formatInner_spec` (`ProverAsm/Runtime/X64/Fmt/Spec.lean`) gives it from `malloc`'s, `realloc`'s and `memcpy`'s
contracts and the placed code (`FmtPlaced`). The code is ingested (`Bridge/ProverX64V3Clmul/Code/Runtime/`:
`FormatInner`, `FmtWrite`, `StringWriteStr`, `ReserveAlloc`, `FmtPad`, `FmtStr*`, `FmtString`, `FmtUsize`,
`FmtU32`, `FmtPadIntegral`, `FmtWritePrefix`; `finish_growB7_` is `Isa/RawVecInnerFinishGrow`).

What the precondition says of the packed arguments, as the pinned code reads them:

- the template (`fmtTemplate`): a literal piece is its length, one byte below `0x80`, then its bytes; an
  argument is the byte `0xc0`; the end is the byte `0`;
- the arguments: 16 bytes each, the value's address and its formatter's (`FmtArgsAt`);
- RDX even. The pinned standard library marks a template without arguments by an odd RDX, twice its length plus
  one, and `format_inner` then copies RDX / 2 bytes from RSI (its first test is of RDX's low bit). The
  array is aligned to `8`, so a call with arguments has RDX even;
- the two constants of the program that the code reads (`FmtConstsAt`), facts of the linked image: the 100 pairs of
  decimal digits, and in `String`'s table of `fmt::Write` functions the word of `write_str`.

It asks neither the stack's alignment nor a bound on the text: the code needs no alignment, and a length past
`2^63` ends at `handle_error`, a stop.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverAsm.Model.Layout.Verifier (displayUsize)

@[expose] public section

/-- `alloc::fmt::format::format_inner`. -/
def fmtInnerLabel : Label := "_RNvNvNtCsgFX3jaOk65H_5alloc3fmt6format12format_inner"

/-! ## The two constants -/

/-- The table of decimal digits, `"000102…99"` (200 bytes). -/
def fmtDigitsLabel : Label := ".Lanon.0f363c1c2085502831f1e7e323c26323.194"

/-- The table's bytes: the two digits of each number below `100`. -/
def fmtDigits : List UInt8 :=
  (List.range 100).flatMap fun n ↦ [UInt8.ofNat (48 + n / 10), UInt8.ofNat (48 + n % 10)]

theorem fmtDigits_length : fmtDigits.length = 200 := by decide +kernel

/-- `String`'s table of `fmt::Write` functions: its drop glue, its size
`24` and alignment `8`, `write_str`, then `write_char` and `write_fmt`, which no covered template reaches. -/
def strWriteVtLabel : Label := ".Lanon.5b0891c04f682e9f79adc2d5f0bf2573.38"

/-- `<String as fmt::Write>::write_str`. -/
def writeStrLabel : Label :=
  "_RNvXsZ_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt5Write9write_str"

/-- `String`'s drop glue. -/
def stringDropLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCsgFX3jaOk65H_5alloc6string6StringEBF_"

/-- A label's address as the linker writes it: 8 bytes, little-endian. -/
def labelBytes [Kraken.Labels] (l : Label) : List UInt8 :=
  (List.range 8).map fun i ↦ UInt8.ofNat ((addrOf l).toNat / 256 ^ i)

/-- The first 32 bytes of `String`'s `fmt::Write` table. -/
def strWriteVtBytes [Kraken.Labels] : List UInt8 :=
  labelBytes stringDropLabel ++ [24, 0, 0, 0, 0, 0, 0, 0] ++ [8, 0, 0, 0, 0, 0, 0, 0] ++
    labelBytes writeStrLabel

theorem strWriteVtBytes_length [Kraken.Labels] : strWriteVtBytes.length = 32 := by
  simp [strWriteVtBytes, labelBytes]

/-- **The program's constants that `format_inner` reads**: the digits and the table's word of `write_str`. -/
def FmtConstsAt [Kraken.Labels] (d : DataMem) : Prop :=
  BytesAt d (addrOf fmtDigitsLabel) fmtDigits ∧
    WordAt d (addrOf strWriteVtLabel + 24#64) 8 (addrOf writeStrLabel).toNat

/-- The constants' regions. -/
def fmtConstRegions [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(addrOf fmtDigitsLabel, 200), (addrOf strWriteVtLabel, 32)]

/-- The constants, from their bytes. -/
theorem FmtConstsAt.of_bytes [Kraken.Labels] {d : DataMem}
    (h1 : BytesAt d (addrOf fmtDigitsLabel) fmtDigits)
    (h2 : BytesAt d (addrOf strWriteVtLabel) strWriteVtBytes) : FmtConstsAt d := by
  refine ⟨h1, wordAt_of_digits (addrOf writeStrLabel).isLt fun i hi ↦ ?_⟩
  have hl : 24 + i < strWriteVtBytes.length := by rw [strWriteVtBytes_length]; omega
  have hb : strWriteVtBytes[24 + i]? = some (UInt8.ofNat ((addrOf writeStrLabel).toNat / 256 ^ i)) := by
    have h24 : (labelBytes stringDropLabel ++ [24, 0, 0, 0, 0, 0, 0, 0] ++
        [8, 0, 0, 0, 0, 0, 0, 0]).length = 24 := by
      simp [labelBytes]
    unfold strWriteVtBytes
    rw [List.getElem?_append_right (by rw [h24]; omega), h24, Nat.add_sub_cancel_left]
    unfold labelBytes
    rw [List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [show addrOf strWriteVtLabel + 24#64 + BitVec.ofNat 64 i =
      addrOf strWriteVtLabel + BitVec.ofNat 64 (24 + i) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h2 _ hl, ← List.getElem?_eq_getElem hl, hb]

/-! ## The template -/

/-- A piece of a template without options: a literal's bytes, or the next argument. -/
inductive FmtPiece where
  | lit (bs : List UInt8)
  | arg

/-- A literal has 1 to 127 bytes: its length is one byte, neither the end's `0` nor `0x80` and above. -/
def FmtPiece.ok : FmtPiece → Bool
  | .lit bs => decide (0 < bs.length ∧ bs.length < 128)
  | .arg => true

/-- The template's bytes. -/
def fmtTemplate : List FmtPiece → List UInt8
  | [] => [0]
  | .lit bs :: ps => UInt8.ofNat bs.length :: (bs ++ fmtTemplate ps)
  | .arg :: ps => 0xc0 :: fmtTemplate ps

/-- The number of arguments a template takes. -/
def fmtArgCount : List FmtPiece → Nat
  | [] => 0
  | .lit _ :: ps => fmtArgCount ps
  | .arg :: ps => fmtArgCount ps + 1

/-- **The text**: the template's literals, each argument's text `ts` in its place. -/
def fmtText : List FmtPiece → List (List UInt8) → List UInt8
  | [], _ => []
  | .lit bs :: ps, ts => bs ++ fmtText ps ts
  | .arg :: ps, t :: ts => t ++ fmtText ps ts
  | .arg :: _, [] => []

/-! ## The arguments -/

/-- An argument: its type, its value's address `p` and, for the two string types, the text's address `q` and
its length `n`. -/
inductive FmtArg where
  | str (p q n : Nat)
  | string (p q n : Nat)
  | u32 (p : Nat)
  | usize (p : Nat)

/-- The value's address. -/
def FmtArg.val : FmtArg → Nat
  | .str p _ _ => p
  | .string p _ _ => p
  | .u32 p => p
  | .usize p => p

/-- The type's `Display::fmt` in the pinned code: for `&str` one copy per crate that instantiates it
(`verifier`'s, `lean_vm_core`'s), with the same instructions. -/
def FmtArg.fmts : FmtArg → List Label
  | .str _ _ _ => ["_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCs2L9M1WNSt1a_8verifier",
      "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"]
  | .string _ _ _ =>
    ["_RNvXsq_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt7Display3fmt.294"]
  | .u32 _ => ["_RNvXs8_NtNtNtCskADBYZwJmSU_4core3fmt3num3impmNtB9_7Display3fmt"]
  | .usize _ => ["_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt"]

/-- **The argument's text is `t` in `d`**: a string's bytes, located by a `&str`'s pointer and length, or a
`String`'s at `8` and `16`; a number's decimal digits. -/
def FmtArg.TextAt (d : DataMem) : FmtArg → List UInt8 → Prop
  | .str p q n, t => WordAt d (BitVec.ofNat 64 p) 8 q ∧ WordAt d (BitVec.ofNat 64 p + 8#64) 8 n ∧
      t.length = n ∧ BytesAt d (BitVec.ofNat 64 q) t
  | .string p q n, t => WordAt d (BitVec.ofNat 64 p + 8#64) 8 q ∧ WordAt d (BitVec.ofNat 64 p + 16#64) 8 n ∧
      t.length = n ∧ BytesAt d (BitVec.ofNat 64 q) t
  | .u32 p, t => ∃ v, WordAt d (BitVec.ofNat 64 p) 4 v ∧ t = (displayUsize v).toUTF8.toList
  | .usize p, t => ∃ v, WordAt d (BitVec.ofNat 64 p) 8 v ∧ t = (displayUsize v).toUTF8.toList

/-- The bytes read through the argument: its value, and a string's text. -/
def FmtArg.reads : FmtArg → List (BitVec 64 × Nat)
  | .str p q n => [(BitVec.ofNat 64 p, 16), (BitVec.ofNat 64 q, n)]
  | .string p q n => [(BitVec.ofNat 64 p, 24), (BitVec.ofNat 64 q, n)]
  | .u32 p => [(BitVec.ofNat 64 p, 4)]
  | .usize p => [(BitVec.ofNat 64 p, 8)]

/-- **The argument array at `a`**, 16 bytes each, the value's address and its formatter's, the arguments' texts
`ts`. -/
def FmtArgsAt [Kraken.Labels] (d : DataMem) : BitVec 64 → List FmtArg → List (List UInt8) → Prop
  | _, [], [] => True
  | a, x :: xs, t :: ts =>
    WordAt d a 8 x.val ∧ (∃ l ∈ x.fmts, WordAt d (a + 8#64) 8 (addrOf l).toNat) ∧
      x.TextAt d t ∧ FmtArgsAt d (a + 16#64) xs ts
  | _, _, _ => False

/-- `n` bytes have a text. -/
theorem exists_bytesAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) :
    ∃ t : List UInt8, t.length = n ∧ BytesAt d a t := by
  refine ⟨bytesOf d a n, by simp [bytesOf], fun i hi ↦ ?_⟩
  have hi' : i < n := by simpa [bytesOf] using hi
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h i hi')
  simp only [bytesOf, List.getElem_map, List.getElem_range, hx, Option.getD_some]

/-- A `u32` has a text. -/
theorem FmtArg.exists_textAt_u32 {d : DataMem} {p : Nat} (h : Mapped d (BitVec.ofNat 64 p) 4) :
    ∃ t, (FmtArg.u32 p).TextAt d t :=
  ⟨_, _, ⟨h, rfl⟩, rfl⟩

/-! ## The contract -/

/-- **`format_inner`'s precondition**, for the template `ps`, the arguments `args` and their texts `ts`, with `S`
bytes of stack and the runtime at `σ`: the direction flag clear; RSI the template, below `2 ^ 62` bytes (its literals'
sum is a capacity), RDX, even, as many arguments as it takes; the program's two constants (`FmtConstsAt`); RDI the 24
bytes of the returned `String`, data memory
that does not wrap around, none of the runtime's, apart from its GOT slots and from the call's stack; every byte the
call reads for its caller, and the constants', data memory that does not wrap around, none of the
runtime's, off the call's stack and its return address and not the result's. -/
def FormatInnerPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ps : List FmtPiece)
    (args : List FmtArg) (ts : List (List UInt8)) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (reg m .rdx).toNat % 2 = 0 ∧
    (∀ p ∈ ps, p.ok = true) ∧ (fmtTemplate ps).length < 2 ^ 62 ∧ fmtArgCount ps = args.length ∧
    BytesAt m.dmem (reg m .rsi) (fmtTemplate ps) ∧ FmtArgsAt m.dmem (reg m .rdx) args ts ∧ FmtConstsAt m.dmem ∧
    (Mapped m.dmem (reg m .rdi) 24 ∧ NoWrap (reg m .rdi) 24 ∧
      (∀ p, InRange (reg m .rdi) 24 p → ¬ σ.own p) ∧ GotApart (reg m .rdi) 24 ∧
      Apart (reg m .rdi) 24 (rspOf m - BitVec.ofNat 64 S) (S + 8)) ∧
    ∀ r ∈ (reg m .rsi, (fmtTemplate ps).length) :: (reg m .rdx, 16 * args.length) ::
        (args.flatMap FmtArg.reads ++ fmtConstRegions),
      Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧
        ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ InRange (reg m .rdi) 24 (r.1 + BitVec.ofNat 64 i)

/-- **`format_inner`'s postcondition**: memory changed only in the result, which the runtime does not take, the
runtime's memory, the stack and what was unmapped; the result a `String` holding `text`, of capacity `cap` below
`2^63`, its pointer not null, that owns the block `eb`, none for capacity `0`; the live blocks `eb` and the old
ones, `eb` handed out by the allocator in the call; the direction flag clear; the hole left alone (`HoleKept`). -/
def FormatInnerPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (text : List UInt8)
    (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ (σ' : RtState) (eb : List (BitVec 64 × Nat)) (cap : Nat) (ptr : BitVec 64),
    RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧
    (∀ p, InRange (reg m .rdi) 24 p → ¬ σ'.own p) ∧
    (WordAt m'.dmem (reg m .rdi) 8 cap ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 ptr.toNat ∧
      WordAt m'.dmem (reg m .rdi + 16#64) 8 text.length ∧ text.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0 ∧
      BytesAt m'.dmem ptr text) ∧
    ((cap = 0 ∧ eb = []) ∨ (cap ≠ 0 ∧ eb = [(ptr, cap)])) ∧
    σ'.live = eb ++ σ.live ∧ (∀ b ∈ eb, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) ∧ HoleKept m m'

/-- **`format_inner`'s contract**: a new `String` holding the text, or a stop at an allocation
failure's entry (a failed allocation, a text that no `String` can hold: `SpecOrAlloc`). Proved from the pinned code
(module doc). -/
def FormatInnerSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ps args ts, ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! fmtInnerLabel) (FormatInnerPre rt S σ ps args ts)
    (FormatInnerPost rt S σ (fmtText ps ts))

/-! ## A larger stack budget -/

theorem FormatInnerPre.down [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ : RtState} {ps : List FmtPiece}
    {args : List FmtArg} {ts : List (List UInt8)} {m : MachineData}
    (hle : S ≤ S') (h : FormatInnerPre rt S' σ ps args ts m) : FormatInnerPre rt S σ ps args ts m := by
  obtain ⟨hrt, hdf, hev, hok, hlt, hn, ht, ha, hc, ⟨o1, o2, o3, o4, o5⟩, hr⟩ := h
  have hs : StackOk m S' := hrt.1
  refine ⟨RtPre.down hle hrt, hdf, hev, hok, hlt, hn, ht, ha, hc, ⟨o1, o2, o3, o4, ?_⟩, fun r hm ↦ ?_⟩
  · have h1 : S' ≤ (rspOf m).toNat := hs.1
    have e : ∀ n ≤ S', (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := fun n hnS ↦ by
      have h2 := (rspOf m).isLt
      have h3 : n < 2 ^ 64 := by omega
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3]
      omega
    unfold Apart at o5 ⊢
    rw [e S' (Nat.le_refl _)] at o5
    rw [e S hle]
    omega
  · obtain ⟨r1, r2, r3⟩ := hr r hm
    exact ⟨r1, r2, fun i hi ↦
      ⟨(r3 i hi).1, fun hsr ↦ (r3 i hi).2.1 (scratch_mono hs hle hsr), (r3 i hi).2.2⟩⟩

/-- **The contract at a larger budget**, from its instance at `S`. -/
theorem FormatInnerSpec.up [Host] {rt : Runtime} {S S' : Nat} (h : FormatInnerSpec rt S) (hle : S ≤ S') :
    FormatInnerSpec rt S' := fun σ ps args ts m hm ↦
  (h σ ps args ts m (FormatInnerPre.down hle hm)).mono fun _ hq ↦ hq.imp_left fun ⟨h1, h2, hq⟩ ↦ ⟨h1, h2, by
    have hrt : RtPre rt S' σ m := hm.1
    obtain ⟨hdf, σ', eb, cap, ptr, hpost, hno, hstr, heb, hl, hh, hk⟩ := hq
    exact ⟨hdf, σ', eb, cap, ptr, RtPost.up hrt.1 hle hpost, hno, hstr, heb, hl,
      fun b hb ↦ Handed.up hrt (fun _ hf ↦ hf.elim) (hh b hb), hk⟩⟩

end

#guard_axioms FmtConstsAt.of_bytes
#guard_axioms FormatInnerSpec.up

end ProverAsm.Runtime
