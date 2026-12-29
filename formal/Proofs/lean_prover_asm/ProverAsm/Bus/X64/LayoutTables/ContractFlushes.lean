module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Bus.X64.LayoutTables.Contract

/-!
# The contracts of `Flushes`' methods that `verifier::layout::tables` calls

Each is stated against the Rust-shaped model (`FlushesRs`, `Model/Layout/Verifier/Form.lean`) and in the shape of
`PairSpec`, the method each ends with: the `Flushes` at RDI with its `push` and `pull` buffers, which gain one
row each. A row is a `Vec<Form>` (`FormsAt`): the forms the call builds are its new live blocks, the forms it is
passed (moved in) keep theirs.

Also the contracts of two functions these methods call: `drop_glue::<Form>`, which frees a form's tree
(`DropFormSpec`), and `Flushes::counted`'s closure `|counter| [&prefix[..], &[counter], suffix].concat()`
(`CountedClosureSpec`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

/-- `<verifier::layout::Flushes>::state_derived`. -/
def stateDerivedLabel : Label := "_RNvMs0_NtCs2L9M1WNSt1a_8verifier6layoutNtB5_7Flushes13state_derived"

section
variable [Kraken.Labels]

/-- `Flushes::state_derived(&mut self, pc, fp, npc, nfp)`'s precondition, with `S` bytes of stack and the runtime at
`σ`: as `PairPre` has the `Flushes` at RDI, its `push` with buffer `bP` and `lP` rows and its `pull` with `bL` and
`lL`; RSI and RDX the columns `pc` and `fp`; RCX and R8 the 24 bytes of the forms `npc` and `nfp` moved in, with
their trees `tP` and `tF`; the two buffers and the trees' blocks live; the `Flushes`, the two moved forms, the stack
and those blocks pairwise apart, the first three none of the runtime's and apart from its GOT slots; `E::ONE` and
`stateDerivedRodata` at their labels, none of them the runtime's, apart from the `Flushes`, the moved forms and
the two buffers (which `pair` may write); the direction flag clear. -/
def StateDerivedPre (rt : Runtime) (S : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (fP fF : FormRs)
    (tP tF : Option Node) (m : MachineData) : Prop :=
  let a := reg m .rdi
  let rs := [(a, 48), (reg m .rcx, 24), (reg m .r8, 24)]
  RtPre rt S σ m ∧ m.df = false ∧ VecHdrAt m.dmem a bP lP ∧ VecHdrAt m.dmem (off a 24) bL lL ∧
    24 * bP.cap < 2 ^ 63 ∧ 24 * bL.cap < 2 ^ 63 ∧
    FormAt m.dmem (reg m .rcx) fP tP ∧ FormAt m.dmem (reg m .r8) fF tF ∧
    BlocksLive σ m.dmem (bP.block 24 ++ bL.block 24 ++ formBlocks tP ++ formBlocks tF) ∧
    (∀ r ∈ rs, Mapped m.dmem r.1 r.2 ∧ GotApart r.1 r.2) ∧ NotOwned σ rs ∧
    Statement.TranscriptTier.Disjoint (rs ++ stackRegion m S ::
      (bP.block 24 ++ bL.block 24 ++ formBlocks tP ++ formBlocks tF)) ∧
    ConstsAt σ S (rs ++ bP.block 24 ++ bL.block 24) [(oneLabel, eNew 1 0 0)] m ∧
    Statement.TablesAt m S stateDerivedRodata ∧
    (∀ b ∈ rs ++ bP.block 24 ++ bL.block 24, Statement.ApartTables b.1 b.2 stateDerivedRodata) ∧
    ∀ t ∈ stateDerivedRodata, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)

/-- The blocks `state_derived` builds: the push row's buffer, its constant's tree `c`, the whole pull row. -/
def stateDerivedFresh (sP sL : FormsShape) (c : Node) : List (BitVec 64 × Nat) :=
  sP.buf.block 24 ++ c.blocks ++ sL.blocks

/-- `Flushes::state_derived`'s postcondition: the runtime goes to some `σ'`, memory changes only in the `Flushes`,
the two old buffers, the runtime's memory, the stack and what was unmapped (`RtPost`); `push` has buffer `bP'` and
`lP + 1` rows, the old rows' bytes then the row `[constant(SEP_STATE), npc, nfp]` (`sP`: its buffer, the constant's
tree `c`, then `tP` and `tF`), and `pull` buffer `bL'` and `lL + 1` rows, the old ones then
`[constant(SEP_STATE), col(pc, 0), col(fp, 0)]` (`sL`); as in `PairPost` each new buffer below `2^63` bytes, live,
the old one or handed out of the runtime's memory, unmapped memory or either old buffer, and the live blocks the
old ones with the old buffers replaced by the new and the blocks the call built (`stateDerivedFresh`) added, those
handed out of the runtime's memory or unmapped memory and pairwise apart; the `Flushes` not the runtime's; the
direction flag clear; the hole left alone (`HoleKept`).
The blocks it gives back may be gone from memory (`RtPostGive`). -/
def StateDerivedPost (rt : Runtime) (S : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (fP fF : FormRs)
    (tP tF : Option Node) (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  let old := bP.block 24 ++ bL.block 24
  ∃ σ' bP' bL' sP sL c, NativeRustcX64.Sym.Cfg.RtPostGive rt S σ σ' (fun p ↦ InRange a 48 p ∨ InRegions old p)
      (InRegions old) m m' ∧
    VecHdrAt m'.dmem a bP' (lP + 1) ∧ VecHdrAt m'.dmem (off a 24) bL' (lL + 1) ∧
    24 * bP'.cap < 2 ^ 63 ∧ 24 * bL'.cap < 2 ^ 63 ∧
    BytesAt m'.dmem bP'.ptr (bytesOf m.dmem bP.ptr (24 * lP)) ∧
    BytesAt m'.dmem bL'.ptr (bytesOf m.dmem bL.ptr (24 * lL)) ∧
    FormsAt m'.dmem (off bP'.ptr (24 * lP)) [constant sepStateRs, fP, fF] sP ∧ sP.forms = [some c, tP, tF] ∧
    FormsAt m'.dmem (off bL'.ptr (24 * lL))
      [constant sepStateRs, col (reg m .rsi).toNat 0, col (reg m .rdx).toNat 0] sL ∧
    let fresh := stateDerivedFresh sP sL c
    BlocksLive σ' m'.dmem (bP'.block 24 ++ bL'.block 24) ∧
    SwapLive σ σ' old (bP'.block 24 ++ bL'.block 24 ++ fresh) ∧
    (bP' = bP ∨ ∀ b ∈ bP'.block 24, Handed S σ σ' (InRegions old) m m' b.1 b.2) ∧
    (bL' = bL ∨ ∀ b ∈ bL'.block 24, Handed S σ σ' (InRegions old) m m' b.1 b.2) ∧
    (∀ b ∈ fresh, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) ∧
    fresh.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧ NotOwned σ' [(a, 48)] ∧ m'.df = false ∧ HoleKept m m'

end

section
variable [Host]

/-- **`Flushes::state_derived`'s contract**: a failed allocation ends at `handle_alloc_error` or in `grow_one`, a
stop entry. -/
def StateDerivedSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bP bL lP lL fP fF tP tF, SpecOrStop (Kraken.label! stateDerivedLabel)
    (StateDerivedPre rt S σ bP bL lP lL fP fF tP tF) (StateDerivedPost rt S σ bP bL lP lL fP fF tP tF)

end

/-! ## `drop_glue::<Form>` -/

/-- `core::ptr::drop_glue::<verifier::layout::Form>`. -/
def dropFormLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCs2L9M1WNSt1a_8verifier6layout4FormEBF_"

section
variable [Kraken.Labels]

/-- `drop_glue::<Form>(form)`'s precondition, with `S` bytes of stack and the runtime at `σ`: RDI the 24 bytes of a
`Form` holding `f`, its tree `t`; the tree's blocks live; the form, the stack and the blocks pairwise apart, the form
none of the runtime's; the direction flag clear. -/
def DropFormPre (rt : Runtime) (S : Nat) (σ : RtState) (f : FormRs) (t : Option Node) (m : MachineData) : Prop :=
  let a := reg m .rdi
  RtPre rt S σ m ∧ m.df = false ∧ FormAt m.dmem a f t ∧ BlocksLive σ m.dmem (formBlocks t) ∧
    Statement.TranscriptTier.Disjoint ((a, 24) :: stackRegion m S :: formBlocks t) ∧ NotOwned σ [(a, 24)]

/-- `drop_glue::<Form>`'s postcondition: the runtime goes to some `σ'`, memory changes only in the runtime's memory,
the stack, the tree's blocks and what was unmapped (`RtPost`, the tree's blocks given back); the tree's blocks
freed, the other live blocks kept; the direction flag clear.
The blocks it gives back may be gone from memory (`RtPostFree`). -/
def DropFormPost (rt : Runtime) (S : Nat) (σ : RtState) (t : Option Node) (m m' : MachineData) : Prop :=
  ∃ σ', NativeRustcX64.Sym.Cfg.RtPostFree rt S σ σ' (InRegions (formBlocks t)) m m' ∧ σ.live.Perm
      (formBlocks t ++ σ'.live) ∧ m'.df = false

end

section
variable [Host]

/-- **`drop_glue::<Form>`'s contract.** -/
def DropFormSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ f t, Spec (Kraken.label! dropFormLabel) (DropFormPre rt S σ f t) (DropFormPost rt S σ t)

end

/-! ## `Flushes::counted`'s closure -/

/-- `<verifier::layout::Flushes>::counted::{closure#0}`. -/
def countedClosureLabel : Label := "_RNCNvMs0_NtCs2L9M1WNSt1a_8verifier6layoutNtB7_7Flushes7counted0B9_"

/-- **The forms `fs` side by side from `a`**, 24 bytes each (a `&[Form]`), their trees `ts`. -/
def FormSliceAt (d : DataMem) (a : BitVec 64) (fs : List FormRs) (ts : List (Option Node)) : Prop :=
  ts.length = fs.length ∧ ∀ i (h : i < fs.length) (h' : i < ts.length), FormAt d (off a (24 * i)) fs[i] ts[i]

/-! ## `Vec<Form>::extend` from a slice -/

/-- `<Vec<Form> as SpecExtend<&Form, slice::Iter<Form>>>::spec_extend`. -/
def specExtendLabel : Label :=
  "_RNvXs1_NtNtCsgFX3jaOk65H_5alloc3vec11spec_extendINtB7_3VecNtNtCs2L9M1WNSt1a_8verifier6layout4FormEINtB5_10SpecExtendRBU_INtNtNtCskADBYZwJmSU_4core5slice4iter4IterBU_EE11spec_extendBY_"

/-- The stack `spec_extend` needs, its callees needing `Sr` and the trees it clones of height at most `H`: its
96 bytes (the return address, six pushes, 40 bytes of locals) and `clone_subtree`'s 192 per level. -/
def specExtendStack (Sr H : Nat) : Nat := Sr + 192 * (H + 1) + 96

section
variable [Kraken.Labels]

/-- `spec_extend(vec, start, end)`'s precondition, with `S` bytes of stack and the runtime at `σ`: RSP 8 past a
multiple of 16 (the ABI's, which `clone_subtree` asks for); RDI a `Vec<Form>` with buffer `b` and `l` elements,
its block below `2^63` bytes and live; RSI and RDX the slice's ends, `fs.length` forms holding `fs` with trees
`ts`, each at a height at most `H` (its word at offset `8`, `hs`); the trees' blocks live; the `Vec`, the slice,
the stack, the buffer's block and the trees' blocks pairwise apart (the slice when it is not empty: an empty
slice's pointer is any), the first two none of the runtime's and the `Vec` apart from the runtime's GOT slots;
the direction flag clear. -/
def SpecExtendPre (rt : Runtime) (S H : Nat) (σ : RtState) (b : Buf) (l : Nat) (fs : List FormRs)
    (ts : List (Option Node)) (hs : List Nat) (m : MachineData) : Prop :=
  let v := reg m .rdi
  let p := reg m .rsi
  let rs := (v, 24) :: if fs = [] then [] else [(p, 24 * fs.length)]
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ VecHdrAt m.dmem v b l ∧ 24 * b.cap < 2 ^ 63 ∧
    reg m .rdx = off p (24 * fs.length) ∧ FormSliceAt m.dmem p fs ts ∧ hs.length = fs.length ∧
    (∀ i (h : i < hs.length), UsizeAt m.dmem (off p (24 * i + 8)) hs[i] ∧ hs[i] ≤ H) ∧
    BlocksLive σ m.dmem (b.block 24 ++ ts.flatMap formBlocks) ∧ NotOwned σ rs ∧ GotApart v 24 ∧
    Statement.TranscriptTier.Disjoint (rs ++ stackRegion m S :: (b.block 24 ++ ts.flatMap formBlocks))

/-- `spec_extend`'s postcondition: the runtime goes to some `σ'`, memory changes only in the `Vec`, the old buffer's
block, the runtime's memory, the stack and what was unmapped (`RtPost`); the `Vec` has buffer `b'` and `l +
fs.length` elements, the old elements' bytes then a clone of each form (`ts'`: the copy `clone_subtree` builds,
none for an empty form), each nonempty form's clone with its source's height word (offset `8`; an empty form's clone
has the root `0` and the length `0`, its height word a stale stack word); the new buffer the old
one or handed out of the runtime's memory, unmapped memory or the old block; the live blocks the old ones with the
old buffer replaced by the new and the clones' blocks added, those handed out of the runtime's memory, unmapped
memory or the old block. The old block (`Handed`'s `G`) gives bytes
only once it is no longer live in `σ'`: the runtime takes it back when the buffer grows. While it stays the buffer
(`b' = b`), the clones' blocks are pairwise apart from it, so none of their bytes is one of its. The new buffer
and the clones' blocks are pairwise apart; the `Vec` is not the runtime's; the direction flag is clear; the hole is
left alone (`HoleKept`).
The blocks it gives back may be gone from memory (`RtPostGive`). -/
def SpecExtendPost (rt : Runtime) (S : Nat) (σ : RtState) (b : Buf) (l : Nat) (fs : List FormRs)
    (m m' : MachineData) : Prop :=
  let v := reg m .rdi
  ∃ σ' b' ts', NativeRustcX64.Sym.Cfg.RtPostGive rt S σ σ' (fun a ↦ InRange v 24 a ∨ InRegions (b.block 24) a)
      (InRegions (b.block 24)) m m' ∧
    VecHdrAt m'.dmem v b' (l + fs.length) ∧ 24 * b'.cap < 2 ^ 63 ∧
    BytesAt m'.dmem b'.ptr (bytesOf m.dmem b.ptr (24 * l)) ∧ FormSliceAt m'.dmem (off b'.ptr (24 * l)) fs ts' ∧
    (∀ i (h : i < fs.length), fs[i].terms ≠ [] → ∃ v, UsizeAt m.dmem (off (reg m .rsi) (24 * i + 8)) v ∧
      UsizeAt m'.dmem (off (off b'.ptr (24 * l)) (24 * i + 8)) v) ∧
    BlocksLive σ' m'.dmem (b'.block 24) ∧ SwapLive σ σ' (b.block 24) (b'.block 24 ++ ts'.flatMap formBlocks) ∧
    (b' = b ∨ ∀ x ∈ b'.block 24, Handed S σ σ' (InRegions (b.block 24)) m m' x.1 x.2) ∧
    (∀ x ∈ ts'.flatMap formBlocks, Handed S σ σ' (InRegions (b.block 24)) m m' x.1 x.2) ∧
    (b'.block 24 ++ ts'.flatMap formBlocks).Pairwise (fun x y ↦ Apart x.1 x.2 y.1 y.2) ∧ NotOwned σ' [(v, 24)] ∧
    m'.df = false ∧ HoleKept m m'

end

section
variable [Host]

/-- **`spec_extend`'s contract**, its callees needing `Sr` bytes of stack: a capacity overflow or a failed
allocation ends at a stop entry, as does the `unwrap` of a nonempty form's root, which `FormAt` does not rule out. -/
def SpecExtendSpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S H σ b l fs ts hs, specExtendStack Sr H ≤ S →
    SpecOrStop (Kraken.label! specExtendLabel) (SpecExtendPre rt S H σ b l fs ts hs) (SpecExtendPost rt S σ b l fs)

end

/-- The stack `counted`'s closure needs: its 144 bytes (the return address, three pushes, 112 bytes of locals) and
`spec_extend`'s. -/
def countedClosureStack (Sr H : Nat) : Nat := specExtendStack Sr H + 144

/-- The `n` forms from `a`, 24 bytes each, each of height at most `H` (its word at offset `8`). -/
def HeightsAt (d : DataMem) (a : BitVec 64) (n H : Nat) : Prop :=
  ∀ i < n, ∃ h, UsizeAt d (off a (24 * i + 8)) h ∧ h ≤ H

section
variable [Kraken.Labels]

/-- `counted`'s closure `side(counter)`'s precondition, with `S` bytes of stack and the runtime at `σ`: RSP 8 past a
multiple of 16 (the ABI's; the code stores a vector to its frame aligned), the return address not the runtime's;
RDI the 24 bytes of the result `Vec<Form>`; RSI the closure's 24 bytes, the captured `prefix: &[Form; 2]` at `p` and
`suffix: &[Form]` at `s` with `suf.length` forms; the two prefix forms `pre` (trees `tp`) and the suffix forms `suf`
(trees `ts`) there; RDX the 24 bytes of the form `counter` moved in, holding `fc`, its tree `tc`; every tree's blocks
live; each form's height (its word at offset `8`) at most `H`, which bounds the stack the clones take; the result,
the closure, the counter, the two slices, the stack and the trees' blocks pairwise apart, the first five none of the
runtime's and the result apart from the runtime's GOT slots; the direction flag clear. -/
def CountedClosurePre (rt : Runtime) (S H : Nat) (σ : RtState) (p s : BitVec 64) (pre suf : List FormRs)
    (tp ts : List (Option Node)) (fc : FormRs) (tc : Option Node) (m : MachineData) : Prop :=
  let c := reg m .rsi
  let rs := [(reg m .rdi, 24), (c, 24), (reg m .rdx, 24), (p, 48), (s, 24 * suf.length)]
  let blocks := tp.flatMap formBlocks ++ ts.flatMap formBlocks ++ formBlocks tc
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ (∀ i < 8, ¬ σ.own (off (rspOf m) i)) ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ UsizeAt m.dmem c p.toNat ∧ UsizeAt m.dmem (off c 8) s.toNat ∧
    UsizeAt m.dmem (off c 16) suf.length ∧ pre.length = 2 ∧ FormSliceAt m.dmem p pre tp ∧
    FormSliceAt m.dmem s suf ts ∧ FormAt m.dmem (reg m .rdx) fc tc ∧
    HeightsAt m.dmem p 2 H ∧ HeightsAt m.dmem s suf.length H ∧ HeightsAt m.dmem (reg m .rdx) 1 H ∧
    BlocksLive σ m.dmem blocks ∧
    Statement.TranscriptTier.Disjoint (rs ++ stackRegion m S :: blocks) ∧ NotOwned σ rs ∧ GotApart (reg m .rdi) 24

/-- `counted`'s closure's postcondition: the runtime goes to some `σ'`, memory changes only in the result, the
runtime's memory, the stack, the counter's tree's blocks and what was unmapped (`RtPost`, the counter's tree given
back); the result a `Vec<Form>` holding `pre ++ fc :: suf` in the blocks `sh` (a copy of each tree, the counter's
too), the call's new live blocks, handed out of the runtime's memory or unmapped memory and pairwise apart; the
counter's tree freed (`SwapLive`); the result not the runtime's; the direction flag clear; the hole left alone
(`HoleKept`).
The blocks it gives back may be gone from memory (`RtPostGive`). -/
def CountedClosurePost (rt : Runtime) (S : Nat) (σ : RtState) (pre suf : List FormRs) (fc : FormRs)
    (tc : Option Node) (m m' : MachineData) : Prop :=
  ∃ σ' sh, NativeRustcX64.Sym.Cfg.RtPostGive rt S σ σ' (fun a ↦ InRange (reg m .rdi) 24 a ∨ InRegions (formBlocks tc) a)
      (InRegions (formBlocks tc)) m m' ∧
    FormsAt m'.dmem (reg m .rdi) (pre ++ fc :: suf) sh ∧ SwapLive σ σ' (formBlocks tc) sh.blocks ∧
    (∀ b ∈ sh.blocks, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) ∧
    sh.blocks.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧ NotOwned σ' [(reg m .rdi, 24)] ∧ m'.df = false ∧
    HoleKept m m'

end

section
variable [Host]

/-- **`counted`'s closure's contract**, its callees needing `Sr` bytes of stack and the forms' trees of height at
most `H`: a capacity overflow or a failed allocation ends at `raw_vec::handle_error`, a stop entry, as does
`spec_extend`'s. -/
def CountedClosureSpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S H σ p s pre suf tp ts fc tc, countedClosureStack Sr H ≤ S → SpecOrStop (Kraken.label! countedClosureLabel)
    (CountedClosurePre rt S H σ p s pre suf tp ts fc tc) (CountedClosurePost rt S σ pre suf fc tc)

end

end ProverAsm.Bus.X64.LayoutTables

end
