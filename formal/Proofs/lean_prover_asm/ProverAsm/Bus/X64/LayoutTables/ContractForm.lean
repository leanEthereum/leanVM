module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Bus.X64.LayoutTables.ContractBuild

/-!
# The contracts of the form and name helpers `verifier::layout::tables` calls

`<Form as Add>::add` (`FormAddSpec`), `<[Vec<Form>] as Concat<Form>>::concat` on two vectors (`ConcatFormsSpec`),
`cols`' `[&str; N]::try_map` (`ColsSpec`), and `tables`' closure `named` (`NamedSpec`), each stated against the
Rust-shaped model (`Model/Layout/Verifier`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

/-! ## `&str`s -/

/-- The `&str`s `xs` from `a`, 16 bytes each (the bytes' address `ps[i]`, then their length), each pointing to its
bytes. -/
def StrsAt (d : DataMem) (a : BitVec 64) (xs : List String) (ps : List (BitVec 64)) : Prop :=
  ps.length = xs.length ∧ ∀ i (h : i < xs.length) (h' : i < ps.length),
    UsizeAt d (off a (16 * i)) ps[i].toNat ∧ UsizeAt d (off a (16 * i + 8)) xs[i].utf8ByteSize ∧
      BytesAt d ps[i] xs[i].toUTF8.toList

/-- The regions a table of `&str`s at `a` reads: the table and each string's bytes. -/
def strsRegions (a : BitVec 64) (xs : List String) (ps : List (BitVec 64)) : List (BitVec 64 × Nat) :=
  (a, 16 * xs.length) :: (ps.zip xs).map fun p ↦ (p.1, p.2.utf8ByteSize)

section
variable [Kraken.Labels]

/-- Read-only bytes a call reads: off the stack, none of the runtime's, apart from `areas` (what the call writes). -/
def ReadOnly (σ : RtState) (S : Nat) (rs areas : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  ∀ r ∈ rs, Mapped m.dmem r.1 r.2 ∧ OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧
    ∀ w ∈ areas, Apart r.1 r.2 w.1 w.2

end

/-! ## `<Form as Add>::add` -/

/-- `<verifier::layout::Form as Add>::add`. -/
def formAddLabel : Label :=
  "_RNvXs_NtCs2L9M1WNSt1a_8verifier6layoutNtB4_4FormNtNtNtCskADBYZwJmSU_4core3ops5arith3Add3add"

/-- `add`'s stack: its 128 bytes (the return address, three pushes, 96 bytes of locals), `add_scaled`'s 368 (the
return address, six pushes, 312 bytes of locals) and their callees'. -/
def formAddStack (Sr : Nat) : Nat := Sr + 496

section
variable [Kraken.Labels]

/-- `add(self, other)`'s precondition: `EntryOk`, RSP 8 past a multiple of 16 (`add_scaled` stores to its frame with
`vmovaps`); RDI the 24 bytes of the result `Form`; RSI and RDX the forms `self` and `other` moved in, holding `f`
and `g`, their trees `tf` and `tg`, whose blocks are live, `f` sorted (`FormRs.Sorted`, as `add_scaled` needs); the
result, the two forms, the stack and the trees' blocks pairwise apart, the first three none of the runtime's and
apart from its GOT slots; `E::ONE` and `clmul`'s and `E::square`'s constants (which `add_scaled`'s `weight *
coefficient` reads), apart from the three forms and the trees' blocks (`add_scaled` writes `self`'s). -/
def FormAddPre (rt : Runtime) (S : Nat) (σ : RtState) (f g : FormRs) (tf tg : Option Node) (m : MachineData) :
    Prop :=
  let rs := [(reg m .rdi, 24), (reg m .rsi, 24), (reg m .rdx, 24)]
  let blocks := formBlocks tf ++ formBlocks tg
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ FormAt m.dmem (reg m .rsi) f tf ∧ f.Sorted ∧
    FormAt m.dmem (reg m .rdx) g tg ∧
    BlocksLive σ m.dmem blocks ∧ (∀ r ∈ rs, Mapped m.dmem r.1 r.2 ∧ GotApart r.1 r.2) ∧ NotOwned σ rs ∧
    Statement.TranscriptTier.Disjoint (rs ++ stackRegion m S :: blocks) ∧
    ConstsAt σ S (rs ++ blocks) [(oneLabel, eNew 1 0 0)] m ∧
    ∀ ts ∈ [clmulRodata, squareRodata], Statement.TablesAt m S ts ∧
      (∀ b ∈ rs ++ blocks, Statement.ApartTables b.1 b.2 ts) ∧
      ∀ t ∈ ts, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)

/-- **A sum's height kept at `0`**: when the form `self` at `a` (in `d`) is a leaf (height `0`), or its root is null
and `other` has terms, a result of at most `n ≤ 11` terms at `a'` (in `d'`) is a leaf. The null root, in the pinned
assembly: `add_scaled`'s first insertion into it (`movq (%r14), %rcx; testq %rcx, %rcx; je .LBB1163_48`, or
`je .LBB1163_49` for an empty monomial) allocates a leaf at `.LBB1163_49` (`movl $544, %edi; callq
*malloc@GOTPCREL(%rip)`) and writes `self`'s root and its height word `0` (`movq %rax, (%r14); movq $0, 8(%r14)`);
it returns at once only when `other`'s root or length is `0` (`testq %rax, %rax` … `jne .LBB1163_122`). Each
later insertion goes into that leaf, which splits only at a twelfth key: at most eleven distinct monomials
(`entryAdd` keeps each entry) keep it a leaf. -/
def HeightKept (d d' : DataMem) (a a' : BitVec 64) (other : FormRs) (n : Nat) : Prop :=
  HeightsAt d a 1 0 ∨ UsizeAt d a 0 ∧ other.terms ≠ [] → n ≤ 11 → HeightsAt d' a' 1 0

/-- `add`'s postcondition: the runtime goes to some `σ'`, memory changes only in the three forms, the two trees'
blocks, the runtime's memory, the stack and what was unmapped (`RtPost`); the result holds `f.add g`, its tree
`n`'s blocks replacing the two trees' among the live blocks, those handed out of the runtime's memory, unmapped
memory or the old trees, pairwise apart; its height kept at `0` from `self`'s (`HeightKept`: `add` calls
`add_scaled(self, other)` and copies `self` into the result, `movq 16(%rbx), %rax` … `vmovups %xmm0, (%r15)` after
the call); its tree occupied when `self`'s was (`Occupied`, `add_scaled`'s); the three forms not the runtime's;
the direction flag clear; the hole left alone (`HoleKept`).
The blocks it gives back may be gone from memory (`RtPostGive`). -/
def FormAddPost (rt : Runtime) (S : Nat) (σ : RtState) (f g : FormRs) (tf tg : Option Node) (m m' : MachineData) :
    Prop :=
  let gone := formBlocks tf ++ formBlocks tg
  ∃ σ' n,
    NativeRustcX64.Sym.Cfg.RtPostGive rt S σ σ' (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange (reg m .rsi) 24 p ∨
      InRange (reg m .rdx) 24 p ∨ InRegions gone p)
      (InRegions gone) m m' ∧
    FormAt m'.dmem (reg m .rdi) (f.add g) n ∧ SwapLive σ σ' gone (formBlocks n) ∧
    (∀ b ∈ formBlocks n, Handed S σ σ' (InRegions gone) m m' b.1 b.2) ∧
    (formBlocks n).Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
    HeightKept m.dmem m'.dmem (reg m .rsi) (reg m .rdi) g (f.add g).terms.length ∧ (Occupied tf → Occupied n) ∧
    NotOwned σ' [(reg m .rdi, 24), (reg m .rsi, 24), (reg m .rdx, 24)] ∧ m'.df = false ∧ HoleKept m m'

end

section
variable [Host]

/-- **`<Form as Add>::add`'s contract**: a failed allocation ends at a stop entry. -/
def FormAddSpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S σ f g tf tg, formAddStack Sr ≤ S → SpecOrStop (Kraken.label! formAddLabel)
    (FormAddPre rt S σ f g tf tg) (FormAddPost rt S σ f g tf tg)

end

/-! ## `[a, b].concat()` -/

/-- `<[Vec<Form>] as Concat<Form>>::concat`, the verifier's instance on two vectors (`[a, b].concat()`). -/
def concatFormsLabel : Label :=
  "_RNvXs0_NtCsgFX3jaOk65H_5alloc5sliceSINtNtB7_3vec3VecNtNtCs2L9M1WNSt1a_8verifier6layout4FormEINtB5_6ConcatBO_E6concatBS_"

/-- `concat`'s stack: its 64 bytes (the return address, four pushes, 24 bytes of locals) and `spec_extend`'s. -/
def concatFormsStack (Sr H : Nat) : Nat := specExtendStack Sr H + 64

section
variable [Kraken.Labels]

/-- `[a, b].concat()`'s precondition: `EntryOk`; RDI the 24 bytes of the result `Vec<Form>`, neither the runtime's
nor on the stack, apart from the GOT slots; RSI the two `Vec<Form>`s `a` and `b` (48 bytes), holding `fa` and `fb`
in the blocks `sa` and `sb`, live, each form's height at most `H`; the result, the two vectors, the stack and those
blocks pairwise apart, the first two none of the runtime's. -/
def ConcatFormsPre (rt : Runtime) (S H : Nat) (σ : RtState) (fa fb : List FormRs) (sa sb : FormsShape)
    (m : MachineData) : Prop :=
  let v := reg m .rsi
  let rs := [(reg m .rdi, 24), (v, 48)]
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ (∀ i < 8, ¬ σ.own (off (rspOf m) i)) ∧
    FormsAt m.dmem v fa sa ∧ FormsAt m.dmem (off v 24) fb sb ∧ HeightsAt m.dmem sa.buf.ptr fa.length H ∧
    HeightsAt m.dmem sb.buf.ptr fb.length H ∧ BlocksLive σ m.dmem (sa.blocks ++ sb.blocks) ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ GotApart (reg m .rdi) 24 ∧ NotOwned σ rs ∧
    Statement.TranscriptTier.Disjoint (rs ++ stackRegion m S :: (sa.blocks ++ sb.blocks))

/-- `concat`'s postcondition: memory changes only in the result, the runtime's memory, the stack and what was
unmapped; the result a `Vec<Form>` holding `fa ++ fb` in the blocks `sh` (a copy of each tree), when every form
is nonempty each of height at most `H` (a nonempty form's copy has its source's height word; an empty form's copy
a stale one, as `spec_extend` writes it), the call's new live blocks; the result not the runtime's; the
direction flag clear; the hole left alone (`HoleKept`). -/
def ConcatFormsPost (rt : Runtime) (S H : Nat) (σ : RtState) (fa fb : List FormRs) (m m' : MachineData) : Prop :=
  ∃ σ' sh, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ FormsAt m'.dmem (reg m .rdi) (fa ++ fb) sh ∧
    ((∀ f ∈ fa ++ fb, f.terms ≠ []) → HeightsAt m'.dmem sh.buf.ptr (fa ++ fb).length H) ∧
    NewBlocks S σ σ' m m' sh.blocks ∧ NotOwned σ' [(reg m .rdi, 24)] ∧ m'.df = false ∧ HoleKept m m'

end

section
variable [Host]

/-- **`[a, b].concat()`'s contract**: a capacity overflow or a failed allocation ends at a stop entry. -/
def ConcatFormsSpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S H σ fa fb sa sb, concatFormsStack Sr H ≤ S → SpecOrStop (Kraken.label! concatFormsLabel)
    (ConcatFormsPre rt S H σ fa fb sa sb) (ConcatFormsPost rt S H σ fa fb)

end

/-! ## `cols` -/

/-- `[&str; n]::try_map` with `cols`' closure `|name| col_index(columns, name)`, the instance for `n` names. The
instances' counts (3, 4, 5, 9) are written as literals: `toString` (`Nat.repr`) does not reduce in a proof. -/
def colsLabel (n : Nat) : Label :=
  "_RINvMsm_NtCskADBYZwJmSU_4core5arrayARej" ++
    (match n with | 3 => "3" | 4 => "4" | 5 => "5" | 9 => "9" | _ => toString n) ++
    "_7try_mapINtNtNtB8_3ops9try_trait17NeverShortCircuitjENCINvMBO_BL_10wrap_mut_1By_NCINvNtCs2L9M1WNSt1a_8verifier6layout4colsKBA_E0E0EB22_"

/-- `try_map`'s stack: its 160 bytes (the return address, six pushes, 104 bytes of locals). -/
def colsStack : Nat := 160

section
variable [Kraken.Labels]

/-- `cols(columns, names)`'s precondition, `n` names: the stack; RDI the `8 · n` bytes of the result, off the
stack; RSI the `n` names `ns` (`&str`s at `pn`), RDX and RCX the slice `columns` (`cs`, at `pc`), every name one of
the columns (else `col_index` reads past them: `panic_bounds_check`); the result apart from what it reads; what it
reads off the stack (`try_map`'s first directives, `pushq %rbp` to `pushq %rax`, write the 56 bytes below RSP
before the first compare). -/
def ColsPre (S : Nat) (cs ns : List String) (pc pn : List (BitVec 64)) (m : MachineData) : Prop :=
  let r := reg m .rdi
  StackOk m S ∧ StrsAt m.dmem (reg m .rsi) ns pn ∧ StrsAt m.dmem (reg m .rdx) cs pc ∧
    (reg m .rcx).toNat = cs.length ∧ (∀ x ∈ ns, x ∈ cs) ∧ Mapped m.dmem r (8 * ns.length) ∧
    OffStack m S r (8 * ns.length) ∧
    ∀ q ∈ strsRegions (reg m .rsi) ns pn ++ strsRegions (reg m .rdx) cs pc,
      Apart q.1 q.2 r (8 * ns.length) ∧ OffStack m S q.1 q.2

/-- `cols`' postcondition: the callee-saved registers kept; the result's words `cols columns names`; memory changed
only in the result and on the scratch stack; the direction flag kept. -/
def ColsPost (S : Nat) (cs ns : List String) (m m' : MachineData) : Prop :=
  Saved m m' ∧ NatsAt m'.dmem (reg m .rdi) (cols cs ns) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ scratch m S p ∨ InRange (reg m .rdi) (8 * ns.length) p) ∧ m'.df = m.df

end

section
variable [Host]

/-- **`cols`' contract**, the instance for `n` names. -/
def ColsSpec (n S : Nat) : Prop :=
  ∀ cs ns pc pn, ns.length = n → Spec (Kraken.label! (colsLabel n)) (ColsPre S cs ns pc pn) (ColsPost S cs ns)

end

/-! ## `named` -/

/-- `tables`' closure `named`, `|columns: &[&str]| columns.iter().map(|name| name.to_string()).collect()`. -/
def namedLabel : Label := "_RNCNvNtCs2L9M1WNSt1a_8verifier6layout6tabless_0B5_"

/-- `named`'s stack: its 80 bytes (the return address, six pushes, 24 bytes of locals) and its callees'. -/
def namedStack (Sr : Nat) : Nat := Sr + 80

section
variable [Kraken.Labels]

/-- `named(columns)`'s precondition: `RtPre`, the direction flag clear; RDI the 24 bytes of the result
`Vec<String>`, neither the runtime's nor on the stack, apart from the GOT slots; RSI and RDX the slice of the names
`cs` (`&str`s at `pc`), at least one (the code calls `malloc(24 · n)` with no test of `n` and tests its copy loop
at the bottom, `incq %r14; cmpq %r14, 8(%rsp); jne .LBB1190_2`, so it copies a first name whatever `n`), at most
`2^63` bytes of headers, each name's bytes read-only and apart from the result. -/
def NamedPre (rt : Runtime) (S : Nat) (σ : RtState) (cs : List String) (pc : List (BitVec 64)) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ StrsAt m.dmem (reg m .rsi) cs pc ∧ (reg m .rdx).toNat = cs.length ∧
    0 < cs.length ∧ 24 * cs.length < 2 ^ 63 ∧ Mapped m.dmem (reg m .rdi) 24 ∧ Regions σ m S [(reg m .rdi, 24)] ∧
    ReadOnly σ S (strsRegions (reg m .rsi) cs pc) [(reg m .rdi, 24)] m

/-- `named`'s postcondition: memory changes only in the result, the runtime's memory, the stack and what was
unmapped; the result a `Vec<String>` holding `cs` (buffer `b`, each name's buffer `names[i]`), its blocks the call's
new live blocks; the result not the runtime's; the direction flag clear; the hole left alone (`HoleKept`). -/
def NamedPost (rt : Runtime) (S : Nat) (σ : RtState) (cs : List String) (m m' : MachineData) : Prop :=
  ∃ σ' b names, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ ColumnsAt m'.dmem (reg m .rdi) cs b names ∧
    NewBlocks S σ σ' m m' (b.block 24 ++ names.flatMap (·.block 1)) ∧ NotOwned σ' [(reg m .rdi, 24)] ∧
    m'.df = false ∧ HoleKept m m'

end

section
variable [Host]

/-- **`named`'s contract**: a capacity overflow or a failed allocation ends at a stop entry. -/
def NamedSpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S σ cs pc, namedStack Sr ≤ S → SpecOrStop (Kraken.label! namedLabel) (NamedPre rt S σ cs pc) (NamedPost rt S σ cs)

end

end ProverAsm.Bus.X64.LayoutTables

end
