module

public import ProverAsm.Runtime.X64.GrowOne
public meta import ProverAsm.Runtime.X64.GrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsEventGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsEventGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsFixupGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsFixupGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne2
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceSrowGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Execute.TraceSrowGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellGrowOne
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64GrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64GrowOne
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192GrowOne2
public meta import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192GrowOne2
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192GrowOne3
public meta import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192GrowOne3
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192GrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192GrowOne
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow3
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow3
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne2
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne2

/-!
# The prover's copies of `RawVec<T>::grow_one`

Each copy meets `GrowOneSpecFor` by `GrowOne.grow_one_gen`, from its two walks (`<copy>WE`, the
call of `finish_grow` with the layout's immediates; `<copy>WP`, after the call) and the contract of
the `finish_grow` it calls:

- `lean_vm_core`'s (`FinishGrow.fgSym`, `FinishGrow.fg_spec`) for `Event`, `Fixup`, `Vec<Drow>`,
  `Drow`, `Krow`, `Srow`, `Box<[Cell; PAGE]>`, `leaf::Block` and `[u64; 25]` (the KECCAK handler's lanes);
  `Fixup`, `Drow` and `Srow` are aligned to `4`;
- `leanvm_prover_pin`'s, `lean_vm_core`'s with its labels renamed (`pin_copy`, `fg_spec_pin`), for
  `Vec<F192>`;
- `pcs`'s and `primitives`'s, for `F64` and `F192`: their `FgSpec` is the theorem's hypothesis;
  `primitives`' is proved in `FinishGrowPrim.lean` (`FinishGrowPrim.fg_spec`, `growOne_spec`);
- `keccak_gkr`'s, for `[F192; 4]`: a `finish_grow` monomorphised for the alignment `8`, taking the
  size in R8 (`FgPreK`, `FgSpecK`), not ingested yet.
-/

namespace ProverAsm.Runtime.X64.GrowOneCopies

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Field

set_option Elab.async false

public section

@[expose] public section

/-- `finish_grow` of `pcs`. -/
def pcsFgSym : Label := "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- `finish_grow` of `primitives`. -/
def primFgSym : Label := "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs7VU6Pm764Vb_21primitives_x86v3clmul"

/-- `finish_grow` of `keccak_gkr`. -/
def kgkrFgSym : Label := "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul"

/-- `finish_grow` of `leanvm_prover_pin`. -/
def pinFgSym : Label := "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4d0hOShpCcT_17leanvm_prover_pin"

/-- The precondition of `keccak_gkr`'s `finish_grow(out, cap, ptr, new_cap, size)` (RDI, RSI, RDX,
RCX, R8), monomorphised for the alignment `8`: `FgPre` with the size in R8 and no alignment
argument. -/
def FgPreK [Kraken.Labels] (rt : Runtime) (S size : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let out := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ (reg m .r8).toNat = size ∧
    8 ≤ nbOf size m ∧ BlocksLive σ m.dmem (old size m) ∧ Mapped m.dmem out 24 ∧ NoWrap out 24 ∧
    Apart out 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    (∀ i < 24, ¬σ.own (out + BitVec.ofNat 64 i)) ∧
    (∀ r ∈ old size m, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ Apart r.1 r.2 out 24) ∧
    GotApart out 24

/-- **The contract of `keccak_gkr`'s `finish_grow`**: `FgPostAl`, the alignment `8`. -/
def FgSpecK [Host] (sym : Label) (rt : Runtime) (S size : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! sym) (FgPreK rt S size σ) (FgPostAl 8 rt S size σ)

/-- `RawVec<segments::Fixup>` (`lean_vm_core`)'s `grow_one`. -/
def fixupGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments5FixupE8grow_oneBS_"

/-- `RawVec<Vec<trace::Drow>>` (`lean_vm_core`; also `Vec<Vec<Krow>>::push_mut`'s)'s `grow_one`. -/
def drowVecGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4DrowEE8grow_oneB18_"

/-- `RawVec<trace::Drow>` (`lean_vm_core`)'s `grow_one`. -/
def drowGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4DrowE8grow_oneBS_"

/-- `RawVec<trace::Krow>` (`lean_vm_core`)'s `grow_one`. -/
def krowGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4KrowE8grow_oneBS_"

/-- `RawVec<trace::Srow>` (`lean_vm_core`)'s `grow_one`. -/
def srowGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4SrowE8grow_oneBS_"

/-- `RawVec<Box<[Cell; PAGE]>>` (`lean_vm_core`)'s `grow_one`. -/
def cellGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_5boxed3BoxANtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4Cellj10000_EE8grow_oneB1b_"

/-- `RawVec<[u64; 25]>` (`lean_vm_core`, the KECCAK handler's lanes)'s `grow_one`. -/
def lanesGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecAyj19_E8grow_oneCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `RawVec<leaf::Block>` (`lean_vm_core`)'s `grow_one`, which `layout_of` calls: `Block` is 40 bytes aligned
to 8. -/
def blockGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf5BlockE8grow_oneBQ_"

/-- `RawVec<F64>` (`pcs`)'s `grow_one`. -/
def f64GrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64E8grow_oneCs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- `RawVec<Vec<F192>>` (`leanvm_prover_pin`)'s `grow_one`. -/
def f192VecGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EE8grow_oneCs4d0hOShpCcT_17leanvm_prover_pin"

/-- `RawVec<F192>` (`primitives`)'s `grow_one`. -/
def f192GrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192E8grow_oneBS_"

/-- `RawVec<[F192; 4]>` (`keccak_gkr`)'s `grow_one`. -/
def f192x4GrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j4_E8grow_oneCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul"

end

/-! ## `leanvm_prover_pin`'s `finish_grow` -/

/-- **`leanvm_prover_pin`'s `finish_grow` is `lean_vm_core`'s**, its labels renamed. -/
theorem pin_copy :
    ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code =
        ProverX64V3Clmul.Runtime.FinishGrowCore.code.map
          (relabel (relabelOf ProverX64V3Clmul.Runtime.FinishGrowCore.code
            ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code)) ∧
      relabelOf ProverX64V3Clmul.Runtime.FinishGrowCore.code
        ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code fgSym = pinFgSym := by
  heavy_decide

/-- **`leanvm_prover_pin`'s `finish_grow` meets its contract**, given the allocator's. -/
theorem fg_spec_pin [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code k)
    {rt : Runtime} {S Sr size : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hS : Sr + 80 ≤ S) : FgSpec pinFgSym rt S size := by
  rw [← pin_copy.2]
  exact fg_spec_relabel _ (pin_copy.1 ▸ hp) hmal hre hS

/-- **`leanvm_prover_pin`'s `finish_grow` meets its contract for every alignment its code
serves**, given the allocator's. -/
theorem fg_specAl_pin [Host] {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code k) {rt : Runtime}
    {S Sr size : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    FinishGrow.FgSpecAl pinFgSym rt S size := by
  rw [← pin_copy.2]
  exact FinishGrow.fg_specAl_relabel _ (pin_copy.1 ▸ hp) hmal hre hS

/-! ## The copies -/

sym_walk eventWE := run SegmentsEventGrowOne.code
    (jumpTable SegmentsEventGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk eventWP := run SegmentsEventGrowOne.code
    (jumpTable SegmentsEventGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<segments::Event>` (`lean_vm_core`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the `finish_grow`
it calls with 48 bytes less of stack. -/
theorem event_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed SegmentsEventGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 32) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 rt S :=
  grow_one_fg hp rfl (eventWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 32) 16]))
    (eventWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk fixupWE := run SegmentsFixupGrowOne.code
    (jumpTable SegmentsFixupGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk fixupWP := run SegmentsFixupGrowOne.code
    (jumpTable SegmentsFixupGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<segments::Fixup>` (`lean_vm_core`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the `finish_grow`
it calls with 48 bytes less of stack. -/
theorem fixup_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed SegmentsFixupGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 12) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor fixupGrowOneSym 12 4 rt S :=
  grow_one_fg hp rfl (fixupWE.trans (rfl : _ = some [callLeaf fgSym 4 (some 12) 16]))
    (fixupWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk drowVecWE := run TraceDrowGrowOne.code
    (jumpTable TraceDrowGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk drowVecWP := run TraceDrowGrowOne.code
    (jumpTable TraceDrowGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<Vec<trace::Drow>>` (`lean_vm_core`; also `Vec<Vec<Krow>>::push_mut`'s)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the `finish_grow`
it calls with 48 bytes less of stack. -/
theorem drowVec_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed TraceDrowGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 24) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor drowVecGrowOneSym 24 8 rt S :=
  grow_one_fg hp rfl (drowVecWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 24) 16]))
    (drowVecWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk drowWE := run TraceDrowGrowOne2.code
    (jumpTable TraceDrowGrowOne2.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk drowWP := run TraceDrowGrowOne2.code
    (jumpTable TraceDrowGrowOne2.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<trace::Drow>` (`lean_vm_core`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the `finish_grow`
it calls with 48 bytes less of stack. -/
theorem drow_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed TraceDrowGrowOne2.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 24) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor drowGrowOneSym 24 4 rt S :=
  grow_one_fg hp rfl (drowWE.trans (rfl : _ = some [callLeaf fgSym 4 (some 24) 16]))
    (drowWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk krowWE := run TraceKrowGrowOne.code
    (jumpTable TraceKrowGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk krowWP := run TraceKrowGrowOne.code
    (jumpTable TraceKrowGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<trace::Krow>` (`lean_vm_core`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the `finish_grow`
it calls with 48 bytes less of stack. -/
theorem krow_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed TraceKrowGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 176) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor krowGrowOneSym 176 8 rt S :=
  grow_one_fg hp rfl (krowWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 176) 16]))
    (krowWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk srowWE := run TraceSrowGrowOne.code
    (jumpTable TraceSrowGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk srowWP := run TraceSrowGrowOne.code
    (jumpTable TraceSrowGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<trace::Srow>` (`lean_vm_core`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the `finish_grow`
it calls with 48 bytes less of stack. -/
theorem srow_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed TraceSrowGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 16) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor srowGrowOneSym 16 4 rt S :=
  grow_one_fg hp rfl (srowWE.trans (rfl : _ = some [callLeaf fgSym 4 (some 16) 16]))
    (srowWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk cellWE := run ExecuteCellGrowOne.code
    (jumpTable ExecuteCellGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk cellWP := run ExecuteCellGrowOne.code
    (jumpTable ExecuteCellGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<Box<[Cell; PAGE]>>` (`lean_vm_core`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the `finish_grow`
it calls with 48 bytes less of stack. -/
theorem cell_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed ExecuteCellGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 8) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor cellGrowOneSym 8 8 rt S :=
  grow_one_fg hp rfl (cellWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 8) 16]))
    (cellWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk lanesWE := run ProverX64V3Clmul.Std.RawVecGrowOne2.code
    (jumpTable ProverX64V3Clmul.Std.RawVecGrowOne2.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk lanesWP := run ProverX64V3Clmul.Std.RawVecGrowOne2.code
    (jumpTable ProverX64V3Clmul.Std.RawVecGrowOne2.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<[u64; 25]>` (`lean_vm_core`, the KECCAK handler's lanes)'s `grow_one` meets `GrowOneSpecFor`**, given
the contract of the `finish_grow` it calls with 48 bytes less of stack. -/
theorem lanes_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne2.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 200) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor lanesGrowOneSym 200 8 rt S :=
  grow_one_fg hp rfl (lanesWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 200) 16]))
    (lanesWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk blockWE := run ProverX64V3Clmul.Bus.LeafBlockGrowOne.code
    (jumpTable ProverX64V3Clmul.Bus.LeafBlockGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk blockWP := run ProverX64V3Clmul.Bus.LeafBlockGrowOne.code
    (jumpTable ProverX64V3Clmul.Bus.LeafBlockGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<leaf::Block>` (`lean_vm_core`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the
`finish_grow` it calls with 48 bytes less of stack. -/
theorem block_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.LeafBlockGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 40) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor blockGrowOneSym 40 8 rt S :=
  grow_one_fg hp rfl (blockWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 40) 16]))
    (blockWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk f64WE := run Gf264F64GrowOne.code
    (jumpTable Gf264F64GrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk f64WP := run Gf264F64GrowOne.code
    (jumpTable Gf264F64GrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<F64>` (`pcs`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the `finish_grow`
it calls with 48 bytes less of stack. -/
theorem f64_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed Gf264F64GrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec pcsFgSym rt Sf 8) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor f64GrowOneSym 8 8 rt S :=
  grow_one_fg hp rfl (f64WE.trans (rfl : _ = some [callLeaf pcsFgSym 8 (some 8) 16]))
    (f64WP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk f192VecWE := run Gf264x3F192GrowOne2.code
    (jumpTable Gf264x3F192GrowOne2.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk f192VecWP := run Gf264x3F192GrowOne2.code
    (jumpTable Gf264x3F192GrowOne2.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<Vec<F192>>` (`leanvm_prover_pin`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the `finish_grow`
it calls with 48 bytes less of stack. -/
theorem f192Vec_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed Gf264x3F192GrowOne2.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec pinFgSym rt Sf 24) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor f192VecGrowOneSym 24 8 rt S :=
  grow_one_fg hp rfl (f192VecWE.trans (rfl : _ = some [callLeaf pinFgSym 8 (some 24) 16]))
    (f192VecWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk f192WE := run Gf264x3F192GrowOne3.code
    (jumpTable Gf264x3F192GrowOne3.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk f192WP := run Gf264x3F192GrowOne3.code
    (jumpTable Gf264x3F192GrowOne3.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<F192>` (`primitives`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the `finish_grow`
it calls with 48 bytes less of stack. -/
theorem f192_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed Gf264x3F192GrowOne3.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec primFgSym rt Sf 24) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor f192GrowOneSym 24 8 rt S :=
  grow_one_fg hp rfl (f192WE.trans (rfl : _ = some [callLeaf primFgSym 8 (some 24) 16]))
    (f192WP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk f192x4WE := run Gf264x3F192GrowOne.code
    (jumpTable Gf264x3F192GrowOne.code) [] (GrowOne.entry 15).i
    (GrowOne.entry 15).S

sym_walk f192x4WP := run Gf264x3F192GrowOne.code
    (jumpTable Gf264x3F192GrowOne.code) [] (GrowOne.post 15).i
    (GrowOne.post 15).S

/-- **`RawVec<[F192; 4]>` (`keccak_gkr`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of `keccak_gkr`'s
`finish_grow` with 48 bytes less of stack. -/
theorem f192x4_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed Gf264x3F192GrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpecK kgkrFgSym rt Sf 96) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor f192x4GrowOneSym 96 8 rt S :=
  grow_one_gen (Pre := fun σ => FgPreK rt Sf 96 σ) hp rfl
    (f192x4WE.trans (rfl : _ = some [callLeaf kgkrFgSym 96 none 15]))
    (f192x4WP.trans rfl) hfg
    (fun _ _ m hc h8 _ => ⟨hc.1, hc.2.1, by rw [h8]; rfl, hc.2.2.2⟩) hS (by decide) (by decide)

end

end ProverAsm.Runtime.X64.GrowOneCopies
