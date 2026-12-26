module

public import ProverX64V3Clmul.Shim.Callees.Frame
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Prove.IsaOp
public import Bridge.ProverX64V3Clmul.Code.Prove.IsaRHint
public import Bridge.ProverX64V3Clmul.Code.Prove.VecVec
public import Bridge.ProverX64V3Clmul.Code.Prove.VecWithU32
import Elf.X64.Sym.Cfg.RtPost
public meta import ProverX64V3Clmul.Shim.Callees.Frame
public meta import ProverAsm.Runtime.X64.GrowOneCopies
public meta import Bridge.ProverX64V3Clmul.Code.Prove.IsaOp
public meta import Bridge.ProverX64V3Clmul.Code.Prove.IsaRHint
public meta import Bridge.ProverX64V3Clmul.Code.Prove.VecVec
public meta import Bridge.ProverX64V3Clmul.Code.Prove.VecWithU32

/-!
# `vec_with::<T>`, every copy

`leanvm_prover_pin::vec_with::<T>(out, n)` (RDI, RSI) returns in the 24 bytes at `out` a
`Status<Vec<T>>` (`VwSpecAl`), for `T` of `size` bytes aligned to `al`: for `n = 0` the empty `Vec`
(capacity `0`, the dangling pointer `al`, length `0`); else it calls the pin's
`finish_grow(tmp, 0, al, n, al, size)` (`FgSpecAl`) with `tmp` 24 bytes of its frame, and returns
the `Vec` of capacity `n`, the new block and length `0`, or, where `finish_grow` reports the error
`1` in `tmp`, `ALLOC_FAILED`: the capacity word all ones (the `Err` niche), the `u32` `4` at byte
`8`, the live blocks unchanged.

The copies differ only in the alignment (RDX, R8, the dangling pointer) and the size (R9) they pass
`finish_grow`. One proof serves them all (`vec_with_gen`), from the two walks of a copy
(`entryLeaves al size`, `postLeaves`); the copies for `isa::Op` (48 bytes), `isa::RHint` (40) and
`Vec<F192>` (24), aligned to `8`, and for `u32` (4 bytes aligned to `4`, `u32_spec`) are its
instances.

The cuts: the entry (the frame of 48 bytes, the two pushes, 24 bytes and the callee's return slot;
`out`, `Frame.lean`), and `post` after the call (`tmp`'s first two words the ghosts `20` and `21`).
-/

namespace ProverX64V3Clmul.Shim.Callees.VecWith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Runtime.X64.FinishGrow (FgPreAl FgPostAl FgSpecAl rsp_sub add_ofNat_sub inRange_nat
  unm_of_kept word_at old)
open ProverAsm.Runtime.X64.GrowOneCopies (pinFgSym)

set_option Elab.async false

@[expose] public section

/-! ## The contract -/

/-- `out`, the object at RDI: 24 bytes. -/
abbrev objs : List (Reg64 × Nat) := [(.rdi, 24)]

/-- `vec_with`'s precondition: the frame's (`FPre`) with `out`'s 24 bytes at RDI. -/
abbrev VwPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  FPre rt S σ objs m

/-- **`vec_with`'s postcondition** for elements of `size` bytes aligned to `al`: DF clear; the
runtime from `σ` to some `σ'`, memory changed only in `out` (`RtPost`), the runtime owning only
what it owned or what was not data memory; at `out` `ALLOC_FAILED` (the capacity word all ones, the
bytes `4, 0, 0, 0` at `8`, the live blocks unchanged), or the `Vec` of capacity `n` (RSI) and length `0` whose pointer `q` is
the dangling `al` for `n = 0`, else a new live block of `size · n` bytes, aligned to `al`, the
allocator's. Either way the hole is left alone (`HoleKept`, `finish_grow`'s). -/
def VwPostAl [Kraken.Labels] (al size : Nat) (rt : Runtime) (S : Nat) (σ : RtState)
    (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let n := (reg m .rsi).toNat; let q := word m'.dmem (out + 8#64)
  m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (InRange out 24) m m' ∧
    (∀ a, σ'.own a → σ.own a ∨ (m.dmem.get? a).isNone) ∧ HoleKept m m' ∧
    ((word m'.dmem out = BitVec.ofNat 64 (2 ^ 64 - 1) ∧ BytesAt m'.dmem (out + 8#64) [4, 0, 0, 0] ∧
        σ'.live = σ.live) ∨
      (word m'.dmem out = reg m .rsi ∧ word m'.dmem (out + 16#64) = 0#64 ∧
        ((n = 0 ∧ q = BitVec.ofNat 64 al ∧ σ'.live = σ.live) ∨
          (n ≠ 0 ∧ q ≠ 0 ∧ q.toNat % al = 0 ∧ size * n + al ≤ 2 ^ 63 ∧
            Handed S σ σ' (fun _ ↦ False) m m' q (size * n) ∧ σ'.live = (q, size * n) :: σ.live))))

/-- **`vec_with`'s postcondition** for elements aligned to `8`, the copies `vec_with_gen` serves. -/
abbrev VwPost [Kraken.Labels] (size : Nat) (rt : Runtime) (S : Nat) (σ : RtState)
    (m m' : MachineData) : Prop :=
  VwPostAl 8 size rt S σ m m'

/-- **`vec_with`'s contract** at the copy `sym`, for elements of `size` bytes aligned to `al`, for
every runtime state. -/
def VwSpecAl [Host] (sym : Label) (al size : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! sym) (VwPre rt S σ) (VwPostAl al size rt S σ)

/-- **`vec_with`'s contract** at the copy `sym`, for elements aligned to `8`. -/
abbrev VwSpec [Host] (sym : Label) (size : Nat) (rt : Runtime) (S : Nat) : Prop :=
  VwSpecAl sym 8 size rt S

/-! ## The cuts and their walks -/

/-- The entry: the frame (two pushes, 24 bytes, the callee's return slot: 48 bytes) and `out`; the
call of `finish_grow` returns to directive 26. -/
abbrev entry : Cut2 := entryC 48 objs 26

/-- After the call: RSP 8 into the frame, RBX `out`, R14 `n`, the other callee-saved registers
the entry's; `tmp`'s first two words, `finish_grow`'s result, the ghosts 20 and 21. -/
def post : Cut2 where
  i := 26
  rs := [(17, 56), (Reg64.rdi.idx, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var Reg64.rsi.idx),
    (.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx),
    (.r15, .var Reg64.r15.idx)]
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var Reg64.r14.idx⟩, ⟨0, 32, 8, .var Reg64.rbx.idx⟩,
    ⟨0, 8, 8, .var 20⟩, ⟨0, 16, 8, .var 21⟩]
  dirty := [(0, 0, 48)]

/-- `n ≠ 0`. -/
abbrev nz : SBool := (SBool.cmp .eq .W64 (.bin .and .W64 (.var 4) (.var 4)) (.lit 0)).not

/-- The flags at the call of `finish_grow`. -/
def callFlags : SFlags where
  cf := some (.lit false)
  zf := some (.lit true)
  sf := some (.lit false)
  of := some (.lit false)

/-- The flags at the return. -/
def retFlags : SFlags where
  cf := some (.cmp .addC .W64 (.lit 24) (.ptr 0 8))
  zf := some (.cmp .eq .W64 (.ptr 0 32) (.lit 0))
  sf := some (.msb .W64 (.ptr 0 32))
  of := some (.cmp .addV .W64 (.lit 24) (.ptr 0 8))

/-- **The entry walk's leaves**, for elements of `size` bytes aligned to `al`: `n ≠ 0`, the call of
`finish_grow` (R8 `al`, R9 `size`, RCX `n`, RSI `0`, RDX `al`, RDI `tmp`); `n = 0`, the empty `Vec`
(the dangling pointer `al`) and the return. -/
def entryLeaves (al size : Nat) : List Leaf :=
  [{ conds := [(nz, true)]
     S :=
      { regs := [some (.var 0), some (.ptr 1 0), some (.var 4), some (.lit al), some (.lit 0),
          some (.ptr 0 8), some (.ptr 0 0), some (.var 7), some (.lit al), some (.lit size),
          some (.var 10), some (.var 11), some (.var 12), some (.var 13), some (.var 4),
          some (.var 15)]
        flags := callFlags
        mem := [⟨0, 0, 8, .retAddr⟩, ⟨0, 32, 8, .var 1⟩, ⟨0, 40, 8, .var 14⟩]
        regions := [56, 24]
        known := [⟨0, 48, 8, .var 16⟩] }
     stop := .call pinFgSym 26 },
   { conds := [(nz, false)]
     S :=
      { regs := [some (.lit al), some (.var 1), some (.var 2), some (.var 3), some (.var 4),
          some (.ptr 1 0), some (.ptr 0 56), some (.var 7), some (.var 8), some (.var 9),
          some (.var 10), some (.var 11), some (.var 12), some (.var 13), some (.var 14),
          some (.var 15)]
        flags := retFlags
        mem := [⟨1, 16, 8, .lit 0⟩, ⟨1, 8, 8, .lit al⟩, ⟨1, 0, 8, .lit 0⟩, ⟨0, 32, 8, .var 1⟩,
          ⟨0, 40, 8, .var 14⟩]
        regions := [56, 24]
        known := [⟨0, 48, 8, .var 16⟩] }
     stop := .ret (.var 16) }]

/-- The frame's words the walk after the call knows. -/
def knownP : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 14⟩, ⟨0, 32, 8, .var 1⟩, ⟨0, 8, 8, .var 20⟩,
    ⟨0, 16, 8, .var 21⟩]

/-- **The walk after `finish_grow`'s leaves**: its success, the `Vec` (capacity `n`, the new
block, length `0`); its error, `ALLOC_FAILED`. -/
def postLeaves : List Leaf :=
  [{ conds := [(.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 20)) (.lit 0), true)]
     S :=
      { regs := [some (.var 21), some (.var 1), some (.reg .rcx), some (.reg .rdx), some (.reg .rsi),
          some (.ptr 1 0), some (.ptr 0 56), some (.var 7), some (.reg .r8), some (.reg .r9),
          some (.reg .r10), some (.reg .r11), some (.var 12), some (.var 13), some (.var 14),
          some (.var 15)]
        flags := retFlags
        mem := [⟨1, 16, 8, .lit 0⟩, ⟨1, 8, 8, .var 21⟩, ⟨1, 0, 8, .var 4⟩]
        regions := [56, 24]
        known := knownP }
     stop := .ret (.var 16) },
   { conds := [(.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 20)) (.lit 0), false)]
     S :=
      { regs := [some (.reg .rax), some (.var 1), some (.reg .rcx), some (.reg .rdx),
          some (.reg .rsi), some (.reg .rdi), some (.ptr 0 56), some (.var 7), some (.reg .r8),
          some (.reg .r9), some (.reg .r10), some (.reg .r11), some (.var 12), some (.var 13),
          some (.var 14), some (.var 15)]
        flags := retFlags
        mem := [⟨1, 0, 8, .lit 18446744073709551615⟩, ⟨1, 8, 4, .lit 4⟩]
        regions := [56, 24]
        known := knownP }
     stop := .ret (.var 16) }]

/-- After `finish_grow`: `n ≠ 0`, the hole as at the entry; `tmp`'s first word (ghost 20) the
error `1`, the live blocks unchanged, or `0` and the new block (ghost 21) aligned to `al`. -/
def PostP [Kraken.Labels] (al size : Nat) (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ reg m0 .rsi ≠ 0 ∧ HoleKept m0 d ∧ ∃ σ1, RtAt rt σ0 m0 [] σ1 d ∧
    ((g 20 = 1#64 ∧ σ1.live = σ0.live) ∨ (g 20 = 0#64 ∧ g 21 ≠ 0 ∧ (g 21).toNat % al = 0 ∧
      size * (reg m0 .rsi).toNat + al ≤ 2 ^ 63 ∧
      Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 21) (size * (reg m0 .rsi).toNat) ∧
      σ1.live = (g 21, size * (reg m0 .rsi).toNat) :: σ0.live))

/-- The function's return, its contract's. -/
def Done [Kraken.Labels] (al size : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ VwPostAl al size rt S σ0 m0 st.data

/-- The `tmp` slot `finish_grow` writes: 8 bytes into the frame. -/
abbrev tmpA (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 40

end

/-! ## The proof -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf al size : Nat} {σ0 : RtState} {m0 : MachineData}
  {code : List Directive} {jt : List (Nat × Nat)}

/-- `tmp`'s bytes are on the stack, the return address included. -/
theorem tmp_scr (hpre : VwPre rt S σ0 m0) (hS : 48 ≤ S) {a : BitVec 64}
    (h : InRange (tmpA m0) 24 a) : scratchRet m0 S a ∧ (rspOf m0).toNat - 40 ≤ a.toNat ∧
      a.toNat < (rspOf m0).toNat - 16 := by
  obtain ⟨hS0, hS1, -⟩ := hpre.2.1.1
  have h40 := rsp_sub (x := rspOf m0) (n := 40) (by omega)
  rw [inRange_iff (by rw [h40]; omega), h40] at h
  refine ⟨?_, by omega, by omega⟩
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

omit [Host] in
/-- Four bytes a leaf wrote, the `u32` `4`. -/
theorem bytes4 [Kraken.Labels] {env : Env} {S' : SState} {m : MachineData} (hm : Match env S' m)
    {r : Nat} {b : BitVec 64} {n off : Nat} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 4 ≤ n) (hw : ∀ t < 4, findWrite r (off + t) S'.mem = some (.lit 4, t)) :
    BytesAt m.dmem (b + BitVec.ofNat 64 off) [4, 0, 0, 0] := by
  intro t ht
  simp only [List.length_cons, List.length_nil] at ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
  unfold memByte
  rw [hw t ht]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Sym.eval] <;> rfl

/-- The regions of `post` are `frameRs`. -/
theorem post_regions {O : BitVec 64 → Prop} {rel : Option (BitVec 64 → Prop)}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 O H post P g st rel) : post.regions g = frameRs 48 objs m0 := by
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hA.fixed.base]; bv_omega
  show [(g 17, 56), (g 5, 24)] = _
  rw [h17, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  rfl

omit [Host] in
/-- What `vec_with` writes is `out`'s. -/
theorem wr_out {a : BitVec 64} (h : WrIn objs [1] m0 a ∨ InRegions [] a) : InRange (reg m0 .rdi) 24 a :=
  h.elim wrIn_one.mp fun ⟨_, hr, _⟩ ↦ by cases hr

/-- The runtime owns what it owned or what was not data memory. -/
theorem own_of {σ1 : RtState} {d : MachineData} (h : RtAt rt σ0 m0 [] σ1 d) :
    ∀ a, σ1.own a → σ0.own a ∨ (m0.dmem.get? a).isNone := fun a ha ↦
  (h.2.2.2 a ha).imp_right fun h ↦ h.elim id fun ⟨_, hr, _⟩ ↦ by cases hr

/-- **After `finish_grow`**: the `Vec` of capacity `n` and the new block, or `ALLOC_FAILED`. -/
theorem post_step (hp : Placed code k) (hP : run code jt [] post.i post.S = some postLeaves)
    (hS : 48 ≤ S) (hpre : VwPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S 48 m0 []) NoH post (PostP al size rt σ0 S m0) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done al size rt S σ0 m0) st := by
  have hreg : (post.envAt k g st.data).regions = frameRs 48 objs m0 := post_regions hA
  have hb1 : (post.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  obtain ⟨hdf, hn0, hh, σ1, hrt, hcase⟩ := hA.p
  refine At2.walk hp hA (cuts := []) (jt := jt) hP ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `finish_grow` succeeded: the `Vec`.
    have hc1 : CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (g 20)) (BitVec.ofNat 64 0) = true :=
      hc.1
    rcases hcase with ⟨h1, -⟩ | ⟨-, hq, hal, hb, hH, hlv⟩
    · rw [h1] at hc1
      exact absurd hc1 (by decide)
    obtain ⟨h1, h2, hdf', hrt', hpost, hso, -⟩ := exit_rt_rt hpre (oldOk_nil _ _ _) hS hA hreg hm hpc
      (wr := [1]) (lim := [(1, 0, 24)]) rfl rfl rfl hdf hrt
    have hw0 := word_at hm (r := 1) (off := 0) (v := .var 4) hb1 (by decide) (by decide +kernel)
    have hw8 := word_at hm (r := 1) (off := 8) (v := .var 21) hb1 (by decide) (by decide +kernel)
    have hw16 := word_at hm (r := 1) (off := 16) (v := .lit 0) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    have hg4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
    refine .done _ ⟨h1, h2, hdf', σ1, ProverAsm.Runtime.X64.FinishGrow.rtpost_mono hpost
      fun _ h ↦ wr_out h, own_of hrt', hole_ent hh hso fun _ h ↦ h.1, .inr ⟨hw0.trans hg4, hw16,
      .inr ⟨fun h ↦ hn0 (BitVec.eq_of_toNat_eq h), ?_⟩⟩⟩
    show word st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 8) ≠ 0 ∧ _
    rw [hw8]
    exact ⟨hq, hal, hb, handed_kept hH (hm.kept_ro hA.wf), hlv⟩
  · -- `finish_grow` failed: `ALLOC_FAILED`, the live blocks unchanged.
    have hc1 : CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (g 20)) (BitVec.ofNat 64 0) = false :=
      hc.1
    have hlv : σ1.live = σ0.live := by
      rcases hcase with ⟨-, h⟩ | ⟨h0, -⟩
      · exact h
      · rw [h0] at hc1
        exact absurd hc1 (by decide)
    obtain ⟨h1, h2, hdf', hrt', hpost, hso, -⟩ := exit_rt_rt hpre (oldOk_nil _ _ _) hS hA hreg hm hpc
      (wr := [1]) (lim := [(1, 0, 24)]) rfl rfl rfl hdf hrt
    have hw0 := word_at hm (r := 1) (off := 0) (v := .lit 18446744073709551615) hb1 (by decide)
      (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    exact .done _ ⟨h1, h2, hdf', σ1, ProverAsm.Runtime.X64.FinishGrow.rtpost_mono hpost
      fun _ h ↦ wr_out h, own_of hrt', hole_ent hh hso fun _ h ↦ h.1,
      .inl ⟨hw0, bytes4 hm (off := 8) hb1 (by decide) (by decide +kernel), hlv⟩⟩

omit [Host] in
/-- A fact of each of the eight bytes of a word. -/
theorem lt8_cases {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ t < 8, P t
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5 | 6, _ => h6
  | 7, _ => h7 | _ + 8, h => absurd h (by omega)

/-- **The entry's walk**: `n = 0` returns the empty `Vec`; else the call of `finish_grow`. -/
theorem entry_step (hp : Placed code k)
    (hE : run code jt [26] entry.i entry.S = some (entryLeaves al size))
    (hfg : FgSpecAl pinFgSym rt Sf size) (hS : Sf + 48 ≤ S) {j : Nat} (hal : al = 2 ^ j) (hj : j ≤ 3)
    (hals : al ≤ size) (hsz : size < 2 ^ 64) (hpre : VwPre rt S σ0 m0) :
    Eventually (step1 Host.exe) (fun st' => Done al size rt S σ0 m0 st' ∨
      ∃ g', At2 k m0 48 (Out σ0 S 48 m0 []) NoH post (PostP al size rt σ0 S m0) g' st'
        (rtRel σ0.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hS48 : 48 ≤ S := by omega
  have hA := (entry_at 26 [] (k := k) hpre (oldOk_nil _ _ _) hS48).toRel (rel := rtRel σ0.own)
  have hreg : (entry.envAt k (g0 48 m0) m0).regions = frameRs 48 objs m0 :=
    entry_regions 48 objs 26 [] m0
  have hb0 : (entry.envAt k (g0 48 m0) m0).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [hreg]; rfl
  have hb1 : (entry.envAt k (g0 48 m0) m0).regions[1]? = some (reg m0 .rdi, 24) := by
    rw [hreg]; rfl
  have hbase0 : (entry.envAt k (g0 48 m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 48 :=
    Env.base_eq (env := entry.envAt k (g0 48 m0) m0) hb0
  have hg4 : g0 48 m0 4 = reg m0 .rsi := hA.fixed.regs .rsi
  obtain ⟨hS0, hS1, -⟩ := hpre.2.1.1
  refine At2.walk hp hA (cuts := [26]) (jt := jt) hE ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `n ≠ 0`: the call of `finish_grow`.
    have hz : (SBool.not (ProverAsm.Runtime.X64.FinishGrow.cZero (.var 4))).eval
        (entry.envAt k (g0 48 m0) m0) = true := hc.1
    simp only [SBool.eval, Bool.not_eq_true'] at hz
    have hn0 : reg m0 .rsi ≠ 0 := fun h ↦ by
      have := ProverAsm.Runtime.X64.FinishGrow.cZero_spec hz
      exact absurd (this.trans (decide_eq_true (hg4.trans h))) (by decide)
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 48 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [hbase0]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = tmpA m0 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 8) rfl]
      show (entry.envAt k (g0 48 m0) m0).base 0 + BitVec.ofInt 64 8 = _
      rw [hbase0]
      bv_omega
    have hrcx : reg st1.data .rcx = reg m0 .rsi := (hm.regs .rcx (.var 4) rfl).trans hg4
    have hrsi : reg st1.data .rsi = 0 := hm.regs .rsi (.lit 0) rfl
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) rfl
    have hW1 : ∀ a, InLim (entry.envAt k (g0 48 m0) m0) [(0, 0, 48)] a → Ent σ0 S 48 m0 [] a :=
      fun a h => inLim_ent hpre (oldOk_nil _ _ _) hS48 hreg (wr := []) rfl h
    have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
      hso1 a fun h => (hW1 a h).2 (.inl ha)
    have hgs := ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.2.1.2.2.2.2.1 hso1
      (inLim_not_got hpre hS48 hreg (wr := []) rfl)
    have hPc := rtpre_callee hpre hS (by decide) hrsp hk1 hinv hgs
    have hold : old size st1.data = [] := ProverAsm.Runtime.X64.FinishGrow.old_of_eq hrsi
    have h40 := rsp_sub (x := rspOf m0) (n := 40) (by omega)
    have hn1 : 1 ≤ (reg m0 .rsi).toNat := by
      have : (reg m0 .rsi).toNat ≠ 0 := fun h ↦ hn0 (BitVec.eq_of_toNat_eq h)
      omega
    have hnb : ProverAsm.Runtime.X64.FinishGrow.nbOf size st1.data = size * (reg m0 .rsi).toNat := by
      unfold ProverAsm.Runtime.X64.FinishGrow.nbOf; rw [hrcx]
    have hal8 : al ≤ 8 := by rw [hal]; exact Nat.pow_le_pow_right (by decide) hj
    have hr8 : (reg st1.data .r8).toNat = al := by
      rw [show reg st1.data .r8 = _ from hm.regs .r8 (.lit al) rfl]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hal8 (by decide))
    have hFg : FgPreAl rt Sf size σ0 st1.data := by
      refine ⟨hm.df.trans hA.p, hPc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr8]; exact ⟨hal ▸ Nat.two_pow_pos j, hal8⟩
      · rw [show reg st1.data .r9 = _ from hm.regs .r9 (.lit size) rfl]
        exact Nat.mod_eq_of_lt hsz
      · rw [hnb, hr8]; exact Nat.le_trans hals (Nat.le_mul_of_pos_right _ hn1)
      · rw [hold]; intro b hb; cases hb
      · rw [hrdi]
        intro i hi
        have ht := tmp_scr hpre hS48 (a := tmpA m0 + BitVec.ofNat 64 i)
          (by unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hi)
        exact hk1 _ (stack_ok hpre (by omega) (by omega)).1
      · rw [hrdi]; unfold NoWrap; rw [h40]; omega
      · rw [hrdi, hrsp]
        unfold Apart
        rw [h40, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
        omega
      · rw [hrdi]
        intro i hi
        have ht := tmp_scr hpre hS48 (a := tmpA m0 + BitVec.ofNat 64 i)
          (by unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hi)
        exact (stack_ok hpre (by omega) (by omega)).2
      · rw [hold]; intro r hr; cases hr
      · rw [hrdi]
        intro l hl i hi h
        exact hpre.2.1.2.2.2.2.2 l hl i hi (tmp_scr hpre hS48 h).1
    refine Eventually.mono (At2.call hA hm hpc (hfg σ0) hFg rfl (B := post) (σ := [])
      (res := []) (resM := [(0, 8, 20), (0, 16, 21)]) (p := 2) (lim := [(0, 0, 48)])
      (clim := [(0, 8, 32)]) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sf a ∨ (st1.data.dmem.get? a).isNone)
      rfl ?_) fun st2 h => .inr ⟨_, h⟩
    intro st2 ⟨hdf2, σ1, hrp, hown, hres⟩
    have hgift : ∀ a, (InRange (reg st1.data .rdi) 24 a ∨ InRegions (old size st1.data) a) →
        InLim (entry.envAt k (g0 48 m0) m0) [(0, 8, 32)] a := by
      rintro a (h | ⟨r, hr, -⟩)
      · rw [hrdi] at h
        obtain ⟨-, h1, h2⟩ := tmp_scr hpre hS48 h
        refine ⟨(0, 8, 32), List.mem_singleton_self _, _, _, hb0, ?_, ?_⟩ <;>
          simp only <;> rw [rsp_sub (by omega)] <;> omega
      · rw [hold] at hr; cases hr
    refine ⟨⟨hrp.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_,
        hrp.1.2.map_rt fun a h ↦ h.elim (fun h ↦ ⟨.inl h, .inl h⟩) fun ⟨r, hr, _⟩ ↦ by
          (rw [hold] at hr; cases hr),
        hrp.1.1⟩, (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] [(0, 8, 20), (0, 16, 21)]) (gC_gok _ _ _ _ _)
        (by decide +kernel) (h.elim id False.elim)), ?_⟩
    · rcases h with h | h | h | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inl h)))
      · exact .inl (hgift a h)
      · exact .inr (.inl (.inr (.inr h)))
    · rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inl (scratch_out hpre hS hrsp h)
      · exact .inr (unm_of_kept hk1 h)
    · have he := (regions_ent hpre (oldOk_nil _ _ _) hS48 hreg hr).2 i hi
      rcases h with h | h | h
      · exact he.2 (.inl h)
      · exact he.2 (scratch_out hpre hS hrsp h)
      · have := hk1 _ he.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · -- `PostP`
      have he8 : (entry.envAt k (g0 48 m0) m0).base 0 + BitVec.ofNat 64 8 = reg st1.data .rdi := by
        rw [hbase0, hrdi]; bv_omega
      have he16 : (entry.envAt k (g0 48 m0) m0).base 0 + BitVec.ofNat 64 16 =
          reg st1.data .rdi + 8#64 := by
        rw [hbase0, hrdi]; bv_omega
      have hrt : RtAt rt σ0 m0 [] σ1 st2.data := ⟨hrp.2.1, hrp.2.2.1, ⟨hrp.got, hrp.threads⟩, fun a ha ↦ by
        rcases hown a ha with h | h | ⟨r, hr, -⟩
        · exact .inl h
        · exact .inr (.inl (unm_of_kept hk1 h))
        · rw [hold] at hr; cases hr⟩
      have hg20 : gC [] [] [(0, 8, 20), (0, 16, 21)] (entry.envAt k (g0 48 m0) m0) st2.data 20 =
          word st2.data.dmem (reg st1.data .rdi) := by
        show word _ (_ + BitVec.ofNat 64 8) = _
        rw [he8]
      have hg21 : gC [] [] [(0, 8, 20), (0, 16, 21)] (entry.envAt k (g0 48 m0) m0) st2.data 21 =
          word st2.data.dmem (reg st1.data .rdi + 8#64) := by
        show word _ (_ + BitVec.ofNat 64 16) = _
        rw [he16]
      have hhk : HoleKept st1.data st2.data :=
        hres.elim (fun h ↦ h.2.2.2) fun h ↦ h.2.2.2.2.2.2.2
      refine ⟨hdf2, hn0, (hole_ent (.refl m0) hso1 fun a h ↦ (hW1 a h).1).trans hhk, σ1, hrt, ?_⟩
      rw [hg20, hg21]
      rcases hres with h | ⟨h0, hb, hq, hma, hH, -, hlv, -⟩
      · exact .inl ⟨h.1, h.2.1⟩
      · rw [hnb, hr8] at hb
        rw [hnb] at hma hH hlv
        rw [hold, List.foldl_nil] at hlv
        have hq8 : (word st2.data.dmem (reg st1.data .rdi + 8#64)).toNat % al = 0 := by
          rw [hal]
          exact hma j (by omega) (hal ▸ Nat.le_trans hals (Nat.le_mul_of_pos_right _ hn1))
        exact .inr ⟨h0, hq, hq8, hb, handed_up hpre (oldOk_nil _ _ _) (G' := fun _ ↦ False)
          (hG' := fun _ h ↦ h.elim) (G := InRegions (old size st1.data))
          (fun a ⟨r, hr, _⟩ ↦ by rw [hold] at hr; cases hr) hk1 hH, hlv⟩
  · -- `n = 0`: the empty `Vec`.
    have hz : (SBool.not (ProverAsm.Runtime.X64.FinishGrow.cZero (.var 4))).eval
        (entry.envAt k (g0 48 m0) m0) = false := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at hz
    have hn : reg m0 .rsi = 0 := by
      have := ProverAsm.Runtime.X64.FinishGrow.cZero_spec hz
      rw [← hg4]; exact of_decide_eq_true this.symm
    obtain ⟨h1, h2, hdf', hrt', hpost, hso, -⟩ := exit_rt_rt hpre (oldOk_nil _ _ _) hS48 hA hreg hm hpc
      (wr := [1]) (lim := [(0, 0, 48), (1, 0, 24)]) rfl rfl rfl hA.p
      (σ1 := σ0) ⟨hpre.2.1.2.1, hpre.2.1.2.2.1, ProverAsm.Runtime.RtTail.refl hpre.2.1.2.2.2.2.1, fun a h => .inl h⟩
    -- the leaf's writes hold the alignment `al`, a variable: by cases on the byte, not `decide`
    have hw0 := word_at hm (r := 1) (off := 0) (v := .lit 0) hb1 (by decide)
      (lt8_cases rfl rfl rfl rfl rfl rfl rfl rfl)
    have hw8 := word_at hm (r := 1) (off := 8) (v := .lit al) hb1 (by decide)
      (lt8_cases rfl rfl rfl rfl rfl rfl rfl rfl)
    have hw16 := word_at hm (r := 1) (off := 16) (v := .lit 0) hb1 (by decide)
      (lt8_cases rfl rfl rfl rfl rfl rfl rfl rfl)
    rw [BitVec.add_zero] at hw0
    exact .done _ (.inl ⟨h1, h2, hdf', σ0, ProverAsm.Runtime.X64.FinishGrow.rtpost_mono hpost
      fun _ h ↦ wr_out h, fun a h ↦ .inl h, hole_ent (.refl m0) hso fun _ h ↦ h.1,
      .inr ⟨hw0.trans hn.symm, hw16,
      .inl ⟨by rw [hn]; rfl, hw8, rfl⟩⟩⟩)

/-- **Every copy of `vec_with::<T>` meets its contract**, for `T` of `size` bytes aligned to
`al = 2^j ≤ 8`, `al ≤ size`, given its two walks and the pin's `finish_grow`'s contract for every
alignment its code serves (`FgSpecAl`) with 48 bytes less of stack. -/
theorem vec_with_gen {sym : Label} (hp : Placed code k) (hsym : code[0]? = some (.label sym))
    (hE : run code jt [26] entry.i entry.S = some (entryLeaves al size))
    (hP : run code jt [] post.i post.S = some postLeaves)
    (hfg : FgSpecAl pinFgSym rt Sf size) (hS : Sf + 48 ≤ S) {j : Nat} (hal : al = 2 ^ j)
    (hj : j ≤ 3) (hals : al ≤ size) (hsz : size < 2 ^ 64) :
    VwSpecAl sym al size rt S := by
  intro σ0 m0 hpre
  rw [show Kraken.label! sym = Host.addrOf k from hp.label (j := 0) hsym]
  refine Eventually.bind (entry_step hp hE hfg hS hal hj hals hsz hpre) fun st h => ?_
  rcases h with h | ⟨g, h⟩
  · exact .done _ h
  · exact post_step hp hP (by omega) hpre h

end

/-! ## The copies -/

section
open ProverX64V3Clmul.Prove

@[expose] public section

/-- `vec_with::<isa::Op>`. -/
def opSym : Label := "_RINvCs4d0hOShpCcT_17leanvm_prover_pin8vec_withNtCsd8h9mZOP97a_3isa2OpEB2_"

/-- `vec_with::<isa::RHint>`. -/
def rhintSym : Label :=
  "_RINvCs4d0hOShpCcT_17leanvm_prover_pin8vec_withNtCsd8h9mZOP97a_3isa5RHintEB2_"

sym_walk opWE := run IsaOp.code (jumpTable IsaOp.code) [26] entry.i entry.S
sym_walk opWP := run IsaOp.code (jumpTable IsaOp.code) [] post.i post.S
sym_walk rhintWE := run IsaRHint.code (jumpTable IsaRHint.code) [26] entry.i entry.S
sym_walk rhintWP := run IsaRHint.code (jumpTable IsaRHint.code) [] post.i post.S
/-- `vec_with::<Vec<F192>>`. -/
def f192VecSym : Label :=
  "_RINvCs4d0hOShpCcT_17leanvm_prover_pin8vec_withINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EEB2_"

sym_walk f192VecWE := run VecVec.code (jumpTable VecVec.code) [26] entry.i entry.S
sym_walk f192VecWP := run VecVec.code (jumpTable VecVec.code) [] post.i post.S
sym_walk u32WE := run VecWithU32.code (jumpTable VecWithU32.code) [26] entry.i entry.S
sym_walk u32WP := run VecWithU32.code (jumpTable VecWithU32.code) [] post.i post.S

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

/-- **`vec_with::<isa::Op>` meets its contract** (48 bytes). -/
theorem op_spec (hp : Placed IsaOp.code k) (hfg : FgSpecAl pinFgSym rt Sf 48) (hS : Sf + 48 ≤ S) :
    VwSpec opSym 48 rt S :=
  vec_with_gen hp rfl (opWE.trans rfl) (opWP.trans rfl) hfg hS (j := 3) rfl (by decide) (by decide)
    (by decide)

/-- **`vec_with::<isa::RHint>` meets its contract** (40 bytes). -/
theorem rhint_spec (hp : Placed IsaRHint.code k) (hfg : FgSpecAl pinFgSym rt Sf 40)
    (hS : Sf + 48 ≤ S) : VwSpec rhintSym 40 rt S :=
  vec_with_gen hp rfl (rhintWE.trans rfl) (rhintWP.trans rfl) hfg hS (j := 3) rfl (by decide)
    (by decide) (by decide)

/-- **`vec_with::<Vec<F192>>` meets its contract** (24 bytes). -/
theorem f192Vec_spec (hp : Placed VecVec.code k) (hfg : FgSpecAl pinFgSym rt Sf 24)
    (hS : Sf + 48 ≤ S) : VwSpec f192VecSym 24 rt S :=
  vec_with_gen hp rfl (f192VecWE.trans rfl) (f192VecWP.trans rfl) hfg hS (j := 3) rfl (by decide)
    (by decide) (by decide)

/-- **`vec_with::<u32>` meets its contract** (4 bytes aligned to `4`), `decode_hint`'s
`VwU32Spec`. -/
theorem u32_spec (hp : Placed VecWithU32.code k) (hfg : FgSpecAl pinFgSym rt Sf 4)
    (hS : Sf + 48 ≤ S) : VwSpecAl VecWithU32.entryLabel 4 4 rt S :=
  vec_with_gen hp rfl (u32WE.trans rfl) (u32WP.trans rfl) hfg hS (j := 2) rfl (by decide)
    (by decide) (by decide)

end

end

end ProverX64V3Clmul.Shim.Callees.VecWith
