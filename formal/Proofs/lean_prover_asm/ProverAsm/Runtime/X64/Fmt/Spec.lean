module

public import ProverAsm.Runtime.X64.Fmt.Num
public import ProverAsm.Runtime.X64.Fmt.Inner
public import ProverAsm.Runtime.X64.Fmt.Placed
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `format_inner`'s contract, from the pinned code

`formatInner_spec`: `FormatInnerSpec` (`ProverX64V3Clmul/Execute/FormatContract.lean`) from the thirteen functions'
placed code (`FmtPlaced`) and the runtime's `malloc`, `realloc` and `memcpy`.
-/

namespace ProverAsm.Runtime.X64.Fmt

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime.X64.Fmt.Disp ProverAsm.Runtime.X64.Fmt.WStr

set_option Elab.async false

public section

section
variable [Host] [View] {rt : Runtime} {S S0 : Nat}

/-- **`write_str` meets its contract.** -/
theorem writeStr_spec {tr : Steps} [TakesV tr]
    (hp : FmtPlaced) {L : List (BitVec 64 × Nat)} (hlib : LibV tr rt S0 L)
    (hS : S0 + 160 ≤ S) (σ : RtState) (a : BitVec 64) (b : SBuf) (bs : List UInt8) :
    WSpec tr writeStrLabel rt S σ L a b bs (WStrPre rt S σ L a b bs) := by
  obtain ⟨_, hg⟩ := hp.grow
  obtain ⟨_, hr⟩ := hp.reserve
  obtain ⟨_, hw⟩ := hp.writeStr
  exact wstr_spec_of (Sf := S0 + 112) (Sm := S0) hw (by omega) (by omega)
    (fun _ _ ↦ Rsv.rsv_spec (Sf := S0 + 48) hr (by omega) fun _ _ ↦ Grow.grow_spec hg hlib (Nat.le_refl _)) hlib

/-- **Each argument's `Display::fmt` meets its contract.** -/
theorem disp_spec {tr : Steps} [TakesV tr]
    (hp : FmtPlaced) {L : List (BitVec 64 × Nat)} (hlib : LibV tr rt S0 L)
    (hS : S0 + 208 ≤ S) (hS' : 224 ≤ S) (σ : RtState) (a : BitVec 64) (b : SBuf)
    (x : FmtArg) (t : List UInt8) : ∀ l ∈ x.fmts, WSpec tr l rt S σ L a b t (DispPre rt S σ L a b x t) := by
  obtain ⟨_, hpd⟩ := hp.pad
  obtain ⟨_, hpi⟩ := hp.padIntegral
  obtain ⟨_, hpx⟩ := hp.writePrefix
  have pad : ∀ σ b, WSpec tr padSym rt S σ L a b t (PadPre rt S σ L a b t) := fun _ _ ↦
    pad_spec hpd (by omega) fun σ b ↦ writeStr_spec hp hlib (by omega) σ a b t
  have padI : ∀ σ b, WSpec tr padIntSym rt (S - 48) σ L a b t (PadIntPre rt (S - 48) σ L a b t) := fun _ _ ↦
    padInt_spec (Sf := 48) hpi (by omega) (fun _ _ ↦ prefix_spec hpx (Nat.le_refl _))
      fun σ b ↦ writeStr_spec hp hlib (by omega) σ a b t
  intro l hl
  cases x with
  | str p q n =>
    simp only [FmtArg.fmts, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · obtain ⟨_, h⟩ := hp.strVerifier
      exact strVerifier_spec h pad
    · obtain ⟨_, h⟩ := hp.strCore
      exact strCore_spec h pad
  | string p q n =>
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨_, h⟩ := hp.string
    exact string_spec h pad
  | u32 p =>
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨_, h⟩ := hp.u32
    exact Num.u32_spec (Sf := S - 48) h (by omega) padI
  | usize p =>
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨_, h⟩ := hp.usize
    exact Num.usize_spec (Sf := S - 48) h (by omega) padI

/-- **`format_inner` meets its contract** under any step relation that takes the steps in the view, with the library's
functions under it. -/
theorem formatInner_specV {tr : Steps} [TakesV tr] {σ : RtState} {ps : List FmtPiece} {xs : List FmtArg}
    {ts : List (List UInt8)} (hp : FmtPlaced) (hlib : LibV tr rt S0 σ.live) (hS : S0 + 400 ≤ S) (hS' : 416 ≤ S) :
    SpecOr tr (FStop (fmtTemplate ps).length (fmtText ps ts).length) (Kraken.label! fmtInnerLabel)
      (fun m ↦ FormatInnerPre rt S σ ps xs ts m ∧ Inner.FmtUse S σ m (fmtRegs ps xs m))
      (FormatInnerPost rt S σ (fmtText ps ts)) := by
  obtain ⟨_, hi⟩ := hp.inner
  obtain ⟨_, hw⟩ := hp.write
  refine Inner.inner_spec (Sf := S - 80) hi (by omega) (by omega) hlib fun _ a _ ↦ ?_
  exact Write.write_spec (Sf := S - 192) hw (by omega) (fun σ b bs ↦ writeStr_spec hp hlib (by omega) σ a b bs)
    fun σ b x t ↦ disp_spec hp hlib (by omega) (by omega) σ a b x t

omit [View] in
/-- **`format_inner` meets its contract** in the program's own run, with the stop `FStop`. -/
theorem formatInner_specS (hp : FmtPlaced) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec S0)
    (hS : S0 + 400 ≤ S) (hS' : 416 ≤ S) : FormatInnerSpecS (step1 Host.exe) rt S :=
  fun σ _ _ _ m hm ↦
    letI : View := ⟨fun _ ↦ True, fun _ ↦ True, fun _ ↦ True, fun _ ↦ True, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
      fun _ _ _ _ _ ↦ trivial⟩
    haveI : TakesV (step1 Host.exe) := ⟨fun _ _ h ↦ Kraken.Effects.AllAcc.all h⟩
    have hlib : LibV (step1 Host.exe) rt S0 σ.live :=
      { malloc := fun σ m h ↦ hmal σ m h.1
        realloc := fun σ n0 m h ↦ hre σ n0 m h.1
        memcpy := fun m h ↦ hmc m h.1 }
    formatInner_specV hp hlib hS hS' m ⟨hm, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
      fun _ _ _ _ ↦ trivial⟩

omit [View] in
/-- **`format_inner` stops only at a failed allocation**, for a template and a text of at most `2 ^ 60` bytes: a
capacity overflow needs more. -/
theorem formatInner_alloc (hp : FmtPlaced) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec S0)
    (hS : S0 + 400 ≤ S) (hS' : 416 ≤ S) (σ : RtState) (ps : List FmtPiece) (args : List FmtArg)
    (ts : List (List UInt8)) (h1 : (fmtTemplate ps).length ≤ 2 ^ 60) (h2 : (fmtText ps ts).length ≤ 2 ^ 60) :
    SpecOr (step1 Host.exe) AllocStop (Kraken.label! fmtInnerLabel) (FormatInnerPre rt S σ ps args ts)
      (FormatInnerPost rt S σ (fmtText ps ts)) := fun m hm ↦
  (formatInner_specS hp hmal hre hmc hS hS' σ ps args ts m hm).monoR fun _ h ↦
    h.imp_right (·.2 ⟨h1, h2⟩)

omit [View] in
/-- **`format_inner` meets its contract.** -/
theorem formatInner_spec (hp : FmtPlaced) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec S0)
    (hS : S0 + 400 ≤ S) (hS' : 416 ≤ S) : FormatInnerSpec rt S :=
  fun σ ps args ts m hm ↦ (formatInner_specS hp hmal hre hmc hS hS' σ ps args ts m hm).monoR fun _ h ↦ h.imp_right (·.1)

end

end

#guard_axioms formatInner_specV
#guard_axioms formatInner_spec
#guard_axioms formatInner_alloc

end ProverAsm.Runtime.X64.Fmt
