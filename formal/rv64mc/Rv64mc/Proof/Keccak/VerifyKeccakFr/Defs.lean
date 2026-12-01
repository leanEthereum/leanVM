/-
  Rv64mc.Proof.Keccak.VerifyKeccakFr.Defs

  A second contract of `verify_keccak` (function 60) for `walk`: `VerifyKeccakW.FnT`'s with the openings' buffers
  fresh (`FnFr`). Where the mirror's run returns openings, the inputs' point, the slices and, when there are
  committed outputs, their point are each a vector whose capacity is zero or whose buffer of that capacity lies
  between `NEXT` at the entry and at the return (`FreshPost`, `FrV`, `Env.Fresh`), so apart from everything
  allocated before the call (`Env.Fresh.disjoint`).

  The proof splits on the mirror's run. Where it fails, `FreshPost` says nothing and `VerifyKeccakW.total` is the
  contract. Where it returns openings, every `Err` exit of the parts is refuted (its run fails), so the parts are
  re-run with that fact (`hsome`) in place of the epilogue's continuation, and the parts from the committed outputs'
  `concat` on carry, besides `VerifyKeccakW`'s invariants, the freshness of what was allocated since: the outputs'
  point (`XO`, its capacity in `s0` or at `sp + 0x38`, its pointer at `sp + 0x150`), the slices (their capacity and
  pointer in `s3`, `s4`) and the inputs' point (the result's first two words). The joins are `VerifyKeccakW`'s with
  these facts: `I441F`, `J480F`, `J488F`, `I512F`, `TBF`, `TOkF`, `T558F`, and `FInvS` at the epilogue.

  ## Main definitions

  * `FrV`, `FreshAt`, `FreshPost`, `PostFr`, `FnFr`, `RunSome`
  * `XO`, `XO2`, `XS`, `I441F`, `J480F`, `J488F`, `I512F`, `TBF`, `TOkF`, `T558F`, `FInvS`

  ## Main results

  * `FrV.mono`, `frV_of_fresh`, `ret_okS`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.InpTE

namespace Rv64mc.Proof.Keccak.VerifyKeccakFr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **A vector's buffer allocated between `m` and `M`**, read from its capacity word `c` and pointer word `q`: no
    capacity, or `16 c` bytes from `q` between `NEXT` in `m` and in `M`. -/
def FrV (env : Env) (m M : MachineState) (c q : Word) : Prop :=
  c = 0#64 ∨ env.Fresh m M q (Layouts.E.byteSize * c.toNat)

theorem FrV.mono {env : Env} {m M X : MachineState} {c q : Word} (h : FrV env m M c q)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : FrV env m X c q :=
  h.imp_right fun ⟨h1, h2⟩ => ⟨h1, by omega⟩

/-- `FrV` of a buffer fresh since a later `NEXT`. -/
theorem frV_of_fresh {env : Env} {m M X : MachineState} {c q : Word} {cap : Nat} (hc : c = BitVec.ofNat 64 cap)
    (hcap : cap < 2 ^ 63) (hf : cap = 0 ∨ env.Fresh M X q (Layouts.E.byteSize * cap))
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : FrV env m X c q := by
  have e : c.toNat = cap := by rw [hc, BitVec.toNat_ofNat]; omega
  rcases hf with h0 | ⟨h1, h2⟩
  · exact .inl (by rw [hc, h0])
  · exact .inr ⟨by omega, by rw [e]; exact h2⟩

/-- **The vector at `a` in `m'` allocated since `m`**: `FrV` of its capacity and pointer words. -/
def FreshAt (env : Env) (m m' : MachineState) (a : Word) : Prop :=
  FrV env m m' (vecCap m' a) (vecPtr m' a)

/-- **The openings' buffers fresh**: where the mirror's run returns openings `o`, the inputs' point, the slices and,
    when `o` has committed outputs, their point, each `FreshAt` the result's words (`VerifyKeccak.OpeningsAt`'s
    offsets). -/
def FreshPost (env : Env) (t : Model.TState) (inst output : List E) (regs : Reg → Word) (m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) : Prop :=
  match (Model.verifyKeccakRust (shOf regs) inst output).run t with
  | some (o, _) =>
    FreshAt env m m' (regs .x10 + BitVec.ofNat 64 Layouts.KeccakOpenings.inputs) ∧
      FreshAt env m m' (regs .x10 + BitVec.ofNat 64 (Layouts.KeccakOpenings.inputs + 24)) ∧
      ∀ pw, o.outputs = some pw → FreshAt env m m' (regs .x10 + BitVec.ofNat 64 Layouts.KeccakOpenings.outputs)
  | none => True

/-- The postcondition: `VerifyKeccakW.PostF` and `FreshPost`. -/
def PostFr (env : Env) (t : Model.TState) (inst output : List E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostF env t inst output regs m r' m' ∧ FreshPost env t inst output regs m r' m'

/-- **`verify_keccak`'s functional total contract with its openings fresh**, for every transcript state, `instance`
    and `output`. -/
def FnFr (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t inst output, HoldsT env p i need (PreF env t inst output) (PostFr env t inst output) Out AbortStop

/-- The mirror's run returns openings. -/
abbrev RunSome (regs : Reg → Word) (t : Model.TState) (inst output : List E) : Prop :=
  (Model.verifyKeccakRust (shOf regs) inst output).run t ≠ none

/-- The committed outputs' point from label 441 to 488: the niche in `s0` (`x`), or `FrV` of `x` and the pointer
    at `sp + 0x150`. -/
def XO (env : Env) (top : Word) (m M : MachineState) (x : Word) : Prop :=
  x = 18446744073709551615#64 ∨ FrV env m M x (M.getMem (top + 18446744073709549408#64))

/-- The committed outputs' point from label 512 on: as `XO` with the capacity (or the niche) at `sp + 0x38`. -/
def XO2 (env : Env) (top : Word) (m M : MachineState) : Prop :=
  XO env top m M (M.getMem (top + 18446744073709549128#64))

/-- The slices from label 512 on: the niche in `s3`, or `FrV` of `s3` and `s4`. -/
def XS (env : Env) (m M : MachineState) (R : Reg → Word) : Prop :=
  R .x19 = 18446744073709551615#64 ∨ FrV env m M (R .x19) (R .x20)

/-- At the inputs' `sumcheck` (label 441): `I441W` and `XO` of `s0`. -/
def I441F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  I441W env ret top regs m t inst output R M ∧ XO env top m M (R .x8)

/-- At the inputs' `open` (label 480): `J480W` and `XO` of `s0`. -/
def J480F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  Inp.J480W env ret top regs m t inst output R M ∧ XO env top m M (R .x8)

/-- After the inputs' `open` (label 488): `J488W` and `XO` of `s0`. -/
def J488F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  Inp.J488W env ret top regs m t inst output R M ∧ XO env top m M (R .x8)

/-- After the slices' `next_scalars` (label 512): `I512W`, `XO2` and `XS`. -/
def I512F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  Inp.I512W env ret top regs m t inst output R M ∧ XO2 env top m M ∧ XS env m M R

/-- At the inputs' check (label 573): `TBW`, `XO2` and `FrV` of the slices (`s3`, `s4`). -/
def TBF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  Inp.TBW env ret top regs m t inst output R M ∧ XO2 env top m M ∧ FrV env m M (R .x19) (R .x20)

/-- The openings returned (label 543): `TOkW`, `XO2` and `FrV` of the slices. -/
def TOkF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  Inp.TOkW env ret top regs m t inst output R M ∧ XO2 env top m M ∧ FrV env m M (R .x19) (R .x20)

/-- After `concat` into the result (label 558): `T558W`, `XO2`, `FrV` of the slices and of the inputs' point (the
    result's first two words). -/
def T558F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  Inp.T558W env ret top regs m t inst output R M ∧ XO2 env top m M ∧ FrV env m M (R .x19) (R .x20) ∧
    FrV env m M (M.getMem (regs .x10)) (M.getMem (regs .x10 + 8#64))

/-- At the epilogue (label 65): `FInvW` and `FreshPost`. -/
def FInvS (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  FInvW env ret top regs m t inst output R M ∧ FreshPost env t inst output regs m R M

set_option rv_sym.heap true in
/-- **The epilogue and the return** (label 65), with `PostFr`. -/
theorem ret_okS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {inst output : List E}
    (hk : ∀ r' m', HoldsT.post env (PostFr env t inst output) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 2544 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, FInvS env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, ⟨hM, hT, hO, hP⟩, hRes⟩, hV⟩, hF⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  rv_introT hR
  rv_symT hp with [hlim]
  · obtain ⟨hF', -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
    refine ⟨?_, hF', hst, ⟨⟨hT, h2 ▸ hO, hP, hRes⟩, hV⟩, hF⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩
  · exact hM.2.1

end Rv64mc.Proof.Keccak.VerifyKeccakFr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.FrV.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.FrV.mono

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.frV_of_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.frV_of_fresh

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.ret_okS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.ret_okS
