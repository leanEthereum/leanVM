/-
  Rv64mc.Proof.Layout.FlushesArithPartsT

  `flushes_arith`'s (188) contract and the last part of its proof. The contract (`PreT`, `PostT`, `OutT`): `sret` a
  caller's 48-byte frame object, aligned; the result a `Flushes` of `Form`s whose whole footprint was allocated by the
  call (what `tables` (175) needs to copy it into its `Vec<Table>`'s buffer); it writes `sret` besides its stack and
  fresh memory. `fin_ok` is the part from the join at instruction 216: the two value `Form`s (at `V`, either branch's)
  copied to `sp + 0x50`, `prod(1, 4, 0)` at `sp + 0x140`, `Flushes::memory(self, address, 11, values)`
  (`MemoryFootT`), the `Flushes` copied to `sret` (`FlushesMoveT.move`), the return.

  ## Main definitions

  * `PreT`, `PostT`, `OutT`, `SpecT`, `MPre`, `MPostF`, `Keep`

  ## Main results

  * `mem_pre`, `fin_ok`
-/

import Rv64mc.Proof.Layout.FlushesArithBaseT
import Rv64mc.Proof.Layout.MemoryFootT
import Rv64mc.Proof.Layout.ProdAlT
import Rv64mc.Proof.Layout.SumMapT
import Rv64mc.Gen.Tmpl.Verifier.Layout.FlushesArith

namespace Rv64mc.Proof.Layout.FlushesArithPartsT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesArithBaseT (Base self base_call base_flush)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40)
open Rv64mc.Gen.Verifier.Layout.FlushesArith (Link tmpl d_c48_d54022a9_words d_c72_414ecd3a_words)

variable {env : Env}

/-- The total precondition: `sret` (`a0`) a caller's 48-byte frame object, 8-byte aligned. -/
def PreT (_env : Env) (regs : Reg → Word) (_m : MachineState) : Prop :=
  StackObj (regs .x2) (regs .x10) 48 ∧ (regs .x10).toNat % 8 = 0

/-- The total postcondition: `sret` a `Flushes` of `Form`s whose footprint lies at or above `NEXT` at the entry. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  FlushesFormT env m' (regs .x10) ∧ ∀ x, FFoot m' (regs .x10) x → (env.next m).toNat ≤ x.toNat

/-- What it writes besides its stack and what it allocates: `sret`'s 48 bytes. -/
def OutT (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop := InRange (regs .x10) 48 b

/-- **The total contract of `flushes_arith`**, or the guest's abort. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) OutT AbortStop

/-- `memory`'s precondition, sealed. -/
@[irreducible] def MPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := MemoryT.PreT env regs m

/-- `memory`'s second postcondition, sealed. -/
@[irreducible] def MPostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  MemoryFootT.PostF env regs m r' m'

/-- The callee-saved registers the function does not save. -/
def Keep (regs R : Reg → Word) : Prop :=
  R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧
    R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- `Base` gives `self` as the `Flushes` steps' preconditions ask it, at the callee's stack pointer `top - 384`. -/
theorem flushesT_of {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hB : Base env ret top regs m M)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (h16 : top.toNat % 16 = 0) :
    PairT.FlushesT env M (top + 18446744073709551232#64) (self top) ∧ (self top).toNat % 8 = 0 ∧
      FlushesFormT env M (self top) := by
  have hlay := env.layout
  have htl := hW.top_le
  have e := FlushesArithBaseT.self_toNat (top := top) (by omega)
  have hsp : (top + 18446744073709551232#64).toNat = top.toNat - 384 := top_sub rfl (by omega)
  obtain ⟨-, hF, -⟩ := hB
  exact ⟨⟨hF.1, hF.2.1, ⟨by omega, by omega⟩, hF.2.2.1⟩, by omega, hF⟩

/-- The join's copy of the values at `V` to `sp + 0x50` (`top - 304`), in the template's order. -/
def cpv (M : MachineState) (top V : Word) : MachineState :=
  (((((M.setMem (top + 18446744073709551344#64) (M.getMem (V + 32#64))).setMem (top + 18446744073709551352#64)
    (M.getMem (V + 40#64))).setMem (top + 18446744073709551312#64) (M.getMem V)).setMem
    (top + 18446744073709551320#64) (M.getMem (V + 8#64))).setMem (top + 18446744073709551328#64)
    (M.getMem (V + 16#64))).setMem (top + 18446744073709551336#64) (M.getMem (V + 24#64))

/-- **The copy of the values**: `Base` kept, `NEXT` kept, both `Form`s at `top - 304` and `top - 280`. -/
theorem cpv_ok {ret top V : Word} {regs : Reg → Word} {m M : MachineState} (hB : Base env ret top regs m M)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hV1 : top.toNat - 256 ≤ V.toNat)
    (hV2 : V.toNat + 48 ≤ top.toNat - 64) (G0 : FormT env M V) (G1 : FormT env M (V + 24#64)) :
    Base env ret top regs m (cpv M top V) ∧ env.next (cpv M top V) = env.next M ∧
      FormT env (cpv M top V) (top + 18446744073709551312#64) ∧
      FormT env (cpv M top V) (top + 18446744073709551336#64) := by
  have hlay := env.layout
  have htl := hW.top_le
  have hnM := hB.1.1.2.1
  have t1 := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
  have t2 := top_sub (top := top) (c := 18446744073709551352#64) (k := 264) rfl (by omega)
  have t3 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have t4 := top_sub (top := top) (c := 18446744073709551320#64) (k := 296) rfl (by omega)
  have t5 := top_sub (top := top) (c := 18446744073709551328#64) (k := 288) rfl (by omega)
  have t6 := top_sub (top := top) (c := 18446744073709551336#64) (k := 280) rfl (by omega)
  have g : ∀ x : Word, (x.toNat < top.toNat - 304 ∨ top.toNat - 256 ≤ x.toNat) →
      (cpv M top V).getMem x = M.getMem x := fun x hx => by
    unfold cpv
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
      get_ne (by omega)]
  have hn : env.next (cpv M top V) = env.next M := g _ (.inl (by omega))
  have hB' : Base env ret top regs m (cpv M top V) := by
    obtain ⟨hM, hF, hI⟩ := hB
    have e := FlushesArithBaseT.self_toNat (top := top) (by omega)
    have hk : ∀ x : Word, x.toNat < (env.next M).toNat → (cpv M top V).getMem x = M.getMem x := fun x hx =>
      g x (.inl (by omega))
    obtain ⟨hF', hsub⟩ := FlushesArithBaseT.keep_self (hW.after hM.2.1 hM.1.1) hlim h16 hF
      (by rw [hn]) (fun b _ h2 => g b (.inl (Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _))))
      fun x hx => hk x (FlushesMoveT.FFoot.lt hF hx)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hF', fun x hx => hI x (hsub x hx)⟩
    · unfold cpv
      exact Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
        (Tactic.frame_store hM.1 (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega)
        (by omega)) (by omega) (by omega)) (by omega) (by omega)
    · unfold cpv; simp only [MachineState.code_setMem]; exact hM.2.1
    · unfold cpv
      refine Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack
        (Env.static_setMem_stack (Env.static_setMem_stack hM.2.2.1 ?_) ?_) ?_) ?_) ?_) ?_ <;> omega
    · exact hM.2.2.2.keep (by omega) (fun a h1 h2 => g a (.inr (by omega))) FlushesArithBaseT.slots
  have f0 := G0.foot
  have f1 := G1.foot
  have hv : ∀ k, k ≤ 48 → (V + BitVec.ofNat 64 k).toNat = V.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have hle : (env.next M).toNat ≤ (env.next (cpv M top V)).toNat := by rw [hn]
  refine ⟨hB', hn, ?_, ?_⟩
  · refine (StateDerivedT.FormT.move (d := top + 18446744073709551312#64) G0 hle (.inr ⟨by omega, by omega⟩)
      (by omega) ?_ ?_ ?_ fun x l1 l2 => g x (.inl (by rcases f0 with h | ⟨-, h, -⟩ <;> omega))).1
    · unfold cpv
      rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
    · rw [StateDerivedT.add_add (d := 18446744073709551320#64) rfl]
      unfold cpv
      rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
    · rw [StateDerivedT.add_add (d := 18446744073709551328#64) rfl]
      unfold cpv
      rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  · have h8 := hv 8 (by omega)
    have h16' := hv 16 (by omega)
    have h24 := hv 24 (by omega)
    refine (StateDerivedT.FormT.move (d := top + 18446744073709551336#64) G1 hle (.inr ⟨by omega, by omega⟩)
      (by omega) ?_ ?_ ?_ fun x l1 l2 => g x (.inl (by rcases f1 with h | ⟨-, h, -⟩ <;> omega))).1
    · unfold cpv
      rw [MachineState.getMem_setMem_eq]
    · rw [StateDerivedT.add_add (d := 18446744073709551344#64) rfl, StateDerivedT.add_add (d := 32#64) rfl]
      unfold cpv
      rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
        MachineState.getMem_setMem_eq]
    · rw [StateDerivedT.add_add (d := 18446744073709551352#64) rfl, StateDerivedT.add_add (d := 40#64) rfl]
      unfold cpv
      rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
        MachineState.getMem_setMem_eq]

/-- **`prod`'s result at `sp + 0x140`** (`top - 64`), from `top - 384`: `Base` kept, the result a `Form`, the two
    values at `top - 304` and `top - 280` kept. -/
theorem prod_ok {ret top : Word} {regs R1 : Reg → Word} {m M m1 : MachineState} {f : LeanVM.Protocol.Verifier.Form}
    (hB : Base env ret top regs m M) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    (G0 : FormT env M (top + 18446744073709551312#64)) (G1 : FormT env M (top + 18446744073709551336#64))
    (d1 : env.Frame (top + 18446744073709551232#64) (Term.Out R1 M) M m1) (hc : m1.code = M.code)
    (hs : env.Static m1) {N : Word} (hN : 0x10000000 ≤ N.toNat)
    (e1 : FormIn N (env.next m1) m1 (top + 18446744073709551552#64) f)
    (a1 : TermAlT.FormAl m1 (top + 18446744073709551552#64)) (r1 : R1 .x10 = top + 18446744073709551552#64) :
    Base env ret top regs m m1 ∧ FormT env m1 (top + 18446744073709551552#64) ∧
      FormT env m1 (top + 18446744073709551312#64) ∧ FormT env m1 (top + 18446744073709551336#64) := by
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have t280 := top_sub (top := top) (c := 18446744073709551336#64) (k := 280) rfl (by omega)
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have o1 : ∀ x : Word, Term.Out R1 M x → top.toNat - 64 ≤ x.toNat ∧ x.toNat < top.toNat - 40 := fun x hx => by
    unfold Term.Out InRange at hx; rw [r1] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  obtain ⟨hB1, -, -⟩ := base_call hB hW hlim h16 d1 hc hs fun b hb => .inl (by have := o1 b hb; omega)
  refine ⟨hB1, TermAlT.formT_of e1 a1 hN (Nat.le_refl _) d1.2.1 hE (.inr ⟨by omega, by omega⟩) (by omega),
    (MemoryIfT.form_thru d1 G0 (by omega) (by omega) fun x hx => by have := o1 x hx; omega).1,
    (MemoryIfT.form_thru d1 G1 (by omega) (by omega) fun x hx => by have := o1 x hx; omega).1⟩

/-- **`memory`'s precondition** at its call from `top - 384`: `self`, `address` the `Form` at `top - 64`, `values`
    the two `Form`s at `top - 304`. -/
theorem mem_pre {ret top : Word} {regs R : Reg → Word} {m M : MachineState} (hB : Base env ret top regs m M)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (P : FormT env M (top + 18446744073709551552#64))
    (G0 : FormT env M (top + 18446744073709551312#64)) (G1 : FormT env M (top + 18446744073709551336#64))
    (s2 : R .x2 = top + 18446744073709551232#64) (s10 : R .x10 = self top)
    (s11 : R .x11 = top + 18446744073709551552#64) (s13 : R .x13 = top + 18446744073709551312#64) :
    MPre env R M := by
  have hlay := env.layout
  have htl := hW.top_le
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have two : (2#64).toNat = 2 := rfl
  unfold MPre MemoryT.PreT
  rw [s2, s10, s11, s13]
  refine ⟨flushesT_of hB hW hlim h16 |>.1, (flushesT_of hB hW hlim h16).2.1, (flushesT_of hB hW hlim h16).2.2,
    ⟨by omega, by omega⟩, P, .inr ⟨by rw [two]; exact .inr ⟨by omega, by omega⟩, .inr (by omega), fun j hj => ?_⟩⟩
  rw [two] at hj
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simpa using G0
  · rw [StateDerivedT.add_add (d := 18446744073709551336#64) rfl]; exact G1

/-- **`Base` after `memory`**, from its second postcondition. -/
theorem mem_post {ret top : Word} {regs R r : Reg → Word} {m M m' : MachineState} (hB : Base env ret top regs m M)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551232#64) (PairT.OutT R M) M m') (hc : m'.code = M.code)
    (hs : env.Static m') (hP : MPostF env R M r m') (r10 : R .x10 = self top) : Base env ret top regs m m' := by
  unfold MPostF MemoryFootT.PostF at hP
  obtain ⟨⟨hF, -⟩, hG⟩ := hP
  rw [r10] at hF hG
  exact base_flush hB hW hlim hf hc hs r10 hF hG

/-- The copy of the `Flushes` from `sp + 8` to `sret` (`a`), in the template's order. -/
def cpS (M : MachineState) (top a : Word) : MachineState :=
  (((((M.setMem (a + 32#64) (M.getMem (top + 18446744073709551272#64))).setMem (a + 40#64)
    (M.getMem (top + 18446744073709551280#64))).setMem a (M.getMem (top + 18446744073709551240#64))).setMem
    (a + 8#64) (M.getMem (top + 18446744073709551248#64))).setMem (a + 16#64)
    (M.getMem (top + 18446744073709551256#64))).setMem (a + 24#64) (M.getMem (top + 18446744073709551264#64))

/-- **The return**: the copy to `sret` gives the postcondition, writing only `sret` besides the frame. -/
theorem cpS_ok {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hB : Base env ret top regs m M)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) :
    (∀ r', PostT env regs m r' (cpS M top (regs .x10))) ∧ env.Frame top (OutT regs m) m (cpS M top (regs .x10)) ∧
      env.Static (cpS M top (regs .x10)) := by
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hpre
  rw [h2] at ha1
  obtain ⟨hM, hF, hI⟩ := hB
  have hlay := env.layout
  have htl := hW.top_le
  have hnM := hM.1.2.1
  have e := FlushesArithBaseT.self_toNat (top := top) (by omega)
  have ha : ∀ k, k ≤ 48 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have a8 := ha 8 (by omega)
  have a16 := ha 16 (by omega)
  have a24 := ha 24 (by omega)
  have a32 := ha 32 (by omega)
  have a40 := ha 40 (by omega)
  have g : ∀ x : Word, (x.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 48 ≤ x.toNat) →
      (cpS M top (regs .x10)).getMem x = M.getMem x := fun x hx => by
    unfold cpS
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
      get_ne (by omega)]
  have hn : env.next (cpS M top (regs .x10)) = env.next M := g _ (.inl (by omega))
  obtain ⟨Fd, sub, -⟩ := FlushesMoveT.move (d := regs .x10) hF (by rw [hn]) (.inr ⟨by omega, by omega⟩) hal
    (by unfold cpS; rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [StateDerivedT.add_add (d := 18446744073709551248#64) rfl]; unfold cpS; rw [get_ne (by omega), get_ne (by
        omega), MachineState.getMem_setMem_eq])
    (by rw [StateDerivedT.add_add (d := 18446744073709551256#64) rfl]; unfold cpS; rw [get_ne (by omega),
        MachineState.getMem_setMem_eq])
    (by rw [StateDerivedT.add_add (d := 18446744073709551264#64) rfl]; unfold cpS; rw [MachineState.getMem_setMem_eq])
    (by rw [StateDerivedT.add_add (d := 18446744073709551272#64) rfl]; unfold cpS
        rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
          MachineState.getMem_setMem_eq])
    (by rw [StateDerivedT.add_add (d := 18446744073709551280#64) rfl]; unfold cpS
        rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    fun x hx => g x (.inl (by have := FlushesMoveT.FFoot.lt hF hx; omega))
  have hF0 := hM.1
  refine ⟨fun _ => ⟨Fd, fun x hx => hI x (sub x hx)⟩,
    ⟨by rw [hn]; exact hF0.1, by rw [hn]; exact hF0.2.1, fun x hx => ?_⟩, ?_⟩
  · by_cases hin : (regs .x10).toNat ≤ x.toNat ∧ x.toNat < (regs .x10).toNat + 48
    · exact absurd (.inr (.inr (.inr hin))) hx
    · rw [g x (by omega)]
      exact hF0.2.2 x fun hw => hx (by
        rcases hw with hw | hw | hw | hw
        · exact .inl hw
        · exact .inr (.inl (by rw [hn]; exact hw))
        · exact .inr (.inr (.inl hw))
        · exact hw.elim)
  · unfold cpS
    refine Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack
      (Env.static_setMem_stack (Env.static_setMem_stack hM.2.2.1 ?_) ?_) ?_) ?_) ?_) ?_ <;> omega

/-- The registers at the join (instruction 216): the stack pointer, `sret` in `s0`, the values' address `V` in `a0`,
    the callee-saved registers kept. -/
def JRegs (top : Word) (regs : Reg → Word) (V : Word) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709551232#64 ∧ R .x8 = regs .x10 ∧ R .x10 = V ∧ Keep regs R

section Fin

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needM : Nat} (hnP : 384 + needP ≤ need) (hnM : 384 + needM ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmem : HoldsT env p L.memory.idx needM (MPre env) (MPostF env) PairT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m)
include hp hL hnP hnM hprod hmem hk hstop hneed hW h16 h2 hpre

set_option rv_sym.heap true in
/-- **From the join** (instruction 216): the values at `V` copied to `sp + 0x50`, `prod`, `memory`, the copy to
    `sret`, the return. -/
theorem fin_ok : ∀ V R M, JRegs top regs V R → Base env ret top regs m M →
    top.toNat - 256 ≤ V.toNat → V.toNat + 48 ≤ top.toNat - 64 → V.toNat % 8 = 0 →
    FormT env M V → FormT env M (V + 24#64) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 432, ret, top⟩ :: rest, R, M⟩ := by
  intro V R M hR hB hV1 hV2 hV3 G0 G1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro G0 G1))
  clear hB G0 G1
  rv_introT hR
  rv_symT hp with [hL, hlim] using [hprod, hmem]
  all_goals
    obtain ⟨hB, G0, G1⟩ := hX.down
    obtain ⟨hBc, hnc, Gc0, Gc1⟩ := cpv_ok hB hW hlim h16 hV1 hV2 G0 G1
  · have := hnc; unfold cpv at this; rw [this]; exact hB.1.1.2.1
  all_goals
    obtain ⟨hB1, P1, H0, H1⟩ := prod_ok hBc hW hlim h16 Gc0 Gc1 hret1_14 hret1_19 hret1_15
      (hW.after hB.1.2.1 hB.1.1.1).next_ge hret1_16
      ⟨hret1_17, hret1_18⟩ rfl
  · exact mem_pre hB1 hW hlim h16 P1 H0 H1 rfl rfl rfl rfl
  all_goals
    have hB2 := mem_post hB1 hW hlim hret2_14 hret2_17 hret2_15 hret2_16 rfl
    have hS := hB2.1.2.2.2
    simp only [Runtime.SavedT.Saved] at hS
    obtain ⟨s8, s16, s24, s32, s40, -⟩ := hS
  · exact s8
  · obtain ⟨hP, hFr, hSt⟩ := cpS_ok hB2 hW hlim h16 h2 hpre
    exact ⟨⟨rfl, s16, s24, s32, s40, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hFr, hSt, hP _⟩

end Fin

/-- The registers kept from the prologue on: the stack pointer, `sret` in `s0`, the callee-saved registers. -/
def BRegs (top : Word) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709551232#64 ∧ R .x8 = regs .x10 ∧ Keep regs R

/-- The sum's precondition, sealed. -/
@[irreducible] def SPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := SumMapT.PreT env regs m

/-- The sum's postcondition, sealed. -/
@[irreducible] def SPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  SumArr3T.PostT env regs m r' m'

/-- The sum's precondition at a call from `top - 384`, its result at `top - 64`, over a static table of `n` triples. -/
theorem s_pre {top : Word} {m : MachineState} {R : Reg → Word} {D : DataRef} {ws : List Word}
    (hd : DataRef.InData env [(D, ws)]) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {n : Nat} (hl : ws.length = n) (hn : 0 < n) (hs : n ≤ 16) (h3 : n % 3 = 0)
    (s2 : R .x2 = top + 18446744073709551232#64) (s10 : R .x10 = top + 18446744073709551552#64)
    (s11 : R .x11 = D.hi + D.lo) (s12 : R .x12 = D.hi + D.lo + BitVec.ofNat 64 (8 * n)) {M : MachineState} :
    SPre env R M := by
  subst hl
  obtain ⟨hw, ha⟩ := FlushesArithBaseT.tbl_win hd hW hn hs
  have hlay := env.layout
  have htl := hW.top_le
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have hw' := inWindow_iff.1 hw
  have e : (D.hi + D.lo + BitVec.ofNat 64 (8 * ws.length)).toNat = (D.hi + D.lo).toNat + 8 * ws.length :=
    toNat_add_ofNat (by omega)
  unfold SPre SumMapT.PreT
  rw [s2, s10, s11, s12, e]
  refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, ha, ?_⟩
  rw [show (D.hi + D.lo).toNat + 8 * ws.length - (D.hi + D.lo).toNat = 8 * ws.length by omega]
  exact hw

/-- The stores after a sum at `top - 64`: its words to `top - 304`, `top - 88`, `top - 72`, `top - 112` (the template's
    shuffles) and to the values' slot `top + c`. -/
def shf (M : MachineState) (top c c8 c16 : Word) : MachineState :=
  ((((((((M.setMem (top + 18446744073709551312#64) (M.getMem (top + 18446744073709551552#64))).setMem
    (top + 18446744073709551320#64) (M.getMem (top + 18446744073709551560#64))).setMem
    (top + 18446744073709551328#64) (M.getMem (top + 18446744073709551568#64))).setMem
    (top + 18446744073709551528#64) (M.getMem (top + 18446744073709551552#64))).setMem
    (top + 18446744073709551544#64) (M.getMem (top + 18446744073709551568#64))).setMem
    (top + 18446744073709551504#64) (M.getMem (top + 18446744073709551552#64))).setMem
    (top + c) (M.getMem (top + 18446744073709551552#64))).setMem
    (top + c8) (M.getMem (top + 18446744073709551560#64))).setMem
    (top + c16) (M.getMem (top + 18446744073709551568#64))

/-- **The stores after a sum**: `Base` kept, the sum's `Form` at `top - k`, the words off the stores kept. -/
theorem shf_ok {ret top c c8 c16 : Word} {regs : Reg → Word} {m M : MachineState} {k : Nat}
    (hB : Base env ret top regs m M) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hc : (top + c).toNat = top.toNat - k) (hk1 : 136 ≤ k) (hk2 : k ≤ 160) (hk8 : k % 8 = 0)
    (e8 : top + c + 8#64 = top + c8) (e16 : top + c + 16#64 = top + c16)
    (P : FormT env M (top + 18446744073709551552#64)) :
    Base env ret top regs m (shf M top c c8 c16) ∧ FormT env (shf M top c c8 c16) (top + c) ∧
      env.Frame top Tactic.F M (shf M top c c8 c16) ∧
      ∀ x : Word, (x.toNat < top.toNat - 304 ∨ (top.toNat - 280 ≤ x.toNat ∧ x.toNat + 8 ≤ top.toNat - k) ∨
        (top.toNat - k + 24 ≤ x.toNat ∧ x.toNat + 8 ≤ top.toNat - 112) ∨ top.toNat - 64 ≤ x.toNat) →
        (shf M top c c8 c16).getMem x = M.getMem x := by
  have hlay := env.layout
  have htl := hW.top_le
  have hnM := hB.1.1.2.1
  have t1 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have t2 := top_sub (top := top) (c := 18446744073709551320#64) (k := 296) rfl (by omega)
  have t3 := top_sub (top := top) (c := 18446744073709551328#64) (k := 288) rfl (by omega)
  have t4 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have t5 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have t6 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have c8' : (top + c8).toNat = top.toNat - k + 8 := by rw [← e8, toNat_add_ofNat (by omega), hc]
  have c16' : (top + c16).toNat = top.toNat - k + 16 := by rw [← e16, toNat_add_ofNat (by omega), hc]
  have g : ∀ x : Word, (x.toNat < top.toNat - 304 ∨ (top.toNat - 280 ≤ x.toNat ∧ x.toNat + 8 ≤ top.toNat - k) ∨
      (top.toNat - k + 24 ≤ x.toNat ∧ x.toNat + 8 ≤ top.toNat - 112) ∨ top.toNat - 64 ≤ x.toNat) →
      (shf M top c c8 c16).getMem x = M.getMem x := fun x hx => by
    unfold shf
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
      get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have hF : env.Frame top Tactic.F M (shf M top c c8 c16) := by
    unfold shf
    refine Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_refl hnM) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;> omega
  have hS : env.Static (shf M top c c8 c16) := by
    unfold shf
    refine Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack
      (Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack
      (Env.static_setMem_stack hB.1.2.2.1 ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> omega
  have hC : (shf M top c c8 c16).code = M.code := by unfold shf; simp only [MachineState.code_setMem]
  refine ⟨FlushesArithBaseT.base_stores hB hW hlim h16 hF hC hS fun x hx => g x (by omega), ?_, hF, g⟩
  refine (FlushesArithBaseT.form_mv P hF hnM (by omega) (by omega) (by omega) ?_ ?_ ?_).1
  · unfold shf
    rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [e8]; unfold shf
    rw [get_ne (by omega), MachineState.getMem_setMem_eq, StateDerivedT.add_add (d := 18446744073709551560#64) rfl]
  · rw [e16]; unfold shf
    rw [MachineState.getMem_setMem_eq, StateDerivedT.add_add (d := 18446744073709551568#64) rfl]

/-- **A sum's call** from `top - 384` to `top - 64`: `Base` kept, its result a `Form`, every other frame word kept. -/
theorem s_call {ret top : Word} {regs R : Reg → Word} {m M m1 : MachineState} {r : Reg → Word}
    (hB : Base env ret top regs m M) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hf : env.Frame (top + 18446744073709551232#64) (SumArr3T.OutT R M) M m1)
    (hc : m1.code = M.code) (hs : env.Static m1) (hP : SPost env R M r m1)
    (r10 : R .x10 = top + 18446744073709551552#64) :
    Base env ret top regs m m1 ∧ FormT env m1 (top + 18446744073709551552#64) ∧
      ∀ a : Word, top.toNat - 384 ≤ a.toNat → a.toNat + 24 ≤ top.toNat - 64 → FormT env M a → FormT env m1 a := by
  have hlay := env.layout
  have htl := hW.top_le
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  unfold SPost SumArr3T.PostT at hP
  unfold SumArr3T.OutT at hf
  rw [r10] at hP hf
  obtain ⟨hB1, -, -⟩ := base_call hB hW hlim h16 hf hc hs fun b hb => .inl (by unfold InRange at hb; omega)
  exact ⟨hB1, hP.1, fun a h1 h2 G => (MemoryIfT.form_thru hf G (by omega) (by omega) fun x hx => by
    unfold InRange at hx; omega).1⟩

/-- **A `col` (or `constant`, `prod`) into the frame slot `top - k`** from `top - 384`: `Base` kept, the result a
    `Form` whose block was allocated by the call, every other `Form` of the frame kept. -/
theorem col_ok {ret top a : Word} {regs R1 : Reg → Word} {m M m1 : MachineState} {f : LeanVM.Protocol.Verifier.Form}
    {k : Nat} (hB : Base env ret top regs m M) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (ha : a.toNat = top.toNat - k) (hk1 : 64 ≤ k) (hk2 : k ≤ 304) (hk8 : k % 8 = 0)
    (d1 : env.Frame (top + 18446744073709551232#64) (Term.Out R1 M) M m1) (hc : m1.code = M.code)
    (hs : env.Static m1) {N : Word} (hN : N = env.next M) (e1 : FormIn N (env.next m1) m1 a f)
    (a1 : TermAlT.FormAl m1 a) (r1 : R1 .x10 = a) :
    Base env ret top regs m m1 ∧ FormT env m1 a ∧
      Fresh40 m1 a (env.next M).toNat (env.next m1).toNat ∧ (∀ x, FFoot m1 (self top) x → FFoot M (self top) x) ∧
      ∀ b : Word, top.toNat - 384 ≤ b.toNat → (b.toNat + 24 ≤ a.toNat ∨ a.toNat + 24 ≤ b.toNat) →
        b.toNat + 24 ≤ top.toNat → FormT env M b →
          FormT env m1 b ∧ vecPtr m1 b = vecPtr M b ∧ vecCap m1 b = vecCap M b := by
  subst hN
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hge := (hW.after hB.1.2.1 hB.1.1.1).next_ge
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have o1 : ∀ x : Word, Term.Out R1 M x → a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 24 := fun x hx => by
    unfold Term.Out InRange at hx; rw [r1] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  obtain ⟨hB1, hsub, -⟩ := base_call hB hW hlim h16 d1 hc hs fun b hb => .inl (by have := o1 b hb; omega)
  refine ⟨hB1, TermAlT.formT_of e1 a1 hge (Nat.le_refl _) d1.2.1 hE (.inr ⟨by omega, by omega⟩) (by omega), ?_, hsub,
    fun b h1 h2 h3 G => MemoryIfT.form_thru d1 G (by omega) (by omega) fun x hx => by
      have := o1 x hx; omega⟩
  unfold Fresh40
  rcases MemoryIfT.blk_of e1 with h | h
  · exact .inl h
  · exact .inr h

/-- **`add`'s precondition** from `top - 384`: the result at `top - 112`, `self` the `Form` at `top - 64` whose block
    ends by `N`, `other` the `Form` at `top - 304` whose block starts from `N`. -/
theorem add_pre' {top : Word} {M m0 : MachineState} {R : Reg → Word} {N : Nat}
    (hW : Windows env top m0) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (G : FormT env M (top + 18446744073709551552#64)) (P : FormT env M (top + 18446744073709551312#64))
    (hb : Fresh40 M (top + 18446744073709551552#64) 0 N)
    (hp : (vecLen M (top + 18446744073709551312#64)).toNat = 0 ∨ N ≤ (vecPtr M (top + 18446744073709551312#64)).toNat)
    (s2 : R .x2 = top + 18446744073709551232#64) (s10 : R .x10 = top + 18446744073709551504#64)
    (s11 : R .x11 = top + 18446744073709551552#64) (s12 : R .x12 = M.getMem (top + 18446744073709551320#64))
    (s13 : R .x13 = M.getMem (top + 18446744073709551328#64)) : MemoryIfT.APre env R M := by
  have htl := hW.top_le
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  unfold MemoryIfT.APre
  refine MemoryIfT.add_pre (N := N) (o := top + 18446744073709551312#64) ⟨by omega, by omega⟩ (by omega)
    ⟨by omega, by omega⟩ (.inl (by omega)) G P ?_ hp s2 s10 s11
    (by rw [s12, StateDerivedT.add_add (d := 18446744073709551320#64) rfl])
    (by rw [s13, StateDerivedT.add_add (d := 18446744073709551328#64) rfl])
  rcases hb with h | ⟨-, h⟩
  · exact .inl h
  · exact .inr h

/-- **`add`'s result at `top - 112`**, from `top - 384`, `self` at `top - 64` with its block fresh since `N`, the
    footprint below `N`: `Base` kept, the result a `Form` fresh since `N`, every `Form` of the frame off the two slots
    whose terms lie below `N` kept. -/
theorem add_ok {ret top : Word} {regs R r : Reg → Word} {m M M' : MachineState} {N : Nat}
    (hB : Base env ret top regs m M) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    (hf : env.Frame (top + 18446744073709551232#64) (FormAddT.OutT R M) M M') (hc : M'.code = M.code)
    (hs : env.Static M') (hP : MemoryIfT.APost env R M r M') (r2 : R .x2 = top + 18446744073709551232#64)
    (r10 : R .x10 = top + 18446744073709551504#64) (r11 : R .x11 = top + 18446744073709551552#64)
    (hb : Fresh40 M (top + 18446744073709551552#64) N (env.next M).toNat) (hNm : (env.next m).toNat ≤ N)
    (hNM : N ≤ (env.next M).toNat)
    (hfoot : ∀ x, FFoot M (self top) x → x.toNat < N) :
    Base env ret top regs m M' ∧ FormT env M' (top + 18446744073709551504#64) ∧
      Fresh40 M' (top + 18446744073709551504#64) N (env.next M').toNat ∧
      ∀ b : Word, top.toNat - 384 ≤ b.toNat → b.toNat + 24 ≤ top.toNat - 40 →
        (b.toNat + 24 ≤ top.toNat - 112 ∨ top.toNat - 88 ≤ b.toNat) → b.toNat + 24 ≤ top.toNat - 64 →
        FormT env M b → ((vecLen M b).toNat = 0 ∨ (vecPtr M b).toNat + 40 * (vecLen M b).toNat ≤ N) →
        FormT env M' b := by
  have hlay := env.layout
  have htl := hW.top_le
  have hnM := hB.1.1.2.1
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have hout : ∀ x, FormAddT.OutT R M x → (top.toNat - 112 ≤ x.toNat ∧ x.toNat < top.toNat - 88) ∨
      (top.toNat - 64 ≤ x.toNat ∧ x.toNat < top.toNat - 40) ∨ (N ≤ x.toNat ∧ x.toNat < (env.next M).toNat) :=
    fun x hx => by
      unfold FormAddT.OutT InRange at hx
      rw [r10, r11] at hx
      rcases hx with h | h | h
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · unfold Fresh40 at hb
        rcases hb with h0 | hb
        · rw [h0] at h; omega
        · exact .inr (.inr (by omega))
  obtain ⟨hB1, -, -⟩ := base_call hB hW hlim h16 hf hc hs fun b hb' => by
    rcases hout b hb' with h | h | h
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨by omega, h.2, fun hx => by have := hfoot b hx; omega⟩
  obtain ⟨G, B⟩ := MemoryIfT.add_res (lo := N) hP (by rw [r2]; exact hf) (by rw [r11]; exact hb) hNM r10
  refine ⟨hB1, G, B, fun b h1 h2 h3 h4 Gb hbN => ?_⟩
  have fb := Gb.foot
  have hx' := hf.2.1
  refine FormReprT.FormT.keep Gb hf.1 (fun x l1 l2 => fkeep hf (.inr (by omega)) (.inr (by omega))
    (fun e => by have := congrArg BitVec.toNat e; omega) fun ho => by rcases hout x ho with h | h | h <;> omega)
    fun x l1 l2 => fkeep hf (.inl (by omega)) (.inl (by rcases fb with h | ⟨-, h, -⟩ <;> omega))
      (fun e => by have := congrArg BitVec.toNat e; rcases fb with h | ⟨-, h, -⟩ <;> omega) fun ho => by
        rcases hout x ho with h | h | h
        · omega
        · omega
        · rcases hbN with h' | h' <;> omega

/-- A block fresh since `lo` is fresh since any earlier bound. -/
theorem fresh_lo {M : MachineState} {a : Word} {lo lo' hi : Nat} (h : Fresh40 M a lo hi) (hl : lo' ≤ lo) :
    Fresh40 M a lo' hi := h.imp id fun h => ⟨by omega, h.2⟩

/-- The stores after an `add` at `top - 112`: its words to `top - 88`, `top - 184`, `top - 208` (the template's
    shuffles) and to the values' slot `top + c`. -/
def sha (M : MachineState) (top c c8 c16 : Word) : MachineState :=
  (((((((M.setMem (top + 18446744073709551528#64) (M.getMem (top + 18446744073709551504#64))).setMem
    (top + 18446744073709551536#64) (M.getMem (top + 18446744073709551512#64))).setMem
    (top + 18446744073709551544#64) (M.getMem (top + 18446744073709551520#64))).setMem
    (top + 18446744073709551432#64) (M.getMem (top + 18446744073709551504#64))).setMem
    (top + 18446744073709551408#64) (M.getMem (top + 18446744073709551504#64))).setMem
    (top + c) (M.getMem (top + 18446744073709551504#64))).setMem
    (top + c8) (M.getMem (top + 18446744073709551512#64))).setMem
    (top + c16) (M.getMem (top + 18446744073709551520#64))

/-- **The stores after an `add`**: `Base` kept, the result moved to `top - k` with its block, the words off the
    stores kept. -/
theorem sha_ok {ret top c c8 c16 : Word} {regs : Reg → Word} {m M : MachineState} {k lo : Nat}
    (hB : Base env ret top regs m M) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hc : (top + c).toNat = top.toNat - k) (hk1 : 232 ≤ k) (hk2 : k ≤ 256)
    (hk8 : k % 8 = 0) (e8 : top + c + 8#64 = top + c8) (e16 : top + c + 16#64 = top + c16)
    (G : FormT env M (top + 18446744073709551504#64))
    (B : Fresh40 M (top + 18446744073709551504#64) lo (env.next M).toNat) :
    Base env ret top regs m (sha M top c c8 c16) ∧ FormT env (sha M top c c8 c16) (top + c) ∧
      Fresh40 (sha M top c c8 c16) (top + c) lo (env.next (sha M top c c8 c16)).toNat ∧
      env.Frame top Tactic.F M (sha M top c c8 c16) ∧
      ∀ x : Word, (x.toNat + 8 ≤ top.toNat - k ∨ (top.toNat - k + 24 ≤ x.toNat ∧ x.toNat + 8 ≤ top.toNat - 208) ∨
        (top.toNat - 200 ≤ x.toNat ∧ x.toNat + 8 ≤ top.toNat - 184) ∨
        (top.toNat - 176 ≤ x.toNat ∧ x.toNat + 8 ≤ top.toNat - 88) ∨ top.toNat - 64 ≤ x.toNat) →
        (sha M top c c8 c16).getMem x = M.getMem x := by
  have hlay := env.layout
  have htl := hW.top_le
  have hnM := hB.1.1.2.1
  have t1 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have t2 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  have t3 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have t4 := top_sub (top := top) (c := 18446744073709551432#64) (k := 184) rfl (by omega)
  have t5 := top_sub (top := top) (c := 18446744073709551408#64) (k := 208) rfl (by omega)
  have t6 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have c8' : (top + c8).toNat = top.toNat - k + 8 := by rw [← e8, toNat_add_ofNat (by omega), hc]
  have c16' : (top + c16).toNat = top.toNat - k + 16 := by rw [← e16, toNat_add_ofNat (by omega), hc]
  have g : ∀ x : Word, (x.toNat + 8 ≤ top.toNat - k ∨ (top.toNat - k + 24 ≤ x.toNat ∧ x.toNat + 8 ≤ top.toNat - 208) ∨
      (top.toNat - 200 ≤ x.toNat ∧ x.toNat + 8 ≤ top.toNat - 184) ∨
      (top.toNat - 176 ≤ x.toNat ∧ x.toNat + 8 ≤ top.toNat - 88) ∨ top.toNat - 64 ≤ x.toNat) →
      (sha M top c c8 c16).getMem x = M.getMem x := fun x hx => by
    unfold sha
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
      get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have hF : env.Frame top Tactic.F M (sha M top c c8 c16) := by
    unfold sha
    refine Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_refl hnM) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;> omega
  have hS : env.Static (sha M top c c8 c16) := by
    unfold sha
    refine Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack
      (Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack
      (Env.static_setMem_stack hB.1.2.2.1 ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> omega
  have hC : (sha M top c c8 c16).code = M.code := by unfold sha; simp only [MachineState.code_setMem]
  have hn : env.next (sha M top c c8 c16) = env.next M := g _ (.inl (by omega))
  have r0 : (sha M top c c8 c16).getMem (top + c) = M.getMem (top + 18446744073709551504#64) := by
    unfold sha; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  have r8 : (sha M top c c8 c16).getMem (top + c + 8#64) = M.getMem (top + 18446744073709551504#64 + 8#64) := by
    rw [e8]; unfold sha
    rw [get_ne (by omega), MachineState.getMem_setMem_eq, StateDerivedT.add_add (d := 18446744073709551512#64) rfl]
  obtain ⟨G', ep, -⟩ := FlushesArithBaseT.form_mv G hF hnM (by omega) (by omega) (by omega) r0 r8 (by
    rw [e16]; unfold sha
    rw [MachineState.getMem_setMem_eq, StateDerivedT.add_add (d := 18446744073709551520#64) rfl])
  refine ⟨FlushesArithBaseT.base_stores hB hW hlim h16 hF hC hS fun x hx => g x (by omega), G', ?_, hF, g⟩
  have ec : vecCap (sha M top c c8 c16) (top + c) = vecCap M (top + 18446744073709551504#64) := by
    simp only [Runtime.VecHdrT.vecCap_eq]; exact r0
  unfold Fresh40 at B ⊢
  rw [ep, ec, hn]
  exact B

section Mid

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hnext : ∀ V R M, JRegs top regs V R → Base env ret top regs m M →
      top.toNat - 256 ≤ V.toNat → V.toNat + 48 ≤ top.toNat - 64 → V.toNat % 8 = 0 →
      FormT env M V → FormT env M (V + 24#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 432, ret, top⟩ :: rest, R, M⟩)
include hp hL hstop hneed hW h16 hnext

set_option rv_sym.heap true in
/-- **The branch with the two sums** (instruction 111): the sums over the two static tables at `sp + 0x140`, each
    moved to the values at `sp + 0xe0`. -/
theorem sumA_ok {needS : Nat} (hnS : 384 + needS ≤ need)
    (hsm : SumMapT.SpecT env p L.sumMapIterTUsizeUsizeU64H42051e64.idx needS)
    (hd0 : DataRef.InData env [(L.d_c48_d54022a9, d_c48_d54022a9_words)])
    (hd1 : DataRef.InData env [(L.d_c72_414ecd3a, d_c72_414ecd3a_words)]) :
    ∀ R M, BRegs top regs R → Base env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩ := by
  have hsm' : HoldsT env p L.sumMapIterTUsizeUsizeU64H42051e64.idx needS (SPre env) (SPost env) SumArr3T.OutT
      AbortStop := by unfold SPre SPost; exact hsm
  intro R M hR hB
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hX := PLift.up hB
  clear hB
  rv_introT hR
  rv_symT hp stop [432] with [hL, hlim] using [hsm']
  all_goals have hB := hX.down
  · exact hB.1.1.2.1
  · exact s_pre hd0 hW hlim h16 (n := 6) rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl
  all_goals
    have hlay := env.layout
    have htl := hW.top_le
    obtain ⟨hB1, P1, k1⟩ := s_call hB hW hlim h16 hret1_14 hret1_17 hret1_15 hret1_16 rfl
    obtain ⟨hS1, A1, -, -⟩ := shf_ok (c := 18446744073709551456#64) (c8 := 18446744073709551464#64)
      (c16 := 18446744073709551472#64) (k := 160) hB1 hW hlim h16 (top_sub rfl (by omega)) (by omega) (by omega) (by
          omega)
      (StateDerivedT.add_add rfl) (StateDerivedT.add_add rfl) P1
  · exact s_pre hd1 hW hlim h16 (n := 9) rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl
  · obtain ⟨hB2, P2, k2⟩ := s_call hS1 hW hlim h16 hret2_14 hret2_17 hret2_15 hret2_16 rfl
    have t160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
    obtain ⟨hS2, B2, FS2, g2⟩ := shf_ok (c := 18446744073709551480#64) (c8 := 18446744073709551488#64)
      (c16 := 18446744073709551496#64) (k := 136) hB2 hW hlim h16 (top_sub rfl (by omega)) (by omega) (by omega) (by
          omega)
      (StateDerivedT.add_add rfl) (StateDerivedT.add_add rfl) P2
    have A2 := k2 (top + 18446744073709551456#64) (by omega) (by omega) A1
    have hnM := hB2.1.1.2.1
    have A3 := (FlushesArithBaseT.form_mv (d := top + 18446744073709551456#64) A2 FS2 hnM (by omega) (by omega)
      (by omega) (g2 _ (by omega))
      (g2 _ (by rw [toNat_add_ofNat (by omega)]; omega)) (g2 _ (by rw [toNat_add_ofNat (by omega)]; omega))).1
    refine hnext (top + 18446744073709551456#64) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hS2 (by
        omega) (by omega) (by omega)
      A3 ?_
    rw [StateDerivedT.add_add (d := 18446744073709551480#64) rfl]
    exact B2

omit hnext in
set_option rv_sym.heap true in
/-- **The first half of the branch without the sums** (instruction 155): `col(5, 0)` at `sp + 0x140`, `col(7, 0)` at
    `sp + 0x50`, their `add` at `sp + 0x110`, moved to `sp + 0x80`. -/
theorem addA_ok {needC needD : Nat} (hnC : 384 + needC ≤ need) (hnD : 384 + needD ≤ need)
    (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hadd : HoldsT env p L.add.idx needD (MemoryIfT.APre env) (MemoryIfT.APost env) FormAddT.OutT AbortStop)
    (hnext2 : ∀ R M, BRegs top regs R → Base env ret top regs m M → FormT env M (top + 18446744073709551360#64) →
      Fresh40 M (top + 18446744073709551360#64) (env.next m).toNat (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 370, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BRegs top regs R → Base env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 310, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hB
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hX := PLift.up hB
  clear hB
  rv_introT hR
  rv_symT hp stop [370] with [hL, hlim] using [hcol, hadd]
  all_goals have hB := hX.down
  · exact hB.1.1.2.1
  all_goals
    have hlay := env.layout
    have htl := hW.top_le
    obtain ⟨hB1, G5, F5, sub1, -⟩ := col_ok (k := 64) hB hW hlim h16 (top_sub rfl (by omega)) (by omega) (by omega)
      (by omega) hret1_14 hret1_19 hret1_15 rfl hret1_16 ⟨hret1_17, hret1_18⟩ rfl
    obtain ⟨hB2, G7, -, sub2, keep2⟩ := col_ok (k := 304) hB1 hW hlim h16 (top_sub rfl (by omega)) (by omega)
      (by omega) (by omega) hret2_14 hret2_19 hret2_15 rfl hret2_16 ⟨hret2_17, hret2_18⟩ rfl
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    obtain ⟨G5', ep, ec⟩ := keep2 (top + 18446744073709551552#64) (by omega) (.inr (by omega)) (by omega) G5
    have n1 := hret2_14.1
    have n0 := hret1_14.1
    have F5' : Fresh40 m2 (top + 18446744073709551552#64) (env.next M).toNat (env.next m2).toNat := by
      unfold Fresh40 at F5 ⊢; rw [ep, ec]; rcases F5 with h | h
      · exact .inl h
      · exact .inr ⟨h.1, by omega⟩
  · refine add_pre' (N := (env.next m1).toNat) hW hlim h16 G5' G7 ?_ (StateDerivedT.FormIn.terms hret2_16 |>.imp id
      (·.1)) rfl rfl rfl rfl rfl
    unfold Fresh40 at F5 ⊢; rw [ep, ec]; rcases F5 with h | h
    · exact .inl h
    · exact .inr ⟨by omega, h.2⟩
  · have hF0 := hB.2.1
    obtain ⟨hB3, Gr, Fr, -⟩ := add_ok (N := (env.next M).toNat) hB2 hW hlim h16 hret3_14 hret3_17 hret3_15 hret3_16
      rfl rfl rfl F5' hn0 (by omega) fun x hx => FlushesMoveT.FFoot.lt hF0 (sub1 x (sub2 x hx))
    obtain ⟨hS, GS, FS, -, -⟩ := sha_ok (c := 18446744073709551360#64) (c8 := 18446744073709551368#64)
      (c16 := 18446744073709551376#64) (k := 256) hB3 hW hlim h16 (top_sub rfl (by omega)) (by omega) (by omega)
      (by omega) (StateDerivedT.add_add rfl) (StateDerivedT.add_add rfl) Gr Fr
    exact hnext2 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hS GS (fresh_lo FS hn0)

set_option rv_sym.heap true in
/-- **The second half of the branch without the sums** (instruction 185): `col(6, 0)`, `col(8, 0)`, their `add`,
    moved to `sp + 0x98`, the first half's at `sp + 0x80` kept. -/
theorem addB_ok {needC needD : Nat} (hnC : 384 + needC ≤ need) (hnD : 384 + needD ≤ need)
    (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hadd : HoldsT env p L.add.idx needD (MemoryIfT.APre env) (MemoryIfT.APost env) FormAddT.OutT AbortStop) :
    ∀ R M, BRegs top regs R → Base env ret top regs m M → FormT env M (top + 18446744073709551360#64) →
      Fresh40 M (top + 18446744073709551360#64) (env.next m).toNat (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 370, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hB G1 F1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro G1 F1))
  clear hB G1 F1
  rv_introT hR
  rv_symT hp stop [432] with [hL, hlim] using [hcol, hadd]
  all_goals obtain ⟨hB, G1, F1⟩ := hX.down
  · exact hB.1.1.2.1
  all_goals
    have hlay := env.layout
    have htl := hW.top_le
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    have t256 := top_sub (top := top) (c := 18446744073709551360#64) (k := 256) rfl (by omega)
    obtain ⟨hB1, G6, F6, sub1, keep1⟩ := col_ok (k := 64) hB hW hlim h16 (top_sub rfl (by omega)) (by omega)
      (by omega) (by omega) hret1_14 hret1_19 hret1_15 rfl hret1_16 ⟨hret1_17, hret1_18⟩ rfl
    obtain ⟨hB2, G8, -, sub2, keep2⟩ := col_ok (k := 304) hB1 hW hlim h16 (top_sub rfl (by omega)) (by omega)
      (by omega) (by omega) hret2_14 hret2_19 hret2_15 rfl hret2_16 ⟨hret2_17, hret2_18⟩ rfl
    obtain ⟨G6', ep, ec⟩ := keep2 (top + 18446744073709551552#64) (by omega) (.inr (by omega)) (by omega) G6
    obtain ⟨G1a, ep1, ec1⟩ := keep1 (top + 18446744073709551360#64) (by omega) (.inl (by omega)) (by omega) G1
    obtain ⟨G1b, ep2, ec2⟩ := keep2 (top + 18446744073709551360#64) (by omega) (.inr (by omega)) (by omega) G1a
    have n0 := hret1_14.1
    have n1 := hret2_14.1
    have F6' : Fresh40 m2 (top + 18446744073709551552#64) (env.next M).toNat (env.next m2).toNat := by
      unfold Fresh40 at F6 ⊢; rw [ep, ec]; rcases F6 with h | h
      · exact .inl h
      · exact .inr ⟨h.1, by omega⟩
  · refine add_pre' (N := (env.next m1).toNat) hW hlim h16 G6' G8 ?_ (StateDerivedT.FormIn.terms hret2_16 |>.imp id
      (·.1)) rfl rfl rfl rfl rfl
    unfold Fresh40 at F6 ⊢; rw [ep, ec]; rcases F6 with h | h
    · exact .inl h
    · exact .inr ⟨by omega, h.2⟩
  · have hF0 := hB.2.1
    have hle := G1b.1.2.2
    obtain ⟨hB3, Gr, Fr, keep3⟩ := add_ok (N := (env.next M).toNat) hB2 hW hlim h16 hret3_14 hret3_17 hret3_15
      hret3_16 rfl rfl rfl F6' hn0 (by omega) fun x hx => FlushesMoveT.FFoot.lt hF0 (sub1 x (sub2 x hx))
    have G1c := keep3 (top + 18446744073709551360#64) (by omega) (by omega) (.inl (by omega)) (by omega) G1b (by
      rw [ep2, ep1]
      unfold Fresh40 at F1
      rw [ec2, ec1] at hle
      rcases F1 with h | h
      · exact .inl (by omega)
      · exact .inr (by omega))
    obtain ⟨hS, GS, -, FS, g⟩ := sha_ok (c := 18446744073709551384#64) (c8 := 18446744073709551392#64)
      (c16 := 18446744073709551400#64) (k := 232) hB3 hW hlim h16 (top_sub rfl (by omega)) (by omega) (by omega)
      (by omega) (StateDerivedT.add_add rfl) (StateDerivedT.add_add rfl) Gr Fr
    have G1d := (FlushesArithBaseT.form_mv (d := top + 18446744073709551360#64) G1c FS hB3.1.1.2.1 (by omega)
      (by omega) (by omega) (g _ (.inl (by omega))) (g _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega)))
      (g _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega)))).1
    refine hnext (top + 18446744073709551360#64) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hS
      (by omega) (by omega) (by omega) G1d ?_
    rw [StateDerivedT.add_add (d := 18446744073709551384#64) rfl]
    exact GS

end Mid

end Rv64mc.Proof.Layout.FlushesArithPartsT
