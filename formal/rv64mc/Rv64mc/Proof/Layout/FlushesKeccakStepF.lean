/-
  Rv64mc.Proof.Layout.FlushesKeccakStepF

  The end of `flushes_keccak`'s (function 187) inner loop body with values: `FlushesKeccakStepT`'s `pMI` and `pM`
  re-run with `memory_if`'s and `memory`'s functional contracts, instantiated at the cell's values (`MIPre`, `MPre`:
  `self` holding `flC j k`, the address `prod`'s value, the counter, `values` holding `limbs j k`). The step's result is
  `cellF j (flC j k) k = flC j (k + 1)` (`cellF_mem`, `cellF_mi`, `flC_succ`); the tables, the side word and the
  passes' words are kept by the step, which writes only `self` and fresh memory (`flush_keep`).

  ## Main definitions

  * `MPre`, `MPost`, `MIPre`, `MIPost`, `NContF`

  ## Main results

  * `prod_okF`, `flush_keep`, `IMemF.flush`, `m_preF`, `mi_preF`, `pMIF`, `pMF`
-/

import Rv64mc.Proof.Layout.FlushesKeccakBodyF
import Rv64mc.Proof.Layout.MemoryF
import Rv64mc.Proof.Layout.MemoryIfF

namespace Rv64mc.Proof.Layout.FlushesKeccakStepF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call formIn_call formIn_keep')
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakBcT
open Rv64mc.Proof.Layout.FlushesKeccakBodyT
open Rv64mc.Proof.Layout.FlushesKeccakStepT
open Rv64mc.Proof.Layout.FlushesKeccakVals
open Rv64mc.Proof.Layout.FlushesKeccakBodyF
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- `memory`'s functional precondition at cell `k` of pass `j`, sealed so that the executor leaves it as one goal. -/
@[irreducible] def MPre (env : Env) (j k : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  MemoryF.PreF env (flC j k) (addrF j k) (65 + 13 * j + k) (limbs j k) regs m

/-- `memory`'s functional postcondition at cell `k` of pass `j`, sealed for the executor. -/
@[irreducible] def MPost (env : Env) (j k : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  MemoryF.PostF env (flC j k) (addrF j k) (limbs j k) regs m r' m'

theorem m_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MemoryF.SpecF env p i need) (j k : Nat) :
    HoldsT env p i need (MPre env j k) (MPost env j k) PairT.OutT AbortStop := by
  unfold MPre MPost; exact h _ _ _ _

/-- `memory_if`'s functional precondition at cell `k` of the second pass, sealed for the executor. -/
@[irreducible] def MIPre (env : Env) (k : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  MemoryIfF.PreF env (flC 1 k) (if k = 1 then 12 else 13) (Model.prodRust 1 9 k) (78 + k) (limbs 1 k) regs m

/-- `memory_if`'s functional postcondition at cell `k` of the second pass, sealed for the executor. -/
@[irreducible] def MIPost (env : Env) (k : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  MemoryIfF.PostF env (flC 1 k) (Model.prodRust 1 9 k) (limbs 1 k) regs m r' m'

theorem mi_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MemoryIfF.SpecF env p i need) (k : Nat) :
    HoldsT env p i need (MIPre env k) (MIPost env k) PairT.OutT AbortStop := by
  unfold MIPre MIPost; exact h _ _ _ _ _

/-- **After the `prod` into `top - 152`, with values**: `IMemF`, `VMemF`, and its value from `0`. -/
theorem prod_okF {m M M1 : MachineState} {top ret D : Word} {regs R' : Reg → Word} {j k : Nat} {f : Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hI : IMemF env top ret regs m D j k M) (hV : VMemF env top j k M)
    (hf : env.Frame (top + 18446744073709550368#64) (Term.Out R' M) M M1)
    (e : FormIn (env.next M) (env.next M1) M1 (top + 18446744073709551464#64) f)
    (a : TermAlT.FormAl M1 (top + 18446744073709551464#64)) (hst : env.Static M1) (hc : M1.code = M.code)
    (r10 : R' .x10 = top + 18446744073709551464#64 := by rfl) :
    IMemF env top ret regs m D j k M1 ∧ VMemF env top j k M1 ∧ FormT env M1 (top + 18446744073709551464#64) ∧
      FormIn 0#64 (env.next M1) M1 (top + 18446744073709551464#64) f := by
  have htl := hW.top_le
  have q := fun c k (hc : (c : Word).toNat + k = 2 ^ 64) (hk : k ≤ 1248) => top_sub (top := top) hc (by omega)
  have a224 := q 18446744073709551392#64 224 rfl (by omega)
  have a200 := q 18446744073709551416#64 200 rfl (by omega)
  have a152 := q 18446744073709551464#64 152 rfl (by omega)
  have ho : ∀ x, Term.Out R' M x → top.toNat - 152 ≤ x.toNat ∧ x.toNat < top.toNat - 128 := fun x hx => by
    have := prod_out (a := top + 18446744073709551464#64) r10 hx; omega
  have hlay := env.layout
  have hlim' : env.stackLimit.toNat ≤ (top + 18446744073709550368#64).toNat := by
    rw [q 18446744073709550368#64 1248 rfl (by omega)]; omega
  have hle : (top + 18446744073709550368#64).toNat ≤ top.toNat - 224 := by
    rw [q 18446744073709550368#64 1248 rfl (by omega)]; omega
  have n0 := hf.1
  have n1 := hf.2.1
  obtain ⟨-, V1, F1⟩ := prod_ok hW hlim h16 hI.1 hV.1 hf e a hst hc r10
  obtain ⟨-, vA, vB⟩ := hV
  refine ⟨IMemF.call hW hlim h16 hI hf (fun x hx => by have := ho x hx; omega) hst hc,
    ⟨V1, formIn_call vA hf hlim' (by omega) (.inl (by omega)) (fun x l1 l2 h => by have := ho x h; omega)
      (fun x l1 l2 h => by have := ho x h; have := hf.2.1; omega),
    formIn_call vB hf hlim' (by omega) (.inl (by omega)) (fun x l1 l2 h => by have := ho x h; omega)
      (fun x l1 l2 h => by have := ho x h; have := hf.2.1; omega)⟩, F1, formIn_lo e (by simp)⟩

/-- `values`, the slice of the cell's two values at `top - 224`. -/
theorem values_okF {m M : MachineState} {top : Word} {j k : Nat} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hV : VMemF env top j k M) :
    SliceV env M (top + 18446744073709551392#64) 2#64 (limbs j k) := by
  have htl := hW.top_le
  have a224 := top_sub (top := top) (c := 18446744073709551392#64) (k := 224) rfl (by omega)
  refine ⟨rfl, by simp only [limbs, List.length_cons, List.length_nil]; omega, fun i hi => ?_⟩
  simp only [limbs, List.length_cons, List.length_nil] at hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simpa [limbs] using hV.2.1
  · have e : top + 18446744073709551392#64 + BitVec.ofNat 64 (24 * 1) = top + 18446744073709551416#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [e]; exact hV.2.2

/-- **What a `Flushes` step on `self` keeps**: the frame outside `self`. -/
theorem flush_keep {m M M1 : MachineState} {top : Word} {R' : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat)
    (hK : KInv env m (top + 18446744073709550416#64) N M) (r10 : R' .x10 = top + 18446744073709550416#64)
    (hf : env.Frame (top + 18446744073709550368#64) (PairT.OutT R' M) M M1) :
    ∀ x : Word, top.toNat - 1248 ≤ x.toNat → (x.toNat < top.toNat - 1200 ∨ top.toNat - 1152 ≤ x.toNat) →
      M1.getMem x = M.getMem x := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, t1232, t1200, t1248⟩ := FlushesKeccakPushT.pnat (top := top) (by omega)
  have x1 := hf.2.1
  have n1 := hf.1
  have ho : ∀ x : Word, PairT.OutT R' M x → (top.toNat - 1200 ≤ x.toNat ∧ x.toNat < top.toNat - 1152) ∨
      x.toNat < (env.next M).toNat := fun x hx' => by
    unfold PairT.OutT at hx'
    rw [r10] at hx'
    rcases hx' with hx' | hx'
    · unfold InRange at hx'; omega
    · exact .inr (hK.slot hx').2
  intro x l1 l2
  exact fkeep hf (.inr (by omega)) (.inr (by omega)) (fun h => by rw [h] at l1; omega) fun h => by
    rcases ho x h with h' | h' <;> omega

/-- **A `Flushes` step on `self`** to `fl'`: `IMemF` at cell `k + 1`. -/
theorem IMemF.flush {m M M1 : MachineState} {top ret D : Word} {regs R' r1 : Reg → Word} {j k : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hI : IMemF env top ret regs m D j k M) (r10 : R' .x10 = top + 18446744073709550416#64)
    (hf : env.Frame (top + 18446744073709550368#64) (PairT.OutT R' M) M M1) (hst : env.Static M1)
    (hpost : StateDerivedT.PostT env R' M r1 M1) (hc : M1.code = M.code)
    (hv : FlushesIn env M1 (top + 18446744073709550416#64) (flC j (k + 1))) :
    IMemF env top ret regs m D j (k + 1) M1 := by
  have htl := hW.top_le
  obtain ⟨hI0, hs, -, hD⟩ := hI
  obtain ⟨N, hK⟩ := hI0.1.1.2
  have kp := flush_keep hW hlim hK r10 hf
  have e1 := top_sub (top := top) (c := 18446744073709550408#64) (k := 1208) rfl (by omega)
  have hF1 : PairFormT.FlushesFormT env M1 (top + 18446744073709550416#64) := by
    unfold StateDerivedT.PostT at hpost; rw [r10] at hpost; exact hpost.1
  have q1 : top.toNat - 1248 ≤ (top + 18446744073709550408#64).toNat := by omega
  have q2 : (top + 18446744073709550408#64).toNat < top.toNat - 1200 := by omega
  refine ⟨IMem.flush hW hlim h16 hI0 r10 hf hst (by unfold FPost; exact hpost) hc,
    by rw [kp _ q1 (.inl q2)]; exact hs, SelfIn.step hF1 hv, FD.congr (by omega) htl
      (fun x l1 l2 => kp x (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) l1) (.inr l1)) hD⟩

/-- **`memory`'s functional precondition** at cell `k` of pass `j`. -/
theorem m_preF {m M : MachineState} {top ret D : Word} {regs R : Reg → Word} {j k : Nat} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hI : IMemF env top ret regs m D j k M) (hV : VMemF env top j k M)
    (hF : FormT env M (top + 18446744073709551464#64))
    (hA : FormIn 0#64 (env.next M) M (top + 18446744073709551464#64) (addrF j k))
    (r2 : R .x2 = top + 18446744073709550368#64) (r10 : R .x10 = top + 18446744073709550416#64)
    (r11 : R .x11 = top + 18446744073709551464#64) (r12 : (R .x12).toNat = 65 + 13 * j + k)
    (r13 : R .x13 = top + 18446744073709551392#64) : MPre env j k R M := by
  have hP := m_pre hW hlim h16 hI.1 hV.1 hF r2 r10 r11 r13
  rw [MemoryT.preS_eq] at hP
  unfold MPre MemoryF.PreF
  rw [r10, r11, r13]
  exact ⟨hP, hI.2.2.1.get, hA, r12, values_okF hW hlim hV⟩

/-- **`memory_if`'s functional precondition** at cell `k` of the second pass. -/
theorem mi_preF {m M : MachineState} {top ret D : Word} {regs R : Reg → Word} {k : Nat} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hI : IMemF env top ret regs m D 1 k M) (hV : VMemF env top 1 k M)
    (hF : FormT env M (top + 18446744073709551464#64))
    (hA : FormIn 0#64 (env.next M) M (top + 18446744073709551464#64) (Model.prodRust 1 9 k))
    (r2 : R .x2 = top + 18446744073709550368#64) (r10 : R .x10 = top + 18446744073709550416#64)
    (r11 : (R .x11).toNat = if k = 1 then 12 else 13)
    (r12 : R .x12 = top + 18446744073709551464#64) (r13 : (R .x13).toNat = 78 + k)
    (r14 : R .x14 = top + 18446744073709551392#64) : MIPre env k R M := by
  have hP := mi_pre hW hlim h16 hI.1 hV.1 hF r2 r10 r12 r14
  rw [MemoryIfT.preS_eq] at hP
  unfold MIPre MemoryIfF.PreF
  rw [r10, r12, r14]
  exact ⟨hP, hI.2.2.1.get, r11, hA, r13, values_okF hW hlim hV⟩

theorem mi_res {M : MachineState} {R : Reg → Word} {a : Word} {fl : Flushes} {addr : Form} {vals : List Form}
    {f c : Nat} (h : FlushesIn env M (R .x10) (Model.FlushesRust.memoryIf fl (R .x11).toNat addr (R .x13).toNat vals))
    (h10 : R .x10 = a) (h11 : (R .x11).toNat = f) (h13 : (R .x13).toNat = c) :
    FlushesIn env M a (Model.FlushesRust.memoryIf fl f addr c vals) := by
  rw [h10, h11, h13] at h; exact h

theorem m_res {M : MachineState} {R : Reg → Word} {a : Word} {fl : Flushes} {addr : Form} {vals : List Form}
    {c : Nat} (h : FlushesIn env M (R .x10) (Model.FlushesRust.memory fl addr (R .x12).toNat vals))
    (h10 : R .x10 = a) (h12 : (R .x12).toNat = c) : FlushesIn env M a (Model.FlushesRust.memory fl addr c vals) := by
  rw [h10, h12] at h; exact h

/-- **What follows the body of cell `k`, with values**: the head at cell `k + 1` unless it was the last, and the
    outer test after the last. -/
def NContF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D : Word) (j k : Nat) : Prop :=
  (k + 1 < 13 → ∀ R M, IRegsF top D j (k + 1) R → R .x22 = 13#64 → IMemF env top ret regs m D j (k + 1) M →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩) ∧
  (∀ R M, R .x2 = top + 18446744073709550368#64 → R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 →
    IMemF env top ret regs m D j 13 M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 429, ret, top⟩ :: rest, R, M⟩)

theorem prodk {k : Nat} (hk : k < 13) :
    Model.prodRust (1#64 : Word).toNat (9#64 : Word).toNat (BitVec.ofNat 64 k).toNat = Model.prodRust 1 9 k := by
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]

theorem last_k {k : Nat} (hk : k < 13) (hc : BitVec.ofNat 64 k + 1#64 = 13#64) : k + 1 = 13 := by
  have := congrArg BitVec.toNat hc
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega

set_option rv_sym.heap true in
/-- **`prod` and `memory_if`** (labels 239 to 257), with values. -/
theorem pMIF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needI : Nat} (hnP : 1248 + needP ≤ need) (hnI : 1248 + needI ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP) (hmi : MemoryIfF.SpecF env p L.memoryIf.idx needI)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D : Word} {j k : Nat} (hk13 : k < 13) (hk : NContF env p i Q ret top rest regs m D j k) :
    MContF env p i Q ret top rest regs m D j k 479 fun R =>
      j = 1 ∧ k ≠ 0 ∧ R .x22 = if k = 1 then 12#64 else 13#64 := by
  intro R M hR hE r21 hI hV
  obtain ⟨rfl, hk0, r22⟩ := hE
  have hmi' := mi_specF hmi k
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.1.1.1.2.1 hI.1.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨⟨r2, r9, r23, r27, r8, r25⟩, r24, r18, r1920, t19, r26⟩ := hR
  have f22 : (R .x22).toNat = if k = 1 then 12 else 13 := by rw [r22]; split <;> rfl
  replace hI : True → IMemF env top ret regs m D 1 k M := fun _ => hI
  replace hV : True → VMemF env top 1 k M := fun _ => hV
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 r27))
  rv_introT hR'
  rv_symT hp stop [517, 429] through * with [hL, hnP, hnI] using [hprod, hmi']
  · exact (hI trivial).1.1.1.1.2.2.1
  · exact (hI trivial).1.1.1.1.1.2.1
  all_goals
    obtain ⟨I1, V1, F1, A1⟩ := prod_okF hW hlim h16 (hI trivial) (hV trivial) hret1_14 hret1_16
      ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
  · exact mi_preF hW hlim h16 I1 V1 F1 (by rw [← prodk hk13]; exact A1) rfl rfl f22 rfl (r21.trans (by omega)) rfl
  all_goals
    have hv := hret2_16
    unfold MIPost MemoryIfF.PostF at hv
    obtain ⟨hp1, hp2⟩ := hv
    have I2 := IMemF.flush hW hlim h16 I1 rfl hret2_14 hret2_15 hp1 hret2_17 (by
      rw [flC_succ, cellF_mi _ hk0]; exact mi_res hp2 rfl f22 (r21.trans (by omega)))
    obtain ⟨n9, n23, n8, n25⟩ := next_regs (D := D) hk13 htl (by omega) r8 r25
  · rw [last_k hk13 hc] at I2
    exact hk.2 _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27]) I2
  · refine hk.1 ?_ _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9]; exact n9,
      by rw [Tactic.rf_get_x23]; exact n23, by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact n8,
      by rw [Tactic.rf_get_x25]; exact n25⟩, by rw [Tactic.rf_get_x24]; exact r24,
      by rw [Tactic.rf_get_x18]; exact r18, by rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; exact r1920,
      by rw [Tactic.rf_get_x19]; exact t19, by rw [Tactic.rf_get_x26]; exact r26⟩
      (by rw [Tactic.rf_get_x22]) I2
    rw [n9] at hc
    by_contra h
    exact hc (by congr 1; omega)

set_option rv_sym.heap true in
/-- **`prod` and `memory`** (labels 312 to 320, then 253 to 257), with values. -/
theorem pMF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needM : Nat} (hnP : 1248 + needP ≤ need) (hnM : 1248 + needM ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP) (hm : MemoryF.SpecF env p L.memory.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D : Word} {j k : Nat} (hk13 : k < 13) (hk : NContF env p i Q ret top rest regs m D j k) :
    MContF env p i Q ret top rest regs m D j k 625 fun R =>
      R .x22 = 13#64 ∧ R .x10 = top + 18446744073709551464#64 ∧ R .x11 = 1#64 ∧
        Model.prodRust 1 (R .x12).toNat (R .x13).toNat = addrF j k ∧ (j = 0 ∨ (j = 1 ∧ k = 0)) := by
  intro R M hR hE r21 hI hV
  obtain ⟨r22, r10, r11, hA, hj⟩ := hE
  have hm' := m_specF hm j k
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.1.1.1.2.1 hI.1.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨⟨r2, r9, r23, r27, r8, r25⟩, r24, r18, r1920, t19, r26⟩ := hR
  replace hI : True → IMemF env top ret regs m D j k M := fun _ => hI
  replace hV : True → VMemF env top j k M := fun _ => hV
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 (And.intro r27 (And.intro r22 (And.intro r10 r11)))))
  rv_introT hR'
  rv_symT hp stop [517, 429] through * with [hL, hnP, hnM] using [hprod, hm']
  · exact (hI trivial).1.1.1.1.2.2.1
  · exact (hI trivial).1.1.1.1.1.2.1
  all_goals
    obtain ⟨I1, V1, F1, A1⟩ := prod_okF (f := addrF j k) hW hlim h16 (hI trivial) (hV trivial) hret1_14
      (by rw [← hA]; exact hret1_16) ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
  · exact m_preF hW hlim h16 I1 V1 F1 A1 rfl rfl rfl r21 rfl
  all_goals
    have hv := hret2_16
    unfold MPost MemoryF.PostF at hv
    obtain ⟨hp1, hp2⟩ := hv
    have I2 := IMemF.flush hW hlim h16 I1 rfl hret2_14 hret2_15 hp1 hret2_17 (by
      rw [flC_succ, cellF_mem _ hj]; exact m_res hp2 rfl r21)
    obtain ⟨n9, n23, n8, n25⟩ := next_regs (D := D) hk13 htl (by omega) r8 r25
  · rw [last_k hk13 hc] at I2
    exact hk.2 _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27]) I2
  · refine hk.1 ?_ _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9]; exact n9,
      by rw [Tactic.rf_get_x23]; exact n23, by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact n8,
      by rw [Tactic.rf_get_x25]; exact n25⟩, by rw [Tactic.rf_get_x24]; exact r24,
      by rw [Tactic.rf_get_x18]; exact r18, by rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; exact r1920,
      by rw [Tactic.rf_get_x19]; exact t19, by rw [Tactic.rf_get_x26]; exact r26⟩
      (by rw [Tactic.rf_get_x22]) I2
    rw [n9] at hc
    by_contra h
    exact hc (by congr 1; omega)

end Rv64mc.Proof.Layout.FlushesKeccakStepF
