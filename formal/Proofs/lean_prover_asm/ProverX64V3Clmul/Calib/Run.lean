module

public import Elf.X64.Sym
public import NativeRustcX64.Spec.Keccak

/-!
# Runs of straight chains of blocks, and a leaf function's frame (x86-64)

What the calibration proof needs around `Sym.exec` that `Elf.X64.Sym.Run` does not have:

- `execChain bs S`: the blocks `bs` run one after the other, each ending in a conditional branch
  that falls through (rustc's bounds checks: the branch goes to a panic), with the conditions it
  falls through on. `chainPart` is it as a block's run, for `sym_part`, which stores the last
  state as a literal. `chain_then`: the machine follows the chain where each condition is false.
- `withBounds x B ps S`: `S` with the bounds `x p < B` for `p ∈ ps` (`Match.withBounds`).
- A leaf function's frame, region 0 of the environment: the `F` bytes below the entry's RSP and
  the return address above them (`frameEnv`), the further regions `rest` after it; at its `ret`
  (`leaf_done`), the function meets the frame part of its contract.
-/

namespace ProverX64V3Clmul.Calib

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The condition of a conditional branch. -/
def condOf : Exit → Option SBool
  | .cond c _ => some c
  | _ => none

/-- The blocks `bs` run in turn from `S`, each ending in a conditional branch, falling through:
the last state and the conditions. -/
def execChain : List (List Directive) → SState → Option (SState × List SBool)
  | [], S => some (S, [])
  | b :: bs, S =>
    match exec b S with
    | some (S', .cond c _) =>
      match execChain bs S' with
      | some (S'', cs) => some (S'', c :: cs)
      | none => none
    | _ => none

/-- `execChain` as one block's run that falls through, where its conditions are `cs`. -/
def chainPart (bs : List (List Directive)) (cs : List SBool) (S : SState) :
    Option (SState × Exit) :=
  match execChain bs S with
  | some (S', cs') => if cs' = cs then some (S', .fall) else none
  | none => none

/-- `S` with the bound `x p < B` for each `p ∈ ps`. -/
def withBounds (x : Nat → Sym) (B : Nat) : List Nat → SState → SState
  | [], S => S
  | p :: ps, S => withBounds x B ps (S.withBound (x p) B)

/-- The environment of `m` with region 0 the `F` bytes below `m0`'s RSP and its return address,
then the regions `rest`. -/
abbrev frameEnv (m0 m : MachineData) (F : Nat) (rest : List (BitVec 64 × Nat)) : Env :=
  Env.ofMachine m ((stackBelow m0 F, F + 8) :: rest)

end

public section

theorem execChain_of_part {bs : List (List Directive)} {cs : List SBool} {S S' : SState}
    {x : Exit} (h : chainPart bs cs S = some (S', x)) : execChain bs S = some (S', cs) := by
  unfold chainPart at h
  split at h
  next S'' cs' hc =>
    split at h
    next e =>
      cases h
      rw [hc, e]
    next => cases h
  next => cases h

theorem infixAt_append {α : Type} {a b c : List α} {k : Nat} (h : (a ++ b).IsInfixAt c k) :
    a.IsInfixAt c k ∧ b.IsInfixAt c (k + a.length) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨⟨b ++ t, by rw [← ht, List.append_assoc]⟩, ⟨t, ?_⟩⟩
  rw [← List.drop_drop, ← ht, List.append_assoc, List.drop_left]

section
variable [Host] {env : Env}

/-- **A chain of blocks** run where each condition is false: from `S` at its first block, the
machine reaches `S'` past its last one. -/
theorem chain_then (hwf : env.WF) {R : MachineState → Prop} :
    ∀ (bs : List (List Directive)) {k : Nat} {S S' : SState} {cs : List SBool}
      {st : MachineState},
      bs.flatten.IsInfixAt Host.prog k → execChain bs S = some (S', cs) →
      (∀ c ∈ cs, c.eval env = false) → Match env S st.data → st.pc = Host.addrOf k →
      (∀ st', Match env S' st'.data → st'.pc = Host.addrOf (k + bs.flatten.length) →
        Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st
  | [], _, _, _, _, _, _, hx, _, hm, hpc, cont => by
    cases hx
    exact cont _ hm (by rw [hpc]; rfl)
  | b :: bs, k, S, S', cs, st, hk, hx, hc, hm, hpc, cont => by
    rw [List.flatten_cons] at hk
    obtain ⟨hb, hbs⟩ := infixAt_append hk
    unfold execChain at hx
    split at hx
    next S1 c l he =>
      split at hx
      next S2 cs' hr =>
        cases hx
        refine exec_at hb he hwf nofun hpc hm fun st1 hm1 hp1 ↦ ?_
        simp only [PcOk, hc c List.mem_cons_self, Bool.false_eq_true, ↓reduceIte] at hp1
        refine chain_then hwf bs hbs hr (fun c' h ↦ hc c' (List.mem_cons_of_mem _ h)) hm1 hp1
          fun st2 hm2 hp2 ↦ cont st2 hm2 ?_
        rw [hp2, List.flatten_cons, List.length_append, Nat.add_assoc]
      next => cases hx
    next => cases hx

end

variable {env : Env} {m : MachineData} {S : SState}

/-- **Bounds the machine state satisfies** may be added. -/
theorem Match.withBounds [Kraken.Labels] {x : Nat → Sym} {B : Nat} {ps : List Nat}
    (hm : Match env S m) (h : ∀ p ∈ ps, ((x p).eval env).toNat < B) :
    Match env (ProverX64V3Clmul.Calib.withBounds x B ps S) m := by
  induction ps generalizing S with
  | nil => exact hm
  | cons p ps ih =>
    exact ih (hm.withBound (h p List.mem_cons_self)) fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

/-! ## A leaf function's frame -/

variable {m0 : MachineData} {F : Nat}

theorem stackBelow_toNat (h : F ≤ (rspOf m0).toNat) :
    (stackBelow m0 F).toNat = (rspOf m0).toNat - F := by
  rw [stackBelow, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m0).isLt
  omega

theorem frame_noWrap (h : StackOk m0 F) : NoWrap (stackBelow m0 F) (F + 8) := by
  unfold NoWrap
  rw [stackBelow_toNat h.1]
  have := h.1
  have := h.2.1
  omega

/-- `F` above the frame's base is RSP. -/
theorem frame_add (F j : Nat) :
    stackBelow m0 F + BitVec.ofNat 64 (F + j) = rspOf m0 + BitVec.ofNat 64 j := by
  rw [stackBelow, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- RSP at entry is the frame's offset `F`. -/
theorem frame_rsp [Kraken.Labels] {rest : List (BitVec 64 × Nat)} (F o : Nat) :
    (Sym.ptr 0 ((F + o : Nat) : Int)).eval (frameEnv m0 m F rest) = rspOf m0 + BitVec.ofNat 64 o := by
  show stackBelow m0 F + BitVec.ofInt 64 ((F + o : Nat) : Int) = _
  rw [BitVec.ofInt_natCast, frame_add]

/-- **The return address**: the frame's offset `F`, while `m` keeps the entry's 8 bytes at RSP. -/
theorem load_ret {rest : List (BitVec 64 × Nat)} (h : StackOk m0 F)
    (hsame : ∀ j < 8, m.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) :
    Int64.ofBitVec ((frameEnv m0 m F rest).load 0 F 8) = retOf m0 := by
  have hget : ∀ j < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
    have := h.2.2 (F + j) (by omega)
    rw [show rspOf m0 - BitVec.ofNat 64 F = stackBelow m0 F from rfl, frame_add] at this
    revert this
    cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) <;> simp
  rw [retOf, loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
  unfold Env.load
  congr 3
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [show (frameEnv m0 m F rest).base 0 = stackBelow m0 F from rfl, Env.ofMachine_mem0,
    frame_add, hsame j hj]

/-- **A function without calls, at its `ret`**: back at the return address, RSP 8 above, memory
the same outside the `F` bytes below RSP, `Saved`; for a block that ends in `ret` with RSP at the
frame's offset `F + 8`, writes only in region 0 below `F`, and the callee-saved registers kept. -/
theorem leaf_done [Host] {rest : List (BitVec 64 × Nat)} {next : Int64} {S0 S : SState}
    {st : MachineState} (h : StackOk m0 F) (hwf : (frameEnv m0 m0 F rest).WF)
    (hm0 : Match (frameEnv m0 m0 F rest) S0 m0) (hm : Match (frameEnv m0 m0 F rest) S st.data)
    (hpc : PcOk (frameEnv m0 m0 F rest) (.ret (.load 0 F 8)) next st)
    (hsp : S.reg .rsp = some (.ptr 0 ((F + 8 : Nat) : Int))) (hkeep : keeps S0 S = true)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 F) F) ∧ Saved m0 st.data := by
  have hnw := frame_noWrap h
  refine ⟨?_, ?_, fun p hp ↦ ?_, hm0.saved hm hwf rfl hkeep⟩
  · simp only [PcOk] at hpc
    rw [hpc]
    exact load_ret h fun _ _ ↦ rfl
  · show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hsp]
    exact frame_rsp F 8
  · refine hm.get?_mem0 hwf fun ⟨w, hwm, b, sz, hbs, h1, h2⟩ ↦ hp ?_
    obtain ⟨hr, hn⟩ := hw w hwm
    rw [hr] at hbs
    cases hbs
    unfold NoWrap at hnw
    rw [inRange_iff (by omega)]
    omega

end

end ProverX64V3Clmul.Calib
