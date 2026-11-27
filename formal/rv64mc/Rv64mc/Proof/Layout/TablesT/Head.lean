/-
  Rv64mc.Proof.Layout.TablesT.Head

  `tables` (function 175) up to the allocation of its buffer: the prologue, `flushes_keccak` into `top - 896`,
  `from_elem` into `top - 64` (92 elements) and its header copied to `top - 920`, `memset` and `keccak_f` on the state
  at `top - 848`, the state copied to `top - 616` and the loop storing 25 pairs into the `from_elem` buffer.

  `H29` is what holds from label 29 to the loop's exit: the saved words (`MemOk`), the first `Flushes` (`KI`, below the
  bound `N`, `NEXT` after `flushes_keccak`), both `Vec<E>` headers vectors, the first of length 92 with its buffer at or
  above `N`. A call or store writing only in `[top - 848, top - 64)` keeps it (`fr_ok`, `st_ok`); so does a store into
  the buffer (`fs_ok`).

  ## Main definitions

  * `cs`, `vs`, `Hi`, `KPost`, `EPost`, `ent`, `H29`, `cp`

  ## Main results

  * `call_keep`, `H29.agree`, `fr_ok`, `st_ok`, `fs_ok`, `ent_ok`, `k_ok`, `e_ok`, `c_ok`, `buf92`, `h29_of`, `pre94`
-/

import Rv64mc.Proof.Layout.TablesBaseT
import Rv64mc.Proof.Layout.FlushesKeccakBaseT
import Rv64mc.Proof.Runtime.FromElemT
import Rv64mc.Proof.Hash.KeccakFT
import Rv64mc.Gen.Tmpl.Verifier.Layout.Tables

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.TablesBaseT

variable {env : Env}

/-- The saved words' offsets: `ra`, `s0` to `s3` at `top - 8` to `top - 40`. -/
abbrev cs : List Word := [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64,
  18446744073709551584#64, 18446744073709551576#64]

/-- The saved words' values, in `cs`' order. -/
abbrev vs (ret : Word) (regs : Reg → Word) : List Word := [ret, regs .x8, regs .x9, regs .x18, regs .x19]

/-- The callee-saved registers `s4` to `s11` as at entry. -/
def Hi (regs R : Reg → Word) : Prop :=
  R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧
    R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- `flushes_keccak`'s postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def KPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  FlushesKeccakBaseT.PostT env regs m r' m'

/-- `from_elem`'s postcondition, sealed. -/
@[irreducible] def EPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Runtime.CloneT.ClonePostT env 16 regs m r' m'

/-- The prologue's five stores. -/
def ent (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)

/-- **What holds from label 29 to the loop's exit.** -/
def H29 (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N : Nat) (M : MachineState) : Prop :=
  MemOk env top Tactic.F cs (vs ret regs) m M ∧ KI env N M (top + 18446744073709550720#64) ∧
    VecT env M (top + 18446744073709551552#64) 16 ∧ vecLen M (top + 18446744073709551552#64) = 92#64 ∧
    N ≤ (vecPtr M (top + 18446744073709551552#64)).toNat ∧ VecT env M (top + 18446744073709550696#64) 16 ∧
    (env.next m).toNat ≤ N

/-- **A call from the frame's bottom** writing only in the frame below the saved words: the saved words kept, and
    every word of the frame or below `NEXT` outside what it writes. -/
theorem call_keep {m M M1 : MachineState} {top ret : Word} {regs : Reg → Word} {out : Word → Prop}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs (vs ret regs) m M) (hf : env.Frame (top + 18446744073709550688#64) out M M1)
    (hc : M1.code = M.code) (hst : env.Static M1)
    (ho : ∀ a, out a → top.toNat ≤ a.toNat + 928 ∧ a.toNat + 40 < top.toNat) :
    MemOk env top Tactic.F cs (vs ret regs) m M1 ∧
      ∀ x : Word, (top.toNat ≤ x.toNat + 928 ∨ x.toNat < (env.next M).toNat) → ¬ out x → M1.getMem x = M.getMem x := by
  have hlay := env.layout
  have htl := hW.top_le
  have q928 := top_sub (top := top) (c := 18446744073709550688#64) (k := 928) rfl (by omega)
  have hx := hM.1.2.1
  have hx1 := hf.2.1
  obtain ⟨hM1, hk⟩ := hM.call_at (K := 40) (F := 928) Runtime.SavedT.slots_le (by omega) hlim q928 hf
    (fun a ha => have := ho a ha; ⟨by omega, this.2⟩)
    (fun a ha hna => fkeep hf (.inr ha) (.inr (by
      have := BitVec.le_def.1 ha; omega)) (fun e => by have := BitVec.le_def.1 ha; rw [e] at this; omega) hna)
    hc hst
  refine ⟨hM1, fun x hx' hno => ?_⟩
  rcases hx' with h | h
  · exact hk x (by omega) hno
  · exact fkeep hf (.inl (by omega)) (.inl h) (fun e => by rw [e] at h; omega) hno

/-- The frame's offsets as numbers. -/
theorem hnat {top : Word} (h : 928 ≤ top.toNat) :
    (top + 18446744073709550720#64).toNat = top.toNat - 896 ∧ (top + 18446744073709551552#64).toNat = top.toNat - 64 ∧
      (top + 18446744073709550696#64).toNat = top.toNat - 920 ∧
      (top + 18446744073709550688#64).toNat = top.toNat - 928 ∧
      (top + 18446744073709550768#64).toNat = top.toNat - 848 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega)⟩

/-- **`H29` kept** by a memory agreeing on the frame below `top - 848` and from `top - 64`, and below `N`. -/
theorem H29.agree {m M M1 : MachineState} {top ret : Word} {regs : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : H29 env top ret regs m N M) (hM1 : MemOk env top Tactic.F cs (vs ret regs) m M1)
    (hn : (env.next M).toNat ≤ (env.next M1).toNat)
    (hk : ∀ x : Word, (top.toNat ≤ x.toNat + 928 ∧ x.toNat + 848 < top.toNat ∨
      top.toNat ≤ x.toNat + 64 ∧ x.toNat + 40 < top.toNat ∨ x.toNat < N) → M1.getMem x = M.getMem x) :
    H29 env top ret regs m N M1 := by
  obtain ⟨-, hK, hV, hl, hp, hV2, hmN⟩ := h
  have htl := hW.top_le
  obtain ⟨q896, q64, q920, -, -⟩ := hnat (top := top) (by omega)
  have e8 : (top + 18446744073709551552#64 + 8#64).toNat = top.toNat - 56 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e16 : (top + 18446744073709551552#64 + 16#64).toNat = top.toNat - 48 := by
    rw [toNat_add_ofNat (by omega)]; omega
  refine ⟨hM1, hK.keep hn (.inr ⟨by omega, by omega⟩) (by omega) (fun b l1 l2 => hk b (.inl ⟨by omega, by omega⟩))
    (fun x hx => hk x (.inr (.inr hx))), vkeep hV (.inr ⟨by omega, by omega⟩) (by omega) hn
    (fun b l1 l2 => hk b (.inr (.inl ⟨by omega, by omega⟩))), ?_, ?_,
    vkeep hV2 (.inr ⟨by omega, by omega⟩) (by omega) hn (fun b l1 l2 => hk b (.inl ⟨by omega, by omega⟩)), hmN⟩
  · rw [vecLen_eq, hk _ (.inr (.inl ⟨by omega, by omega⟩))]; exact hl
  · rw [vecPtr_eq, hk _ (.inr (.inl ⟨by omega, by omega⟩))]; exact hp

/-- **A call writing only in `[top - 848, top - 64)`** keeps `H29`. -/
theorem fr_ok {m M M1 : MachineState} {top ret : Word} {regs : Reg → Word} {N : Nat} {out : Word → Prop}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : H29 env top ret regs m N M) (hf : env.Frame (top + 18446744073709550688#64) out M M1)
    (hc : M1.code = M.code) (hst : env.Static M1)
    (ho : ∀ a, out a → top.toNat ≤ a.toNat + 848 ∧ a.toNat + 64 < top.toNat) :
    H29 env top ret regs m N M1 := by
  have htl := hW.top_le
  have hlay := env.layout
  have hx := h.1.1.2.1
  obtain ⟨hM1, kp⟩ := call_keep hW hlim h.1 hf hc hst fun a ha => by have := ho a ha; omega
  have hN := h.2.1.2.2
  exact h.agree hW hlim h16 hM1 hf.1 fun x hx => kp x (by omega) fun ho' => by have := ho x ho'; omega

/-- **A store into `[top - 848, top - 64)`** keeps `H29`. -/
theorem st_ok {m M : MachineState} {top ret a v : Word} {regs : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : H29 env top ret regs m N M) (h1 : top.toNat ≤ a.toNat + 848) (h2 : a.toNat + 72 ≤ top.toNat) :
    H29 env top ret regs m N (M.setMem a v) := by
  have hlay := env.layout
  have hx := h.1.1.2.1
  have hN := h.2.1.2.2
  obtain ⟨hM1, hn⟩ := h.1.slot (K := 40) (F := 928) (a := a) (v := v) Runtime.SavedT.slots_le hlim (by omega) (by omega)
  exact h.agree hW hlim h16 hM1 (by rw [hn]) fun x hx' => get_ne (by omega)

/-- **A store into memory allocated since the entry, at or above `N`** keeps `H29`. -/
theorem fs_ok {m M : MachineState} {top ret a v : Word} {regs : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : H29 env top ret regs m N M) (h1 : N ≤ a.toNat) (h2 : a.toNat + 8 ≤ (env.next M).toNat) :
    H29 env top ret regs m N (M.setMem a v) := by
  have hlay := env.layout
  have hx := h.1.1.2.1
  have htl := hW.top_le
  have hmN := h.2.2.2.2.2.2
  obtain ⟨hM1, hn⟩ := h.1.fresh (K := 40) (a := a) (v := v) Runtime.SavedT.slots_le (by omega) (by omega) h2
  exact h.agree hW hlim h16 hM1 (by rw [hn]) fun x hx' => get_ne (by omega)

/-- **The prologue**: the five saved words. -/
theorem ent_ok {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (hS : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    MemOk env top Tactic.F cs (vs ret regs) m (ent m top ret regs) ∧ env.next (ent m top ret regs) = env.next m := by
  have hlay := env.layout
  have htl := hW.top_le
  have q8 := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have q16 := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
  have q24 := top_sub (top := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
  have q32 := top_sub (top := top) (c := 18446744073709551584#64) (k := 32) rfl (by omega)
  have q40 := top_sub (top := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
  have hn : env.next (ent m top ret regs) = env.next m := by
    show (ent m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr
    unfold ent; repeat rw [get_ne (by omega)]
  refine ⟨⟨?_, by unfold ent; simp only [MachineState.code_setMem], ?_, ?_⟩, hn⟩
  · unfold ent
    repeat refine Tactic.frame_store ?_ (by omega) (by omega)
    exact Tactic.frame_refl hnx
  · unfold ent
    repeat (first | exact hS | refine Env.static_setMem_stack ?_ (by omega))
  · unfold ent
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;> (repeat rw [get_ne (by omega)]) <;> rw [MachineState.getMem_setMem_eq]

/-- **After `flushes_keccak`**: its `Flushes` at `top - 896`, below `NEXT` after it. -/
theorem k_ok {m M M1 : MachineState} {top ret : Word} {regs R R' : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs (vs ret regs) m M)
    (hf : env.Frame (top + 18446744073709550688#64) (FlushesSetT.OutT R M) M M1)
    (r10 : R .x10 = top + 18446744073709550720#64) (hc : M1.code = M.code) (hst : env.Static M1)
    (hP : KPost env R M R' M1) :
    MemOk env top Tactic.F cs (vs ret regs) m M1 ∧ KI env (env.next M1).toNat M1 (top + 18446744073709550720#64) := by
  have htl := hW.top_le
  obtain ⟨q896, -, -, -, -⟩ := hnat (top := top) (by omega)
  obtain ⟨hM1, -⟩ := call_keep hW hlim hM hf hc hst fun a ha => by
    unfold FlushesSetT.OutT InRange at ha; rw [r10] at ha; omega
  unfold KPost FlushesKeccakBaseT.PostT at hP
  rw [r10] at hP
  exact ⟨hM1, hP, fun x hx => FlushesMoveT.FFoot.lt hP hx, Nat.le_refl _⟩

/-- **After `from_elem` into `top - 64`**: its vector of 92 elements, its buffer at or above `N`. -/
theorem e_ok {m M M1 : MachineState} {top ret : Word} {regs R R' : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hM : MemOk env top Tactic.F cs (vs ret regs) m M) (hK : KI env N M (top + 18446744073709550720#64))
    (hf : env.Frame (top + 18446744073709550688#64) (SretVecOut R M) M M1)
    (r10 : R .x10 = top + 18446744073709551552#64) (r12 : R .x12 = 92#64) (hc : M1.code = M.code)
    (hst : env.Static M1) (hP : EPost env R M R' M1) (hNn : N = (env.next M).toNat) :
    MemOk env top Tactic.F cs (vs ret regs) m M1 ∧ KI env N M1 (top + 18446744073709550720#64) ∧
      VecT env M1 (top + 18446744073709551552#64) 16 ∧ vecLen M1 (top + 18446744073709551552#64) = 92#64 ∧
      N ≤ (vecPtr M1 (top + 18446744073709551552#64)).toNat := by
  have htl := hW.top_le
  have hlay := env.layout
  have hx := hM.1.2.1
  obtain ⟨q896, q64, -, -, -⟩ := hnat (top := top) (by omega)
  obtain ⟨hM1, kp⟩ := call_keep hW hlim hM hf hc hst fun a ha => by
    unfold SretVecOut InRange at ha; rw [r10] at ha; simp only [Layouts.Vec.byteSize] at ha; omega
  have ho : ∀ x : Word, SretVecOut R M x → top.toNat ≤ x.toNat + 64 := fun x ha => by
    unfold SretVecOut InRange at ha; rw [r10] at ha; omega
  unfold EPost Runtime.CloneT.ClonePostT at hP
  rw [r10, r12] at hP
  obtain ⟨hV, hl, hfr⟩ := hP
  refine ⟨hM1, hK.keep hf.1 (.inr ⟨by omega, by omega⟩) (by omega)
    (fun b l1 l2 => kp b (.inl (by omega)) fun h => by have := ho b h; omega)
    (fun x hx' => kp x (.inr (by omega)) fun h => by have := ho x h; omega), hV, hl, ?_⟩
  rcases hfr with h | h
  · exact absurd h (by decide)
  · unfold Env.Fresh at h; omega

/-- The header's copy (instructions 18 to 20). -/
def cp (M : MachineState) (top : Word) : MachineState :=
  ((M.setMem (top + 18446744073709550696#64) (M.getMem (top + 18446744073709551552#64))).setMem
    (top + 18446744073709550704#64) (M.getMem (top + 18446744073709551560#64))).setMem
    (top + 18446744073709550712#64) (M.getMem (top + 18446744073709551568#64))

/-- **After the header's copy**: `H29`. -/
theorem c_ok {m M : MachineState} {top ret : Word} {regs : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hM : MemOk env top Tactic.F cs (vs ret regs) m M) (hK : KI env N M (top + 18446744073709550720#64))
    (hV : VecT env M (top + 18446744073709551552#64) 16) (hl : vecLen M (top + 18446744073709551552#64) = 92#64)
    (hp : N ≤ (vecPtr M (top + 18446744073709551552#64)).toNat) (hmN : (env.next m).toNat ≤ N) :
    H29 env top ret regs m N (cp M top) := by
  have htl := hW.top_le
  have hlay := env.layout
  have hx := hM.1.2.1
  have hN := hK.2.2
  obtain ⟨q896, q64, q920, -, -⟩ := hnat (top := top) (by omega)
  have q912 := top_sub (top := top) (c := 18446744073709550704#64) (k := 912) rfl (by omega)
  have q904 := top_sub (top := top) (c := 18446744073709550712#64) (k := 904) rfl (by omega)
  have q56 := top_sub (top := top) (c := 18446744073709551560#64) (k := 56) rfl (by omega)
  have q48 := top_sub (top := top) (c := 18446744073709551568#64) (k := 48) rfl (by omega)
  obtain ⟨M1, n1⟩ := hM.slot (K := 40) (F := 928) (a := top + 18446744073709550696#64)
    (v := M.getMem (top + 18446744073709551552#64)) Runtime.SavedT.slots_le hlim (by omega) (by omega)
  obtain ⟨M2, n2⟩ := M1.slot (K := 40) (F := 928) (a := top + 18446744073709550704#64)
    (v := M.getMem (top + 18446744073709551560#64)) Runtime.SavedT.slots_le hlim (by omega) (by omega)
  obtain ⟨M3, n3⟩ := M2.slot (K := 40) (F := 928) (a := top + 18446744073709550712#64)
    (v := M.getMem (top + 18446744073709551568#64)) Runtime.SavedT.slots_le hlim (by omega) (by omega)
  have hn : env.next (cp M top) = env.next M := by unfold cp; rw [n3, n2, n1]
  have hk : ∀ x : Word, (x.toNat + 920 < top.toNat ∨ top.toNat ≤ x.toNat + 896) →
      (cp M top).getMem x = M.getMem x := fun x hx' => by
    unfold cp; rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have e8 : ∀ c d : Word, c + 8#64 = d → top + c + 8#64 = top + d := fun c d h => by rw [BitVec.add_assoc, h]
  refine ⟨M3, hK.keep (by rw [hn]) (.inr ⟨by omega, by omega⟩) (by omega) (fun b l1 l2 => hk b (.inr (by omega)))
    (fun x hx' => hk x (.inl (by omega))), vkeep hV (.inr ⟨by omega, by omega⟩) (by omega) (by rw [hn])
    (fun b l1 l2 => hk b (.inr (by omega))), ?_, ?_,
    CloneFormsT.vecT_copy hV (.inr ⟨by omega, by omega⟩) (by omega) (by rw [hn]) ?_ ?_ ?_, hmN⟩
  · rw [vecLen_eq, hk _ (.inr (by rw [toNat_add_ofNat (by omega)]; omega))]; exact hl
  · rw [vecPtr_eq, hk _ (.inr (by rw [toNat_add_ofNat (by omega)]; omega))]; exact hp
  · unfold cp; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [e8 _ 18446744073709550704#64 rfl, e8 _ 18446744073709551560#64 rfl]; unfold cp
    rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [show top + 18446744073709550696#64 + 16#64 = top + 18446744073709550712#64 by rw [BitVec.add_assoc]; rfl,
      show top + 18446744073709551552#64 + 16#64 = top + 18446744073709551568#64 by rw [BitVec.add_assoc]; rfl]
    unfold cp; rw [MachineState.getMem_setMem_eq]

/-- **A vector of 92 `E`s**: its buffer's 1472 bytes allocated, aligned, in the heap. -/
theorem buf92 {M : MachineState} {a : Word} (h : VecT env M a 16) (hl : vecLen M a = 92#64) :
    (vecPtr M a).toNat + 1472 ≤ (env.next M).toNat ∧ 0x10000000 ≤ (vecPtr M a).toNat ∧
      (vecPtr M a).toNat % 8 = 0 := by
  have hb := PairFormT.vecT_bufCap h
  have hlc := h.2.2
  rw [hl] at hlc
  have e : (92#64 : Word).toNat = 92 := rfl
  rcases hb with h0 | ⟨h1, h2, h3⟩
  · omega
  · unfold Env.Live at h2; exact ⟨by omega, h1, h3⟩

/-- **From the entry to `keccak_f`'s return** (label 29): `H29`, with `N` `NEXT` after `flushes_keccak`. -/
theorem h29_of {m M1 M2 M3 M4 : MachineState} {top ret : Word} {regs R1 R1' R2 R2' R3 R4 : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hS : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (f1 : env.Frame (top + 18446744073709550688#64) (FlushesSetT.OutT R1 (ent m top ret regs)) (ent m top ret regs)
      M1) (r1 : R1 .x10 = top + 18446744073709550720#64) (c1 : M1.code = (ent m top ret regs).code)
    (s1 : env.Static M1) (p1 : KPost env R1 (ent m top ret regs) R1' M1)
    (f2 : env.Frame (top + 18446744073709550688#64) (SretVecOut R2 M1) M1 M2)
    (r2 : R2 .x10 = top + 18446744073709551552#64) (r2' : R2 .x12 = 92#64) (c2 : M2.code = M1.code)
    (s2 : env.Static M2) (p2 : EPost env R2 M1 R2' M2)
    (f3 : env.Frame (top + 18446744073709550688#64) (CopyOut R3 (cp M2 top)) (cp M2 top) M3)
    (r3 : R3 .x10 = top + 18446744073709550768#64) (r3' : R3 .x12 = 200#64) (c3 : M3.code = (cp M2 top).code)
    (s3 : env.Static M3)
    (f4 : env.Frame (top + 18446744073709550688#64) (Spec.Hash.KeccakF.Out R4 M3) M3 M4)
    (r4 : R4 .x10 = top + 18446744073709550768#64) (c4 : M4.code = M3.code) (s4 : env.Static M4) :
    H29 env top ret regs m (env.next M1).toNat M4 ∧ VecT env M2 (top + 18446744073709551552#64) 16 ∧
      vecLen M2 (top + 18446744073709551552#64) = 92#64 ∧
      (env.next M1).toNat ≤ (vecPtr M2 (top + 18446744073709551552#64)).toNat ∧
      (env.next M2).toNat ≤ (env.next M4).toNat := by
  have htl := hW.top_le
  obtain ⟨-, -, -, -, q848⟩ := hnat (top := top) (by omega)
  obtain ⟨M0, n0⟩ := ent_ok (ret := ret) (regs := regs) hW hlim hS hnx
  obtain ⟨K1, I1⟩ := k_ok hW hlim M0 f1 r1 c1 s1 p1
  obtain ⟨K2, I2, V2, l2, P2⟩ := e_ok hW hlim h16 K1 I1 f2 r2 r2' c2 s2 p2 rfl
  have H := c_ok hW hlim h16 K2 I2 V2 l2 P2 K1.next_le
  have H3 := fr_ok hW hlim h16 H f3 c3 s3 fun a ha => by
    have := Hash.KeccakFT.copyOut_frame (o := 848) q848 (by omega) r3 ha
    rw [r3', show (200#64 : Word).toNat = 200 from rfl] at this; omega
  refine ⟨fr_ok hW hlim h16 H3 f4 c4 s4 fun a ha => by
    unfold Spec.Hash.KeccakF.Out InRange at ha; rw [r4] at ha
    have e : Spec.Hash.KeccakF.stateBytes = 200 := rfl
    omega, V2, l2, P2, ?_⟩
  have hlay := env.layout
  have hn : env.next (cp M2 top) = env.next M2 := by
    show (cp M2 top).getMem env.nextAddr = M2.getMem env.nextAddr
    have q920 := top_sub (top := top) (c := 18446744073709550696#64) (k := 920) rfl (by omega)
    have q912 := top_sub (top := top) (c := 18446744073709550704#64) (k := 912) rfl (by omega)
    have q904 := top_sub (top := top) (c := 18446744073709550712#64) (k := 904) rfl (by omega)
    unfold cp; rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have := f3.1; have := f4.1; rw [hn] at *; omega

/-- **The state's copy and the two stores** (instructions 39 to 42) keep `H29`. -/
theorem pre94 {m M4 M6 : MachineState} {top ret : Word} {regs R6 : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : H29 env top ret regs m N M4) (f6 : env.Frame (top + 18446744073709550688#64) (CopyOut R6 M4) M4 M6)
    (r6 : R6 .x10 = top + 18446744073709551000#64) (r6' : R6 .x12 = 200#64) (c6 : M6.code = M4.code)
    (s6 : env.Static M6) :
    H29 env top ret regs m N ((M6.setMem (top + 18446744073709551200#64) 0#64).setMem
      (top + 18446744073709551208#64) 0#64) ∧
      (env.next M4).toNat ≤ (env.next ((M6.setMem (top + 18446744073709551200#64) 0#64).setMem
        (top + 18446744073709551208#64) 0#64)).toNat := by
  have htl := hW.top_le
  have q616 := top_sub (top := top) (c := 18446744073709551000#64) (k := 616) rfl (by omega)
  have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
  have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
  have H6 := fr_ok hW hlim h16 h f6 c6 s6 fun a ha => by
    have := Hash.KeccakFT.copyOut_frame (o := 616) q616 (by omega) r6 ha
    rw [r6', show (200#64 : Word).toNat = 200 from rfl] at this; omega
  have hlay := env.layout
  refine ⟨st_ok hW hlim h16 (st_ok hW hlim h16 H6 (by omega) (by omega)) (by omega) (by omega), ?_⟩
  rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
  exact f6.1

end Rv64mc.Proof.Layout.TablesT
