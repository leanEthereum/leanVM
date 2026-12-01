/-
  Rv64mc.Proof.Hash.KeccakHashP.Defs

  The invariants of `keccak_hash`'s partial proof against `Spec.Hash.KeccakHash.specS`. Every part keeps `MemInvK`:
  the frame (writing at most the digest's slot), the static data, the saved registers' slots, and every byte apart
  from the stack below the stack pointer at entry as at entry (`keep`). The callees keep `NEXT` (their second
  contracts, `Spec/Runtime/KeepsNext.lean`), so a call writes no byte apart from the caller's stack but its `Out`
  (`keep_call`), which is in the frame. The state's lanes after `j` full blocks are `St bs j`, the fold
  `Model.keccakHashRust` makes.

  ## Main definitions

  * `MemInvK`, `St`, `FxK`, `ContK`, `CtxK`

  ## Main results

  * `keep_call`, `keep_setMem`, `MemInvK.prologue`, `MemInvK.call`, `MemInvK.stack`, `MemInvK.byte`
  * `St_succ`, `length_St`, `data_bytes`
-/

import Rv64mc.Proof.Hash.KeccakHashT
import Rv64mc.Proof.Runtime.KeepsNext
import Rv64mc.Spec.Hash.DigestStack
import Rv64mc.Proof.Hash.XorBlockLanes
import Rv64mc.Proof.Hash.KeccakF.Defs

namespace Rv64mc.Proof.Hash.KeccakHashP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash
open Rv64mc.Proof.Hash.KeccakHashT (saves lo_toNat)
open Rv64mc.Gen.Verifier.Hash.KeccakHash (Link tmpl)

variable {env : Env}

/-- Every byte apart from the stack below `top` as in `m`. -/
def KeepAll (env : Env) (top : Word) (m M : MachineState) : Prop :=
  ∀ b, OffStack env top b 1 → M.getByte b = m.getByte b

/-- **A call keeps the bytes apart from the caller's stack**: it keeps `NEXT`, its stack and `Out` are in the
    caller's stack. -/
theorem keep_call {top t : Word} {out : Word → Prop} {m M M' : MachineState} (hK : KeepAll env top m M)
    (hf : env.Frame t out M M') (hn : env.next M' = env.next M) (ht : t.toNat ≤ top.toNat)
    (htop : top.toNat % 8 = 0) (hout : ∀ a, out a → env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) :
    KeepAll env top m M' := by
  intro b hb
  rw [← hK b hb]
  refine getByte_congr ?_
  have hal := toNat_alignToDword b
  by_cases ha : alignToDword b = env.nextAddr
  · rw [ha]; exact hn
  refine hf.2.2 _ fun hw => ?_
  unfold OffStack at hb
  rcases hw with hw | hw | hw | hw
  · omega
  · rw [hn] at hw; omega
  · exact ha hw
  · have := hout _ hw; omega

/-- A store into the stack below `top` keeps the bytes apart from it. -/
theorem keep_setMem {top a v : Word} {m M : MachineState} (hK : KeepAll env top m M)
    (hlo : env.stackLimit.toNat ≤ a.toNat) (hhi : a.toNat < top.toNat) (htop : top.toNat % 8 = 0) :
    KeepAll env top m (M.setMem a v) := by
  intro b hb
  rw [getByte_setMem_ne fun he => ?_]
  · exact hK b hb
  have := toNat_alignToDword b
  have := congrArg BitVec.toNat he
  unfold OffStack at hb
  omega

/-- What the parts keep of memory: the frame (writing at most the slot), the static data, the saved registers'
    slots, and every byte apart from the stack below `top`. -/
def MemInvK (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  env.Frame top (DigestOut (regs .x10)) m M ∧ env.Static M ∧
    (∀ a, top + 0xffffffffffffffd0#64 ≤ a → a ≤ top + 0xfffffffffffffff8#64 →
      M.getMem a = (saves m top ret regs).getMem a) ∧
    KeepAll env top m M

/-- The prologue's memory keeps `MemInvK`. -/
theorem MemInvK.prologue {ret top : Word} {regs : Reg → Word} {m : MachineState} (hS : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hroom : env.stackLimit.toNat + 0x30 ≤ top.toNat)
    (htop : top.toNat % 8 = 0) : MemInvK env ret top regs m (saves m top ret regs) := by
  obtain ⟨hF, hS', -, hsv⟩ := KeccakHashT.MemInv.prologue (ret := ret) (regs := regs) hS hnx hroom
  refine ⟨hF, hS', hsv, ?_⟩
  unfold saves
  repeat refine keep_setMem ?_ ?_ ?_ htop
  · exact fun _ _ => rfl
  all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- A call writing at most the stack below the saved slots, and keeping `NEXT`, keeps `MemInvK`. -/
theorem MemInvK.call {ret top t : Word} {regs : Reg → Word} {m M M' : MachineState} {out : Word → Prop}
    (hroom : env.stackLimit.toNat + 0x30 ≤ top.toNat) (htop : top.toNat % 8 = 0) (h : MemInvK env ret top regs m M)
    (hf : env.Frame t out M M') (ht : t.toNat + 0x30 ≤ top.toNat)
    (hout : ∀ a, out a → env.stackLimit.toNat ≤ a.toNat ∧ a.toNat + 0x30 < top.toNat) (hs : env.Static M')
    (hn : env.next M' = env.next M) : MemInvK env ret top regs m M' := by
  obtain ⟨hF, hS, hsv, hK⟩ := h
  have := env.layout
  refine ⟨hF.trans hf (by omega) fun a ha => Or.inl ⟨(hout a ha).1, by have := (hout a ha).2; omega⟩, hs,
    fun a h1 h2 => ?_, keep_call hK hf hn (by omega) htop fun a ha => ⟨(hout a ha).1, by have := (hout a ha).2; omega⟩⟩
  have := BitVec.le_def.1 h1
  rw [lo_toNat (by omega)] at this
  rw [hf.2.2 a fun hw => ?_]
  · exact hsv a h1 h2
  have := hf.2.1
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · subst hw; omega
  · have := hout a hw; omega

/-- A store into the stack below the saved slots keeps `MemInvK`. -/
theorem MemInvK.stack {ret top x v : Word} {regs : Reg → Word} {m M : MachineState}
    (h : MemInvK env ret top regs m M) (htop : top.toNat % 8 = 0) (hlo : env.stackLimit.toNat ≤ x.toNat)
    (hhi : x.toNat + 0x38 ≤ top.toNat) : MemInvK env ret top regs m (M.setMem x v) := by
  obtain ⟨hF, hS, hsv, hK⟩ := h
  refine ⟨Tactic.frame_slot hF hlo (by omega), Env.static_setMem_stack hS hlo, fun a h1 h2 => ?_,
    keep_setMem hK hlo (by omega) htop⟩
  rw [MachineState.getMem_setMem_ne (fun he => ?_)]
  · exact hsv a h1 h2
  · subst he
    have := BitVec.le_def.1 h1
    rw [lo_toNat (by omega)] at this
    omega

/-- A byte store into the stack below the saved slots keeps `MemInvK`. -/
theorem MemInvK.byte {ret top x : Word} {c : BitVec 8} {regs : Reg → Word} {m M : MachineState}
    (h : MemInvK env ret top regs m M) (htop : top.toNat % 8 = 0) (hlo : env.stackLimit.toNat + 7 ≤ x.toNat)
    (hhi : x.toNat + 0x31 ≤ top.toNat) : MemInvK env ret top regs m (M.setByte x c) := by
  rw [setByte_def]
  have := toNat_alignToDword x
  exact h.stack htop (by omega) (by omega)

/-! ## The state -/

/-- The block loop's step: block `j` XORed in, permuted. -/
def step (bs : List (BitVec 8)) (s : List Word) (j : Nat) : List Word :=
  Model.keccakFRust (Model.xorBlockRust s ((bs.drop (136 * j)).take 136))

/-- The state after `j` full blocks. -/
def St (bs : List (BitVec 8)) (j : Nat) : List Word := (List.range j).foldl (step bs) (List.replicate 25 0)

theorem St_succ (bs : List (BitVec 8)) (j : Nat) : St bs (j + 1) = step bs (St bs j) j := by
  simp only [St, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_keccakFRust {ws : List Word} (h : ws.length = 25) : (Model.keccakFRust ws).length = 25 := by
  rw [← Rv64mc.Proof.Hash.KeccakF.stAt_0]; exact Rv64mc.Proof.Hash.KeccakF.length_stAt h 0

theorem length_St (bs : List (BitVec 8)) (j : Nat) : (St bs j).length = 25 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [St_succ, step]
    exact length_keccakFRust (by rw [Rv64mc.Proof.Hash.XorBlockLanes.length_xorBlockRust, ih])

/-- `Model.keccakHashRust` from the full blocks' state. -/
theorem keccakHashRust_eq (bs : List (BitVec 8)) :
    Model.keccakHashRust bs = (List.range 4).flatMap fun i =>
      Model.toLeBytes ((Model.keccakFRust (Model.xorBlockRust (St bs (bs.length / 136))
        (Model.padBlockRust (bs.drop (136 * (bs.length / 136)))))).getD i 0) := rfl

/-! ## The data -/

/-- The data's bytes, apart from the stack, read through `KeepAll`. -/
theorem data_bytes {top a : Word} {bs : List (BitVec 8)} {m M : MachineState} (hK : KeepAll env top m M)
    (hb : BytesAt m a bs) (ho : bs.length = 0 ∨ env.Owned m top a bs.length)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) : BytesAt M a bs := by
  refine hb.keep fun k hk => hK _ ?_
  have := env.layout
  have h1 := hb.1
  unfold OffStack
  rw [toNat_add_lt (by omega)]
  rcases ho with h | h
  · omega
  rcases h.1 with h | h <;> omega

/-! ## The fixed facts -/

/-- What the entry gives every part. -/
structure FxK (env : Env) (needC : Nat) (bs : List (BitVec 8)) (top : Word) (regs : Reg → Word)
    (m : MachineState) : Prop where
  sp : regs .x2 = top
  room : env.stackLimit.toNat + (0x180 + needC) ≤ top.toNat
  al : top.toNat % 16 = 0
  slot : DigestSlot env m top (regs .x10)
  len : regs .x12 = BitVec.ofNat 64 bs.length
  dat : BytesAt m (regs .x11) bs
  down : bs.length = 0 ∨ env.Owned m top (regs .x11) bs.length
  static : env.Static m
  nx : (env.next m).toNat ≤ env.heapEnd.toNat
  nal : env.nextAddr.toNat % 8 = 0

/-- The continuation every part is proved against: the contract's, at the return. -/
abbrev ContK (env : Env) (p : Lprog (Op Reg) Reg) (G : State rvIsa → Prop) (n : Nat) (Q : State rvIsa → Prop)
    (bs : List (BitVec 8)) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', Holds.post env (KeccakHash.PostS env bs) (fun regs _ => DigestOut (regs .x10)) ret top regs m r' m' →
    rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩

/-- The fixed facts every part takes. -/
structure CtxK (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needC : Nat) (G : State rvIsa → Prop)
    (n : Nat) (Q : State rvIsa → Prop) (bs : List (BitVec 8)) (ret top : Word) (rest : List Frame)
    (regs : Reg → Word) (m : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hcpy : Holds env p L.memcpy.idx needC (fun regs m => CopyPre false regs m ∧ CopyApart env regs m)
    (WithNext env (CopyPost env)) CopyOut
  hset : Holds env p L.memset.idx needC
    (fun regs m => SetPre regs m ∧ ((regs .x12).toNat = 0 ∨ env.Owned m (regs .x2) (regs .x10) (regs .x12).toNat))
    (WithNext env SetPost) CopyOut
  hxb : XorBlock.specRN env p L.xorBlock.idx needC
  hkf : KeccakF.specN env p L.keccakF.idx needC
  F : FxK env needC bs top regs m
  hk : ContK env p G n Q bs ret top rest regs m

end Rv64mc.Proof.Hash.KeccakHashP
