/-
  Rv64mc.Proof.Hash.KeccakFP.Defs

  The invariants of `keccak_f`'s windows-free partial proof (`Spec.Hash.KeccakF.spec`): those of the functional total
  proof (`Proof/Hash/KeccakF/Defs.lean`) with the windows left out. A partial run needs no access in a window, since
  one outside traps; the state is apart from the frame, the static data and `NEXT` by its being owned
  (`Env.Owned`, `FxP.own`), in place of the total proof's window facts, and the three constant tables lie in the
  static data by `KeccakFT.data_static` (up to their last word's end), aligned by `TablesAligned` (a fact about the
  image's addresses). `MemInvP` is `KeccakFT.MemInv` without the code, which a partial callee's postcondition does
  not give, and with `NEXT` kept when its address is a multiple of 8 (the stores are apart from it, `memset`'s and
  `memcpy`'s destinations in the frame), for `NEXT`-keeping contract `Spec.Hash.KeccakF.specN`.

  ## Main definitions

  * `TablesAligned`, `MemInvP`, `InvP`, `HeadP`, `BodyP`, `InnerP`, `FxP`
  * `HeadFP`, `InnerFP`, `ChiFP`, `PostChiFP`, `PostNC`, `ContFP`, `CtxFP`

  ## Main results

  * `tables_okP`, `MemInvP.stack`, `MemInvP.state`, `MemInvP.call`, `MemInvP.prologue`, `cnt_stateP`
-/

import Rv64mc.Proof.Hash.KeccakF.Entry
import Rv64mc.Proof.Hash.KeccakF.Tables
import Rv64mc.Spec.Runtime.MemsetOwned
import Rv64mc.Proof.Runtime.KeepsNext

namespace Rv64mc.Proof.Hash.KeccakFP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash.KeccakF
open Rv64mc.Proof.Hash.KeccakFT (saves tables data_static lo_toNat cnt cnt_toNat)
open Rv64mc.Proof.Hash.KeccakF (stAt Lanes RCAt thetaR piR)
open Rv64mc.Gen.Verifier.Hash.KeccakF

variable {env : Env}

/-- The three tables' bases are multiples of 8 and their words do not wrap: a fact about the image's addresses. -/
def TablesAligned (L : Link) : Prop :=
  DataRef.Aligned L.d_c192_f8e6964a 24 ∧ DataRef.Aligned L.d_c200_f4afdee4 25 ∧ DataRef.Aligned L.d_c100_179d68cc 13

/-- A table of `n` words in `env.data`, its base aligned: in the static data, so below `NEXT`. -/
theorem table_rangeP {m : MachineState} (hs : env.Static m) {d : DataRef} {ws : List Word}
    (hd : ∀ k (hk : k < ws.length), (d.hi + d.lo + BitVec.ofNat 64 (8 * k), ws[k]) ∈ env.data)
    (hn : 0 < ws.length) (hal : DataRef.Aligned d ws.length) :
    (d.hi + d.lo).toNat % 8 = 0 ∧ env.staticLo.toNat ≤ (d.hi + d.lo).toNat ∧
      (d.hi + d.lo).toNat + 8 * ws.length ≤ env.staticHi.toNat + 7 := by
  have h0 := hd 0 hn
  have h1 := hd (ws.length - 1) (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  have s0 := data_static hs h0
  have s1 := data_static hs h1
  have e : (d.hi + d.lo + BitVec.ofNat 64 (8 * (ws.length - 1))).toNat = (d.hi + d.lo).toNat + 8 * (ws.length - 1) :=
    toNat_add_ofNat (by have := hal.2; omega)
  simp only [e] at s1
  exact ⟨hal.1, s0.1, by omega⟩

/-- The three tables' ranges, in the static data. -/
theorem tables_okP {L : Link} (hdata : DataRef.InData env (tables L)) (hal : TablesAligned L) {m : MachineState}
    (hs : env.Static m) :
    ((L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo).toNat % 8 = 0 ∧
      env.staticLo.toNat ≤ (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo).toNat ∧
      (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo).toNat + 192 ≤ env.staticHi.toNat + 7) ∧
    ((L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo).toNat % 8 = 0 ∧
      env.staticLo.toNat ≤ (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo).toNat ∧
      (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo).toNat + 200 ≤ env.staticHi.toNat + 7) ∧
    ((L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo).toNat % 8 = 0 ∧
      env.staticLo.toNat ≤ (L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo).toNat ∧
      (L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo).toNat + 104 ≤ env.staticHi.toNat + 7) :=
  ⟨table_rangeP (ws := d_c192_f8e6964a_words) hs
      (hdata (L.d_c192_f8e6964a, d_c192_f8e6964a_words) (List.mem_cons_self ..)) (by decide) hal.1,
    table_rangeP (ws := d_c200_f4afdee4_words) hs (hdata (L.d_c200_f4afdee4, d_c200_f4afdee4_words)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by decide) hal.2.1,
    table_rangeP (ws := d_c100_179d68cc_words) hs (hdata (L.d_c100_179d68cc, d_c100_179d68cc_words)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (by decide) hal.2.2⟩

/-- What every part of the body keeps of memory: the frame (writing at most the state), the static data, the
    saved registers' slots and, `NEXT`'s address a multiple of 8, `NEXT`. -/
def MemInvP (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  env.Frame top (Out regs m) m M ∧ env.Static M ∧
    (∀ a, top + 0xffffffffffffff98#64 ≤ a → a ≤ top + 0xfffffffffffffff8#64 →
      M.getMem a = (saves m top ret regs).getMem a) ∧
    (env.nextAddr.toNat % 8 = 0 → env.next M = env.next m)

/-- What every part of the body keeps: the stack pointer, the state's pointer in `s0`, and `MemInvP`. -/
def InvP (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word) (M : MachineState) :
    Prop :=
  r .x2 = top + 0xfffffffffffffd70#64 ∧ r .x8 = regs .x10 ∧ MemInvP env ret top regs m M

/-- The round loop's head, `k` rounds left: the round counter in `a3`. -/
def HeadP (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  InvP env ret top regs m r M ∧ r .x23 = top + 0xfffffffffffffed0#64 ∧ (r .x13).toNat + k = 24 ∧ 0 < k

/-- Inside a round, `k` rounds left: the round counter in its stack slot. -/
def BodyP (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  InvP env ret top regs m r M ∧ r .x23 = top + 0xfffffffffffffed0#64 ∧
    (M.getMem (top + 0xfffffffffffffde8#64)).toNat + k = 24 ∧ 0 < k

/-- The `π` loop's head, `n` lanes left: `a1`, `a2`, `a3` the next rotation, lane and destination index. -/
def InnerP (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k n : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  BodyP env ret top regs m k r M ∧ r .x10 = L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo ∧
    r .x11 = L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo + BitVec.ofNat 64 (4 * (25 - n)) ∧
    r .x12 = regs .x10 + BitVec.ofNat 64 (8 * (25 - n)) ∧
    r .x13 = L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo + BitVec.ofNat 64 (8 * (25 - n)) ∧ 0 < n ∧ n ≤ 25

/-- What the entry gives every part: the stack room for the frame and `memcpy`'s or `memset`'s, the stack top's
    alignment, the state owned, the static data, `NEXT`'s bound and the tables. -/
structure FxP (env : Env) (L : Link) (needC : Nat) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  room : env.stackLimit.toNat + (0x290 + needC) ≤ top.toNat
  al : top.toNat % 16 = 0
  own : env.Owned m top (regs .x10) stateBytes
  static : env.Static m
  nx : (env.next m).toNat ≤ env.heapEnd.toNat
  tabs : DataRef.InData env (tables L)
  tal : TablesAligned L

/-- The state below the heap's end or at or above the stack top, without wrapping. -/
theorem FxP.swin {L : Link} {needC : Nat} {top : Word} {regs : Reg → Word} {m : MachineState}
    (F : FxP env L needC top regs m) :
    ((regs .x10).toNat + 200 ≤ env.heapEnd.toNat ∨ top.toNat ≤ (regs .x10).toNat) ∧
      (regs .x10).toNat + 200 < 2 ^ 64 := by
  have h := F.own
  have := F.nx
  unfold Env.Owned stateBytes at h
  omega

/-- A store into the stack below the saved registers keeps `MemInvP`. -/
theorem MemInvP.stack {ret top x v : Word} {regs : Reg → Word} {m M : MachineState}
    (h : MemInvP env ret top regs m M) (hlo : env.stackLimit.toNat ≤ x.toNat) (hhi : x.toNat + 0x70 ≤ top.toNat) :
    MemInvP env ret top regs m (M.setMem x v) := by
  obtain ⟨hF, hS, hsv, hn⟩ := h
  refine ⟨Tactic.frame_slot hF hlo (by omega), Env.static_setMem_stack hS hlo, fun a h1 h2 => ?_,
    fun ha => (Env.next_setMem_stack hlo).trans (hn ha)⟩
  rw [MachineState.getMem_setMem_ne (fun he => ?_)]
  · exact hsv a h1 h2
  · subst he
    have := BitVec.le_def.1 h1
    rw [lo_toNat (by omega)] at this
    omega

/-- A store into the state keeps `MemInvP`. -/
theorem MemInvP.state {L : Link} {needC : Nat} {ret top x v : Word} {regs : Reg → Word} {m M : MachineState}
    (F : FxP env L needC top regs m) (h : MemInvP env ret top regs m M) (hx : InRange (regs .x10) stateBytes x) :
    MemInvP env ret top regs m (M.setMem x v) := by
  obtain ⟨hF, hS, hsv, hn⟩ := h
  have hwin := F.swin
  have hroom := F.room
  have := env.layout
  unfold InRange stateBytes at hx
  have hne : x ≠ env.nextAddr := fun he => by subst he; omega
  refine ⟨Tactic.frame_out hF hx hne, Tactic.static_store hS (by omega), fun a h1 h2 => ?_,
    fun ha => (Env.next_setMem_ne hne).trans (hn ha)⟩
  rw [MachineState.getMem_setMem_ne (fun he => ?_)]
  · exact hsv a h1 h2
  · subst he
    have := BitVec.le_def.1 h1
    have := BitVec.le_def.1 h2
    rw [lo_toNat (by omega)] at *
    rw [BitVec.toNat_add] at this
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- A store into the state at an offset of its pointer keeps `MemInvP`. -/
theorem MemInvP.stateAt {L : Link} {needC : Nat} {ret top c v : Word} {regs : Reg → Word} {m M : MachineState}
    (F : FxP env L needC top regs m) (h : MemInvP env ret top regs m M) (hc : c.toNat + 8 ≤ stateBytes) :
    MemInvP env ret top regs m (M.setMem (regs .x10 + c) v) := by
  refine h.state F ?_
  have := F.swin
  unfold InRange stateBytes at *
  rw [BitVec.toNat_add]
  omega

/-- A store into the state's first lane keeps `MemInvP`. -/
theorem MemInvP.state0 {L : Link} {needC : Nat} {ret top v : Word} {regs : Reg → Word} {m M : MachineState}
    (F : FxP env L needC top regs m) (h : MemInvP env ret top regs m M) :
    MemInvP env ret top regs m (M.setMem (regs .x10) v) :=
  h.state F ⟨Nat.le_refl _, by unfold stateBytes; omega⟩

/-- A call that writes at most the stack below the saved slots keeps `MemInvP`. -/
theorem MemInvP.call {L : Link} {needC : Nat} {ret top t : Word} {regs : Reg → Word} {m M M' : MachineState}
    {out : Word → Prop} (F : FxP env L needC top regs m) (h : MemInvP env ret top regs m M)
    (hf : env.Frame t out M M') (ht : t.toNat + 0x68 ≤ top.toNat)
    (hout : ∀ a, out a → env.stackLimit.toNat ≤ a.toNat ∧ a.toNat + 0x68 < top.toNat) (hs : env.Static M')
    (hn' : env.nextAddr.toNat % 8 = 0 → env.next M' = env.next M) : MemInvP env ret top regs m M' := by
  obtain ⟨hF, hS, hsv, hn⟩ := h
  have hroom := F.room
  have := env.layout
  refine ⟨hF.trans hf (by omega) fun a ha => Or.inl ⟨(hout a ha).1, by have := (hout a ha).2; omega⟩, hs,
    fun a h1 h2 => ?_, fun ha => (hn' ha).trans (hn ha)⟩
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

/-- The prologue's memory keeps `MemInvP`. -/
theorem MemInvP.prologue {L : Link} {needC : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (F : FxP env L needC top regs m) : MemInvP env ret top regs m (saves m top ret regs) := by
  have hroom := F.room
  have hS := F.static
  refine ⟨?_, ?_, fun _ _ _ => rfl, fun _ => ?_⟩
  · unfold saves
    repeat refine Tactic.frame_slot ?_ ?_ ?_
    · exact Env.Frame.refl F.nx
    all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · unfold saves
    repeat refine Env.static_setMem_stack ?_ ?_
    · exact hS
    all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · unfold saves
    repeat refine Env.next_setMem_stack_trans ?_ ?_
    · rfl
    all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- A store into the `π` loop's array keeps `MemInvP`. -/
theorem MemInvP.pi {ret top s v : Word} {regs : Reg → Word} {m M : MachineState} {n : Nat}
    (hroom : env.stackLimit.toNat + (0x290 + n) ≤ top.toNat) (h : MemInvP env ret top regs m M) (hs : s.toNat ≤ 192) :
    MemInvP env ret top regs m (M.setMem (top + 0xfffffffffffffed0#64 + s) v) := by
  refine h.stack ?_ ?_ <;> rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

/-- A store into the state keeps the counter. -/
theorem cnt_stateP {L : Link} {needC : Nat} {top c v : Word} {regs : Reg → Word} {m M : MachineState}
    (F : FxP env L needC top regs m) (hc : c.toNat + 8 ≤ stateBytes) :
    (M.setMem (regs .x10 + c) v).getMem (cnt top) = M.getMem (cnt top) := by
  refine MachineState.getMem_setMem_ne fun h => ?_
  have hroom := F.room
  have hwin := F.swin
  have := env.layout
  have := congrArg BitVec.toNat h
  rw [cnt_toNat (by omega), BitVec.toNat_add] at this
  unfold stateBytes at hc
  omega

/-- A store at the state's first lane keeps the counter: `cnt_stateP` at offset `0`. -/
theorem cnt_state0P {L : Link} {needC : Nat} {top v : Word} {regs : Reg → Word} {m M : MachineState}
    (F : FxP env L needC top regs m) : (M.setMem (regs .x10) v).getMem (cnt top) = M.getMem (cnt top) := by
  have := cnt_stateP (c := 0#64) (v := v) (M := M) F (by decide)
  rwa [BitVec.add_zero] at this

/-! ## The functional invariants -/

/-- The round loop's head, `k` rounds left, with the lanes and the round constants. -/
def HeadFP (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (k : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  HeadP env ret top regs m k r M ∧ Lanes top (stAt ws k) r M ∧ RCAt top M

/-- The `π` loop's head, `n` lanes left: `InnerP`, the round constants, this round's constant in its slot, the
    θ-lanes in the state, and the array's entries the loop has written. -/
def InnerFP (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word)
    (k n : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  InnerP env L ret top regs m k n r M ∧ RCAt top M ∧
    M.getMem (top + 0xfffffffffffffde0#64) = Model.keccakRCRust.getD (24 - k) 0 ∧
    (∀ j < 25, M.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = (thetaR (stAt ws k)).getD j 0) ∧
    ∀ j < 25 - n, M.getMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * Model.keccakPiRust.getD j 0)) =
      ((thetaR (stAt ws k)).getD j 0).rotateLeft (Model.keccakRhoRust.getD j 0)

/-- After the `π` loop: `BodyP`, the round constants, this round's constant in its slot, and the array `ρ` and `π`
    made of the θ-lanes. -/
def ChiFP (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (k : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  BodyP env ret top regs m k r M ∧ RCAt top M ∧
    M.getMem (top + 0xfffffffffffffde0#64) = Model.keccakRCRust.getD (24 - k) 0 ∧
    ∀ j < 25, M.getMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * Model.keccakPiRust.getD j 0)) =
      ((thetaR (stAt ws k)).getD j 0).rotateLeft (Model.keccakRhoRust.getD j 0)

/-- After χ and ι, before the round loop's test (`pc` 751): `InvP`, the array's base, the round counter incremented
    in `a3`, `24` in `a0`, and the round's lanes in the head's registers and slots and in the state. -/
def PostChiFP (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (k : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  InvP env ret top regs m r M ∧ r .x23 = top + 0xfffffffffffffed0#64 ∧ (r .x13).toNat + k = 25 ∧ r .x10 = 24#64 ∧
    0 < k ∧ Lanes top (stAt ws (k - 1)) r M ∧ RCAt top M ∧
    ∀ j < 25, M.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = (stAt ws (k - 1)).getD j 0

/-- `Post`, and `NEXT` kept if its address is a multiple of 8. -/
def PostNC (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Post ws regs m r' m' ∧ (env.nextAddr.toNat % 8 = 0 → env.next m' = env.next m)

/-- The continuation every part is proved against: the contract's, at the return. -/
abbrev ContFP (env : Env) (p : Lprog (Op Reg) Reg) (G : State rvIsa → Prop) (n : Nat) (Q : State rvIsa → Prop)
    (ws : List Word) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', Holds.post env (PostNC env ws) Out ret top regs m r' m' → rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩

/-- The fixed facts every part takes. -/
structure CtxFP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needC : Nat) (G : State rvIsa → Prop)
    (n : Nat) (Q : State rvIsa → Prop) (ws : List Word) (ret top : Word) (rest : List Frame) (regs : Reg → Word)
    (m : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hset : MemsetSpecO env p L.memset.idx needC
  F : FxP env L needC top regs m
  hws : ws.length = 25
  hk : ContFP env p G n Q ws ret top rest regs m

end Rv64mc.Proof.Hash.KeccakFP
