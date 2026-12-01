/-
  Rv64mc.Proof.Layout.TablesT.Mid

  What `tables` (function 175) carries from the allocation of its buffer `B` (`alloc(480)`, label 57) to the copies
  into it. `G env top ret regs m B k M`: the saved words, `B`'s block allocated since the entry, the first `Table` at
  `top - 920` (its `Flushes` at `top - 896`) and the next `k` at `top - 400 + 72 j` (`tw j`), each `TB` (a `Vec<E>`
  and a `Flushes` whose footprint avoids `B`). A memory agreeing on those `Table`s (`Prot`) and below `NEXT` off `B`
  keeps it (`G.agree`).

  A round (labels 55 to 81 and three more like it) is a builder returning its `Flushes` into a frame slot `d`
  (`bstep`: its footprint, at or above `NEXT` at its entry, avoids `B`), `from_elem` into the next `Table`'s `Vec<E>`
  (`estep`), and the six words copied from `d` into that `Table` (`cp6`, `cstep`).

  ## Main definitions

  * `tw`, `Prot`, `G`, `BPost`, `chain6`

  ## Main results

  * `tw_nat`, `G.agree`, `al_ok`, `bstep`, `estep`, `cp6`, `ccore`, `cstep`, `round_ok`, `round4_ok`
-/

import Rv64mc.Proof.Layout.TablesT.Head

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.TablesBaseT

variable {env : Env}

/-- The offset of the frame `Table` `j < 4`: `top - 400 + 72 j`. -/
def tw (j : Nat) : Word := BitVec.ofNat 64 (2 ^ 64 - (400 - 72 * j))

theorem tw_nat {top : Word} {j : Nat} (hj : j < 4) (h : 928 ≤ top.toNat) :
    (top + tw j).toNat = top.toNat - (400 - 72 * j) :=
  top_sub (by unfold tw; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) (by omega)

/-- The `Table`s built so far: the first at `top - 920` and the `k` from `top - 400`. -/
def Prot (top : Word) (k : Nat) (x : Word) : Prop :=
  (top.toNat ≤ x.toNat + 920 ∧ x.toNat + 848 < top.toNat) ∨
    (top.toNat ≤ x.toNat + 400 ∧ x.toNat + 400 < top.toNat + 72 * k)

/-- **What holds from the buffer's allocation to the copies**, with `k ≤ 4` frame `Table`s built after the first. -/
def G (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (B : Word) (k : Nat) (M : MachineState) :
    Prop :=
  MemOk env top Tactic.F cs (vs ret regs) m M ∧ (env.next m).toNat ≤ B.toNat ∧
    B.toNat + 480 ≤ (env.next M).toNat ∧ B.toNat % 8 = 0 ∧ TB env B M (top + 18446744073709550696#64) ∧
    ∀ j, j < k → TB env B M (top + tw j)

/-- **`G` kept** by a memory agreeing on the `Table`s and below `NEXT` off the block. -/
theorem G.agree {m M M1 : MachineState} {top ret B : Word} {regs : Reg → Word} {k : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hk4 : k ≤ 4) (h : G env top ret regs m B k M) (hM1 : MemOk env top Tactic.F cs (vs ret regs) m M1)
    (hn : (env.next M).toNat ≤ (env.next M1).toNat)
    (hk : ∀ x : Word, (Prot top k x ∨ x.toNat < (env.next M).toNat ∧ (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat)) →
      M1.getMem x = M.getMem x) :
    G env top ret regs m B k M1 := by
  obtain ⟨-, hB1, hB2, hB3, h5, hT⟩ := h
  have htl := hW.top_le
  have q920 := top_sub (top := top) (c := 18446744073709550696#64) (k := 920) rfl (by omega)
  refine ⟨hM1, hB1, by omega, hB3, h5.keep hn (.inr ⟨by omega, by omega⟩) (by omega)
    (fun b l1 l2 => hk b (.inl (.inl ⟨by omega, by omega⟩))) (fun x l1 l2 => hk x (.inr ⟨l1, l2⟩)),
    fun j hj => (hT j hj).keep hn ?_ ?_ (fun b l1 l2 => hk b (.inl (.inr ?_))) (fun x l1 l2 => hk x (.inr ⟨l1, l2⟩))⟩
  · have := tw_nat (top := top) (by omega : j < 4) (by omega); exact .inr ⟨by omega, by omega⟩
  · have := tw_nat (top := top) (by omega : j < 4) (by omega); omega
  · have := tw_nat (top := top) (by omega : j < 4) (by omega); omega

/-- **`alloc`** of the block from `H29`: `G` with no frame `Table` after the first. -/
theorem al_ok {m M M1 : MachineState} {top ret B : Word} {regs : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : H29 env top ret regs m N M) (hf : env.Frame (top + 18446744073709550688#64) (fun _ => False) M M1)
    (hst : env.Static M1) (hc : M1.code = M.code) (h1 : (env.next M).toNat ≤ B.toNat) (h2 : B.toNat % 8 = 0)
    (h3 : B.toNat + (480#64 : Word).toNat = (env.next M1).toNat) :
    G env top ret regs m B 0 M1 := by
  have htl := hW.top_le
  have hlay := env.layout
  obtain ⟨hM, hK, -, -, -, hV2, hmN⟩ := h
  have hx := hM.1.2.1
  have hN := hK.2.2
  have q896 := top_sub (top := top) (c := 18446744073709550720#64) (k := 896) rfl (by omega)
  have q920 := top_sub (top := top) (c := 18446744073709550696#64) (k := 920) rfl (by omega)
  obtain ⟨hM1, kp⟩ := call_keep hW hlim hM hf hc hst fun _ h => h.elim
  have e480 : (480#64 : Word).toNat = 480 := rfl
  have hn := hf.1
  refine ⟨hM1, by omega, by omega, h2, ⟨vkeep hV2 (.inr ⟨by omega, by omega⟩) (by omega) hn
    (fun b l1 l2 => kp b (.inl (by omega)) id), ?_⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have e24 : top + 18446744073709550696#64 + 24#64 = top + 18446744073709550720#64 := by rw [BitVec.add_assoc]; rfl
  rw [e24]
  exact (hK.keep hn (.inr ⟨by omega, by omega⟩) (by omega) (fun b l1 l2 => kp b (.inl (by omega)) id)
    (fun x l1 => kp x (.inr (by omega)) id)).fb (by omega)

/-- A builder's postcondition (every builder's is this, by its own name), sealed. -/
@[irreducible] def BPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  FlushesSetT.PostT env regs m r' m'

/-- **A builder returning into `d`**, writing nothing of the `Table`s: `G` kept, its `Flushes` at `d` avoiding the
    block. -/
theorem bstep {m M M1 : MachineState} {top ret B d : Word} {regs R R' : Reg → Word} {k : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hk4 : k ≤ 4) (h : G env top ret regs m B k M)
    (hf : env.Frame (top + 18446744073709550688#64) (fun b => InRange (R .x10) 48 b) M M1) (r10 : R .x10 = d)
    (hc : M1.code = M.code) (hst : env.Static M1) (hP : BPost env R M R' M1)
    (hd : top.toNat ≤ d.toNat + 928 ∧ d.toNat + 88 < top.toNat)
    (hap : ∀ x : Word, InRange d 48 x → ¬ Prot top k x) :
    G env top ret regs m B k M1 ∧ FB env B M1 d := by
  have hlay := env.layout
  have htl := hW.top_le
  have hx := h.1.1.2.1
  have hB := h.2.2.1
  obtain ⟨hM1, kp⟩ := call_keep hW hlim h.1 hf hc hst fun a ha => by
    unfold InRange at ha; rw [r10] at ha; omega
  unfold BPost FlushesSetT.PostT at hP
  rw [r10] at hP
  refine ⟨h.agree hW hlim h16 hk4 hM1 hf.1 fun x hx' => kp x ?_ ?_, hP.1, fun x hx' => .inr ?_⟩
  · rcases hx' with hx' | hx'
    · unfold Prot at hx'; omega
    · exact .inr hx'.1
  · rw [r10]; intro hi
    rcases hx' with hx' | hx'
    · exact hap x hi hx'
    · unfold InRange at hi; omega
  · have := hP.2 x hx'; omega

/-- **`from_elem` into the `Vec<E>` at `T`**, writing nothing of the `Table`s nor of the `Flushes` at `d`: `G` and the
    `Flushes` kept, the vector at `T`. -/
theorem estep {m M M1 : MachineState} {top ret B d T : Word} {regs R R' : Reg → Word} {k : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hk4 : k ≤ 4) (h : G env top ret regs m B k M) (hD : FB env B M d)
    (hf : env.Frame (top + 18446744073709550688#64) (SretVecOut R M) M M1) (r10 : R .x10 = T)
    (hc : M1.code = M.code) (hst : env.Static M1) (hP : EPost env R M R' M1)
    (hT : top.toNat ≤ T.toNat + 928 ∧ T.toNat + 64 < top.toNat)
    (hd : top.toNat ≤ d.toNat + 928 ∧ d.toNat + 88 < top.toNat) (hd8 : d.toNat % 8 = 0)
    (hap : ∀ x : Word, InRange T 24 x → ¬ Prot top k x ∧ ¬ InRange d 48 x) :
    G env top ret regs m B k M1 ∧ FB env B M1 d ∧ VecT env M1 T 16 ∧
      ∀ x : Word, x.toNat < (env.next M).toNat → M1.getMem x = M.getMem x := by
  have hlay := env.layout
  have htl := hW.top_le
  have hx := h.1.1.2.1
  have hB := h.2.2.1
  have ho : ∀ a, SretVecOut R M a → InRange T 24 a := fun a ha => by
    unfold SretVecOut at ha; rw [r10] at ha; exact ha
  obtain ⟨hM1, kp⟩ := call_keep hW hlim h.1 hf hc hst fun a ha => by
    have := ho a ha; unfold InRange at this; omega
  unfold EPost Runtime.CloneT.ClonePostT at hP
  rw [r10] at hP
  refine ⟨h.agree hW hlim h16 hk4 hM1 hf.1 fun x hx' => kp x ?_ ?_, hD.keep hf.1 (.inr ⟨by omega, by omega⟩)
    hd8 (fun b l1 l2 => kp b (.inl (by omega)) fun hi => (hap b (ho b hi)).2 ⟨l1, l2⟩)
    (fun x l1 l2 => kp x (.inr l1) fun hi => by have := ho x hi; unfold InRange at this; omega), hP.1,
    fun x l1 => kp x (.inr l1) fun hi => by have := ho x hi; unfold InRange at this; omega⟩
  · rcases hx' with hx' | hx'
    · unfold Prot at hx'; omega
    · exact .inr hx'.1
  · intro hi
    rcases hx' with hx' | hx'
    · exact (hap x (ho x hi)).1 hx'
    · have := ho x hi; unfold InRange at this; omega

/-- Six words of `Y` stored into `X` (the copy of a `Flushes`, in the template's order). -/
def chain6 (X Y : MachineState) (A0 A8 A16 A24 A32 A40 D0 D8 D16 D24 D32 D40 : Word) : MachineState :=
  (((((X.setMem A32 (Y.getMem D32)).setMem A40 (Y.getMem D40)).setMem A0 (Y.getMem D0)).setMem A8
    (Y.getMem D8)).setMem A16 (Y.getMem D16)).setMem A24 (Y.getMem D24)

/-- **The copy of a `Flushes`** from `D0` in `Y` to the frame slot `A0` of `X`, which agrees with `Y` below `NEXT`
    off the block: the copy avoids the block too, and the copy changes nothing below `NEXT`. -/
theorem cp6 {B : Word} {X Y : MachineState} {A0 A8 A16 A24 A32 A40 D0 D8 D16 D24 D32 D40 : Word}
    (hF : FB env B Y D0) (hn : (env.next Y).toNat ≤ (env.next X).toNat)
    (hY : (env.next Y).toNat ≤ env.heapEnd.toNat)
    (hXY : ∀ x : Word, x.toNat < (env.next Y).toNat → X.getMem x = Y.getMem x)
    (hw : InWin env A0 48) (hal : A0.toNat % 8 = 0) (hst : env.stackLimit.toNat ≤ A0.toNat)
    (a8 : A0 + 8#64 = A8) (a16 : A0 + 16#64 = A16) (a24 : A0 + 24#64 = A24) (a32 : A0 + 32#64 = A32)
    (a40 : A0 + 40#64 = A40) (d8 : D0 + 8#64 = D8) (d16 : D0 + 16#64 = D16) (d24 : D0 + 24#64 = D24)
    (d32 : D0 + 32#64 = D32) (d40 : D0 + 40#64 = D40) :
    FB env B (chain6 X Y A0 A8 A16 A24 A32 A40 D0 D8 D16 D24 D32 D40) A0 ∧
      env.next (chain6 X Y A0 A8 A16 A24 A32 A40 D0 D8 D16 D24 D32 D40) = env.next X ∧
      ∀ x : Word, x.toNat < env.stackLimit.toNat →
        (chain6 X Y A0 A8 A16 A24 A32 A40 D0 D8 D16 D24 D32 D40).getMem x = X.getMem x := by
  subst a8 a16 a24 a32 a40 d8 d16 d24 d32 d40
  have hlay := env.layout
  have hlt : A0.toNat + 48 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hw; omega
  have e8 : (A0 + 8#64).toNat = A0.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (A0 + 16#64).toNat = A0.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (A0 + 24#64).toNat = A0.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (A0 + 32#64).toNat = A0.toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (A0 + 40#64).toNat = A0.toNat + 40 := toNat_add_ofNat (by omega)
  have hlow : ∀ x : Word, x.toNat < env.stackLimit.toNat →
      (chain6 X Y A0 (A0 + 8#64) (A0 + 16#64) (A0 + 24#64) (A0 + 32#64) (A0 + 40#64) D0 (D0 + 8#64) (D0 + 16#64)
        (D0 + 24#64) (D0 + 32#64) (D0 + 40#64)).getMem x = X.getMem x := fun x hx => by
    unfold chain6; repeat rw [get_ne (by omega)]
  have hn' := hlow env.nextAddr (by omega)
  refine ⟨hF.move (by unfold Env.next; rw [hn']; exact hn) hw hal ?_ ?_ ?_ ?_ ?_ ?_ fun x l1 _ => by
    rw [hlow x (by omega), hXY x l1], hn', hlow⟩
  · unfold chain6; rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · unfold chain6; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · unfold chain6; rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  · unfold chain6; rw [MachineState.getMem_setMem_eq]
  · unfold chain6
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
      MachineState.getMem_setMem_eq]
  · unfold chain6
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]

/-- **The copy of the `Flushes` at `d` into the frame `Table` at `T`**, whose `Vec<E>` is in place and which overlaps
    none of the `k` built: `G` kept, the `Table` at `T`. -/
theorem ccore {m M3 M4 : MachineState} {top ret B d T A0 A8 A16 A24 A32 A40 D8 D16 D24 D32 D40 : Word}
    {regs : Reg → Word} {k : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hk : k ≤ 4) (h : G env top ret regs m B k M4) (hV : VecT env M4 T 16) (hF : FB env B M3 d)
    (hn : (env.next M3).toNat ≤ (env.next M4).toNat) (hY : (env.next M3).toNat ≤ env.heapEnd.toNat)
    (hXY : ∀ x : Word, x.toNat < (env.next M3).toNat → M4.getMem x = M3.getMem x)
    (hA : T + 24#64 = A0) (hT : top.toNat ≤ T.toNat + 928 ∧ T.toNat + 112 ≤ top.toNat) (hT8 : T.toNat % 8 = 0)
    (hap : ∀ x : Word, T.toNat ≤ x.toNat → x.toNat < T.toNat + 72 → ¬ Prot top k x)
    (a8 : A0 + 8#64 = A8) (a16 : A0 + 16#64 = A16) (a24 : A0 + 24#64 = A24) (a32 : A0 + 32#64 = A32)
    (a40 : A0 + 40#64 = A40) (d8 : d + 8#64 = D8) (d16 : d + 16#64 = D16) (d24 : d + 24#64 = D24)
    (d32 : d + 32#64 = D32) (d40 : d + 40#64 = D40) :
    G env top ret regs m B k (chain6 M4 M3 A0 A8 A16 A24 A32 A40 d D8 D16 D24 D32 D40) ∧
      TB env B (chain6 M4 M3 A0 A8 A16 A24 A32 A40 d D8 D16 D24 D32 D40) T := by
  have hlay := env.layout
  have htl := hW.top_le
  have eA : A0.toNat = T.toNat + 24 := by rw [← hA, toNat_add_ofNat (by omega)]
  obtain ⟨hFB, hn', hlow⟩ := cp6 hF hn hY hXY (A0 := A0) (.inr ⟨by omega, by omega⟩) (by omega) (by omega)
    a8 a16 a24 a32 a40 d8 d16 d24 d32 d40
  subst a8 a16 a24 a32 a40
  have e8 : (A0 + 8#64).toNat = A0.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (A0 + 16#64).toNat = A0.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (A0 + 24#64).toNat = A0.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (A0 + 32#64).toNat = A0.toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (A0 + 40#64).toNat = A0.toNat + 40 := toNat_add_ofNat (by omega)
  have kf : ∀ x : Word, (x.toNat < A0.toNat ∨ A0.toNat + 48 ≤ x.toNat) →
      (chain6 M4 M3 A0 (A0 + 8#64) (A0 + 16#64) (A0 + 24#64) (A0 + 32#64) (A0 + 40#64) d D8 D16 D24 D32
        D40).getMem x = M4.getMem x := fun x hx => by
    unfold chain6; repeat rw [get_ne (by omega)]
  have hM := h.1
  obtain ⟨M1, n1⟩ := hM.slot (K := 40) (F := 928) (a := A0 + 32#64) (v := M3.getMem D32) Runtime.SavedT.slots_le
    hlim (by omega) (by omega)
  obtain ⟨M2, -⟩ := M1.slot (K := 40) (F := 928) (a := A0 + 40#64) (v := M3.getMem D40) Runtime.SavedT.slots_le
    hlim (by omega) (by omega)
  obtain ⟨M3', -⟩ := M2.slot (K := 40) (F := 928) (a := A0) (v := M3.getMem d) Runtime.SavedT.slots_le
    hlim (by omega) (by omega)
  obtain ⟨M4', -⟩ := M3'.slot (K := 40) (F := 928) (a := A0 + 8#64) (v := M3.getMem D8) Runtime.SavedT.slots_le
    hlim (by omega) (by omega)
  obtain ⟨M5, -⟩ := M4'.slot (K := 40) (F := 928) (a := A0 + 16#64) (v := M3.getMem D16) Runtime.SavedT.slots_le
    hlim (by omega) (by omega)
  obtain ⟨M6, -⟩ := M5.slot (K := 40) (F := 928) (a := A0 + 24#64) (v := M3.getMem D24) Runtime.SavedT.slots_le
    hlim (by omega) (by omega)
  refine ⟨h.agree hW hlim h16 hk M6 (congrArg BitVec.toNat hn').ge fun x hx' => kf x ?_,
    vkeep hV (.inr ⟨by omega, by omega⟩) hT8 (congrArg BitVec.toNat hn').ge fun b l1 l2 => kf b (.inl (by omega)),
    by rw [hA]; exact hFB⟩
  rcases hx' with hx' | hx'
  · by_contra hc
    exact hap x (by omega) (by omega) hx'
  · have := h.1.1.2.1; omega

/-- **The copy of the `Flushes` at `d` into the `Table` `k`**, whose `Vec<E>` is in place: `G` with one more frame
    `Table`. -/
theorem cstep {m M3 M4 : MachineState} {top ret B d A0 A8 A16 A24 A32 A40 D8 D16 D24 D32 D40 : Word}
    {regs : Reg → Word} {k : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hk : k < 4) (h : G env top ret regs m B k M4) (hV : VecT env M4 (top + tw k) 16) (hF : FB env B M3 d)
    (hn : (env.next M3).toNat ≤ (env.next M4).toNat) (hY : (env.next M3).toNat ≤ env.heapEnd.toNat)
    (hXY : ∀ x : Word, x.toNat < (env.next M3).toNat → M4.getMem x = M3.getMem x)
    (hA : top + tw k + 24#64 = A0)
    (a8 : A0 + 8#64 = A8) (a16 : A0 + 16#64 = A16) (a24 : A0 + 24#64 = A24) (a32 : A0 + 32#64 = A32)
    (a40 : A0 + 40#64 = A40) (d8 : d + 8#64 = D8) (d16 : d + 16#64 = D16) (d24 : d + 24#64 = D24)
    (d32 : d + 32#64 = D32) (d40 : d + 40#64 = D40) :
    G env top ret regs m B (k + 1) (chain6 M4 M3 A0 A8 A16 A24 A32 A40 d D8 D16 D24 D32 D40) := by
  have htl := hW.top_le
  have hT := tw_nat (top := top) hk (by omega)
  obtain ⟨hG, hTB⟩ := ccore hW hlim h16 (by omega) h hV hF hn hY hXY hA ⟨by omega, by omega⟩ (by omega)
    (fun x l1 l2 hp => by unfold Prot at hp; omega) a8 a16 a24 a32 a40 d8 d16 d24 d32 d40
  refine ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1, fun j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
  · exact hG.2.2.2.2.2 j hj
  · subst hj; exact hTB

/-- **A round for the `Table` `k < 4`**: a builder into `top - 648`, `from_elem` into the `Table`'s `Vec<E>`, the copy
    of the `Flushes` into it. -/
theorem round_ok {m M M3 M4 : MachineState} {top ret B A0 A8 A16 A24 A32 A40 D8 D16 D24 D32 D40 : Word}
    {regs R3 R3' R4 R4' : Reg → Word} {k : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hk : k < 4) (h : G env top ret regs m B k M)
    (f3 : env.Frame (top + 18446744073709550688#64) (fun b => InRange (R3 .x10) 48 b) M M3)
    (r3 : R3 .x10 = top + 18446744073709550968#64) (c3 : M3.code = M.code) (s3 : env.Static M3)
    (p3 : BPost env R3 M R3' M3)
    (f4 : env.Frame (top + 18446744073709550688#64) (SretVecOut R4 M3) M3 M4) (r4 : R4 .x10 = top + tw k)
    (c4 : M4.code = M3.code) (s4 : env.Static M4) (p4 : EPost env R4 M3 R4' M4)
    (hA : top + tw k + 24#64 = A0)
    (a8 : A0 + 8#64 = A8) (a16 : A0 + 16#64 = A16) (a24 : A0 + 24#64 = A24) (a32 : A0 + 32#64 = A32)
    (a40 : A0 + 40#64 = A40) (d8 : top + 18446744073709550968#64 + 8#64 = D8)
    (d16 : top + 18446744073709550968#64 + 16#64 = D16) (d24 : top + 18446744073709550968#64 + 24#64 = D24)
    (d32 : top + 18446744073709550968#64 + 32#64 = D32) (d40 : top + 18446744073709550968#64 + 40#64 = D40) :
    G env top ret regs m B (k + 1)
      (chain6 M4 M3 A0 A8 A16 A24 A32 A40 (top + 18446744073709550968#64) D8 D16 D24 D32 D40) := by
  have htl := hW.top_le
  have q648 := top_sub (top := top) (c := 18446744073709550968#64) (k := 648) rfl (by omega)
  have hT := tw_nat (top := top) hk (by omega)
  obtain ⟨G3, F3⟩ := bstep hW hlim h16 (by omega) h f3 r3 c3 s3 p3 ⟨by omega, by omega⟩ fun x hx hp => by
    unfold InRange at hx; unfold Prot at hp; omega
  obtain ⟨G4, F4, V4, A4⟩ := estep hW hlim h16 (by omega) G3 F3 f4 r4 c4 s4 p4 ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (by omega) fun x hx => ⟨fun hp => by unfold InRange at hx; unfold Prot at hp; omega,
      fun hi => by unfold InRange at hx hi; omega⟩
  exact cstep hW hlim h16 hk G4 V4 F3 f4.1 G3.1.1.2.1 A4 hA a8 a16 a24 a32 a40 d8 d16 d24 d32 d40

/-- **The last round**: `flushes_jump` into `top - 112`, `from_elem` into the `Table` at `top - 648` (where the
    builders returned before), the copy of the `Flushes` into it. -/
theorem round4_ok {m M M3 M4 : MachineState} {top ret B A0 A8 A16 A24 A32 A40 D8 D16 D24 D32 D40 : Word}
    {regs R3 R3' R4 R4' : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : G env top ret regs m B 4 M)
    (f3 : env.Frame (top + 18446744073709550688#64) (fun b => InRange (R3 .x10) 48 b) M M3)
    (r3 : R3 .x10 = top + 18446744073709551504#64) (c3 : M3.code = M.code) (s3 : env.Static M3)
    (p3 : BPost env R3 M R3' M3)
    (f4 : env.Frame (top + 18446744073709550688#64) (SretVecOut R4 M3) M3 M4)
    (r4 : R4 .x10 = top + 18446744073709550968#64)
    (c4 : M4.code = M3.code) (s4 : env.Static M4) (p4 : EPost env R4 M3 R4' M4)
    (hA : top + 18446744073709550968#64 + 24#64 = A0)
    (a8 : A0 + 8#64 = A8) (a16 : A0 + 16#64 = A16) (a24 : A0 + 24#64 = A24) (a32 : A0 + 32#64 = A32)
    (a40 : A0 + 40#64 = A40) (d8 : top + 18446744073709551504#64 + 8#64 = D8)
    (d16 : top + 18446744073709551504#64 + 16#64 = D16) (d24 : top + 18446744073709551504#64 + 24#64 = D24)
    (d32 : top + 18446744073709551504#64 + 32#64 = D32) (d40 : top + 18446744073709551504#64 + 40#64 = D40) :
    G env top ret regs m B 4
        (chain6 M4 M3 A0 A8 A16 A24 A32 A40 (top + 18446744073709551504#64) D8 D16 D24 D32 D40) ∧
      TB env B (chain6 M4 M3 A0 A8 A16 A24 A32 A40 (top + 18446744073709551504#64) D8 D16 D24 D32 D40)
        (top + 18446744073709550968#64) := by
  have htl := hW.top_le
  have q648 := top_sub (top := top) (c := 18446744073709550968#64) (k := 648) rfl (by omega)
  have q112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  obtain ⟨G3, F3⟩ := bstep hW hlim h16 (le_refl _) h f3 r3 c3 s3 p3 ⟨by omega, by omega⟩ fun x hx hp => by
    unfold InRange at hx; unfold Prot at hp; omega
  obtain ⟨G4, F4, V4, A4⟩ := estep hW hlim h16 (le_refl _) G3 F3 f4 r4 c4 s4 p4 ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (by omega) fun x hx => ⟨fun hp => by unfold InRange at hx; unfold Prot at hp; omega,
      fun hi => by unfold InRange at hx hi; omega⟩
  exact ccore hW hlim h16 (le_refl _) G4 V4 F3 f4.1 G3.1.1.2.1 A4 hA ⟨by omega, by omega⟩ (by omega)
    (fun x l1 l2 hp => by unfold Prot at hp; omega) a8 a16 a24 a32 a40 d8 d16 d24 d32 d40

end Rv64mc.Proof.Layout.TablesT
