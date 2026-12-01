/-
  Rv64mc.Proof.Layout.BuildLayoutT.Inv

  What `build_layout`'s parts after `tables`' call carry of the heap. `Kb N M M'`: `M'` agrees with `M` on every word
  below `N`; the tables are frozen at `tables`' return (`TabsT`, kept by `Kb` below `NEXT` there: `TabsT.keep`).
  `VI`: a vector of `BusBlock`s (`push`, `pull` or `count`) with `n` blocks, its buffer allocated since a bound `N` or
  empty and dangling, each block's coordinates a `Vec<Form>` whose footprint avoids the three vectors' buffers
  (`Off3`); `V3`: the three, their buffers pairwise apart (`Disj`). `V3.keep`: kept by a memory agreeing below `NEXT`
  and on the three headers.

  ## Main definitions

  * `Kb`, `TabsT`, `InB`, `Off3`, `VI`, `Disj`, `V3`

  ## Main results

  * `Kb.store`, `Kb.frame`, `TabsT.keep`, `VI.blk_lt`, `V3.keep`, `BlkV.move`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.Heights
import Rv64mc.Proof.Layout.BuildLayoutT.ExtKeep

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.ExtendTrustedT (InFoot bufHi VecFormT.foot_lt VecFormT.keep' VecFormT.move')
open Rv64mc.Proof.Layout.TablesBaseT (TabT KI)
open Rv64mc.Proof.Layout.FormReprT (vecT_buf vecT_lt)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

variable {env : Env}

/-- **`M'` agrees with `M` on every word below `N`.** -/
def Kb (N : Nat) (M M' : MachineState) : Prop := ∀ x : Word, x.toNat < N → M'.getMem x = M.getMem x

theorem Kb.refl (N : Nat) (M : MachineState) : Kb N M M := fun _ _ => rfl

theorem Kb.trans {N N' : Nat} {M M1 M2 : MachineState} (h1 : Kb N M M1) (h2 : Kb N' M1 M2) (hN : N ≤ N') :
    Kb N M M2 := fun x hx => (h2 x (by omega)).trans (h1 x hx)

theorem Kb.mono {N N' : Nat} {M M' : MachineState} (h : Kb N M M') (hN : N' ≤ N) : Kb N' M M' :=
  fun x hx => h x (by omega)

/-- `Kb` across a store at or above `N`. -/
theorem Kb.store {N : Nat} {M M' : MachineState} {a v : Word} (h : Kb N M M') (ha : N ≤ a.toNat) :
    Kb N M (M'.setMem a v) := fun x hx => by
  rw [StateDerivedT.get_ne (by omega)]; exact h x hx

/-- **`Kb` across a callee's frame**, from a memory whose `NEXT` is at least `N`, its `out` at or above `N`. -/
theorem Kb.frame {N : Nat} {M M' : MachineState} {top : Word} {out : Word → Prop} (hf : env.Frame top out M M')
    (hN : N ≤ (env.next M).toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ a, out a → N ≤ a.toNat) : Kb N M M' := fun x hx => by
  have hlay := env.layout
  refine hf.2.2 x fun hw => ?_
  rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | h1
  · omega
  · omega
  · subst h1; omega
  · have := hout x h1; omega

/-- **The six tables** of the buffer at `B`. -/
def TabsT (env : Env) (M : MachineState) (B : Word) : Prop := ∀ i, i < 6 → TabT env M B i

/-- **The tables kept** by a memory agreeing below `NEXT`, `NEXT` no lower, their buffer in a window below `NEXT`. -/
theorem TabsT.keep {M M' : MachineState} {B : Word} (h : TabsT env M B) (hw : InWin env B 480) (hal : B.toNat % 8 = 0)
    (hB : B.toNat + 480 ≤ (env.next M).toNat) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : Kb (env.next M).toNat M M') : TabsT env M' B := by
  intro i hi
  obtain ⟨hv, hf, ht⟩ := h i hi
  have hlt : B.toNat + 480 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hw; omega
  have e0 : (B + BitVec.ofNat 64 (80 * i)).toNat = B.toNat + 80 * i := toNat_add_ofNat (by omega)
  have e24 : (B + BitVec.ofNat 64 (80 * i + 24)).toNat = B.toNat + 80 * i + 24 := toNat_add_ofNat (by omega)
  have e72 : (B + BitVec.ofNat 64 (80 * i + 72)).toNat = B.toNat + 80 * i + 72 := toNat_add_ofNat (by omega)
  have hki : KI env (env.next M).toNat M (B + BitVec.ofNat 64 (80 * i + 24)) :=
    ⟨hf, fun x hx => FlushesMoveT.FFoot.lt hf hx, Nat.le_refl _⟩
  refine ⟨TablesBaseT.vkeep hv (hw.sub (by omega) (by omega)) (by omega) hn fun b h1 h2 => hk b (by omega),
    (hki.keep hn (hw.sub (by omega) (by omega)) (by omega) (fun b h1 h2 => hk b (by omega)) fun x hx => hk x hx).1, ?_⟩
  rw [hk _ (by omega)]; exact ht

/-- `x` in the buffer of the vector of 48-byte elements at `h`, to its capacity. -/
def InB (M : MachineState) (h x : Word) : Prop := (vecPtr M h).toNat ≤ x.toNat ∧ x.toNat < bufHi M h

/-- `x` off the three vectors' buffers. -/
def Off3 (M : MachineState) (P Q C x : Word) : Prop := ¬ InB M P x ∧ ¬ InB M Q x ∧ ¬ InB M C x

/-- **The vector of `BusBlock`s at `h` with `n` blocks**: `VecT`, `n` at most its capacity, its buffer allocated at
    or above `N` or empty and dangling (below `8`), each block's coordinates a `Vec<Form>` whose footprint lies off
    the three buffers. -/
def VI (env : Env) (N : Nat) (M : MachineState) (P Q C h : Word) (n : Nat) : Prop :=
  VecT env M h 48 ∧ n ≤ (vecCap M h).toNat ∧
    (((vecCap M h).toNat = 0 ∧ (vecPtr M h).toNat ≤ 8) ∨ N ≤ (vecPtr M h).toNat) ∧
    ∀ j, j < n → VecFormT env M (vecPtr M h + BitVec.ofNat 64 (48 * j)) ∧
      ∀ b, InFoot M (vecPtr M h + BitVec.ofNat 64 (48 * j)) b → Off3 M P Q C b

/-- Two vectors' buffers apart. -/
def Disj (M : MachineState) (h1 h2 : Word) : Prop :=
  (vecCap M h1).toNat = 0 ∨ (vecCap M h2).toNat = 0 ∨ bufHi M h1 ≤ (vecPtr M h2).toNat ∨
    bufHi M h2 ≤ (vecPtr M h1).toNat

/-- **The three vectors** `push`, `pull`, `count` with `nP`, `nQ`, `nC` blocks, their buffers apart. -/
def V3 (env : Env) (N : Nat) (M : MachineState) (P Q C : Word) (nP nQ nC : Nat) : Prop :=
  VI env N M P Q C P nP ∧ VI env N M P Q C Q nQ ∧ VI env N M P Q C C nC ∧ Disj M P Q ∧ Disj M P C ∧ Disj M Q C

/-- A non-empty buffer lies below `NEXT`, and does not wrap. -/
theorem VI.buf {N : Nat} {M : MachineState} {P Q C h : Word} {n : Nat} (hv : VI env N M P Q C h n) :
    (vecCap M h).toNat = 0 ∨ (0x10000000 ≤ (vecPtr M h).toNat ∧ bufHi M h ≤ (env.next M).toNat ∧
      (vecPtr M h).toNat % 8 = 0) := by
  rcases PairFormT.vecT_bufCap hv.1 with h0 | ⟨h1, h2, h3⟩
  · exact .inl h0
  · unfold Env.Live at h2; unfold bufHi; exact .inr ⟨h1, by rw [Nat.mul_comm]; exact h2, h3⟩

/-- A block's address as a number, and its 48 bytes below `NEXT`. -/
theorem VI.blk_lt {N : Nat} {M : MachineState} {P Q C h : Word} {n j : Nat} (hv : VI env N M P Q C h n)
    (hj : j < n) : (vecPtr M h + BitVec.ofNat 64 (48 * j)).toNat = (vecPtr M h).toNat + 48 * j ∧
      (vecPtr M h).toNat + 48 * j + 48 ≤ bufHi M h ∧ bufHi M h ≤ (env.next M).toNat := by
  have hc := hv.2.1
  rcases hv.buf with h0 | ⟨-, h2, -⟩
  · omega
  · have : (env.next M).toNat < 2 ^ 64 := (env.next M).isLt
    unfold bufHi at h2 ⊢
    exact ⟨toNat_add_ofNat (by omega), by omega, by omega⟩

/-- `InB` depends only on the header's two words. -/
theorem InB.congr {M M' : MachineState} {h x : Word} (hc : vecCap M' h = vecCap M h)
    (hp : vecPtr M' h = vecPtr M h) : InB M' h x ↔ InB M h x := by
  unfold InB bufHi; rw [hc, hp]

/-- **`VI` kept** by a memory agreeing below `NEXT` and on the three headers' capacities and pointers and on the
    vector's own header, `NEXT` no lower. -/
theorem VI.keep {N : Nat} {M M' : MachineState} {P Q C h : Word} {n : Nat} (hv : VI env N M P Q C h n)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hk : Kb (env.next M).toNat M M')
    (h0 : M'.getMem h = M.getMem h) (h8 : M'.getMem (h + 8#64) = M.getMem (h + 8#64))
    (h16 : M'.getMem (h + 16#64) = M.getMem (h + 16#64))
    (hP : ∀ x, InB M' P x ↔ InB M P x) (hQ : ∀ x, InB M' Q x ↔ InB M Q x) (hC : ∀ x, InB M' C x ↔ InB M C x) :
    VI env N M' P Q C h n := by
  obtain ⟨hV, hnc, hb, hB⟩ := hv
  have hw := hV.1
  have hal := hV.2.1.2.1
  have ec : vecCap M' h = vecCap M h := by rw [vecCap_eq, vecCap_eq, h0]
  have ep : vecPtr M' h = vecPtr M h := by rw [vecPtr_eq, vecPtr_eq, h8]
  refine ⟨CloneFormsT.vecT_copy hV hw hal hn h0 h8 h16, by rw [ec]; exact hnc, by rw [ec, ep]; exact hb, ?_⟩
  intro j hj
  obtain ⟨e, hlt, hnx⟩ := VI.blk_lt ⟨hV, hnc, hb, hB⟩ hj
  obtain ⟨hf, hoff⟩ := hB j hj
  rw [ep]
  obtain ⟨hf', hsub⟩ := VecFormT.keep' hf hn (fun b h1 h2 => hk b (by omega)) fun x hx => hk x (VecFormT.foot_lt hf hx)
  refine ⟨hf', fun b hb' => ?_⟩
  obtain ⟨o1, o2, o3⟩ := hoff b (hsub b hb')
  exact ⟨fun h' => o1 ((hP b).1 h'), fun h' => o2 ((hQ b).1 h'), fun h' => o3 ((hC b).1 h')⟩

/-- **`V3` kept** by a memory agreeing below `NEXT` and on the three headers, `NEXT` no lower. -/
theorem V3.keep {N : Nat} {M M' : MachineState} {P Q C : Word} {nP nQ nC : Nat} (hv : V3 env N M P Q C nP nQ nC)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hk : Kb (env.next M).toNat M M')
    (p0 : M'.getMem P = M.getMem P) (p8 : M'.getMem (P + 8#64) = M.getMem (P + 8#64))
    (p16 : M'.getMem (P + 16#64) = M.getMem (P + 16#64))
    (q0 : M'.getMem Q = M.getMem Q) (q8 : M'.getMem (Q + 8#64) = M.getMem (Q + 8#64))
    (q16 : M'.getMem (Q + 16#64) = M.getMem (Q + 16#64))
    (c0 : M'.getMem C = M.getMem C) (c8 : M'.getMem (C + 8#64) = M.getMem (C + 8#64))
    (c16 : M'.getMem (C + 16#64) = M.getMem (C + 16#64)) : V3 env N M' P Q C nP nQ nC := by
  have cP : vecCap M' P = vecCap M P := by rw [vecCap_eq, vecCap_eq, p0]
  have pP : vecPtr M' P = vecPtr M P := by rw [vecPtr_eq, vecPtr_eq, p8]
  have cQ : vecCap M' Q = vecCap M Q := by rw [vecCap_eq, vecCap_eq, q0]
  have pQ : vecPtr M' Q = vecPtr M Q := by rw [vecPtr_eq, vecPtr_eq, q8]
  have cC : vecCap M' C = vecCap M C := by rw [vecCap_eq, vecCap_eq, c0]
  have pC : vecPtr M' C = vecPtr M C := by rw [vecPtr_eq, vecPtr_eq, c8]
  have iP := fun x => InB.congr (x := x) cP pP
  have iQ := fun x => InB.congr (x := x) cQ pQ
  have iC := fun x => InB.congr (x := x) cC pC
  obtain ⟨vP, vQ, vC, dPQ, dPC, dQC⟩ := hv
  refine ⟨vP.keep hn hk p0 p8 p16 iP iQ iC, vQ.keep hn hk q0 q8 q16 iP iQ iC, vC.keep hn hk c0 c8 c16 iP iQ iC,
    ?_, ?_, ?_⟩ <;> unfold Disj bufHi at * <;> simp only [cP, pP, cQ, pQ, cC, pC] <;> assumption

/-- **A `BlkV` moved**: its header's words copied to `b`, in a window and aligned, with every word below `NEXT`
    kept, `NEXT` no lower. -/
theorem BlkV.move {M M' : MachineState} {a b : Word} (h : BlkV env M a) (hw : InWin env b 24)
    (hal : b.toNat % 8 = 0) (hn : (env.next M).toNat ≤ (env.next M').toNat) (hk : Kb (env.next M).toNat M M')
    (h0 : M'.getMem b = M.getMem a) (h8 : M'.getMem (b + 8#64) = M.getMem (a + 8#64))
    (h16 : M'.getMem (b + 16#64) = M.getMem (a + 16#64)) : BlkV env M' b := by
  obtain ⟨hV, hB⟩ := h
  have ep : vecPtr M' b = vecPtr M a := by rw [vecPtr_eq, vecPtr_eq, h8]
  have el : vecLen M' b = vecLen M a := by rw [vecLen_eq, vecLen_eq, h16]
  refine ⟨CloneFormsT.vecT_copy hV hw hal hn h0 h8 h16, ?_⟩
  rw [ep, el]
  intro j hj
  obtain ⟨hb, hl, -⟩ := vecT_buf hV
  have hlive : (vecPtr M a).toNat + 48 * j + 48 ≤ (env.next M).toNat := by
    rcases hb with h0 | ⟨-, h2, -⟩
    · omega
    · unfold Env.Live at h2; nlinarith
  have := (env.next M).isLt
  have e : (vecPtr M a + BitVec.ofNat 64 (48 * j)).toNat = (vecPtr M a).toNat + 48 * j := toNat_add_ofNat (by omega)
  exact ExtendTrustedT.VecFormT.keep (hB j hj) hn (fun x h1 h2 => hk x (by omega))
    fun x hx => hk x (VecFormT.foot_lt (hB j hj) hx)

/-! ## The states after `tables`' call -/

/-- The headers of `push`, `pull` and `count`: `sp + 0x58`, `sp + 0x70`, `sp + 0x88`. -/
abbrev hP (top : Word) : Word := top + 18446744073709551160#64
abbrev hQ (top : Word) : Word := top + 18446744073709551184#64
abbrev hC (top : Word) : Word := top + 18446744073709551208#64

/-- **The frame words from `tables`' return on**: the heights' capacity `hc` at `sp`, the tables' length `6` at
    `sp + 0x10`, the heights' length `hl` at `sp + 0x18`, the tables' pointer `B` at `sp + 0x38`, the tables' header
    `(6, B, 6)` at `sp + 0x40`. -/
def FW (top : Word) (M : MachineState) (hc hl B : Word) : Prop :=
  M.getMem (top + 18446744073709551072#64) = hc ∧ M.getMem (top + 18446744073709551088#64) = 6#64 ∧
    M.getMem (top + 18446744073709551096#64) = hl ∧ M.getMem (top + 18446744073709551128#64) = B ∧
    M.getMem (top + 18446744073709551136#64) = 6#64 ∧ M.getMem (top + 18446744073709551144#64) = B ∧
    M.getMem (top + 18446744073709551152#64) = 6#64

/-- **The heights**: capacity `hc`, pointer `hp`, length `hl = min(rows, 6)`, a buffer of words. -/
def HF (env : Env) (regs : Reg → Word) (hc hp hl : Word) (M : MachineState) : Prop :=
  BufT env M hc hp 8 ∧ hl.toNat = min (regs .x14).toNat 6 ∧ hl.toNat ≤ hc.toNat ∧ hc.toNat * 8 < 2 ^ 63

/-- **The tables**, frozen at `MT` (`tables`' return): `TabsT` of their buffer `B`, in a window below `NEXT` there,
    the memory `M` agreeing with `MT` below it. -/
def TF (env : Env) (MT : MachineState) (B : Word) (M : MachineState) : Prop :=
  TabsT env MT B ∧ InWin env B 480 ∧ B.toNat % 8 = 0 ∧ B.toNat + 480 ≤ (env.next MT).toNat ∧
    (env.next MT).toNat ≤ (env.next M).toNat ∧ Kb (env.next MT).toNat MT M

/-- **The state of the frame after `tables`' call**, shared by the outer loop and the parts after it: `Mem`, `FV`,
    `FW`, the heights `HF`, the tables `TF`, the three vectors of `BusBlock`s `V3` with their lengths, allocated
    since `tables`' return. -/
def SF (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState) (B hc hp hl : Word)
    (M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ FV top regs M ∧ FW top M hc hl B ∧ HF env regs hc hp hl M ∧ TF env MT B M ∧
    V3 env (env.next MT).toNat M (hP top) (hQ top) (hC top) (vecLen M (hP top)).toNat (vecLen M (hQ top)).toNat
      (vecLen M (hC top)).toNat

/-- **The outer loop's head** (label 212) before table `k`: `SF`, the counter `x27 = k < hl`, its bound `x21 = hl`,
    the heights' pointer `x19`, the rows' pointer `x20`. -/
def OI (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x19 = hp ∧ R .x20 = regs .x13 ∧ k < hl.toNat ∧ SF env top ret regs m MT B hc hp hl M

/-- **After the outer loop** (label 315): `SF`, the heights' pointer `x19`. -/
def MS (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  ∃ MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x19 = hp ∧ SF env top ret regs m MT B hc hp hl M

/-- `Kb` across a store into the frame. -/
theorem Kb.slot {N : Nat} {M M' : MachineState} {top c v : Word} (h : Kb N M M')
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hN : N ≤ env.heapEnd.toNat)
    (hc : 18446744073709551072 ≤ c.toNat) : Kb N M (M'.setMem (top + c) v) := by
  have := c.isLt
  have := env.layout
  exact h.store (by rw [BitVec.toNat_add]; omega)

/-- **Three empty vectors** `(0, 8, 0)` at the frame's three headers. -/
theorem V3.init {N : Nat} {M : MachineState} {top : Word} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (p0 : M.getMem (hP top) = 0#64) (p8 : M.getMem (top + 18446744073709551168#64) = 8#64)
    (p16 : M.getMem (top + 18446744073709551176#64) = 0#64)
    (q0 : M.getMem (hQ top) = 0#64) (q8 : M.getMem (top + 18446744073709551192#64) = 8#64)
    (q16 : M.getMem (top + 18446744073709551200#64) = 0#64)
    (c0 : M.getMem (hC top) = 0#64) (c8 : M.getMem (top + 18446744073709551216#64) = 8#64)
    (c16 : M.getMem (top + 18446744073709551224#64) = 0#64) :
    V3 env N M (hP top) (hQ top) (hC top) (vecLen M (hP top)).toNat (vecLen M (hQ top)).toNat
      (vecLen M (hC top)).toNat := by
  have one : ∀ {c : Word} {d e : Word}, c.toNat % 8 = 0 →
      18446744073709551160 ≤ c.toNat → c.toNat ≤ 18446744073709551208 →
      top + c + 8#64 = d → top + c + 16#64 = e →
      M.getMem (top + c) = 0#64 → M.getMem d = 8#64 → M.getMem e = 0#64 →
      VI env N M (hP top) (hQ top) (hC top) (top + c) (vecLen M (top + c)).toNat := by
    intro c d e _ h1 h2 ed ee g0 g8 g16
    have hc := c.isLt
    have ea : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    have hw : InWin env (top + c) 24 := .inr ⟨by omega, by omega⟩
    have hl : vecLen M (top + c) = 0#64 := by rw [vecLen_eq, ee, g16]
    have hcap : vecCap M (top + c) = 0#64 := by rw [vecCap_eq, g0]
    have hptr : vecPtr M (top + c) = 8#64 := by rw [vecPtr_eq, ed, g8]
    refine ⟨vecT_of hw (by omega) g0 (by rw [ed, g8]) (by rw [ee, g16]) (.inl rfl) (by simp) (by simp), ?_, ?_,
      ?_⟩
    · rw [hl, hcap]
    · rw [hcap, hptr]; exact .inl ⟨rfl, by decide⟩
    · rw [hl]; intro j hj; exact absurd hj (by simp)
  have dz : ∀ {a b : Word}, vecCap M a = 0#64 → Disj M a b := fun h => .inl (by rw [h]; rfl)
  have cP : vecCap M (hP top) = 0#64 := by rw [vecCap_eq, p0]
  have cQ : vecCap M (hQ top) = 0#64 := by rw [vecCap_eq, q0]
  exact ⟨one (by decide) (by decide) (by decide) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
      p0 p8 p16,
    one (by decide) (by decide) (by decide) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
      q0 q8 q16,
    one (by decide) (by decide) (by decide) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
      c0 c8 c16, dz cP, dz cP, dz cQ⟩

end Rv64mc.Proof.Layout.BuildLayoutT
