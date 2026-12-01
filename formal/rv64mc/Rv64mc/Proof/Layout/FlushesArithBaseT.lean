/-
  Rv64mc.Proof.Layout.FlushesArithBaseT

  What every part of `flushes_arith`'s (188) proof keeps (`Base`): the frame from the entry with the five saved
  registers' slots (`SavedT.MemOk`), and the `Flushes` at `sp + 8` (`top - 376`, the 384-byte frame's `self`) a
  `Flushes` of `Form`s whose footprint lies at or above `NEXT` at the entry. `base_call` carries it across a callee that
  leaves the `Flushes` alone (`col`, `constant`, `prod`, `add`, the sums): its writes in the frame below the slots and
  off the `Flushes`' 48 bytes, or in memory allocated since the entry and off the footprint; `base_flush` across a
  `Flushes` step (`state_step`, `bytecode`, `memory_cols`, `memory`) whose post grows it only by fresh memory
  (`PairFootT.Grows`); the start from `Flushes::default()` (`FlushesDefaultT.default`) is `FlushesArithT.st0_ok`.

  ## Main definitions

  * `self`, `cs`, `Base`

  ## Main results

  * `slots`, `self_toNat`, `base_call`, `base_flush`
-/

import Rv64mc.Proof.Layout.FlushesDefaultT
import Rv64mc.Proof.Layout.MemoryColsFootT
import Rv64mc.Proof.Runtime.SavedT

namespace Rv64mc.Proof.Layout.FlushesArithBaseT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.SavedT (MemOk SlotsIn slots_le)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.PairT (OutT SlotOut)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT lo hi)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.PairFootT (Grows)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub fkeep)

variable {env : Env}

/-- The `Flushes`' address, `sp + 8` of the 384-byte frame. -/
abbrev self (top : Word) : Word := top + 18446744073709551240#64

/-- The saved registers' slots: `ra`, `s0`, `s1`, `s2`, `s3` from `top - 8` down. -/
abbrev cs : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64]

theorem slots : SlotsIn 40 cs := slots_le

/-- **What every part keeps**: the frame, code, static data and saved slots (`MemOk`), the `Flushes` at `sp + 8` a
    `Flushes` of `Form`s whose footprint lies at or above `NEXT` at the entry. -/
def Base (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19] m M ∧ FlushesFormT env M (self top) ∧
    ∀ x, FFoot M (self top) x → (env.next m).toNat ≤ x.toNat

theorem self_toNat {top : Word} (h : 376 ≤ top.toNat) : (self top).toNat = top.toNat - 376 :=
  top_sub rfl h

/-- The header's words at `self + k`. -/
theorem self_add {top : Word} {k : Nat} (h : 384 ≤ top.toNat) (hk : k ≤ 48) :
    (self top + BitVec.ofNat 64 k).toNat = top.toNat - 376 + k := by
  rw [toNat_add_ofNat (by have := self_toNat (top := top) (by omega); omega), self_toNat (by omega)]

/-- `move` to the same address: the `Flushes` kept by a memory agreeing on its 48 bytes and footprint. -/
theorem keep_self {M X : MachineState} {top : Word} (hW : Windows env top M) (hlim : env.stackLimit.toNat + 384 ≤
    top.toNat)
    (h16 : top.toNat % 16 = 0) (hF : FlushesFormT env M (self top)) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hs : ∀ b : Word, top.toNat - 376 ≤ b.toNat → b.toNat < top.toNat - 328 → X.getMem b = M.getMem b)
    (hf : ∀ x : Word, FFoot M (self top) x → X.getMem x = M.getMem x) :
    FlushesFormT env X (self top) ∧ ∀ x, FFoot X (self top) x → FFoot M (self top) x := by
  have hlay := env.layout
  have htl := hW.top_le
  have e := self_toNat (top := top) (by omega)
  have g : ∀ k, k ≤ 40 → X.getMem (self top + BitVec.ofNat 64 k) = M.getMem (self top + BitVec.ofNat 64 k) :=
    fun k hk => hs _ (by rw [self_add (by omega) (by omega)]; omega) (by rw [self_add (by omega) (by omega)]; omega)
  obtain ⟨h1, h2, -⟩ := FlushesMoveT.move hF hn (.inr ⟨by omega, by omega⟩) (by omega) (by simpa using g 0 (by omega))
    (g 8 (by omega)) (g 16 (by omega)) (g 24 (by omega)) (g 32 (by omega)) (g 40 (by omega)) hf
  exact ⟨h1, h2⟩

/-- **`Base` across a callee leaving the `Flushes` alone**, from `sp = top - 384`: what it writes of the caller's is
    in the frame below the slots and off the `Flushes`' header, or allocated since the entry, below `NEXT` at the
    call and off the footprint. The footprint only shrinks; every other word of the frame reads as before. -/
theorem base_call {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : Base env ret top regs m M) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    (hf : env.Frame (top + 18446744073709551232#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ b, out' b → (top.toNat - 384 ≤ b.toNat ∧ b.toNat + 40 < top.toNat ∧
        (b.toNat + 8 ≤ top.toNat - 376 ∨ top.toNat - 328 ≤ b.toNat)) ∨
      ((env.next m).toNat ≤ b.toNat ∧ b.toNat < (env.next M).toNat ∧ ¬ FFoot M (self top) b)) :
    Base env ret top regs m X ∧ (∀ x, FFoot X (self top) x → FFoot M (self top) x) ∧
      ∀ b : Word, top.toNat - 384 ≤ b.toNat → ¬ out' b → X.getMem b = M.getMem b := by
  obtain ⟨hM, hF, hI⟩ := hB
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hnM := hM.1.2.1
  have hnm := hM.1.1
  have hnX := hf.2.1
  have hMX := hf.1
  have hsp : (top + 18446744073709551232#64).toNat = top.toNat - 384 := top_sub rfl (by omega)
  have rd : ∀ b : Word, top.toNat - 384 ≤ b.toNat → ¬ out' b → X.getMem b = M.getMem b := fun b h1 h2 =>
    fkeep hf (.inr (by omega)) (.inr (by omega)) (fun e => by rw [e] at h1; omega) h2
  have nob : ∀ b : Word, top.toNat - 384 ≤ b.toNat → (top.toNat - 40 ≤ b.toNat ∨
      (top.toNat - 376 ≤ b.toNat ∧ b.toNat < top.toNat - 328)) → ¬ out' b := fun b h1 h2 ho => by
    rcases hout b ho with h | h <;> omega
  have hW' : Windows env top M := hW.after hM.2.1 hnm
  obtain ⟨hF', hsub⟩ := keep_self (X := X) hW' hlim h16 hF hf.1
    (fun b h1 h2 => have h0 : top.toNat - 384 ≤ b.toNat := Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1
      rd b h0 (nob b h0 (.inr ⟨h1, h2⟩)))
    fun x hx => by
      have hlt := FFoot.lt hF hx
      have hge := hI x hx
      exact fkeep hf (.inl (by omega)) (.inl hlt) (fun e => by rw [e] at hlt; omega) fun ho => by
        rcases hout x ho with h | h
        · omega
        · exact h.2.2 hx
  refine ⟨⟨hM.call slots (by omega) (by omega) hf hc hs (fun b hb => ?_)
    (fun b h1 h2 => rd b (by omega) (nob b (by omega) (.inl h1))), hF', fun x hx => hI x (hsub x hx)⟩, hsub, rd⟩
  rcases hout b hb with h | h
  · exact Tactic.mw_stack ⟨by omega, by omega⟩
  · exact Tactic.mw_fresh ⟨h.1, by omega⟩

/-- A word of a next slot `pair` may write lies in the `Flushes`' footprint. -/
theorem slot_foot {M : MachineState} {a b : Word} (h : SlotOut M a b ∨ SlotOut M (a + 24#64) b) : FFoot M a b := by
  unfold SlotOut at h
  unfold FFoot lo hi
  simp only [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inl ⟨by rw [show a + 24#64 + 8#64 = a + 32#64 by rw [BitVec.add_assoc]; rfl] at h2 ⊢; omega,
      by rw [show a + 24#64 + 8#64 = a + 32#64 by rw [BitVec.add_assoc]; rfl] at h3 ⊢; omega⟩)

/-- **`Base` across a `Flushes` step** at `self`, from `sp = top - 384`, that keeps it a `Flushes` of `Form`s and grows
    it only by fresh memory. -/
theorem base_flush {ret top : Word} {regs R : Reg → Word} {m M X : MachineState}
    (hB : Base env ret top regs m M) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551232#64) (OutT R M) M X) (hc : X.code = M.code) (hs : env.Static X)
    (r10 : R .x10 = self top) (hF : FlushesFormT env X (self top)) (hG : Grows env M X (self top)) :
    Base env ret top regs m X := by
  obtain ⟨hM, hF0, hI⟩ := hB
  have hlay := env.layout
  have htl := hW.top_le
  have hnM := hM.1.2.1
  have hnm := hM.1.1
  have hnX := hf.2.1
  have hMX := hf.1
  have e := self_toNat (top := top) (by omega)
  have hsp : (top + 18446744073709551232#64).toNat = top.toNat - 384 := top_sub rfl (by omega)
  have hout : ∀ b, OutT R M b → (top.toNat - 376 ≤ b.toNat ∧ b.toNat < top.toNat - 328) ∨
      ((env.next m).toNat ≤ b.toNat ∧ b.toNat < (env.next M).toNat) := fun b hb => by
    unfold OutT at hb
    rw [r10] at hb
    rcases hb with hb | hb
    · unfold InRange at hb; exact .inl (by omega)
    · have hb' := slot_foot hb
      exact .inr ⟨hI b hb', FFoot.lt hF0 hb'⟩
  refine ⟨hM.call slots (by omega) (by omega) hf hc hs (fun b hb => ?_) (fun b h1 h2 => ?_), hF, fun x hx => ?_⟩
  · rcases hout b hb with h | h
    · exact Tactic.mw_stack ⟨by omega, by omega⟩
    · exact Tactic.mw_fresh ⟨h.1, by omega⟩
  · exact fkeep hf (.inr (by omega)) (.inr (by omega)) (fun e => by rw [e] at h1; omega) fun ho => by
      rcases hout b ho with h | h <;> omega
  · rcases hG x hx with h | h
    · exact hI x h
    · omega

/-- **A frame store chain keeps the heap**: a memory that differs from `M` only on the stack (`env.Frame top F`) agrees
    with it below `NEXT`. -/
theorem frame_heap {top : Word} {M S : MachineState} (hf : env.Frame top Tactic.F M S)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) :
    ∀ x : Word, x.toNat < (env.next M).toNat → S.getMem x = M.getMem x := fun x hx => by
  have hlay := env.layout
  exact fkeep hf (.inl (by omega)) (.inl hx) (fun e => by rw [e] at hx; omega) id

/-- **`Base` across stores into the frame**: a memory differing from `M` only on the stack, keeping the code, the
    static data, the saved slots and the `Flushes`' header. -/
theorem base_stores {ret top : Word} {regs : Reg → Word} {m M S : MachineState} (hB : Base env ret top regs m M)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hf : env.Frame top Tactic.F M S) (hc : S.code = M.code) (hs : env.Static S)
    (hk : ∀ x : Word, (top.toNat - 376 ≤ x.toNat ∧ x.toNat < top.toNat - 328) ∨
      (top.toNat - 40 ≤ x.toNat ∧ x.toNat < top.toNat) → S.getMem x = M.getMem x) :
    Base env ret top regs m S := by
  obtain ⟨hM, hF, hI⟩ := hB
  have hlay := env.layout
  have htl := hW.top_le
  have hnM := hM.1.2.1
  have hh := frame_heap hf hnM
  obtain ⟨hF', hsub⟩ := keep_self (hW.after hM.2.1 hM.1.1) hlim h16 hF hf.1 (fun b h1 h2 => hk b (.inl ⟨h1, h2⟩))
    fun x hx => hh x (FFoot.lt hF hx)
  exact ⟨hM.call slots (by omega) (Nat.le_refl _) hf hc hs (fun _ h => h.elim)
    (fun a h1 h2 => hk a (.inr ⟨h1, h2⟩)), hF', fun x hx => hI x (hsub x hx)⟩

/-- **A `Form` moved by frame stores**: its header's words at `d`, its terms' block kept. -/
theorem form_mv {top s d : Word} {M S : MachineState} (G : FormReprT.FormT env M s) (hf : env.Frame top Tactic.F M S)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hd : env.stackLimit.toNat ≤ d.toNat) (hd2 : d.toNat + 24 ≤
        0xc0000000)
    (hal : d.toNat % 8 = 0)
    (h0 : S.getMem d = M.getMem s) (h8 : S.getMem (d + 8#64) = M.getMem (s + 8#64))
    (h16 : S.getMem (d + 16#64) = M.getMem (s + 16#64)) :
    FormReprT.FormT env S d ∧ vecPtr S d = vecPtr M s ∧ vecLen S d = vecLen M s := by
  have f0 := G.foot
  exact StateDerivedT.FormT.move G hf.1 (.inr ⟨hd, hd2⟩) hal h0 h8 h16 fun x l1 l2 =>
    frame_heap hf hnM x (by rcases f0 with h | ⟨-, h, -⟩ <;> omega)

/-- **A static table of `n` words** lies in one window, aligned. -/
theorem tbl_win {top : Word} {m : MachineState} {D : DataRef} {ws : List Word} (hd : DataRef.InData env [(D, ws)])
    (hW : Windows env top m) (hn : 0 < ws.length) (hs : ws.length ≤ 16) :
    inWindow (D.hi + D.lo) (8 * ws.length) = true ∧ (D.hi + D.lo).toNat % 8 = 0 := by
  have h0 := hW.data_ok _ (hd _ (List.mem_singleton_self _) 0 hn)
  have hl := hW.data_ok _ (hd _ (List.mem_singleton_self _) (ws.length - 1) (show ws.length - 1 < ws.length by omega))
  dsimp only at h0 hl
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  rw [inWindow_iff] at h0 hl ⊢
  have e : (D.hi + D.lo + BitVec.ofNat 64 (8 * (ws.length - 1))).toNat = (D.hi + D.lo).toNat + 8 * (ws.length - 1) :=
    toNat_add_ofNat (by omega)
  rw [e] at hl
  refine ⟨by omega, h0.2⟩

/-- **`Base` across stores** into the frame below the slots and off the `Flushes`' header, and into a region
    `[lo, hi)` allocated since the entry and below the footprint's start: every word that changed is one of those. -/
theorem base_write {ret top : Word} {regs : Reg → Word} {m M S : MachineState} {lo hi : Nat}
    (hB : Base env ret top regs m M) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hlo : (env.next m).toNat ≤ lo) (hhi : hi ≤ (env.next M).toNat)
    (hfoot : ∀ x, FFoot M (self top) x → x.toNat < lo) (hc : S.code = M.code) (hs : env.Static S)
    (hk : ∀ x : Word, ¬ (top.toNat - 384 ≤ x.toNat ∧ x.toNat + 40 < top.toNat ∧
      (x.toNat + 8 ≤ top.toNat - 376 ∨ top.toNat - 328 ≤ x.toNat)) → ¬ (lo ≤ x.toNat ∧ x.toNat < hi) →
      S.getMem x = M.getMem x) :
    Base env ret top regs m S := by
  obtain ⟨hM, hF, hI⟩ := hB
  have hlay := env.layout
  have htl := hW.top_le
  have hnM := hM.1.2.1
  have hnm := hM.1.1
  have hn : env.next S = env.next M := hk _ (by omega) (by omega)
  obtain ⟨hF', hsub⟩ := keep_self (X := S) (hW.after hM.2.1 hnm) hlim h16 hF (by rw [hn])
    (fun b h1 h2 => hk b (by omega) (by omega)) fun x hx => by
      have := FFoot.lt hF hx; have := hfoot x hx; exact hk x (by omega) (by omega)
  refine ⟨⟨⟨by rw [hn]; exact hnm, by rw [hn]; exact hnM, fun x hx => ?_⟩, hc.trans hM.2.1, hs,
    hM.2.2.2.keep (by omega) (fun a h1 h2 => hk a (by omega) (by omega)) slots⟩, hF', fun x hx => hI x (hsub x hx)⟩
  by_cases h1 : top.toNat - 384 ≤ x.toNat ∧ x.toNat + 40 < top.toNat ∧
      (x.toNat + 8 ≤ top.toNat - 376 ∨ top.toNat - 328 ≤ x.toNat)
  · exact absurd (.inl ⟨by omega, by omega⟩) hx
  by_cases h2 : lo ≤ x.toNat ∧ x.toNat < hi
  · exact absurd (.inr (.inl ⟨by omega, by rw [hn]; omega⟩)) hx
  rw [hk x h1 h2]
  exact hM.1.2.2 x fun hw => hx (by
    rcases hw with hw | hw | hw | hw
    · exact .inl hw
    · exact .inr (.inl (by rw [hn]; exact hw))
    · exact .inr (.inr (.inl hw))
    · exact hw.elim)

end Rv64mc.Proof.Layout.FlushesArithBaseT
