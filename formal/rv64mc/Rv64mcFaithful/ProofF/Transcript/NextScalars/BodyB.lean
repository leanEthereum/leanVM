/-
  Rv64mcFaithful.ProofF.Transcript.NextScalars.BodyB

  **The push into `next_scalars`' buffer** (labels 108 to 124, then 166 to 168): from the cut `Pu`, where the buffer
  is full (`j = collectCap j`), its growth by `do_reserve_and_handle` to `2 cap` through `GrowSpecT.siteHdr` (the
  stop where it finds no room: `grow_noRoom`, the no-abort side); then the element's store at `ptr + 16 j`, the
  length `j + 1`, and the loop's head `Hd (j + 1)` or, for `j + 1 = count`, the `Ok` header (`ok_exit`).

  ## Main definitions

  * `BufK`: a buffer of a given capacity and peak, holding any number of scalars
  * `St`: the cut at label 109, the buffer with room for the `j + 1`-th scalar

  ## Main results

  * `buf_iff`, `grow_noRoom`, `grow_st`, `st_hd`, `body_store`, `body_grow`, `body_b`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalars.Loop
import Rv64mcFaithful.ProofF.Whir.DeriveConfig.Grow

namespace Rv64mc.ProofF.Transcript.NextScalars

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.Hyps (GrowSpecT DoReserveSpecT oldBlocks growLive hdrCap hdrPtr HdrOk Copied)
open Rv64mc.ProofF.Auto (AllocAtS GrowNew GrowHdr)
open Rv64mc.GenF.Verifier.Transcript.Transcript.NextScalars (Link tmpl)
open Rv64mc.ProofF.Runtime.FromElemOpt (keepA_of_unw apart_of_unw heapW_of_blk)

/-- **A buffer of capacity `c`** at `Q` holding the scalars `xs`: `Buf` with the capacity and the peak `P` given
apart from the length. -/
def BufK (env : EnvH) (live : List Hole) (τ c P : Nat) (g' : LHeap) (Q : Word) (xs : List E) (M : MachineState) :
    Prop :=
  AllocAt env.alloc M g' (⟨Q.toNat, alignSize (16 * c)⟩ :: live) ∧ g'.list.hi ≤ τ + P ∧
    (⟨Q.toNat, alignSize (16 * c)⟩ : Hole) ∉ live ∧ Q.toNat % 8 = 0 ∧ env.alloc.bottom ≤ Q.toNat ∧
    Q.toNat + alignSize (16 * c) ≤ env.alloc.top ∧
    ∀ k (h : k < xs.length), EAtH M (Q + BitVec.ofNat 64 (16 * k)) (Model.limbs xs[k])

theorem buf_iff {env : EnvH} {live : List Hole} {τ j : Nat} {g' : LHeap} {Q : Word} {xs : List E}
    {M : MachineState} :
    Buf env live τ j g' Q xs M ↔ BufK env live τ (collectCap j) (collectP j) g' Q xs M ∧ xs.length = j :=
  ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨⟨a, b, c, d, e, f, h⟩, g⟩, fun ⟨⟨a, b, c, d, e, f, h⟩, g⟩ =>
    ⟨a, b, c, d, e, f, g, h⟩⟩

/-- **The cut at label 109**: the `j + 1`-th scalar `v` read and pushed (its limbs in `s10`, `s11`), the buffer with
room for it, of capacity `collectCap (j + 1)`, its pointer `Q` in `s6` and at `sp + 16`. -/
def St (env : EnvH) (live bs : List Hole) (τ : Nat) (A ret top : Word) (regs : Reg → Word) (m : MachineState)
    (t : Model.TState) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ xs v tj' g' Q, (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧
      R .x18 = regs .x11 ∧ R .x19 = A + 8#64 ∧ R .x20 = BitVec.ofNat 64 j ∧ R .x21 = A ∧ R .x22 = Q ∧
      R .x23 = BitVec.ofNat 64 (16 * (j - 1)) ∧ R .x24 = 1#64 ∧ R .x25 = 4#64 ∧ R .x26 = (Model.limbs v).1 ∧
      R .x27 = (Model.limbs v).2) ∧
    Saves ret top regs M ∧ M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 (collectCap (j + 1)) ∧
    M.getMem (top + 18446744073709551472#64) = Q ∧ 1 ≤ j ∧ j < (regs .x12).toNat ∧
    (Model.TM.nextScalars (j + 1)).run t = some (xs ++ [v], tj') ∧ TranscriptAtH env M (regs .x11) tj' bs ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧ xs.length = j ∧ j < collectCap (j + 1) ∧
    BufK env live τ (collectCap (j + 1)) (collectP (j + 1)) g' Q xs M ∧ Frame env live top regs m M

/-- **The store's three words**: the scalar's limbs at `a0`, `a1`, the length `w` at `sp + 24`. -/
abbrev stM (M : MachineState) (a0 a1 top : Word) (v : E) (w : Word) : MachineState :=
  ((M.setMem a0 (Model.limbs v).1).setMem a1 (Model.limbs v).2).setMem (top + 18446744073709551480#64) w

/-- **What the store leaves** (labels 109 to 113): from `St`'s facts, the scalar `v` at `ptr + 16 j`, the buffer
of the first `j + 1` scalars, the saves, the header's slots, the transcript and the frame kept. -/
theorem st_hd {env : EnvH} {live bs : List Hole} {τ : Nat} {ret top : Word} {regs : Reg → Word}
    {m : MachineState} (C : Cx env live bs top regs m) (h2 : regs .x2 = top) {j : Nat} {xs : List E} {v : E}
    {tj' : Model.TState} {g' : LHeap} {Qw : Word} {M : MachineState} (hS : Saves ret top regs M)
    (hcap : M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 (collectCap (j + 1)))
    (hQs : M.getMem (top + 18446744073709551472#64) = Qw) (hjn : j < (regs .x12).toNat)
    (hT : TranscriptAtH env M (regs .x11) tj' bs)
    (h328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64)) (hlen : xs.length = j)
    (hB : BufK env live τ (collectCap (j + 1)) (collectP (j + 1)) g' Qw xs M) (hF : Frame env live top regs m M)
    {a0 a1 : Word} (e0 : a0.toNat = Qw.toNat + 16 * j) (e1 : a1.toNat = Qw.toNat + 16 * j + 8) (w : Word) :
    Saves ret top regs (stM M a0 a1 top v w) ∧
      (stM M a0 a1 top v w).getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 (collectCap (j + 1)) ∧
      (stM M a0 a1 top v w).getMem (top + 18446744073709551472#64) = Qw ∧
      TranscriptAtH env (stM M a0 a1 top v w) (regs .x11) tj' bs ∧
      (stM M a0 a1 top v w).getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
      Buf env live τ (j + 1) g' Qw (xs ++ [v]) (stM M a0 a1 top v w) ∧
      Frame env live top regs m (stM M a0 a1 top v w) := by
  have hwf := C.win.winFacts
  unfold WinFacts at hwf
  have hroom := C.room
  obtain ⟨hA, hhi, hfr, hQ8, hQb, hQt, hel⟩ := hB
  have hcc := le_collectCap (j := j + 1) (by omega) (by omega)
  have halg := le_alignSize (16 * collectCap (j + 1))
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  have hk : FrameW (fun y => y = a0 ∨ y = a1 ∨ y = top + 18446744073709551480#64) M (stM M a0 a1 top v w) :=
    fun y hy => by
      simp only [not_or] at hy
      rw [MachineState.getMem_setMem_ne hy.2.2, MachineState.getMem_setMem_ne hy.2.1,
        MachineState.getMem_setMem_ne hy.1]
  have hW : ∀ y, (y = a0 ∨ y = a1 ∨ y = top + 18446744073709551480#64) →
      HeapW env live [] (fun _ _ _ => False) regs m y := by
    rintro y (rfl | rfl | rfl)
    · exact heapW_of_blk hA.1 (by omega) (by omega)
    · exact heapW_of_blk hA.1 (by omega) (by omega)
    · exact HeapW.stack (by omega) (by rw [h2]; omega)
  have hne : ∀ y : Word, top.toNat - 160 ≤ y.toNat → y.toNat ≠ top.toNat - 136 →
      (stM M a0 a1 top v w).getMem y = M.getMem y := fun y h1 h3 =>
    hk y (by rintro (rfl | rfl | rfl) <;> omega)
  have hlo : ∀ y : Word, y.toNat < Qw.toNat + 16 * j → (stM M a0 a1 top v w).getMem y = M.getMem y := fun y h1 =>
    hk y (by rintro (rfl | rfl | rfl) <;> omega)
  obtain ⟨hT', h328', hF'⟩ := heap_keep C hW hk (by simp only [stM, MachineState.code_setMem]) hT h328 hF
  have hsl : ∀ c : Word, 2 ^ 64 - 160 < c.toNat → c.toNat ≠ 2 ^ 64 - 136 →
      (stM M a0 a1 top v w).getMem (top + c) = M.getMem (top + c) := fun c hc hc' => by
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact hne _ (by rw [e]; omega) (by rw [e]; omega)
  refine ⟨saves_keep hS fun c hc => hsl c (by omega) (by omega), (hsl _ (by decide) (by decide)).trans hcap,
    (hsl _ (by decide) (by decide)).trans hQs, hT', h328', buf_iff.2 ⟨⟨?_, hhi, hfr, hQ8, hQb, hQt, ?_⟩,
    by simp [hlen]⟩, hF'⟩
  · have hkb : ∀ y : Word, Qw.toNat ≤ y.toNat → y.toNat < Qw.toNat + alignSize (16 * collectCap (j + 1)) →
        Auto.KeepA env g' y := fun y h1 h3 =>
      Auto.keepA_live hA.1 (by omega) (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)
    exact Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem hA (hkb a0 (by omega) (by omega)))
      (hkb a1 (by omega) (by omega))) (Auto.keepA_out hA.1 (by omega))
  · intro k hk'
    simp only [List.length_append, List.length_singleton] at hk'
    have hq' : (Qw + BitVec.ofNat 64 (16 * k)).toNat = Qw.toNat + 16 * k := toNat_add_lt (by omega)
    have hq8 : (Qw + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c1).toNat = Qw.toNat + 16 * k + 8 := by
      rw [toNat_add_lt (by simp only [GenF.Layouts.E.c1]; omega), hq']
    have hq0 : Qw + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c0 = Qw + BitVec.ofNat 64 (16 * k) := by
      simp only [GenF.Layouts.E.c0, BitVec.add_zero]
    rcases Nat.lt_or_ge k j with hkj | hkj
    · obtain ⟨h0, h1⟩ := hel k (by omega)
      rw [List.getElem_append_left (by omega)]
      refine ⟨?_, ?_⟩
      · rw [hq0, hlo (Qw + BitVec.ofNat 64 (16 * k)) (by rw [hq']; omega)]
        rw [hq0] at h0; exact h0
      · rw [hlo _ (by rw [hq8]; omega)]; exact h1
    · obtain rfl : k = j := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
      have ea0 : Qw + BitVec.ofNat 64 (16 * k) = a0 := BitVec.eq_of_toNat_eq (by rw [hq', e0])
      have ea1 : Qw + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c1 = a1 :=
        BitVec.eq_of_toNat_eq (by rw [hq8, e1])
      refine ⟨?_, ?_⟩
      · rw [hq0, ea0, stM, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      · rw [ea1, stM, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **The store and the loop's test** (labels 109 to 116, then 166 to 168): from `St`, the scalar at `ptr + 16 j`,
the length `j + 1`; the loop's head `Hd (j + 1)` or, at the count, the `Ok` header. -/
theorem body_store {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {A ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (h2 : regs .x2 = top)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => Post env t bs live τ regs m m')
      (HeapW env live [] Out) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {j : Nat} (hhd : ∀ R M, Hd env live bs τ A ret top regs m t (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hS : St env live bs τ A ret top regs m t j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨xs, v, tj', g', Qw, hRr, hS, hcap, hQs, hj1, hjn, hrun, hT, h328, hlen, hjc, hB, hF⟩ := hS
  obtain ⟨hW, hroom, hal, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id C
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hWM : WindowsH env top M := hF.2.2.1
  have hstM : env.Static M := hF.2.1
  have hcc := le_collectCap (j := j + 1) (by omega) (by omega)
  have halg := le_alignSize (16 * collectCap (j + 1))
  have hQb := hB.2.2.2.2.1
  have hQt := hB.2.2.2.2.2.1
  have hQ8 := hB.2.2.2.1
  have e00 : (Qw + BitVec.ofNat 64 (16 * (j - 1))).toNat = Qw.toNat + 16 * (j - 1) := toNat_add_ofNat (by omega)
  have e0 : (Qw + BitVec.ofNat 64 (16 * (j - 1)) + 16#64).toNat = Qw.toNat + 16 * j := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, toNat_add_ofNat (by rw [e00]; omega), e00]; omega
  have e1 : (Qw + BitVec.ofNat 64 (16 * (j - 1)) + 24#64).toNat = Qw.toNat + 16 * j + 8 := by
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, toNat_add_ofNat (by rw [e00]; omega), e00]; omega
  rv_introT hRr
  rv_symTH hp stop [154, 254]
  -- the loop goes on: `Hd (j + 1)`
  · obtain ⟨hS', hc', hq', hT', h328', hB', hF'⟩ :=
      st_hd (v := v) C h2 hS hcap hQs hjn hT h328 hlen hB hF e0 e1 (BitVec.ofNat 64 j + 1#64)
    have hlt : j + 1 < (regs .x12).toNat := by
      rcases Nat.lt_or_ge (j + 1) (regs .x12).toNat with h | h
      · exact h
      · exfalso; apply hc; apply BitVec.eq_of_toNat_eq
        rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact hhd _ _ ⟨xs ++ [v], tj', g', Qw, ⟨rfl, rfl, rfl, rfl, rfl, (BitVec.ofNat_add j 1).symm, rfl, rfl,
      by rw [show 16 * (j + 1 - 1) = 16 * (j - 1) + 16 by omega, BitVec.ofNat_add]; rfl, rfl, rfl⟩, hS', hc', hq',
      by omega, hlt, hrun, hT', h328', hB', hF'⟩
  -- the count reached: the `Ok` header
  · obtain ⟨hS', hc', hq', hT', h328', hB', hF'⟩ :=
      st_hd (v := v) C h2 hS hcap hQs hjn hT h328 hlen hB hF e0 e1 (BitVec.ofNat 64 j + 1#64)
    have hn : (regs .x12).toNat = j + 1 := by
      rw [hc, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ok_exit hp h2 C hk hn (by omega) hrun ⟨rfl, rfl, rfl, hcap, hQs⟩ hS' hT' h328' hB' hF'

/-- **The grow's stop** (the no-abort side): no room for the doubled buffer above the first `j` reads' peak leaves
no room for the `n`-read's peak, `j < n`. -/
theorem grow_noRoom {ae : AllocEnv} {τ j n : Nat} (h1 : 1 ≤ j) (hjn : j < n) (hn : n < 2 ^ 64)
    (hj : j = collectCap j) (h : ¬ Room ae (τ + collectP j) (alignSize (16 * (2 * collectCap j)))) :
    ¬ Room ae τ (collectP n) := fun hr => h (by
  have hm := collectP_mono (show j + 1 ≤ n by omega) hn
  rw [(collectCap_succ_eq h1 (by omega) hj).2] at hm
  unfold Room at hr ⊢
  omega)

/-- **What the grow leaves** (from `GrowSpecT.siteHdr`'s post): the new block of twice the capacity for the old,
the scalars copied, the header's capacity `2 cap` and pointer, the saves, the transcript and the frame kept. -/
theorem grow_st {env : EnvH} {live bs : List Hole} {τ : Nat} {A ret top : Word} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} (C : Cx env live bs top regs m) (h2 : regs .x2 = top) {j : Nat}
    {xs : List E} {v : E} {tj' : Model.TState} {g' : LHeap} {Qw : Word} {M : MachineState}
    (hS : Saves ret top regs M) (hj1 : 1 ≤ j) (hjn : j < (regs .x12).toNat)
    (hrun : (Model.TM.nextScalars (j + 1)).run t = some (xs ++ [v], tj')) (hT : TranscriptAtH env M (regs .x11) tj' bs)
    (h328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64)) (hB : Buf env live τ j g' Qw xs M)
    (hF : Frame env live top regs m M) (hjc : j = collectCap j) {r' : Reg → Word} {m1 : MachineState}
    (hr2 : r' .x2 = top + 18446744073709551456#64)
    (hW1 : ∀ a, ¬ Auto.GrowHdrW env (⟨Qw.toNat, alignSize (16 * collectCap j)⟩ :: live)
      [⟨Qw.toNat, alignSize (16 * collectCap j)⟩] (top + 18446744073709551464#64) r' M a → m1.getMem a = M.getMem a)
    (hcode : m1.code = M.code)
    (hpo : ∃ q g'', GrowNew env g' (⟨Qw.toNat, alignSize (16 * collectCap j)⟩ :: live) (τ + collectP j)
      (collectCap j) Qw.toNat (2 * collectCap j) 8 16 q g'' m1 ∧
      memNat m1 (top + 18446744073709551464#64).toNat = 2 * collectCap j ∧
      memNat m1 ((top + 18446744073709551464#64).toNat + 8) = q ∧ Copied M m1 Qw.toNat q (16 * collectCap j))
    {R : Reg → Word}
    (hR : R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧
      R .x18 = regs .x11 ∧ R .x19 = A + 8#64 ∧ R .x20 = BitVec.ofNat 64 j ∧ R .x21 = A ∧
      R .x22 = m1.getMem (top + 18446744073709551472#64) ∧
      R .x23 = BitVec.ofNat 64 (16 * (j - 1)) ∧ R .x24 = 1#64 ∧ R .x25 = 4#64 ∧ R .x26 = (Model.limbs v).1 ∧
      R .x27 = (Model.limbs v).2) :
    St env live bs τ A ret top regs m t j R m1 := by
  obtain ⟨q, g'', hG, hcm, hqm, hcp⟩ := hpo
  obtain ⟨hA, hhi, hfr, hQ8, hQb, hQt, hlen, hel⟩ := hB
  have hwf := C.win.winFacts
  unfold WinFacts at hwf
  have hroom := C.room
  have hcj := le_collectCap hj1 (by omega : j < 2 ^ 64)
  have halg := le_alignSize (16 * collectCap j)
  obtain ⟨hc1, hp1⟩ := collectCap_succ_eq hj1 (by omega) hjc
  have e152 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have e144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have hq : (m1.getMem (top + 18446744073709551472#64)).toNat = q := by
    rw [← memNat_word e144, ← hqm, e152, show top.toNat - 152 + 8 = top.toNat - 144 by omega]
  have e8 : (top + 18446744073709551464#64 + 8).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, e152]; simp; omega
  have hnew := hG.live
  have hblk : (⟨Qw.toNat, alignSize (16 * collectCap j)⟩ : Hole) ≠ ⟨q, alignSize (16 * (2 * collectCap j))⟩ :=
    fun e => hG.fresh (e ▸ List.mem_cons_self ..)
  have hgl : growLive (⟨Qw.toNat, alignSize (16 * collectCap j)⟩ :: live) (collectCap j) Qw.toNat 16 q
      (2 * collectCap j) = ⟨q, alignSize (16 * (2 * collectCap j))⟩ :: live := by
    rw [growLive, ite_eq_right_of_eq_false _ _ (eq_false (show collectCap j ≠ 0 by omega))]
    rw [List.erase_cons_tail (by simpa using hblk.symm), List.erase_cons_head]
  have hGW : ∀ y, Auto.GrowHdrW env (⟨Qw.toNat, alignSize (16 * collectCap j)⟩ :: live)
      [⟨Qw.toNat, alignSize (16 * collectCap j)⟩] (top + 18446744073709551464#64) r' M y →
      HeapW env live [] (fun _ _ _ => False) regs m y := fun y h => by
    have e160 : (r' .x2).toNat = top.toNat - 160 := by rw [hr2]; exact toNat_neg rfl (by omega)
    rcases h with h | h | h | ⟨h1, h3, hp⟩
    · exact HeapW.stack h.1 (by rw [h2]; omega)
    · rcases h with rfl | rfl
      · exact HeapW.stack (by rw [e152]; omega) (by rw [e152, h2]; omega)
      · exact HeapW.stack (by rw [e8]; omega) (by rw [e8, h2]; omega)
    · exact HeapW.static h.1 h.2
    · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, _, hm⟩ => hp ⟨b, List.mem_cons_of_mem _ hb,
        fun hb' => hfr (by rw [List.mem_singleton] at hb'; exact hb' ▸ hb), hm⟩⟩))
  have hst : ∀ y : Word, top.toNat - 160 ≤ y.toNat → y.toNat ≠ top.toNat - 152 → y.toNat ≠ top.toNat - 144 →
      m1.getMem y = M.getMem y := fun y h1 h3 h4 => hW1 y fun h => by
    rcases h with h | h | h | ⟨h5, h6, -⟩
    · rw [hr2, toNat_neg (k := 160) rfl (by omega)] at h; omega
    · rcases h with rfl | rfl
      · exact h3 e152
      · exact h4 e8
    · omega
    · omega
  obtain ⟨hT', h328', hF'⟩ := heap_keep C hGW hW1 hcode hT h328 hF
  have hS' : Saves ret top regs m1 := saves_keep hS fun c hc => by
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact hst _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
  have hlt : q + 16 * (2 * collectCap j) ≤ env.alloc.top := by
    have := hG.hi; have := le_alignSize (16 * (2 * collectCap j)); omega
  refine ⟨xs, v, tj', g'', _, hR, hS', ?_, rfl, hj1, hjn, hrun, hT', h328', hlen, by omega,
    ⟨by rw [hc1, hq, ← hgl]; exact hG.mem, by rw [hp1]; have := hG.top; omega, fun h => hG.fresh ?_,
      by rw [hq]; exact hG.al8, by rw [hq]; exact hG.lo, by rw [hq, hc1]; exact hG.hi, fun k hk => ?_⟩, hF'⟩
  · refine BitVec.eq_of_toNat_eq ?_
    rw [← memNat_word rfl, hcm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hc1]
  · rw [hc1, hq] at h; exact List.mem_cons_of_mem _ h
  · obtain ⟨h0, h1⟩ := hel k hk
    rw [hlen] at hk
    have hcp' : Copied M m1 Qw.toNat (m1.getMem (top + 18446744073709551472#64)).toNat (16 * collectCap j) := by
      rw [hq]; exact hcp
    have hc0 := Whir.DeriveConfig.copied_word hcp' hQ8 (by rw [hq]; exact hG.al8) (by omega) (by rw [hq]; omega)
      (k := 2 * k) (by omega)
    have hc1' := Whir.DeriveConfig.copied_word hcp' hQ8 (by rw [hq]; exact hG.al8) (by omega) (by rw [hq]; omega)
      (k := 2 * k + 1) (by omega)
    have ea : ∀ (P : Word) (i : Nat), P.toNat + 16 * collectCap j ≤ 2 ^ 32 → i ≤ 8 → k < collectCap j →
        P + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 i = P + BitVec.ofNat 64 (8 * (2 * k) + i) := fun P i hP hi hk' =>
      BitVec.eq_of_toNat_eq (by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    refine ⟨?_, ?_⟩
    · rw [ea _ _ (by rw [hq]; omega) (by simp [GenF.Layouts.E.c0]) (by omega)]
      rw [ea _ _ (by omega) (by simp [GenF.Layouts.E.c0]) (by omega)] at h0
      simp only [GenF.Layouts.E.c0, Nat.add_zero] at h0 ⊢
      rw [hc0]; exact h0
    · rw [ea _ _ (by rw [hq]; omega) (by simp [GenF.Layouts.E.c1]) (by omega)]
      rw [ea _ _ (by omega) (by simp [GenF.Layouts.E.c1]) (by omega)] at h1
      simp only [GenF.Layouts.E.c1, show 8 * (2 * k) + 8 = 8 * (2 * k + 1) by omega] at h1 ⊢
      rw [hc1']; exact h1

set_option rv_sym.heap true in
/-- **The capacity check and the grow** (labels 108, 117 to 124): from `Pu`, where the buffer is full, its growth to
twice its capacity (the stop where there is no room); to `St`. -/
theorem body_grow {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) {needR : Nat}
    (hres : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {A ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (h2 : regs .x2 = top)
    (hnR : env.stackLimit.toNat + (160 + needR) ≤ top.toNat)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ (collectP (regs .x12).toNat) ∨
        nextScalarsFail (regs .x12).toNat t) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {j : Nat} (hst : ∀ R M, St env live bs τ A ret top regs m t j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hP : Pu env live bs τ A ret top regs m t j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨xs, v, tj', g', Qw, hRr, hS, hcap, hQs, hj1, hjn, hrun, hT, h328, hB, hF⟩ := hP
  obtain ⟨hA, hhi, hfr, hQ8, hQb, hQt, hlen, hel⟩ := id hB
  obtain ⟨hW, hroom, hal, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id C
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  have hcj := le_collectCap hj1 (by omega : j < 2 ^ 64)
  have halg := le_alignSize (16 * collectCap j)
  have hWM : WindowsH env top M := hF.2.2.1
  have hstM : env.Static M := hF.2.1
  have hAS := AllocAtS.intro hA
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have e152 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have e144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have hjeq : BitVec.ofNat 64 j = BitVec.ofNat 64 (collectCap j) → j = collectCap j := fun h => by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hhc : ∀ r : Reg → Word, r .x10 = top + 18446744073709551464#64 → hdrCap r M = collectCap j := fun r h => by
    unfold hdrCap
    rw [h, memNat_word rfl, hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hhp : ∀ r : Reg → Word, r .x10 = top + 18446744073709551464#64 → hdrPtr r M = Qw.toNat := fun r h => by
    unfold hdrPtr
    rw [h, memNat_word (a := top + 18446744073709551472#64) (by rw [e152, e144]; omega), hQs]
  have hg := hres.siteHdr hae (g := g') (lv := ⟨Qw.toNat, alignSize (16 * collectCap j)⟩ :: live) hhi
    (a := top + 18446744073709551464#64) (cap := collectCap j) (ptr := Qw.toNat) (s := 16) (n := 2 * collectCap j)
    (own := [⟨Qw.toNat, alignSize (16 * collectCap j)⟩]) (by unfold oldBlocks; split <;> first | omega | rfl)
  rv_introT hRr
  rv_symTH hp stop [218] with [hL] using [hg]
  · have := hjeq hc
    refine ⟨rfl, hhc _ rfl, hhp _ rfl, rfl, ?_⟩
    rw [hhc _ rfl]
    change max (max _ ((BitVec.ofNat 64 j).toNat + (1#64).toNat)) 4 = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  · exact Or.inl ⟨by rw [e160, e152]; omega, by rw [e152]; omega⟩
  · intro b hb
    rw [List.mem_singleton] at hb
    rw [hb]
    exact List.mem_cons_self ..
  · exact Or.inl (grow_noRoom hj1 hjn (regs .x12).isLt (hjeq hc) ‹_›)
  · exact hst _ _ (grow_st C h2 hS hj1 hjn hrun hT h328 hB hF (hjeq hc) rfl hret1_14 hret1_17 hret1_16
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl))
  · have hlt : j < collectCap j := by
      rcases Nat.lt_or_ge j (collectCap j) with h | h
      · exact h
      · exact absurd (congrArg (BitVec.ofNat 64) (show j = collectCap j by omega)) hc
    obtain ⟨hc1, hp1⟩ := collectCap_succ_lt hj1 (by omega) hlt
    refine hst _ _ ⟨xs, v, tj', g', Qw, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl, hS,
      by rw [hc1]; exact hcap, hQs, hj1, hjn, hrun, hT, h328, hlen, by omega, ?_, hF⟩
    rw [hc1, hp1]
    exact ⟨hA, hhi, hfr, hQ8, hQb, hQt, hel⟩

/-- **The push** (labels 108 to 124, then 109 to 113): from `Pu`, the buffer grown where it is full, the scalar
stored; to `Hd (j + 1)`, or the `Ok` return. -/
theorem body_b {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) {needR : Nat}
    (hres : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    {live bs : List Hole} {τ : Nat} {t : Model.TState} {Q : State rvIsa → Prop} {A ret top : Word}
    {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (h2 : regs .x2 = top)
    (hnR : env.stackLimit.toNat + (160 + needR) ≤ top.toNat)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ (collectP (regs .x12).toNat) ∨
        nextScalarsFail (regs .x12).toNat t) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => Post env t bs live τ regs m m')
      (HeapW env live [] Out) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {j : Nat} (hhd : ∀ R M, Hd env live bs τ A ret top regs m t (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hP : Pu env live bs τ A ret top regs m t j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R, M⟩ :=
  body_grow hp hL hae hres C h2 hnR hstop (fun _ _ hS => body_store hp C h2 hk hhd hS) hP

end Rv64mc.ProofF.Transcript.NextScalars
