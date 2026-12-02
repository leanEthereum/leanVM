/-
  Rv64mcFaithful.ProofF.Bus.TryMap.Z

  **`try_map` with closure 1, from label 78 (pc 156) to the return** (wave B1b): an empty `memory_low`, so no copy: the
  second column's bounds check (its panic is `TryMapFail`), its value, the two claims' twelve stores (empty points at
  the dangling pointer `8`) and the return.
-/

import Rv64mcFaithful.ProofF.Bus.TryMap.Cut
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.Shared.Lemmas.ColumnClaim

namespace Rv64mc.ProofF.Bus.TryMap

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bus.Claim (SliceAt)
open Rv64mc.GenF.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

set_option maxHeartbeats 210000 in -- one executor run to the restores, then the return with the heap off
set_option rv_sym.heap true in
/-- **From label 78 to the return.** -/
theorem z (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {needB : Nat} (hnB : 144 + needB ≤ need)
    (hB : AbortsH env p L.panicBoundsCheck.idx needB)
    {g : LHeap} {live : List Hole} {τ : Nat} {low mem : List E} {bm : List Hole} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧
      (¬ Room env.alloc τ (tryMapP regs m) ∨ TryMapFail mem live [] τ regs m) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env
      (fun regs m r' m' => HeapPost env.alloc live [] τ (tryMapP regs m)
        (TryMapPost low mem bm live [] τ regs m r' m') m')
      (HeapW env live [] TryMapOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (h2 : regs .x2 = top) (h3 : env.stackLimit.toNat + need ≤ top.toNat)
    (h4 : env.Static m) (h33 : top.toNat % 16 = 0) (hw : WindowsH env top m)
    (hP : TryMapPre low mem bm live [] τ regs m) (hA : AllocAt env.alloc m g live)
    (hc1 : regs .x11 < m.getMem (mref regs m + 16#64)) (hn0 : m.getMem (regs .x13 + 16#64) = 0#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 156, ret, top⟩ :: rest, R1 regs m top ret, mem1 m top ret regs⟩ := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hw.winFacts
  obtain ⟨-, hx2a0, ha0top, ha08, h13lo, h13hi, h13al, h13ap, hSl, hmlo, hmhi, hmal, hmap, hEV, hbm⟩ := hP
  obtain ⟨hlowlen, -, -⟩ := hSl
  replace hmlo : (regs .x2).toNat ≤ (mref regs m).toNat := hmlo
  replace hmhi : (mref regs m).toNat + 24 ≤ 0xc0000000 := hmhi
  replace hEV : EVecAtH m (mref regs m) (mem.map Model.limbs) bm := hEV
  obtain ⟨hmlen, hmpb, hmbuf, hmel⟩ := evec_facts hEV
  clear hEV
  simp only [List.length_map] at hmlen hmpb hmbuf hmel
  have hc0 : (regs .x11).toNat < mem.length := by rw [← hmlen]; exact BitVec.lt_def.1 hc1
  obtain ⟨bM, hbM, hbMa, hbMs⟩ := hmbuf.resolve_left (by omega)
  clear hmbuf
  have hbMk := hA.1.2.2.1.block bM (hbm bM hbM)
  rw [hA.1.1, hA.1.2.1] at hbMk
  simp only [Hole.stop] at hbMk
  have hlow0 : low = [] := List.eq_nil_of_length_eq_zero (by rw [hlowlen]; unfold lowLen; rw [hn0]; rfl)
  subst hlow0
  have h2n : (regs .x2).toNat = top.toNat := by rw [h2]
  have hP0 : tryMapP regs m = 0 := by simp [tryMapP, lowLen, hn0]
  have hmA : ∀ y : Word, env.alloc.bottom ≤ y.toNat → y.toNat < env.alloc.top →
      (mem1 m top ret regs).getMem y = m.getMem y := fun y h1' h2' =>
    mem1_frame (env := env) (by omega) y fun h => by omega
  have hel : ∀ c : Word, c.toNat < mem.length →
      (m.getMem (mref regs m + 8#64) + c <<< 4).toNat = (m.getMem (mref regs m + 8#64)).toNat + 16 * c.toNat ∧
      (m.getMem (mref regs m + 8#64) + c <<< 4 + 8#64).toNat =
        (m.getMem (mref regs m + 8#64)).toNat + 16 * c.toNat + 8 := fun c hc => by
    have hs := shl4 (n := c) (by omega)
    have e1 : (m.getMem (mref regs m + 8#64) + c <<< 4).toNat = (m.getMem (mref regs m + 8#64)).toNat + 16 * c.toNat :=
      by rw [BitVec.toNat_add, hs]; omega
    exact ⟨e1, by rw [toNat_add_lt (by rw [e1]; omega), e1]⟩
  have helA : ∀ c : Word, c.toNat < mem.length →
      (mptr regs m + c <<< 4).toNat = (mptr regs m).toNat + 16 * c.toNat ∧
      (mptr regs m + c <<< 4 + 8#64).toNat = (mptr regs m).toNat + 16 * c.toNat + 8 := hel
  have hbMa' : bM.addr = (mptr regs m).toNat := hbMa
  have hmpb' : (mptr regs m).toNat + 16 * mem.length < 2 ^ 64 := hmpb
  have hval : ∀ c : Word, c.toNat < mem.length → Model.limbs (mem.getD c.toNat 0) =
      ((mem1 m top ret regs).getMem (m.getMem (mref regs m + 8#64) + c <<< 4),
        (mem1 m top ret regs).getMem (m.getMem (mref regs m + 8#64) + c <<< 4 + 8#64)) := fun c hc => by
    obtain ⟨e1, e2⟩ := hel c hc
    obtain ⟨h0, h1⟩ := hmel c.toNat hc
    rw [hmA _ (by rw [e1]; omega) (by rw [e1]; omega), hmA _ (by rw [e2]; omega) (by rw [e2]; omega),
      shl4_ofNat (by omega)]
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, List.getElem_map, BitVec.add_zero] at h0 h1
    rw [List.getD_eq_getElem _ _ hc]
    exact Prod.ext h0.symm h1.symm
  have hg := mem1_get m top ret regs
  have ha0 : (regs .x10 + 48#64).toNat = (regs .x10).toNat + 48 := toNat_add_lt (by omega)
  have hkeep : ∀ M0 : MachineState, ∀ n q0 c0 v0 v1 q1 c1 w0 w1 y : Word,
      ¬ ((regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 96) →
      (claimStores (claimStores M0 (regs .x10) n q0 c0 v0 v1) (regs .x10 + 48#64) n q1 c1 w0 w1).getMem y =
        M0.getMem y := fun M0 _ _ _ _ _ _ _ _ _ y hy => by
    rw [claimStores_keep (by rw [ha0]; omega) (by rw [ha0]; omega), claimStores_keep (by omega) (by omega)]
  have hS : ∀ c : Word, ∀ k : Nat, c.toNat + k = 2 ^ 64 → 8 ≤ k → k ≤ 104 →
      ¬ ((regs .x10).toNat ≤ (top + c).toNat ∧ (top + c).toNat < (regs .x10).toNat + 96) := fun c k hc _ _ h => by
    rw [toNat_neg hc (by omega)] at h; omega
  unfold R1 mem1
  rv_symTH hp stop [194] with [hL] using [hB]
  -- the second column's element
  all_goals
    have hc1' : (regs .x12).toNat < mem.length := by
      rw [← hmlen]; exact BitVec.lt_def.1 hc
  all_goals obtain ⟨he1, he2⟩ := helA (regs .x12) hc1'
  · exact hw.heap (by rw [he1]; omega) (by rw [he1]; omega)
  · rw [he1]; have := hbMk.2.1; omega
  · exact hw.heap (by rw [he2]; omega) (by rw [he2]; omega)
  · rw [he2]; have := hbMk.2.1; omega
  -- the restores and the return, with the heap off
  set_option rv_sym.heap false in rv_symTH hp with [hL]
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 8 rfl (by omega) (by omega))]; exact hg.1
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 16 rfl (by omega) (by omega))]; exact hg.2.1
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 24 rfl (by omega) (by omega))]; exact hg.2.2.1
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 32 rfl (by omega) (by omega))]; exact hg.2.2.2.1
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 40 rfl (by omega) (by omega))]; exact hg.2.2.2.2.1
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 48 rfl (by omega) (by omega))]; exact hg.2.2.2.2.2.1
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 56 rfl (by omega) (by omega))]; exact hg.2.2.2.2.2.2.1
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 64 rfl (by omega) (by omega))]
    exact hg.2.2.2.2.2.2.2.1
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 72 rfl (by omega) (by omega))]
    exact hg.2.2.2.2.2.2.2.2.1
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 80 rfl (by omega) (by omega))]
    exact hg.2.2.2.2.2.2.2.2.2.1
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 88 rfl (by omega) (by omega))]
    exact hg.2.2.2.2.2.2.2.2.2.2.1
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 96 rfl (by omega) (by omega))]
    exact hg.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ (hS _ 104 rfl (by omega) (by omega))]
    exact hg.2.2.2.2.2.2.2.2.2.2.2.2
  -- the frame
  · intro a ha
    rw [two_claims, hkeep _ _ _ _ _ _ _ _ _ _ _ fun h => ha (HeapW.out h)]
    exact mem1_frame (env := env) (by omega) a fun h => ha (HeapW.stack h.1 (by rw [h2]; exact h.2))
  -- the post
  · rw [two_claims, hn0]
    have hfr : FrameW (fun y => env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat ∨
        (regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 96) m
        (claimStores (claimStores (mem1 m top ret regs) (regs .x10) 0#64 8#64 (regs .x11)
          ((mem1 m top ret regs).getMem (mptr regs m + regs .x11 <<< 4))
          ((mem1 m top ret regs).getMem (mptr regs m + regs .x11 <<< 4 + 8#64)))
          (regs .x10 + 48#64) 0#64 8#64 (regs .x12)
          ((mem1 m top ret regs).getMem (m.getMem (mref regs m + 8#64) + regs .x12 <<< 4))
          ((mem1 m top ret regs).getMem (m.getMem (mref regs m + 8#64) + regs .x12 <<< 4 + 8#64))) :=
      fun y hy => by
        rw [hkeep _ _ _ _ _ _ _ _ _ _ _ fun h => hy (.inr h)]
        exact mem1_frame (env := env) (by omega) y fun h => hy (.inl h)
    have hc0claim := claimAt_claimStores (M := mem1 m top ret regs) (a := regs .x10) (q := 8#64) (c := regs .x11)
      (v0 := (mem1 m top ret regs).getMem (mptr regs m + regs .x11 <<< 4))
      (v1 := (mem1 m top ret regs).getMem (mptr regs m + regs .x11 <<< 4 + 8#64))
      (pt := []) (v := mem.getD (regs .x11).toNat 0) (bs := []) (by omega) (by simp) (by simp)
      (BufH.nil _) (.inl rfl) (fun k hk => absurd hk (by simp)) (hval _ hc0)
    have hc1claim := claimAt_claimStores
      (M := claimStores (mem1 m top ret regs) (regs .x10) (BitVec.ofNat 64 ([] : List E).length) 8#64 (regs .x11)
        ((mem1 m top ret regs).getMem (mptr regs m + regs .x11 <<< 4))
        ((mem1 m top ret regs).getMem (mptr regs m + regs .x11 <<< 4 + 8#64)))
      (a := regs .x10 + 48#64) (q := 8#64) (c := regs .x12)
      (v0 := (mem1 m top ret regs).getMem (m.getMem (mref regs m + 8#64) + regs .x12 <<< 4))
      (v1 := (mem1 m top ret regs).getMem (m.getMem (mref regs m + 8#64) + regs .x12 <<< 4 + 8#64))
      (pt := []) (v := mem.getD (regs .x12).toNat 0) (bs := []) (by rw [ha0]; omega) (by simp) (by simp)
      (BufH.nil _) (.inl rfl) (fun k hk => absurd hk (by simp)) (hval _ hc1')
    refine ⟨g, live, allocAt_keep hA hfr fun a ha => ⟨by omega, by omega⟩,
      by rw [hP0]; exact ⟨fun b hb _ => hb, fun b hb hn => absurd hb hn⟩, hc0, hc1', [], [], rfl,
      fun b hb => by simp at hb, ?_, hc1claim⟩
    refine ColumnClaimAtH.move hc0claim (by omega) (by omega) (fun j hj => ?_) (fun b hb => by simp at hb)
    rw [claimStores_keep (by rw [ha0]; omega) (by rw [ha0, toNat_add_lt (by omega)]; omega)]
    rfl

end Rv64mc.ProofF.Bus.TryMap
