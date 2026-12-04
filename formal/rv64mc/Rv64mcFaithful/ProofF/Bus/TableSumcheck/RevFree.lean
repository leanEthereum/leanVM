/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RevFree

  **`table_sumcheck`'s point reversed and the challenges freed** (labels 164 to 182, 221 to 226): from the
  reversal's entry with `n > 0` challenges at `src` (in their block in use) and the point's new block at `pp`,
  `rv_loop` writes `ch.reverse` at `pp`, then `ch_free` frees the challenges' block; for `n = 0`, `pt_zero` then the
  free; to the weights (label 183).

  ## Main results

  * `rev_free`, `pt_none`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Rev
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ChFree

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Bytecode.Evaluate (At Rd)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **Labels 164 to 182**, `n > 0`: the challenges `ch` (`n` of them, capacity `cap`) at `src`, in their block in
use since the entry, and the point's block at `pp`, both in `lv`; `rv_loop` writes `ch.reverse` at `pp` (`BK`: only
the point's block changes), then `ch_free` frees the challenges' block. To label 183 with `Mx` without it, the point
at `pp` and the frames of both stretches. -/
theorem rev_free (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_3.addr = 0xa0002008#64) {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD)
    (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    {ch : List E} {cap : Nat} {src pp : Word} (hn : 0 < ch.length) (hle : ch.length ≤ cap) (hcl : cap < 2 ^ 60)
    (hbC : (⟨src.toNat, alignSize (16 * cap)⟩ : Hole) ∈ lv ∧ (⟨src.toNat, alignSize (16 * cap)⟩ : Hole) ∉ live)
    (hbP : (⟨pp.toNat, alignSize (16 * ch.length)⟩ : Hole) ∈ lv ∧
      (⟨pp.toNat, alignSize (16 * ch.length)⟩ : Hole) ∉ live)
    (hne : (⟨src.toNat, alignSize (16 * cap)⟩ : Hole) ≠ ⟨pp.toNat, alignSize (16 * ch.length)⟩)
    (hsv : ∀ j (h : j < ch.length), M.getMem (src + BitVec.ofNat 64 (16 * j)) = (Model.limbs ch[j]).1 ∧
      M.getMem (src + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs ch[j]).2)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (h10 : r .x10 = src + BitVec.ofNat 64 (16 * (ch.length - 1)) + 8#64)
    (h11 : r .x11 = pp + BitVec.ofNat 64 (16 * 0) + 8#64)
    (h18 : r .x18 = pp + BitVec.ofNat 64 (16 * ch.length) + 8#64) (h9 : r .x9 = src)
    (h19 : r .x19 = BitVec.ofNat 64 cap)
    (hk : ∀ r' (M1 M' : MachineState) (lv' : List Hole), r' .x2 = top + 18446744073709551040#64 →
      r' .x8 = r .x8 → r' .x9 = src → r' .x19 = BitVec.ofNat 64 cap → r' .x20 = r .x20 → r' .x21 = r .x21 →
      r' .x22 = r .x22 → r' .x26 = r .x26 → lv' = lv.erase ⟨src.toNat, alignSize (16 * cap)⟩ →
      Mx env Out live lv' τ' top ret regs m M' →
      (∀ j (h : j < ch.reverse.length), M'.getMem (pp + BitVec.ofNat 64 (16 * j)) = (Model.limbs ch.reverse[j]).1 ∧
        M'.getMem (pp + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs ch.reverse[j]).2) →
      BK env top pp ch.length M M1 →
      (∀ y, ¬ StepW env lv' (top + 18446744073709551040#64) y → M'.getMem y = M1.getMem y) →
      At p i Q ret top rest 366 r' M') :
    At p i Q ret top rest 328 r M := by
  have hW := hM.2.2.2.2.1
  have hsl := hW.stackLimit_ge
  have hlay := env.layout
  obtain ⟨f1, f2, f3, -⟩ := allocFacts env hW
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have hC := hM.blk hbC.1
  have hPb := hM.blk hbP.1
  simp only at hC hPb
  have hle16 := le_alignSize (16 * cap)
  have hle16' := le_alignSize (16 * ch.length)
  -- the two blocks are apart
  have hdj : src.toNat + alignSize (16 * cap) ≤ pp.toNat ∨ pp.toNat + alignSize (16 * ch.length) ≤ src.toNat := by
    obtain ⟨g, hA, -⟩ := hM.1
    have hcn := hA.1.2.2.1
    have hd := (List.pairwise_append.1 hcn.disj).2.1
    have : Std.Symm Disj := ⟨fun _ _ h => Disj.symm h⟩
    have := hd.forall hbC.1 hbP.1 hne
    simp only [Disj, Hole.stop] at this
    exact this
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hcp : 0 < cap := by omega
  have rdh : ∀ a : Word, env.alloc.bottom ≤ a.toNat → a.toNat + 8 ≤ env.alloc.top → a.toNat % 8 = 0 →
      Rd env top a := fun a h1 h2 h3 => ⟨hW.heap h1 h2, h3, by omega⟩
  have hsrc : ∀ j, j < ch.length → (src + BitVec.ofNat 64 (16 * j)).toNat = src.toNat + 16 * j ∧
      (src + BitVec.ofNat 64 (16 * j) + 8#64).toNat = src.toNat + 16 * j + 8 := fun j hj => by
    have e : (src + BitVec.ofNat 64 (16 * j)).toNat = src.toNat + 16 * j := toNat_off (by omega)
    exact ⟨e, by bv_omega⟩
  have hpp : ∀ j, j < ch.length → (pp + BitVec.ofNat 64 (16 * j)).toNat = pp.toNat + 16 * j ∧
      (pp + BitVec.ofNat 64 (16 * j) + 8#64).toNat = pp.toNat + 16 * j + 8 := fun j hj => by
    have e : (pp + BitVec.ofNat 64 (16 * j)).toNat = pp.toNat + 16 * j := toNat_off (by omega)
    exact ⟨e, by bv_omega⟩
  have hD : RvD env top M src pp ch := by
    refine ⟨fun j hj => ?_, hsv, fun j hj => ?_, fun j hj => ?_, fun a h1 h2 => .inl (by omega), by omega⟩
    · obtain ⟨e0, e8⟩ := hsrc j hj
      exact ⟨rdh _ (by omega) (by omega) (by omega), rdh _ (by omega) (by omega) (by omega)⟩
    · obtain ⟨e0, e8⟩ := hsrc j hj
      unfold OffW
      exact ⟨by omega, by omega⟩
    · obtain ⟨e0, e8⟩ := hpp j hj
      exact ⟨rdh _ (by omega) (by omega) (by omega), rdh _ (by omega) (by omega) (by omega)⟩
  refine rv_loop hp hW hD (a2 := top + 18446744073709551040#64) (a8 := r .x8) (a9 := src)
    (a19 := BitVec.ofNat 64 cap) (a20 := r .x20) (a21 := r .x21) (a22 := r .x22) (a26 := r .x26)
    (fun r1 M1 e2 e19 e20 e8 e21 e22 e26 e9 hpt hbk => ?_) 0 r M hn (by rw [h10, Nat.sub_zero]) h11 h18 h2 h19 rfl
    rfl rfl rfl rfl h9 (fun _ _ h => absurd h (Nat.not_lt_zero _)) ⟨fun _ _ => rfl, hM.2.2.2.1, rfl⟩
  have hM1 : Mx env Out live lv τ' top ret regs m M1 :=
    hM.write hx2 hlim hl hOs (W := fun y => pp.toNat ≤ y.toNat ∧ y.toNat < pp.toNat + 16 * ch.length)
      (fun y hy => .inr (.inr ⟨_, hbP.1, hbP.2, by simp only [Hole.Mem, Hole.stop]; omega⟩))
      (fun a ha => hbk.1 a (.inr (by unfold OffW; omega))) hbk.2.1 hbk.2.2
  refine ch_free hp hL hae hDA hDe hroom h16 hM1 hx2 hl (fun y hy => (hOs y hy).1) hcl (fun _ => hbC) e2 e19 e9
    fun r2 M2 lv' g2 g8 g9 g19 g20 g21 g22 _ _ _ g26 _ _ cp hM2 hf2 => ?_
  have hlv' := cp hcp
  have hppl : (⟨pp.toNat, alignSize (16 * ch.length)⟩ : Hole) ∈ lv' := by
    rw [hlv']; exact (List.mem_erase_of_ne (Ne.symm hne)).2 hbP.1
  have nsw : ∀ a : Word, pp.toNat ≤ a.toNat → a.toNat < pp.toNat + 16 * ch.length →
      ¬ StepW env lv' (top + 18446744073709551040#64) a := fun a h1 h2 hs => by
    rcases hs with h | h | h | ⟨-, -, hpr⟩
    · omega
    · exact h
    · omega
    · exact hpr ⟨_, hppl, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  refine hk r2 M1 M2 lv' g2 (g8.trans e8) g9 g19 (g20.trans e20) (g21.trans e21) (g22.trans e22) (g26.trans e26)
    hlv' hM2 (fun j hj => ?_) hbk hf2
  have hj' : j < ch.length := by simpa using hj
  obtain ⟨v1, v2⟩ := hpt j hj
  obtain ⟨e0, e8⟩ := hpp j hj'
  exact ⟨(hf2 _ (nsw _ (by omega) (by omega))).trans v1, (hf2 _ (nsw _ (by omega) (by omega))).trans v2⟩

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.rev_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rev_free

/-- **Labels 221 to 226, 172 to 182**, `n = 0`: `pt_zero` (the empty point's words in the frame), then, when the
challenges' capacity `cap` is not `0`, `ch_body` frees their block at `src`; to label 183. -/
theorem pt_none (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_3.addr = 0xa0002008#64) {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD)
    (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat)) {cap : Nat} {src : Word}
    (hcl : cap < 2 ^ 60)
    (hbC : 0 < cap → (⟨src.toNat, alignSize (16 * cap)⟩ : Hole) ∈ lv ∧
      (⟨src.toNat, alignSize (16 * cap)⟩ : Hole) ∉ live)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h19 : r .x19 = BitVec.ofNat 64 cap)
    (h9 : r .x9 = src)
    (hk : ∀ r' (M1 M' : MachineState) (lv' : List Hole), r' .x2 = top + 18446744073709551040#64 →
      r' .x8 = r .x8 → r' .x9 = src → r' .x19 = BitVec.ofNat 64 cap → r' .x20 = r .x20 → r' .x21 = r .x21 →
      r' .x22 = r .x22 → r' .x26 = r .x26 → (cap = 0 → lv' = lv) →
      (0 < cap → lv' = lv.erase ⟨src.toNat, alignSize (16 * cap)⟩) → Mx env Out live lv' τ' top ret regs m M' →
      M1.getMem (top + 18446744073709551064#64) = 0#64 → M1.getMem (top + 18446744073709551112#64) = 0#64 →
      M1.getMem (top + 18446744073709551072#64) = 8#64 →
      (∀ y, y.toNat ≠ top.toNat - 552 → y.toNat ≠ top.toNat - 504 → y.toNat ≠ top.toNat - 544 →
        M1.getMem y = M.getMem y) →
      (∀ y, ¬ StepW env lv' (top + 18446744073709551040#64) y → M'.getMem y = M1.getMem y) →
      At p i Q ret top rest 366 r' M') :
    At p i Q ret top rest 442 r M := by
  refine pt_zero hp (by omega) h16 hM hx2 hcl h2 h19
    fun r1 M1 e2 e8 e9 e19 e20 e21 e22 _ _ _ e26 _ z0 z1 z2 hM1 hf1 => ⟨fun hc0 => ?_, fun hc0 => ?_⟩
  · exact hk r1 M1 M1 lv e2 e8 (e9.trans h9) e19 e20 e21 e22 e26 (fun _ => rfl) (fun h => absurd hc0 (by omega))
      hM1 z0 z1 z2 hf1 fun _ _ => rfl
  · obtain ⟨hbm, hbn⟩ := hbC (by omega)
    refine ch_body hp hL hae hDA hDe hroom h16 hM1 hx2 hl hOs hcl (by omega) hbm hbn e2 e19 (e9.trans h9)
      fun r2 M2 g2 g8 g9 g19 g20 g21 g22 _ _ _ g26 _ hM2 hf2 => ?_
    exact hk r2 M1 M2 _ g2 (g8.trans e8) g9 g19 (g20.trans e20) (g21.trans e21) (g22.trans e22) (g26.trans e26)
      (fun h => absurd h hc0) (fun _ => rfl) hM2 z0 z1 z2 hf1 hf2

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.pt_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pt_none

end Rv64mc.ProofF.Bus.TableSumcheck
