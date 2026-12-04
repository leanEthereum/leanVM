/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TailAll

  **`table_sumcheck`'s frees on the error paths, composed** (labels 1446 to 1520): the drop loop over `n > 0` rows
  from its entry (`dentry`, `drop_loop`) to label 1480; and `rw_free`, `wt_free` and `pt_free2` in turn, from label
  1480 to the epilogue (label 1521) with the rows' buffer, the weights' block and the point's block erased from the
  blocks in use where their counts are not zero (`ers`).

  ## Main definitions

  * `ers`, `tailLv`

  ## Main results

  * `tail_free`, `drop_all`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TailFree
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.DropLoop
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmPre

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- `b` erased from `lv` when the count `w` is not zero. -/
def ers (w : Word) (b : Hole) (lv : List Hole) : List Hole := if w = 0#64 then lv else lv.erase b

/-- **The blocks in use after the three frees**, read from the frame at `M` with the rows' pointer `a9` and the
weights' size `a21`. -/
def tailLv (top : Word) (M : MachineState) (a9 a21 : Word) (lv : List Hole) : List Hole :=
  ers (M.getMem (top + 18446744073709551064#64)) (ptBlk top M)
    (ers (M.getMem (top + 18446744073709551104#64)) (wtBlk top M a21)
      (ers (M.getMem (top + 18446744073709551488#64)) (rwBlk top M a9) lv))

theorem ers_sub {w : Word} {b c : Hole} {lv : List Hole} (h : c ∈ ers w b lv) : c ∈ lv := by
  unfold ers at h; split at h
  · exact h
  · exact List.mem_of_mem_erase h

theorem mem_ers {w : Word} {b c : Hole} {lv : List Hole} (h : c ∈ lv) (hne : c ≠ b) : c ∈ ers w b lv := by
  unfold ers; split
  · exact h
  · exact (List.mem_erase_of_ne hne).2 h

theorem mem_ers' {w : Word} {b c : Hole} {lv : List Hole} (h : c ∈ lv) (hne : w ≠ 0#64 → c ≠ b) :
    c ∈ ers w b lv := by
  unfold ers; split
  · exact h
  · exact (List.mem_erase_of_ne (hne ‹_›)).2 h

theorem ers_of_eq {w : Word} {b : Hole} {lv lv' : List Hole} (h0 : w = 0#64 → lv' = lv)
    (h1 : w ≠ 0#64 → lv' = lv.erase b) : lv' = ers w b lv := by
  unfold ers; split
  · exact h0 ‹_›
  · exact h1 ‹_›

/-- **Labels 1480 to 1520**: the three frees in turn, to the epilogue with `tailLv`; the three blocks, where their
counts are not zero, in use, not the caller's and distinct. -/
theorem tail_free (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA12 : L.d_ALLOCATOR_12.addr = 0xa0002008#64) (hDA13 : L.d_ALLOCATOR_13.addr = 0xa0002008#64)
    (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64) (hDA8 : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (hrb : M.getMem (top + 18446744073709551488#64) ≠ 0#64 → rwBlk top M (r .x9) ∈ lv ∧ rwBlk top M (r .x9) ∉ live)
    (hwb : M.getMem (top + 18446744073709551104#64) ≠ 0#64 → wtBlk top M (r .x21) ∈ lv ∧
      wtBlk top M (r .x21) ∉ live ∧ wtBlk top M (r .x21) ≠ rwBlk top M (r .x9))
    (hpb : M.getMem (top + 18446744073709551064#64) ≠ 0#64 → ptBlk top M ∈ lv ∧ ptBlk top M ∉ live ∧
      ptBlk top M ≠ rwBlk top M (r .x9) ∧ ptBlk top M ≠ wtBlk top M (r .x21))
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 →
      Mx env Out live (tailLv top M (r .x9) (r .x21) lv) τ' top ret regs m M' →
      (∀ y : Word, top.toNat - 576 ≤ y.toNat ∨ (∃ b ∈ live, b.Mem y.toNat) → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 3042 r' M') :
    At p i Q ret top rest 2960 r M := by
  refine rw_free hp hL hae hDA12 hDe hroom h16 hM hx2 hl hOs h2 hrb ?_
  intro r1 M1 lv1 e2 e21 h10 h11 hM1 hk1
  have hlv1 := ers_of_eq h10 h11
  subst hlv1
  have hlay := env.layout
  have t104 : (top + 18446744073709551104#64).toNat = top.toNat - 512 := toNat_neg rfl (by omega)
  have t096 : (top + 18446744073709551096#64).toNat = top.toNat - 520 := toNat_neg rfl (by omega)
  have t064 : (top + 18446744073709551064#64).toNat = top.toNat - 552 := toNat_neg rfl (by omega)
  have t072 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := toNat_neg rfl (by omega)
  have hl1 : ∀ b ∈ live, b ∈ ers (M.getMem (top + 18446744073709551488#64)) (rwBlk top M (r .x9)) lv :=
    fun b hb => mem_ers' (hl b hb) fun h0 e => (hrb h0).2 (e ▸ hb)
  have mw1 : M1.getMem (top + 18446744073709551104#64) = M.getMem (top + 18446744073709551104#64) :=
    hk1 _ (by omega)
  have mW1 : wtBlk top M1 (r1 .x21) = wtBlk top M (r .x21) := by
    unfold wtBlk; rw [hk1 _ (by omega), e21]
  refine wt_free hp hL hae hDA13 hDe hroom h16 hM1 hx2 hl1 hOs e2 (fun h0 => ?_) ?_
  · rw [mw1] at h0
    obtain ⟨hw1, hw2, hw3⟩ := hwb h0
    rw [mW1]
    exact ⟨mem_ers' hw1 fun _ => hw3, hw2⟩
  intro r2 M2 lv2 f2 g0 g1 hM2 hk2
  rw [mw1] at g0
  rw [mw1, mW1] at g1
  have hlv2 := ers_of_eq g0 g1
  subst hlv2
  have hl2 : ∀ b ∈ live, b ∈ ers (M.getMem (top + 18446744073709551104#64)) (wtBlk top M (r .x21))
      (ers (M.getMem (top + 18446744073709551488#64)) (rwBlk top M (r .x9)) lv) :=
    fun b hb => mem_ers' (hl1 b hb) fun h0 e => (hwb h0).2.1 (e ▸ hb)
  have mp2 : M2.getMem (top + 18446744073709551064#64) = M.getMem (top + 18446744073709551064#64) := by
    rw [hk2 _ (by omega), hk1 _ (by omega)]
  have mP2 : ptBlk top M2 = ptBlk top M := by
    unfold ptBlk; rw [hk2 _ (by omega), hk1 _ (by omega), hk2 _ (by omega), hk1 _ (by omega)]
  refine pt_free2 hp hL hae hDA14 hDA8 hDe hroom h16 hM2 hx2 hl2 hOs f2 (fun h0 => ?_) ?_
  · rw [mp2] at h0
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hpb h0
    rw [mP2]
    exact ⟨mem_ers' (mem_ers' hp1 fun _ => hp3) fun _ => hp4, hp2⟩
  intro r3 M3 lv3 q2 q0 q1 hM3 hk3
  rw [mp2] at q0
  rw [mp2, mP2] at q1
  have hlv3 := ers_of_eq q0 q1
  subst hlv3
  exact hk r3 M3 q2 hM3 fun y hy => by rw [hk3 y hy, hk2 y hy, hk1 y hy]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tail_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tail_free

/-- **Labels 1446 to 1479**, `n > 0` rows at `s1`: the drop loop from its entry, to label 1480 with every row's
buffers with a nonzero capacity (`dAll`) erased from the blocks in use. -/
theorem drop_all (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_11.addr = 0xa0002008#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv0 : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hx2 : regs .x2 = top) (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {R : Word} {n : Nat} (hn : 0 < n) (hov : (R + 32#64).toNat + 48 * n < 2 ^ 64) (ha8 : (R + 32#64).toNat % 8 = 0)
    (ha32 : 32 ≤ (R + 32#64).toNat)
    (hw : ∀ k < n, inWindow (dA (R + 32#64) k + 18446744073709551584#64) 8 = true ∧
      inWindow (dA (R + 32#64) k + 18446744073709551592#64) 8 = true ∧
      inWindow (dA (R + 32#64) k + 18446744073709551608#64) 8 = true ∧ inWindow (dA (R + 32#64) k) 8 = true)
    (hD : (dAll M (R + 32#64) n).Nodup) (hDl : ∀ b ∈ dAll M (R + 32#64) n, b ∈ lv0 ∧ b ∉ live)
    (hl0 : ∀ b ∈ live, b ∈ lv0)
    (hrw : ∀ k < n, ∀ y, dWord (dA (R + 32#64) k) y → ∃ rb ∈ lv0, rb ∉ dAll M (R + 32#64) n ∧ rb.Mem y.toNat)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h9 : r .x9 = R) (h13 : r .x13 = BitVec.ofNat 64 n)
    (hM : Mx env Out live lv0 τ' top ret regs m M)
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 → r' .x9 = R → r' .x21 = r .x21 →
      Mx env Out live ((dAll M (R + 32#64) n).foldl List.erase lv0) τ' top ret regs m M' →
      (∀ y, y ≠ L.d_ALLOCATOR_11.hi + L.d_ALLOCATOR_11.lo →
        ¬ StepW env ((dAll M (R + 32#64) n).foldl List.erase lv0) (top + 18446744073709551040#64) y →
        M'.getMem y = M.getMem y) →
      At p i Q ret top rest 2960 r' M') :
    At p i Q ret top rest 2892 r M := by
  obtain ⟨i1, -⟩ := imgFacts hae
  have e19 : (L.d_ALLOCATOR_11.hi + L.d_ALLOCATOR_11.lo).toNat = env.alloc.heap := by
    rw [hL.d_ALLOCATOR_11.trans hDA, i1]; rfl
  refine dentry hp hL h2 fun r' e2 e8 e20 e19' e18 e9 e21 => ?_
  have hA8 : (L.d_ALLOCATOR_11.hi + L.d_ALLOCATOR_11.lo + 8#64).toNat = env.alloc.heap + 8 := by
    rw [BitVec.toNat_add, e19]
    have := env.layout
    have : env.alloc.heap + 8 < 2 ^ 64 := by rw [hae]; decide
    simp only [show (8#64).toNat = 8 from rfl]; omega
  refine drop_loop hp hL hae hDe hroom h16 hx2 hOs hov ha8 ha32 hw hD hDl hl0 hrw e19 hA8
    (fun r'' M'' f2 f9 f21 hM'' hk'' => hk r'' M'' f2 (by rw [f9, e9, h9]) (by rw [f21, e21]) hM'' hk'')
    n 0 (by omega) hn r' M e2 (by rw [e8, h9]; simp [dA]) rfl e18 e19'
    (by rw [e20, h9, h13, ofNat_shl2, show n * 2 ^ 5 + n * 2 ^ 4 = 48 * n by simp only [Nat.reducePow]; omega]; rfl)
    rfl (by simpa [dAll] using hM) (fun _ _ _ => rfl)

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.drop_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop_all

end Rv64mc.ProofF.Bus.TableSumcheck
