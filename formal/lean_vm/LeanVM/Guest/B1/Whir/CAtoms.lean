/-
  LeanVM.Guest.B1.Whir.CAtoms

  Small blocks of the template at fixed values: a heap buffer, a permutation, a materialized
  pointer, a store.
-/

module

public import LeanVM.Guest.B1.Whir.CBlk
public import LeanVM.Guest.B1.Whir.RoundComplete
import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.Common.Run
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Continuity

/-!
# Small blocks at fixed values

* `heap_blk`: `HeapBuf(g^e)` at `k`: its size `g^e`, its pointer any given word.
* `keccak_blk`: a `KECCAK` on a free reader: its outputs any words; `MsgR.free`,
  `SqueezesR.free`: a message's and a run of squeezes' permutations likewise.
* `osMatS_blkA`: a fixed buffer's pointer materialized as the plan says.
* `stores_blk`: loads of values already fixed (stores into memory), holding where memory does.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop}

/-- **A heap buffer** `HeapBuf(g^e)` at `k`, its pointer `p`. -/
theorem heap_blk (σ : Val) (e k : ℕ) (p : E) :
    BlkA M H σ k (k + 2) (osHeap e k) (fun σ' ↦ σ' (.n k) = gw e ∧ σ' (.n (k + 1)) = p) := by
  refine BlkA.ofHM (lstF k [gw e, p]) fun C rd _ σ' _ hr ↦ ?_
  have e0 := lstF_at hr (by simp) 0 (by simp)
  have e1 := lstF_at hr (by simp) 1 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at e0 e1
  refine ⟨?_, e0, e1⟩
  simp only [osHeap, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const, osCst]
  exact ⟨e0, trivial⟩

/-- **A permutation**, on readers where a `KECCAK` holds of any words (the completeness side's
free reader): its three outputs, the challenge cell, the second cell and the token, any words `vs`. -/
theorem keccak_blk {σ : Val} {ins : List ℕ} {tok out : ℕ} (vs : List E) (hl : ins.length = 9)
    (hfr : FreeHM M H) :
    BlkA M H σ out (out + 3) [osKeccak ins tok out]
      (fun σ' ↦ ∀ j < 3, σ' (.n (out + j)) = vs.getD j 0) := by
  refine BlkA.ofHM (lstF out vs) fun C rd hH σ' _ hr ↦ ⟨?_, fun j hj ↦ ?_⟩
  · simp only [allOk_cons, allOk_nil, and_true]
    exact (stmtOk_osKeccak hl).mpr (PermR.free (hfr.free hH) _ _ _ _ _)
  · rw [hr _ (by omega) (by omega)]; simp [lstF]

/-- A message's permutations hold of any words on a free reader. -/
theorem MsgR.free {rd : Reader} (hf : rd.free = true) :
    ∀ (ps : List (E × ℕ)) (t c d t' : E), MsgR rd ps t c d t'
  | _ :: _ :: _ :: _ :: g :: rest, _, c, d, t' =>
    ⟨0, 0, 0, PermR.free hf _ _ _ _ _, MsgR.free hf (g :: rest) 0 c d t'⟩
  | [], _, _, _, _ => PermR.free hf _ _ _ _ _
  | [_], _, _, _, _ => PermR.free hf _ _ _ _ _
  | [_, _], _, _, _, _ => PermR.free hf _ _ _ _ _
  | [_, _, _], _, _, _, _ => PermR.free hf _ _ _ _ _
  | [_, _, _, _], _, _, _, _ => PermR.free hf _ _ _ _ _

/-- Squeezes hold of any challenges on a free reader, the last token any word past the first. -/
theorem SqueezesR.free {rd : Reader} (hf : rd.free = true) :
    ∀ (rs : List E) (t t' : E), (rs = [] → t' = t) → SqueezesR rd rs.length t rs t'
  | [], _, _, h => ⟨rfl, h rfl⟩
  | r :: rs, _, t', _ => ⟨r, 0, t', rs, PermR.free hf _ _ _ _ _, rfl, SqueezesR.free hf rs t' t' fun _ ↦ rfl⟩

/-- A fixed buffer's pointer, as a block at fixed values. -/
theorem osMatS_blkA {P : List (ℕ × ℕ × ℕ)} {base off : ℕ} {s : OsSt} (σ : Val)
    (hbase : base < s.k) (hmb : MatsBelow s.k s.mats) (hm : ∀ C rd, HM M H C rd → MatsOk σ s.mats)
    (hoff : off < u128Bound) :
    BlkA M H σ s.k (osMatS P base off s).2.2.k (osMatS P base off s).1
      (fun σ' ↦ σ' (.n (osMatS P base off s).2.1) = σ (.n base) * gen ^ off ∧
        MatsOk σ' (osMatS P base off s).2.2.mats ∧
        MatsBelow (osMatS P base off s).2.2.k (osMatS P base off s).2.2.mats) :=
  BlkA.ofHM _ (fun C rd hH ↦ osMatS_blk σ hbase hmb (hm C rd hH) hoff) (osMatP_noWin _ _ _ _ _)

/-- The materializations after a fixed buffer's pointer lie below the next free value. -/
theorem osMatS_below {P : List (ℕ × ℕ × ℕ)} {base off : ℕ} {s : OsSt} (hmb : MatsBelow s.k s.mats)
    (hbase : base < s.k) : MatsBelow (osMatS P base off s).2.2.k (osMatS P base off s).2.2.mats := by
  by_cases h0 : off = 0
  · simp only [osMatS, osMatsAfter, osMatP, h0, ↓reduceIte]; exact hmb
  · have hk : (osMatS P base off s).2.2.k = s.k + 2 := by
      simp only [osMatS, (osMatP_shape P s.mats base off s.k).2 h0]
    rw [hk]
    exact matsBelow_after hmb hbase (by omega) (by omega)

/-- **Stores**: loads of fixed values, holding where memory holds them. -/
theorem stores_blk {σ : Val} {k : ℕ} {ss : List Stmt}
    (h : ∀ C rd, HM M H C rd → ∀ σ', AgreeBelow k σ σ' → AllOk C rd σ' ss)
    (hw : ss.all Stmt.noWin = true := by kernel_rfl) :
    BlkA M H σ k k ss (fun _ ↦ True) :=
  BlkA.ofHM (fun _ ↦ 0) (fun C rd hH σ' ha _ ↦ ⟨h C rd hH σ' ha, trivial⟩) hw

end
end LeanVM.Guest.B1.Whir
