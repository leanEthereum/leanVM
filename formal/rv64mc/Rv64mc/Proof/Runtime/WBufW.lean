/-
  Rv64mc.Proof.Runtime.WBufW

  A buffer of one word per element (`WordsAt m a ws`, word `k` at `a + 8 k`: a `Vec<K>`, `Vec<u64>` or `Vec<usize>`
  buffer) that a function fills or changes in place, `EBufW`'s analogue: a store of word `i` replaces it (`store`),
  a store just past the end appends (`push`); reads of a word (`get`) and of a prefix (`take`); a callee's frame
  keeps it when it is the caller's and outside the callee's `out` (`frame`); a copy byte by byte of an aligned
  buffer to an aligned destination (`of_copy`), and so the contents a header's buffer keeps across `grow_one`
  (`of_grown`). The addresses are hypotheses on `toNat`, the form the executor's address terms reduce to.

  ## Main results

  * `get`, `store`, `push`, `nil`, `take`, `frame`, `of_copy`, `of_grown`
-/

import Rv64mc.Proof.Runtime.VecReprT
import Rv64mc.Proof.Transcript.Bytes

namespace Rv64mc.Proof.Runtime.WBufW

open RiscvZkvm.Rv64 Rv64mc.Spec.Runtime

variable {m M : MachineState} {a : Word} {ws : List Word}

theorem addr (h : WordsAt m a ws) {k : Nat} (hk : k < ws.length) :
    (a + BitVec.ofNat 64 (8 * k)).toNat = a.toNat + 8 * k := by
  have := h.1; rw [toNat_add_ofNat (by omega)]

/-- Word `k`, at any address `a + 8 k`. -/
theorem get (h : WordsAt m a ws) {k : Nat} (hk : k < ws.length) {b : Word} (hb : b.toNat = a.toNat + 8 * k) :
    m.getMem b = ws[k] := by
  rw [show b = a + BitVec.ofNat 64 (8 * k) from BitVec.eq_of_toNat_eq (by rw [addr h hk, hb])]
  exact h.2 k hk

/-- **A store of word `i`** replaces it. -/
theorem store (h : WordsAt m a ws) {i : Nat} (hi : i < ws.length) (v : Word) {b : Word}
    (hb : b.toNat = a.toNat + 8 * i) : WordsAt (m.setMem b v) a (ws.set i v) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun k hk => ?_⟩
  rw [List.length_set] at hk
  have ck := addr h hk
  by_cases hki : k = i
  · subst hki
    rw [List.getElem_set_self, show a + BitVec.ofNat 64 (8 * k) = b from BitVec.eq_of_toNat_eq (by rw [ck, hb])]
    exact MachineState.getMem_setMem_eq
  · rw [List.getElem_set_ne (Ne.symm hki), MachineState.getMem_setMem_ne (fun e => by
      rw [e] at ck; rcases Nat.lt_or_gt_of_ne hki with hl | hl <;> omega)]
    exact h.2 k hk

/-- **A store just past the end** appends. -/
theorem push (h : WordsAt m a ws) (v : Word) {b : Word} (hb : b.toNat = a.toNat + 8 * ws.length)
    (hn : a.toNat + 8 * (ws.length + 1) < 2 ^ 64) : WordsAt (m.setMem b v) a (ws ++ [v]) := by
  refine ⟨by simpa using hn, fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  have ck : (a + BitVec.ofNat 64 (8 * k)).toNat = a.toNat + 8 * k := by rw [toNat_add_ofNat (by omega)]
  by_cases hkl : k = ws.length
  · subst hkl
    rw [List.getElem_append_right (Nat.le_refl _), show a + BitVec.ofNat 64 (8 * ws.length) = b from
      BitVec.eq_of_toNat_eq (by rw [ck, hb])]
    simp
  · have hk' : k < ws.length := by omega
    rw [List.getElem_append_left hk', MachineState.getMem_setMem_ne (fun e => by rw [e] at ck; omega)]
    exact h.2 k hk'

/-- An empty buffer, anywhere. -/
theorem nil (h : a.toNat < 2 ^ 64) : WordsAt m a [] :=
  ⟨by simpa using h, fun _ hk => absurd hk (by simp)⟩

/-- A prefix of the buffer. -/
theorem take (h : WordsAt m a ws) (n : Nat) : WordsAt m a (ws.take n) := by
  refine ⟨by have := h.1; simp only [List.length_take] at *; omega, fun k hk => ?_⟩
  rw [List.getElem_take]
  exact h.2 k (by simp only [List.length_take] at hk; omega)

/-- **A callee's frame keeps the caller's buffer**: allocated before or at or above the callee's stack pointer
    (`Env.Owned`), outside the callee's `out`. -/
theorem frame {env : Env} {top : Word} {out : Word → Prop} (h : WordsAt m a ws) (hf : env.Frame top out m M)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (ho : env.Owned m top a (8 * ws.length)) (hout : ∀ b, InRange a (8 * ws.length) b → ¬ out b) :
    WordsAt M a ws := by
  refine h.keep ?_
  rcases ho.1 with hl | hl
  · exact hf.keeps_live hnx hl hout
  · exact hf.keeps_above hlim hl hout

/-- **A buffer copied byte by byte** (`memcpy`'s or `grow_one`'s postcondition) to an aligned destination, from an
    aligned source. -/
theorem of_copy {dst : Word} (h : WordsAt m a ws) (hd : dst.toNat % 8 = 0) (hs : a.toNat % 8 = 0)
    (hdn : dst.toNat + 8 * ws.length < 2 ^ 64)
    (hc : ∀ k, k < 8 * ws.length → M.getByte (dst + BitVec.ofNat 64 k) = m.getByte (a + BitVec.ofNat 64 k)) :
    WordsAt M dst ws :=
  Transcript.WordsAt.of_copy h hd hs hdn hc

/-- **A header's buffer across `grow_one`** (`GrowOnePost`'s `Grown`): the words it held, at most its old capacity
    many, are at the new pointer. -/
theorem of_grown {env : Env} {h : Word} (hw : WordsAt m (m.getMem (rvPtrAt h)) ws)
    (hl : ws.length ≤ (m.getMem (rvCapAt h)).toNat)
    (hb : VecReprT.BufT env m (m.getMem (rvCapAt h)) (m.getMem (rvPtrAt h)) 8)
    (hb' : VecReprT.BufT env M (M.getMem (rvCapAt h)) (M.getMem (rvPtrAt h)) 8)
    (hg : Grown env m M h ((m.getMem (rvCapAt h)).toNat + 1) 8) : WordsAt M (M.getMem (rvPtrAt h)) ws := by
  rcases Nat.eq_zero_or_pos ws.length with h0 | h0
  · rw [List.length_eq_zero_iff.mp h0]; exact nil (M.getMem _).isLt
  obtain ⟨-, -, hsa⟩ := hb.resolve_left (by omega)
  obtain ⟨-, hl', hda⟩ := hb'.resolve_left (by have := hg.1; omega)
  unfold Env.Live at hl'
  have := (env.next M).isLt
  have := hg.1
  exact of_copy hw hda hsa (by omega) fun k hk => hg.2.2 k (by omega)

end Rv64mc.Proof.Runtime.WBufW

/-- info: 'Rv64mc.Proof.Runtime.WBufW.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.WBufW.push

/-- info: 'Rv64mc.Proof.Runtime.WBufW.of_grown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.WBufW.of_grown
