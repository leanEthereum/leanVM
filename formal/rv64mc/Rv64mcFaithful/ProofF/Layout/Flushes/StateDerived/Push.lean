/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Push

  **A `Vec<Vec<Form>>` pushed or regrown**, as `Flushes::pair`'s two pushes do in `state_derived` and `counted`: the
  pushed `Vec<Form>` given by its three header words and its content (`FormsV`, so that it may come from registers
  or from a frame slot), the vector with room pushed (`vecs_push`), the vector regrown by `grow_one` with its old
  elements' bytes copied (`vecs_grow`).

  ## Main definitions

  * `FormsV`: a `Vec<Form>` by its header's words `cap`, `ptr`, `len`

  ## Main results

  * `formsV_at`, `formsV_of`, `FormsV.keep`, `FormsV.keepB`
  * `vecs_push`, `vecs_grow`
-/

import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Basic

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Layout (InBlocks ArrH addN inBlocks_flatten)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK forms_move)

/-- **A `Vec<Form>` whose header's words are `c`, `p`, `l`**, holding `xs` and owning `bs`: `VecAtH`'s body, with
the header given by value. -/
def FormsV (M : MachineState) (c p l : Word) (xs : List Form) (bs : List Hole) : Prop :=
  ∃ (cap : Nat) (buf : List Hole) (ebs : List (List Hole)), c = BitVec.ofNat 64 cap ∧
    l = BitVec.ofNat 64 xs.length ∧ xs.length ≤ cap ∧ cap < 2 ^ 64 ∧ p.toNat + 24 * cap < 2 ^ 64 ∧
    BufH p (24 * cap) buf ∧ ArrH 24 FormAtH M p xs ebs ∧ bs = buf ++ ebs.flatten

variable {M M' : MachineState}

theorem formsV_at {c p l s : Word} {xs : List Form} {bs : List Hole} (h : FormsV M c p l xs bs)
    (h0 : M.getMem s = c) (h8 : M.getMem (s + 8#64) = p) (h16 : M.getMem (s + 16#64) = l) : FormsAtH M s xs bs := by
  obtain ⟨cap, buf, ebs, rfl, rfl, hle, hlt, hov, hb, ha, rfl⟩ := h
  exact Layout.VecAtH.of_arr
    (by rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero]; exact h0)
    h8 h16 hle hlt hov hb ha

theorem formsV_of {s : Word} {xs : List Form} {bs : List Hole} (h : FormsAtH M s xs bs) :
    FormsV M (M.getMem s) (M.getMem (s + 8#64)) (M.getMem (s + 16#64)) xs bs := by
  obtain ⟨cap, buf, ebs, hc, hl, hle, hlt, hov, hb, ha, rfl⟩ := Layout.VecAtH.arr h
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero] at hc
  exact ⟨cap, buf, ebs, hc, hl, hle, hlt, hov, hb, ha, rfl⟩

/-- **A `FormsV` is kept** by its buffer's used bytes and its elements' blocks. -/
theorem FormsV.keep {c p l : Word} {xs : List Form} {bs : List Hole} (h : FormsV M c p l xs bs)
    (hk : ∀ y : Word, (p.toNat ≤ y.toNat ∧ y.toNat < p.toNat + 24 * xs.length) ∨ InBlocks bs y →
      M'.getMem y = M.getMem y) : FormsV M' c p l xs bs := by
  obtain ⟨cap, buf, ebs, rfl, rfl, hle, hlt, hov, hb, ha, rfl⟩ := h
  refine ⟨cap, buf, ebs, rfl, rfl, hle, hlt, hov, hb, Layout.ArrH.keepF ha (by omega) fun y hy => hk y ?_, rfl⟩
  rcases hy with hy | ⟨b, hb', hm⟩
  · exact .inl hy
  · exact .inr ⟨b, List.mem_append_right _ hb', hm⟩

/-- **A `FormsV` is kept** by its blocks (its buffer's used bytes lie in its buffer's block). -/
theorem FormsV.keepB {c p l : Word} {xs : List Form} {bs : List Hole} (h : FormsV M c p l xs bs)
    (hk : ∀ y : Word, InBlocks bs y → M'.getMem y = M.getMem y) : FormsV M' c p l xs bs := by
  refine h.keep fun y hy => hy.elim (fun hr => hk y ?_) (hk y)
  obtain ⟨cap, buf, ebs, -, -, hle, -, -, hb, -, rfl⟩ := h
  rcases hb with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  · omega
  · have := le_alignSize (24 * cap)
    exact ⟨b, List.mem_append_left _ (List.mem_singleton_self _), by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A `Vec<Form>` pushed** into a `Vec<Vec<Form>>` with room: the header's capacity and pointer kept, its length one
more, the new element's three words at the end of the buffer, the old elements' bytes and every old element's block
kept. -/
theorem vecs_push {h : Word} {xs : List (List Form)} {bp : List Hole} {e : List Form} {eb : List Hole}
    {c p l : Word} (hv : FormVecsAtH M h xs bp) (hroom : xs.length < (M.getMem h).toNat)
    (h0 : M'.getMem h = M.getMem h) (h8 : M'.getMem (h + 8#64) = M.getMem (h + 8#64))
    (h16 : M'.getMem (h + 16#64) = BitVec.ofNat 64 (xs.length + 1))
    (hs0 : M'.getMem (M.getMem (h + 8#64) + BitVec.ofNat 64 (24 * xs.length)) = c)
    (hs8 : M'.getMem (M.getMem (h + 8#64) + BitVec.ofNat 64 (24 * xs.length) + 8#64) = p)
    (hs16 : M'.getMem (M.getMem (h + 8#64) + BitVec.ofNat 64 (24 * xs.length) + 16#64) = l)
    (hold : ∀ y : Word, (M.getMem (h + 8#64)).toNat ≤ y.toNat →
      y.toNat < (M.getMem (h + 8#64)).toNat + 24 * xs.length → M'.getMem y = M.getMem y)
    (hk : BK M M' bp.tail) (he : FormsV M' c p l e eb) : FormVecsAtH M' h (xs ++ [e]) (bp ++ eb) := by
  unfold FormVecsAtH at hv ⊢
  obtain ⟨cap, buf, ebs, hc0, -, -, hlt, hov, hb, harr, rfl⟩ := Layout.VecAtH.arr hv
  have z : ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Vec.cap = x := fun x => BitVec.add_zero x
  rw [z] at hc0
  simp only [GenF.Layouts.Vec.byteSize, show BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 from rfl] at hov hb harr
  rw [hc0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hroom
  replace hk : BK M M' ebs.flatten := by
    rcases hb with ⟨h0', -⟩ | ⟨-, b, rfl, -⟩
    · omega
    · exact hk
  have hpe : (M.getMem (h + 8#64) + BitVec.ofNat 64 (24 * xs.length)).toNat =
      (M.getMem (h + 8#64)).toNat + 24 * xs.length := toNat_add_ofNat (by omega)
  have hx : FormsAtH M' (M.getMem (h + 8#64) + BitVec.ofNat 64 (24 * xs.length)) e eb := formsV_at he hs0 hs8 hs16
  have := Layout.VecAtH.of_arr (M := M') (a := h) (xs := xs ++ [e]) (by rw [z, h0, hc0]) h8
    (by simpa using h16) (by simp only [List.length_append, List.length_singleton]; omega) hlt hov hb
    (Layout.ArrH.snoc ⟨harr.1, fun k h1 h2 => ?_⟩ hx)
  · simpa only [List.flatten_append, List.flatten_singleton, List.append_assoc] using this
  · have e1 : ∀ o, o < 24 → (M.getMem (h + 8#64) + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 o).toNat =
        (M.getMem (h + 8#64)).toNat + 24 * k + o := fun o ho => by
      rw [addN, toNat_add_ofNat (a := M.getMem (h + 8#64)) (k := 24 * k + o) (by omega), Nat.add_assoc]
    exact forms_move (harr.2 k h1 h2) (fun o ho _ => hold _ (by rw [e1 o ho]; omega) (by rw [e1 o ho]; omega))
      fun y hy => hk y (inBlocks_flatten h2 hy)

/-- **A `Vec<Vec<Form>>` regrown**: the header's new capacity `nc` and pointer `q` (its new block `nb`), the old
elements' bytes copied from the old buffer, their blocks kept. -/
theorem vecs_grow {a : Word} {xs : List (List Form)} {cap nc : Nat} {ptr q : Word} {buf rest : List Hole} {nb : Hole}
    (h : FormVecsAtH M a xs (buf ++ rest))
    (hc : M.getMem a = BitVec.ofNat 64 cap) (hcap : cap < 2 ^ 64)
    (hp : M.getMem (a + 8#64) = ptr) (hbuf : BufH ptr (24 * cap) buf)
    (hc' : M'.getMem a = BitVec.ofNat 64 nc) (hp' : M'.getMem (a + 8#64) = q)
    (hl' : M'.getMem (a + 16#64) = BitVec.ofNat 64 xs.length)
    (hle : xs.length ≤ nc) (hnc : nc < 2 ^ 64) (hq : q.toNat + 24 * nc < 2 ^ 64) (hnb : BufH q (24 * nc) [nb])
    (hw : ∀ k, k < xs.length → WK M M' (ptr + BitVec.ofNat 64 (24 * k)) (q + BitVec.ofNat 64 (24 * k)) 24)
    (hk : BK M M' rest) : FormVecsAtH M' a xs ([nb] ++ rest) := by
  unfold FormVecsAtH at h ⊢
  have z : ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Vec.cap = x := fun x => BitVec.add_zero x
  obtain ⟨cap', buf', ebs', hc0, -, -, hlt, -, hb', harr, hbs⟩ := Layout.VecAtH.arr h
  rw [z] at hc0
  simp only [GenF.Layouts.Vec.byteSize, show BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 from rfl] at hb' harr
  have hcc : cap' = cap := by
    have h1 := congrArg BitVec.toNat (hc0.symm.trans hc)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hcap] at h1
    exact h1
  subst hcc
  rw [hp] at hb' harr
  have hbb : buf' = buf := Shared.BufH.unique hb' hbuf
  subst hbb
  have hee : ebs'.flatten = rest := List.append_cancel_left hbs.symm
  rw [← hee]
  refine Layout.VecAtH.of_arr (by rw [z]; exact hc') hp' hl' hle hnc hq hnb ⟨harr.1, fun k hk1 hk2 => ?_⟩
  exact forms_move (harr.2 k hk1 hk2) (hw k hk1) fun y hy => hk y (hee ▸ inBlocks_flatten hk2 hy)

end Rv64mc.ProofF.Layout.StateDerived
