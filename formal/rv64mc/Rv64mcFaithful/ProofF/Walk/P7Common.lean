/-
  Rv64mcFaithful.ProofF.Walk.P7Common

  **What part P7 shares between its segments** (the tables' loop, labels 632 to 708): the frame slots the loop
  writes (`O7`: the table index at `0xc0`, the claims' header at `0x328`, the allocation's slot at `0x358`), what
  every state of the loop carries unchanged (`Fix7`: `Md`, the root, the run through `table_sumcheck`, the bases,
  the OOD sample, the transcript) and its keeping by a run within `WS` over `O7` whose protected blocks are the ones
  `Md` and the OOD sample own and the entry's (`Fix7.keep`).

  ## Main definitions

  * `O7`, `Fix7`
  * `oc7`, `S674`

  ## Main results

  * `Cut.rowAt_move7`, `Cut.rows_move7`, `Cut.Md.keep7`, `Ok.fix7_keep`
  * `Cut.zip_take_succ7`, `Cut.tableClaims_succ7`, `Cut.rowClaims_succ7`, `Cut.rowClaims_length7`,
    `Cut.tableClaims_length7`, `Cut.claims_length7`, `Cut.tableClaimsCap_append7`, `Cut.capT_succ7`,
    `Cut.ClaimBuf.of_vec7`, `Cut.ClaimBuf.to_vec7`, `Cut.ClaimBuf.keep7`, `Cut.ClaimBuf.push7`, `O7.out`,
    `heapAt_disj7`, `heapAt_mem7`, `heapAt_blk7`, `heapAt_oc7`, `ocTables_oc7`
-/

import Rv64mcFaithful.ProofF.Walk.P3Common
import Rv64mcFaithful.ProofF.Walk.P3Keep
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Walk

/-- **The frame slots the tables' loop writes**, from `sp`: the table index at `0xc0`, the claims' header at
`0x328` to `0x340`, the allocation's result slot at `0x358` to `0x370`. -/
def O7 (sp a : Word) : Prop :=
  (sp.toNat + 0xc0 ≤ a.toNat ∧ a.toNat < sp.toNat + 0xc8) ∨
    (sp.toNat + 0x328 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x340) ∨
    (sp.toNat + 0x358 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x370)

end Rv64mc.ProofF.Walk

namespace Rv64mc.ProofF.Walk.Cut

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
  LeanVM.Protocol.Compile
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK vec_move evec_move formVecs_move layout_move)
open Rv64mc.ProofF.Layout (InBlocks addN)
open Rv64mc.ProofF.Bus.TableSumcheck (RowAtH RowsAtH)
open LeanVM.Protocol.Verifier (ColumnClaim)

variable {M M' : MachineState} {R0 : Reg → Word} {env : EnvH} {bc : Model.BytecodeRust} {pi : List (BitVec 8)}
  {pf : Proof} {bbs pbs live0 : List Hole} {m0 : MachineState} {τ0 : Nat}

/-- **A `(Vec<E>, Vec<E>)` kept** by its 48 bytes and its blocks. -/
theorem rowAt_move7 (M M' : MachineState) (p : Word) (x : List E × List E) (eb : List Hole) (h : RowAtH M p x eb)
    (hp : p.toNat + 48 < 2 ^ 64)
    (hk : ∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 48 → M'.getMem y = M.getMem y)
    (hb : ∀ y, InBlocks eb y → M'.getMem y = M.getMem y) : RowAtH M' p x eb := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  have hw := WK.of_rk hk hp
  exact ⟨b1, b2, evec_move h1 (hw.sub (by decide) (by decide)) (BK.left hb),
    evec_move h2 (hw.sub (by decide) (by decide)) (BK.right hb), rfl⟩

/-- **The evaluations moved** by their header's words and their blocks. -/
theorem rows_move7 {p q : Word} {rows : List (List E × List E)} {bs : List Hole}
    (h : RowsAtH M p rows bs) (hw : WK M M' p q 24) (hb : BK M M' bs) : RowsAtH M' q rows bs :=
  vec_move (sz := 48) (El := RowAtH) rowAt_move7 (by decide) h hw hb

/-- **`Md` kept** by a memory that agrees on the frame below the saves outside the loop's slots (`O7`) and on the
blocks held, with the frame re-established. -/
theorem Md.keep7 {regs regs' : Reg → Word} {v : V} {k : Bk}
    (h : Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs M v k)
    (hfr : Fr env bc pi pf bbs pbs live0 R0 m0 τ0 regs' M')
    (hsp : (spOf R0).toNat + 0x620 ≤ 2 ^ 64)
    (hbR : ∀ b ∈ k.bR, b.addr + b.size ≤ 2 ^ 64)
    (hK : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < (spOf R0).toNat + 0x5b8 → ¬ O7 (spOf R0) y →
      M'.getMem y = M.getMem y)
    (hB : BK M M' k.toM) :
    Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs' M' v k := by
  obtain ⟨-, hslot, ⟨he8, hf0⟩, ⟨p40, p60, p68⟩, hann, hrows, hrate, hhv, hbus, hxi, ⟨hevs, e30, e38, eb8⟩, hlay,
    hwd⟩ := h
  have kw : ∀ o, o + 8 ≤ 0x5b8 → (o + 8 ≤ 0xc0 ∨ (0xc8 ≤ o ∧ o + 8 ≤ 0x328) ∨ (0x340 ≤ o ∧ o + 8 ≤ 0x358) ∨
      0x370 ≤ o) → M'.getMem (sl R0 o) = M.getMem (sl R0 o) :=
    fun o h1 h2 => hK _ (by rw [sl_toNat' hsp (by omega)]; omega) (by rw [sl_toNat' hsp (by omega)]; omega)
      (by unfold O7; rw [sl_toNat' hsp (by omega)]; omega)
  have wk : ∀ o n, o + n ≤ 0x5b8 → ((0xc8 ≤ o ∧ o + n ≤ 0x328) ∨ 0x370 ≤ o) → n % 8 = 0 →
      WK M M' (sl R0 o) (sl R0 o) n :=
    fun o n h1 h2 h8 o' h3 h4 => by rw [sl, addN]; exact kw _ (by omega) (by omega)
  have hBR : BK M M' k.bR := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  have hBL : BK M M' k.bL := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  have hBB : BK M M' k.bB := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  have hBX : BK M M' k.bX := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  have hBE : BK M M' k.bE := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toM, Bk.toB, hb], hm⟩
  refine ⟨hfr, (kw 0xb0 (by omega) (by omega)).trans hslot,
    ⟨(kw 0xe8 (by omega) (by omega)).trans he8, (kw 0xf0 (by omega) (by omega)).trans hf0⟩, ?_, ?_, ?_,
    (kw 0x90 (by omega) (by omega)).trans hrate, ?_, ?_,
    evec_move hxi (wk _ _ (by omega) (by omega) (by omega)) hBX, ⟨rows_move7 hevs
      (wk _ _ (by omega) (by omega) (by omega)) hBE, ?_, (kw 0x38 (by omega) (by omega)).trans e38, ?_⟩,
    layout_move hlay (wk _ _ (by omega) (by omega) (by omega)) hBL, ?_⟩
  · rw [kw 0x40 (by omega) (by omega), kw 0x2e8 (by omega) (by omega), kw 0x60 (by omega) (by omega),
      kw 0x2b8 (by omega) (by omega), kw 0x68 (by omega) (by omega), kw 0x300 (by omega) (by omega)]
    exact ⟨p40, p60, p68⟩
  · rw [kw 0x50 (by omega) (by omega), kw 0x48 (by omega) (by omega)]; exact hann
  · rw [kw 0x88 (by omega) (by omega)]
    refine hrows.keep hBR ?_
    obtain ⟨-, hbuf, -⟩ := hrows
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := hbR b (by rw [hbe]; exact List.mem_singleton_self _)
      have := le_alignSize 48
      omega
  · rw [kw 0x58 (by omega) (by omega), kw 0xa8 (by omega) (by omega)]; exact hhv
  · obtain ⟨b2, b3, b4, b5, h2, h3, h4, h5, he⟩ := hbus
    rw [he] at hBB
    exact ⟨b2, b3, b4, b5, evec_move h2 (wk _ _ (by omega) (by omega) (by omega)) hBB.left.left.left,
      evec_move h3 (wk _ _ (by omega) (by omega) (by omega)) hBB.left.left.right,
      formVecs_move h4 (wk _ _ (by omega) (by omega) (by omega)) hBB.left.right,
      evec_move h5 (wk _ _ (by omega) (by omega) (by omega)) hBB.right, he⟩
  · rw [kw 0x30 (by omega) (by omega), kw 0x318 (by omega) (by omega)]; exact e30
  · rw [kw 0xb8 (by omega) (by omega), kw 0x318 (by omega) (by omega)]; exact eb8
  · obtain ⟨w3, w2, w1, w0⟩ := hwd
    exact ⟨(kw 0xc8 (by omega) (by omega)).trans w3, (kw 0xd0 (by omega) (by omega)).trans w2,
      (kw 0xd8 (by omega) (by omega)).trans w1, (kw 0xe0 (by omega) (by omega)).trans w0⟩

/-! ## The claims of the tables so far -/

/-- A zip with one more element of its second list. -/
theorem zip_take_succ7 {α β : Type} : ∀ (xs : List α) (ys : List β) (n : Nat) (ha : n < xs.length)
    (hb : n < ys.length), xs.zip (ys.take (n + 1)) = xs.zip (ys.take n) ++ [(xs[n], ys[n])]
  | _ :: _, _ :: _, 0, _, _ => by simp
  | a :: xs, b :: ys, n + 1, ha, hb => by
    simp only [List.take_succ_cons, List.zip_cons_cons, List.getElem_cons_succ, List.cons_append]
    rw [zip_take_succ7 xs ys n (by simpa using ha) (by simpa using hb)]

/-- **The claims of one more table**: table `t`'s after those of the tables before it. -/
theorem tableClaims_succ7 (v : V) {t : Nat} (h6 : t < 6) (ht : t < v.evs.length) :
    Model.tableClaimsRust (v.evs.take (t + 1)) = Model.tableClaimsRust (v.evs.take t) ++ rowClaims v t (nv v t) := by
  have hb : Model.globalColumnBasesRust.length = 6 := by decide
  unfold Model.tableClaimsRust rowClaims nv
  rw [zip_take_succ7 _ _ t (by omega) ht, List.flatMap_append, List.flatMap_singleton,
    List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ (by omega)]
  obtain ⟨pt, vs⟩ := v.evs[t]
  simp

/-- **One more claim of table `t`**: value `j`'s, column `base + j`, at the table's point. -/
theorem rowClaims_succ7 (v : V) {t j : Nat} (hj : j < nv v t) :
    rowClaims v t (j + 1) = rowClaims v t j ++
      [⟨Model.globalColumnBasesRust.getD t 0 + j, (v.evs.getD t ([], [])).1,
        (v.evs.getD t ([], [])).2.getD j 0⟩] := by
  unfold nv at hj
  unfold rowClaims
  generalize v.evs.getD t ([], []) = x at hj ⊢
  rw [List.take_add_one, List.map_append, List.getElem?_eq_getElem (by simpa using hj)]
  simp [List.getElem_zipIdx, List.getElem?_eq_getElem hj]

/-- Table `t`'s first `j` claims number `j`, for `j` up to its values' count. -/
theorem rowClaims_length7 (v : V) {t j : Nat} (hj : j ≤ nv v t) : (rowClaims v t j).length = j := by
  unfold nv at hj; unfold rowClaims
  generalize v.evs.getD t ([], []) = x at hj ⊢
  simp; omega

/-- The tables' claims' count: the values of the tables so far. -/
theorem tableClaims_length7 : ∀ evs : List (List E × List E), evs.length ≤ 6 →
    (Model.tableClaimsRust evs).length = (evs.map fun e => e.2.length).sum := by
  intro evs h
  induction evs using List.reverseRecOn with
  | nil => rfl
  | append_singleton es e ih =>
    have hl : es.length < 6 := by simp at h; omega
    have e1 : (es ++ [e]).take es.length = es := by simp
    have e2 : es ++ [e] = (es ++ [e]).take (es.length + 1) := by simp
    have h1 := ih (by omega)
    unfold Model.tableClaimsRust at h1 ⊢
    have hz : Model.globalColumnBasesRust.zip (es ++ [e]) =
        Model.globalColumnBasesRust.zip es ++ [(Model.globalColumnBasesRust[es.length]'(by
          have : Model.globalColumnBasesRust.length = 6 := by decide
          omega), e)] := by
      have := zip_take_succ7 Model.globalColumnBasesRust (es ++ [e]) es.length
        (by have : Model.globalColumnBasesRust.length = 6 := by decide
            omega) (by simp)
      rw [← e2, e1] at this; simpa using this
    rw [hz, List.flatMap_append, List.length_append, h1]
    simp

/-- The claims' count at table `t`: the bus's and the first `t` tables'. -/
theorem claims_length7 (v : V) (hv : v.evs.length ≤ 6) (t : Nat) :
    (v.bus.claims ++ Model.tableClaimsRust (v.evs.take t)).length = lenT v.bus (v.evs.take t) := by
  rw [List.length_append, tableClaims_length7 _ (by simp; omega)]
  simp [lenT, List.map_take]

/-- `tableClaimsCap` over two runs of tables. -/
theorem tableClaimsCap_append7 : ∀ (a b : List (List E × List E)) (cap len : Nat),
    tableClaimsCap (a ++ b) cap len =
      tableClaimsCap b (tableClaimsCap a cap len) (len + (a.map fun e => e.2.length).sum)
  | [], b, cap, len => by simp [tableClaimsCap]
  | (pt, vs) :: a, b, cap, len => by
    simp only [List.cons_append, tableClaimsCap, List.map_cons, List.sum_cons]
    rw [tableClaimsCap_append7 a b, Nat.add_assoc len]

/-- **The claims' capacity and count after table `t`**: `capIn` (the reserve's rule), and `t`'s values more. -/
theorem capT_succ7 (v : V) {t : Nat} (ht : t < v.evs.length) :
    capT v.bus (v.evs.take (t + 1)) = capIn v t ∧
      lenT v.bus (v.evs.take (t + 1)) = lenT v.bus (v.evs.take t) + nv v t := by
  have e : v.evs.take (t + 1) = v.evs.take t ++ [v.evs[t]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem ht]; rfl
  unfold capT lenT capIn nv
  rw [e, tableClaimsCap_append7, List.getD_eq_getElem _ _ ht]
  obtain ⟨pt, vs⟩ := v.evs[t]
  simp [tableClaimsCap, Nat.add_assoc, capT, lenT, List.map_take]

/-! ## A claims' buffer -/

/-- **A claims' buffer from the `Vec`** at `a`: its capacity word, pointer word and length word. -/
theorem ClaimBuf.of_vec7 {a : Word} {cs : List ColumnClaim} {bs : List Hole} (h : ColumnClaimsAtH M a cs bs) :
    ∃ c, c < 2 ^ 64 ∧ M.getMem a = BitVec.ofNat 64 c ∧ M.getMem (a + 16#64) = BitVec.ofNat 64 cs.length ∧
      ClaimBuf M (M.getMem (a + 8#64)) c cs bs := by
  obtain ⟨c, ptr, buf, ebs, hc, hp, hl, hle, hlt, hpl, hbuf, hel, hE, rfl⟩ := h
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero] at hc hp hl
  refine ⟨c, hlt, hc, hl, ?_⟩
  change M.getMem (a + BitVec.ofNat 64 8) = ptr at hp
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hp]
  exact ⟨buf, ebs, hle, hlt, hpl, hbuf, hel, hE, rfl⟩

/-- **The `Vec` from a claims' buffer** and the three header words. -/
theorem ClaimBuf.to_vec7 {a ptr : Word} {c : Nat} {cs : List ColumnClaim} {bs : List Hole}
    (h : ClaimBuf M ptr c cs bs) (hc : M.getMem a = BitVec.ofNat 64 c) (hp : M.getMem (a + 8#64) = ptr)
    (hl : M.getMem (a + 16#64) = BitVec.ofNat 64 cs.length) : ColumnClaimsAtH M a cs bs := by
  obtain ⟨buf, ebs, hle, hlt, hpl, hbuf, hel, hE, rfl⟩ := h
  exact ⟨c, ptr, buf, ebs, by simpa using hc, hp, hl, hle, hlt, hpl, hbuf, hel, hE, rfl⟩

/-- **A claims' buffer kept** by a memory agreeing on its blocks. -/
theorem ClaimBuf.keep7 {ptr : Word} {c : Nat} {cs : List ColumnClaim} {bs : List Hole}
    (h : ClaimBuf M ptr c cs bs) (hb : BK M M' bs) : ClaimBuf M' ptr c cs bs := by
  obtain ⟨buf, ebs, hle, hlt, hpl, hbuf, hel, hE, rfl⟩ := h
  simp only [GenF.Layouts.ColumnClaim.byteSize] at hpl hbuf hE ⊢
  refine ⟨buf, ebs, hle, hlt, hpl, hbuf, hel, fun k hk hk' => ?_, rfl⟩
  have hck : 48 * k + 48 ≤ 48 * c := by omega
  have ex : (ptr + BitVec.ofNat 64 (48 * k)).toNat = ptr.toNat + 48 * k := toNat_add_ofNat (by omega)
  show ColumnClaimAtH M' (ptr + BitVec.ofNat 64 (48 * k)) _ _
  refine (hE k hk hk').move (by omega) (by omega) (fun j hj => ?_) fun b hb' y h1 h2 =>
    hb y ⟨b, List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem hk', hb'⟩), h1, h2⟩
  have ey : (ptr + BitVec.ofNat 64 (48 * k) + BitVec.ofNat 64 (8 * j)).toNat = ptr.toNat + 48 * k + 8 * j := by
    rw [toNat_add_ofNat (by omega), ex]
  obtain ⟨b, hb', hm⟩ := buf_in hbuf (by omega) (by rw [ey]; omega) (by rw [ey]; omega)
  exact hb _ ⟨b, List.mem_append_left _ hb', hm⟩

/-- **One more claim in a claims' buffer**: a memory agreeing outside the claim's 48 bytes at slot `|cs|`, inside
the buffer's block, holding the claim there owning `bN`; the buffer's blocks pairwise apart and distinct. -/
theorem ClaimBuf.push7 {ptr : Word} {c : Nat} {cs : List ColumnClaim} {bs bN : List Hole} {cl : ColumnClaim}
    (h : ClaimBuf M ptr c cs bs) (hlt : cs.length < c)
    (hk : ∀ y : Word, ¬ (ptr.toNat + 48 * cs.length ≤ y.toNat ∧ y.toNat < ptr.toNat + 48 * cs.length + 48) →
      M'.getMem y = M.getMem y)
    (hD : ∀ b ∈ bs, ∀ b' ∈ bs, ∀ x : Nat, b.Mem x → b'.Mem x → b = b') (hnd : bs.Nodup)
    (hcl : ColumnClaimAtH M' (ptr + BitVec.ofNat 64 (48 * cs.length)) cl bN) :
    ClaimBuf M' ptr c (cs ++ [cl]) (bs ++ bN) := by
  obtain ⟨buf, ebs, hle, hc64, hpl, hbuf, hel, hE, rfl⟩ := h
  simp only [GenF.Layouts.ColumnClaim.byteSize] at hpl hbuf hE ⊢
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bb, rfl, hba, hbs⟩
  · omega
  have hal := le_alignSize (48 * c)
  -- a block of the claims' points misses the buffer's block
  have hpt : ∀ b ∈ ebs.flatten, ∀ x : Nat, b.Mem x → ¬ bb.Mem x := fun b hb x h1 h2 => by
    have e := hD b (List.mem_append_right _ hb) bb (List.mem_append_left _ (List.mem_singleton_self _)) x h1 h2
    subst e
    exact (List.nodup_append.1 hnd).2.2 _ (List.mem_singleton_self _) _ hb rfl
  refine ⟨[bb], ebs ++ [bN], by simp; omega, hc64, hpl,
    .inr ⟨by simp only [GenF.Layouts.ColumnClaim.byteSize]; omega, bb, rfl, hba, hbs⟩, by simp [hel],
    fun k hkk hk' => ?_, by simp⟩
  show ColumnClaimAtH M' (ptr + BitVec.ofNat 64 (48 * k)) _ _
  rcases Nat.lt_or_ge k cs.length with hkl | hkl
  · have hck : 48 * k + 48 ≤ 48 * cs.length := by omega
    have ex : (ptr + BitVec.ofNat 64 (48 * k)).toNat = ptr.toNat + 48 * k := toNat_add_ofNat (by omega)
    rw [List.getElem_append_left hkl, List.getElem_append_left (by omega)]
    refine (hE k hkl (by omega)).move (by omega) (by omega) (fun j hj => hk _ ?_) fun b hb' y h1 h2 => hk y ?_
    · rw [toNat_add_ofNat (by omega), ex]; omega
    · have hb'' : b ∈ ebs.flatten := List.mem_flatten.2 ⟨_, List.getElem_mem (by omega), hb'⟩
      intro hy
      exact hpt b hb'' y.toNat ⟨h1, h2⟩ (by simp only [Hole.Mem, Hole.stop]; omega)
  · obtain rfl : k = cs.length := by simp at hkk; omega
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    rw [List.getElem_append_right (by omega)]
    simpa [hel] using hcl

end Rv64mc.ProofF.Walk.Cut

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)
open Rv64mc.ProofF.Layout (InBlocks)

variable {V : Ent} {L : Link} {need : Nat}

/-- **What every state of the tables' loop carries unchanged**: `Md`, the root, the run through `table_sumcheck`,
the bases, the OOD sample, the transcript after `table_sumcheck`. -/
structure Fix7 (V : Ent) (v : Cut.V) (k : Cut.Bk) (r : Reg → Word) (M : MachineState) : Prop where
  md : Cut.Md V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M v k
  root : DigestAtH M (Cut.sl V.R0 0x260) v.root
  model : Cut.RunC V.bc V.pi V.pf v
  bases : Cut.Bases V.R0 M
  ood : Cut.OodAt V.R0 M v.ood k.bO
  transcript : Cut.Tr V.env V.pbs V.R0 M v.t5

/-- `O7`'s slots lie in the frame below the saves, apart from the transcript. -/
theorem O7.out {a : Word} (h : O7 V.sp a) : V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := by
  unfold O7 at h; omega

/-- **`Fix7` kept** by a run within `WS` over `O7` whose protected blocks include `k.toM` and the entry's, the
blocks `k.toM` held at a cut. -/
theorem Ok.fix7_keep (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {r r' : Reg → Word} {M M' : MachineState}
    {lv lvp own : List Hole} {j oc : Nat} (hF : Fix7 V v k r M)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hown : ∀ b ∈ k.toM, b ∈ own)
    (hf : FrameW (WS V lvp (O7 V.sp)) M M') (hlvp : ∀ b ∈ k.toM ++ V.live, b ∈ lvp) (h2 : r' .x2 = V.sp)
    (hst : V.env.Static M') (hcd : M'.code = M.code) : Fix7 V v k r' M' := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hsp : Cut.spOf V.R0 = V.sp := hO.sp_eq
  have hfr' := hO.fr_ws (fun _ => O7.out) hF.md.fr hf (fun b hb => hlvp b (List.mem_append_right _ hb)) h2 hst hcd
  have hK : ∀ y : Word, V.sp.toNat ≤ y.toNat → y.toNat < V.sp.toNat + 0x5b8 → ¬ O7 V.sp y →
      M'.getMem y = M.getMem y := fun y h1 h2 h3 => hf y (hO.mw_frame h1 h3)
  have hB : BK M M' k.toM := fun y ⟨b, hb, hm⟩ => by
    have hi := (hH.fresh b (hown b hb)).2
    unfold InHeapB at hi
    simp only [Hole.Mem, Hole.stop] at hm
    refine hf y ?_
    rintro (h | h | h | ⟨-, -, h⟩)
    · omega
    · have := O7.out h; omega
    · omega
    · exact h ⟨b, hlvp b (List.mem_append_left _ hb), List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have hbk : ∀ {bs : List Hole}, (∀ b ∈ bs, b ∈ k.toM) → BK M M' bs := fun hs y ⟨b, hb, hm⟩ =>
    hB y ⟨b, hs b hb, hm⟩
  have hsl : ∀ o, o < 0x620 → (Cut.sl V.R0 o).toNat = V.sp.toNat + o := fun o ho => by
    rw [hO.sl_eq]; exact hO.sl_toNat ho
  refine ⟨hF.md.keep7 hfr' (by rw [hsp]; omega) (fun b hb => heapAt_bnd hH b (hown b (by simp [Cut.Bk.toM,
    Cut.Bk.toB, hb]))) (by rw [hsp]; exact hK) hB, ?_, hF.model, fun t ht => ?_, ?_,
    hO.tr_ws (fun _ => O7.out) (fun a ha => by unfold O7 at ha; simp only [GenF.Layouts.Transcript.byteSize]; omega)
      hF.transcript hf (fun b hb => hlvp b (List.mem_append_right _ hb))⟩
  · exact Rv64mc.Proof.Transcript.digest_keep hF.root fun y h1 h2 => hK y (by
      rw [toNat_alignToDword, hsl _ (by omega)] at h1; omega) (by rw [hsl _ (by omega)] at h2; omega) (by
      unfold O7; rw [toNat_alignToDword, hsl _ (by omega)] at h1; rw [hsl _ (by omega)] at h2; omega)
  · rw [hK _ (by rw [hsl _ (by omega)]; omega) (by rw [hsl _ (by omega)]; omega)
      (by unfold O7; rw [hsl _ (by omega)]; omega)]
    exact hF.bases t ht
  · exact hF.ood.keep (fun o ho => hK _ (by simp at ho; rw [hsl _ (by omega)]; omega)
      (by simp at ho; rw [hsl _ (by omega)]; omega) (by simp at ho; unfold O7; rw [hsl _ (by omega)]; omega))
      (hbk fun b hb => by simp [Cut.Bk.toM, Cut.Bk.toB, hb])

/-- **The blocks in use at a cut are pairwise apart.** -/
theorem heapAt_disj7 {M : MachineState} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) :
    ∀ b ∈ lv, ∀ b' ∈ lv, ∀ x : Nat, b.Mem x → b'.Mem x → b = b' := fun b hb b' hb' x h1 h2 => by
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.budget
  exact hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ hb') h1 h2

/-- A block a cut holds is in use. -/
theorem heapAt_mem7 {M : MachineState} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) {b : Hole} (hb : b ∈ own) : b ∈ lv :=
  h.perm.symm.subset (List.mem_append_left _ hb)

/-- **The heap at a cut kept** by stores into the blocks it holds. -/
theorem heapAt_blk7 {M M' : MachineState} {W : Word → Prop} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hc : FrameW W M M')
    (hW : ∀ a, W a → ∃ b ∈ own, b.Mem a.toNat) :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M' own j oc := by
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  obtain ⟨hp, hf, hn, ⟨τ, ⟨g, hA, hown, hτ⟩, hbu⟩, hch⟩ := h
  refine ⟨hp, hf, hn, ⟨τ, ⟨g, Rv64mc.ProofF.Auto.allocAt_frame hA hc fun a ha => ?_, hown, hτ⟩, hbu⟩, hch⟩
  obtain ⟨b, hb, hm⟩ := hW a ha
  have hi := (hf b hb).2
  unfold InHeapB at hi
  simp only [Hole.Mem, Hole.stop] at hm
  exact Rv64mc.ProofF.Auto.keepA_live hA.1 (by omega) (hp.symm.subset (List.mem_append_left _ hb))
    (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **The heap at a cut with a larger charge** still within `walk`'s own buffers. -/
theorem heapAt_oc7 {M : MachineState} {lv own : List Hole} {j oc oc' : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hle : oc ≤ oc')
    (hw : oc' ≤ walkOwnP V.bc V.pi V.pf) : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc' := by
  obtain ⟨hp, hf, hn, ⟨τ, hH, hbu⟩, -⟩ := h
  exact ⟨hp, hf, hn, ⟨τ, hH, by omega⟩, hw⟩

/-- **What the claims' buffers charge before value `j`'s clone** of table `t`: the tables before it, its reserve,
its first `j` clones. -/
def oc7 (v : Cut.V) (t j : Nat) : Nat :=
  Cut.ocTables v.bus v.evs t 0 +
    reserveB GenF.Layouts.ColumnClaim.byteSize (Cut.capT v.bus (v.evs.take t)) (Cut.lenT v.bus (v.evs.take t))
      (nv v t) + j * allocP (GenF.Layouts.E.byteSize * (v.evs.getD t ([], [])).1.length)

/-- Value `j`'s clone charged: `C7`'s charge. -/
theorem ocTables_oc7 (v : Cut.V) (t j : Nat) :
    Cut.ocTables v.bus v.evs t (j + 1) =
      oc7 v t j + allocP (GenF.Layouts.E.byteSize * (v.evs.getD t ([], [])).1.length) := by
  simp only [Cut.ocTables, oc7, nv, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_zero, Nat.succ_mul]
  omega

/-- **Label 674**: table `t`'s value `j` (`j < |values|`) about to be cloned: the claims' buffer at `capIn` holding
the bus's, the first `t` tables' and table `t`'s first `j` claims; `s8` their count, `s3` the next claim's slot plus
24, `s2` its column, `s9` the values left, `s1` value `j`'s second limb, `s5` the row, `t` at `0xc0`. -/
structure S674 (V : Ent) (v : Cut.V) (k : Cut.Bk) (t j : Nat) (lv : List Hole) (r : Reg → Word)
    (M : MachineState) : Prop where
  fix : Fix7 V v k r M
  idx : t < 6 ∧ M.getMem (Cut.sl V.R0 0xc0) = BitVec.ofNat 64 t ∧
    r .x21 = M.getMem (Cut.sl V.R0 0x318) + BitVec.ofNat 64 (48 * t) ∧ j < nv v t
  claims : Cut.ClaimBuf M (M.getMem (Cut.sl V.R0 0x330)) (Cut.capIn v t)
      (v.bus.claims ++ Model.tableClaimsRust (v.evs.take t) ++ Cut.rowClaims v t j) k.bC ∧
    M.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (Cut.capIn v t)
  rg : r .x24 = BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take t) + j) ∧
    r .x19 = M.getMem (Cut.sl V.R0 0x330) + BitVec.ofNat 64 (48 * (Cut.lenT v.bus (v.evs.take t) + j) + 24) ∧
    r .x18 = BitVec.ofNat 64 (Model.globalColumnBasesRust.getD t 0 + j) ∧
    r .x25 = BitVec.ofNat 64 (nv v t - j) ∧
    r .x9 = M.getMem (r .x21 + 0x20#64) + BitVec.ofNat 64 (16 * j + 8)
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC) 8 (oc7 v t j)

end Rv64mc.ProofF.Walk

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.Cut.ClaimBuf.of_vec7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.ClaimBuf.of_vec7

/-- info: 'Rv64mc.ProofF.Walk.Cut.ClaimBuf.to_vec7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.ClaimBuf.to_vec7

/-- info: 'Rv64mc.ProofF.Walk.Cut.ClaimBuf.keep7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.ClaimBuf.keep7

/-- info: 'Rv64mc.ProofF.Walk.Cut.ClaimBuf.push7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.ClaimBuf.push7

/-- info: 'Rv64mc.ProofF.Walk.Cut.rowAt_move7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.rowAt_move7

/-- info: 'Rv64mc.ProofF.Walk.Cut.rows_move7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.rows_move7

/-- info: 'Rv64mc.ProofF.Walk.Cut.Md.keep7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.Md.keep7

/-- info: 'Rv64mc.ProofF.Walk.O7.out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.O7.out

/-- info: 'Rv64mc.ProofF.Walk.Ok.fix7_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.fix7_keep

/-- info: 'Rv64mc.ProofF.Walk.heapAt_disj7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_disj7

/-- info: 'Rv64mc.ProofF.Walk.heapAt_mem7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_mem7

/-- info: 'Rv64mc.ProofF.Walk.heapAt_blk7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_blk7

/-- info: 'Rv64mc.ProofF.Walk.heapAt_oc7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_oc7

/-- info: 'Rv64mc.ProofF.Walk.ocTables_oc7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ocTables_oc7

/-- info: 'Rv64mc.ProofF.Walk.Cut.zip_take_succ7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.zip_take_succ7

/-- info: 'Rv64mc.ProofF.Walk.Cut.tableClaims_succ7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.tableClaims_succ7

/-- info: 'Rv64mc.ProofF.Walk.Cut.rowClaims_succ7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.rowClaims_succ7

/-- info: 'Rv64mc.ProofF.Walk.Cut.rowClaims_length7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.rowClaims_length7

/-- info: 'Rv64mc.ProofF.Walk.Cut.tableClaims_length7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.tableClaims_length7

/-- info: 'Rv64mc.ProofF.Walk.Cut.claims_length7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.claims_length7

/-- info: 'Rv64mc.ProofF.Walk.Cut.tableClaimsCap_append7' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.tableClaimsCap_append7

/-- info: 'Rv64mc.ProofF.Walk.Cut.capT_succ7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.capT_succ7
