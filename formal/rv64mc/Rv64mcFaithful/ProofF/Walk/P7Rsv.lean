/-
  Rv64mcFaithful.ProofF.Walk.P7Rsv

  **The tables' reserve** (labels 700 to 708, then 654 to 660): from `R700`, the claims grown by
  `do_reserve_and_handle` to `Cut.capIn`, their buffer moved by the byte copy (the claims' points kept in their
  blocks); to value `0`'s clone (`S674`) with the new buffer for the old (`seg700`). The reserve's stop halts only
  without `Room`, bounded by `Cut.budget_own`.

  ## Main results

  * `Ok.notGrow7`, `growW_ws7`: the grow's write set
  * `ClaimBuf.grow7`, `heapAt_grow7`: the claims and the heap after the grow
  * `R700.charge7`, `R700.fin7`, `seg700`
-/

import Rv64mcFaithful.ProofF.Walk.P7Head
import Rv64mcFaithful.ProofF.Auto.SiteGrow
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FReserve

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Auto (AllocAtS GrowNew GrowHdrW)
open LeanVM.Protocol.Verifier (ColumnClaim)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The words a grow of the claims' header keeps** in the frame: every slot but the header's capacity and
pointer. -/
theorem Ok.notGrow7 (hO : Ok V L need) {lv own : List Hole} {Rg : Reg → Word} {M : MachineState}
    (hRg : Rg .x2 = V.sp) {o : Nat} (ho : o < 0x620) (h1 : o ≠ 808) (h2 : o ≠ 816) :
    ¬ GrowHdrW V.env lv own (V.sp + 808#64) Rg M (V.sp + BitVec.ofNat 64 o) := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have e := hO.sl_toNat ho
  have e0 : (V.sp + 808#64).toNat = V.sp.toNat + 808 := hO.sl_toNat (by decide)
  unfold GrowHdrW HeapW MayWriteH
  rw [hRg, e]
  rintro (h | h | h | ⟨h3, h4, -⟩)
  · omega
  · rcases h with h | h <;> have := congrArg BitVec.toNat h
    · rw [e, e0] at this; omega
    · rw [e, show (V.sp + 808#64 + 8).toNat = V.sp.toNat + 816 by bv_omega] at this; omega
  · omega
  · omega

/-- **A grow of the claims' header within `WS` over `O7`**, for blocks in use other than the freed buffer. -/
theorem growW_ws7 (hO : Ok V L need) {lv lvp own : List Hole} {Rg : Reg → Word} {M m1 : MachineState}
    (hRg : Rg .x2 = V.sp)
    (hk : ∀ a, ¬ GrowHdrW V.env lv own (V.sp + 808#64) Rg M a → m1.getMem a = M.getMem a)
    (hp : ∀ b ∈ lvp, b ∈ lv ∧ b ∉ own) : FrameW (WS V lvp (O7 V.sp)) M m1 := fun a ha => hk a fun hw => by
  have hfrn := hO.frn
  have e0 : (V.sp + 808#64).toNat = V.sp.toNat + 808 := hO.sl_toNat (by decide)
  unfold GrowHdrW HeapW MayWriteH at hw
  rw [hRg] at hw
  apply ha
  rcases hw with h | h | h | ⟨h1, h3, hp'⟩
  · exact .inl h
  · refine .inr (.inl ?_)
    unfold O7
    rcases h with rfl | rfl
    · rw [e0]; omega
    · rw [show (V.sp + 808#64 + 8).toNat = V.sp.toNat + 816 by bv_omega]; omega
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, _, hm⟩ => hp' ⟨b, (hp b hb).1, (hp b hb).2, hm⟩⟩))

/-- **The claims moved by a grow's byte copy**: the buffer at `Q` with capacity `nc` and its new block, each claim's
words copied from `P`, the claims' points kept in their blocks. -/
theorem ClaimBuf.grow7 {M m1 : MachineState} {P Q : Word} {c nc : Nat} {cs : List ColumnClaim}
    {ebs : List (List Hole)} (hle : cs.length ≤ c) (hpl : P.toNat + 48 * c < 2 ^ 64) (hel : ebs.length = cs.length)
    (hE : ∀ k (h : k < cs.length) (h' : k < ebs.length),
      ColumnClaimAtH M (P + BitVec.ofNat 64 (48 * k)) cs[k] ebs[k])
    (hp8 : c ≠ 0 → P.toNat % 8 = 0) (hq8 : Q.toNat % 8 = 0) (hcn : cs.length ≤ nc) (hnc : nc < 2 ^ 64)
    (hQn : Q.toNat + 48 * nc < 2 ^ 64) (hpos : 0 < nc) (hcq : c ≤ nc) (hcp : Copied M m1 P.toNat Q.toNat (48 * c))
    (hb : ∀ b ∈ ebs.flatten, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → m1.getMem y = M.getMem y) :
    Cut.ClaimBuf m1 Q nc cs (⟨Q.toNat, alignSize (48 * nc)⟩ :: ebs.flatten) := by
  refine ⟨[⟨Q.toNat, alignSize (48 * nc)⟩], ebs, hcn, hnc, by simp only [GenF.Layouts.ColumnClaim.byteSize]; omega,
    .inr ⟨by simp only [GenF.Layouts.ColumnClaim.byteSize]; omega, _, rfl, rfl, rfl⟩, hel, fun k hk hk' => ?_, rfl⟩
  simp only [GenF.Layouts.ColumnClaim.byteSize] at hE ⊢
  have hc0 : c ≠ 0 := by omega
  have ea : ∀ (x : Word) (a b : Nat), x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) :=
    fun x a b => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  refine (hE k hk hk').move (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    (fun j hj => ?_) fun b hb' y h1 h2 =>
      hb b (List.mem_flatten.2 ⟨_, List.getElem_mem hk', hb'⟩) y h1 h2
  rw [ea, ea]
  exact Rv64mc.ProofF.Layout.BuildLayout.FReserve.copied_at hcp (hp8 hc0) hq8 (by omega) (by omega) (by omega)
    (by omega)

/-- **The heap at a cut after a grow** of a buffer it holds: the new block for the old, the grow charged. -/
theorem heapAt_grow7 {M m1 : MachineState} {lv O E : List Hole} {cap ptr nc q : Nat} {g g' : LHeap}
    {τc oc oc' : Nat}
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (O ++ (oldBlocks cap ptr 48 ++ E)) 8 oc)
    (hbud : τc + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 8 + oc)
    (hN : GrowNew V.env g lv τc cap ptr nc 8 48 q g' m1) (hoc : oc + alignSize (48 * nc) ≤ oc')
    (hw : oc' ≤ walkOwnP V.bc V.pi V.pf) :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ (growLive lv cap ptr 48 q nc) m1
      (O ++ (⟨q, alignSize (48 * nc)⟩ :: E)) 8 oc' := by
  obtain ⟨hp, hf, hn, -, -⟩ := hH
  have hlv : ∀ b ∈ O ++ E, b ∈ lv := fun b hb => hp.symm.subset (by
    rcases List.mem_append.1 hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ hb)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb)))
  have hnb := hN.fresh
  have hlL : ∀ b ∈ V.live, b ∈ lv := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  refine ⟨?_, fun b hb => ?_, ?_, ⟨τc + alignSize (48 * nc), ⟨g', hN.mem, by simp, hN.top⟩, by omega⟩, hw⟩
  · have hm : (O ++ (⟨q, alignSize (48 * nc)⟩ :: E)) ++ V.live = O ++ ⟨q, alignSize (48 * nc)⟩ :: (E ++ V.live) := by
      simp
    rw [hm]
    refine List.Perm.trans ?_ List.perm_middle.symm
    unfold growLive
    by_cases hc : cap = 0
    · simp only [hc, ↓reduceIte, oldBlocks, List.nil_append] at hp ⊢
      exact hp.cons _ |>.trans (by simp)
    · simp only [hc, ↓reduceIte, oldBlocks] at hp ⊢
      have hob : (⟨ptr, alignSize (48 * cap)⟩ : Hole) ∈ lv := hp.symm.subset (by simp)
      have hne : (⟨q, alignSize (48 * nc)⟩ : Hole) ≠ ⟨ptr, alignSize (48 * cap)⟩ := fun e => hnb (e ▸ hob)
      rw [List.erase_cons_tail (by simpa using hne)]
      refine List.Perm.cons _ ?_
      have h1 := hp.erase ⟨ptr, alignSize (48 * cap)⟩
      have e : (O ++ ([⟨ptr, alignSize (48 * cap)⟩] ++ E) ++ V.live) =
          O ++ ⟨ptr, alignSize (48 * cap)⟩ :: (E ++ V.live) := by simp
      rw [e] at h1
      refine h1.trans ?_
      refine (List.perm_middle.erase _).trans ?_
      simp
  · rcases List.mem_append.1 hb with hb | hb
    · exact hf b (List.mem_append_left _ hb)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨fun h => hnb (hlL _ h), hN.lo, hN.hi, hN.al8⟩
      · exact hf b (List.mem_append_right _ (List.mem_append_right _ hb))
  · refine List.nodup_middle.2 (List.Nodup.cons (fun h => hnb (hlv _ h)) ?_)
    exact hn.sublist (List.Sublist.append_left (List.sublist_append_right _ _) _)

/-- **`S674` at value `0` after the reserve** (labels 706 to 708, 654 to 660): the grow's new block for the old
claims' buffer, the claims moved to it at `Cut.capIn`, the grow charged as `oc7`; `s8` reloaded, `s3` the first
claim's slot plus 24, `s1` value `0`'s second limb. -/
theorem R700.fin7 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t : Nat} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hR : R700 V v k t lv r M) {g : LHeap} {τc : Nat}
    (hbud : τc + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 8 + Cut.ocTables v.bus v.evs t 0)
    {Rg : Reg → Word} (hRg : Rg .x2 = V.sp) {m1 : MachineState}
    (hk : ∀ a, ¬ GrowHdrW V.env lv (oldBlocks (Cut.capT v.bus (v.evs.take t))
      (M.getMem (Cut.sl V.R0 0x330)).toNat 48) (V.sp + 808#64) Rg M a → m1.getMem a = M.getMem a)
    (hst : V.env.Static m1) (hcd : m1.code = M.code) {q : Nat} {g' : LHeap}
    (hN : GrowNew V.env g lv τc (Cut.capT v.bus (v.evs.take t)) (M.getMem (Cut.sl V.R0 0x330)).toNat
      (max (max (2 * Cut.capT v.bus (v.evs.take t)) (Cut.lenT v.bus (v.evs.take t) + nv v t)) 4) 8 48 q g' m1)
    (hc1 : memNat m1 (V.sp + 808#64).toNat =
      max (max (2 * Cut.capT v.bus (v.evs.take t)) (Cut.lenT v.bus (v.evs.take t) + nv v t)) 4)
    (hq1 : memNat m1 ((V.sp + 808#64).toNat + 8) = q)
    (hcp : Copied M m1 (M.getMem (Cut.sl V.R0 0x330)).toNat q (48 * Cut.capT v.bus (v.evs.take t)))
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (h21 : r' .x21 = r .x21) (h24 : r' .x24 = m1.getMem (V.sp + 824#64))
    (h19 : r' .x19 = m1.getMem (V.sp + 816#64) +
      (m1.getMem (V.sp + 824#64) <<< 5 + m1.getMem (V.sp + 824#64) <<< 4) + 24#64)
    (h18 : r' .x18 = r .x18) (h25 : r' .x25 = r .x25) (h9 : r' .x9 = r .x9 + 8#64) :
    ∃ k' lv', S674 V v k' t 0 lv' r' m1 := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  obtain ⟨ht, hc0, h21'⟩ := hR.idx
  obtain ⟨hroom, hlt, -⟩ := hR.room
  obtain ⟨g24, g25, g9, g18⟩ := hR.rg
  have ht' : t < v.evs.length := by rw [hR.fix.model.evsLen]; exact ht
  have e8 : Cut.sl V.R0 0x328 + 8#64 = Cut.sl V.R0 0x330 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  have e16 : Cut.sl V.R0 0x328 + 16#64 = Cut.sl V.R0 0x338 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  obtain ⟨c, hc, hcw, hlw, hB⟩ := Cut.ClaimBuf.of_vec7 hR.claims.1
  have ec : c = Cut.capT v.bus (v.evs.take t) := by
    have h := congrArg BitVec.toNat (hcw.symm.trans hR.claims.2)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hlt] at h
  subst ec
  rw [e8] at hB
  rw [e16, Cut.claims_length7 v (by rw [hR.fix.model.evsLen]) t] at hlw
  obtain ⟨buf, ebs, hle, -, hpl, hbuf, hel, hE, hbs⟩ := hB
  have hlenE := Cut.claims_length7 v (by rw [hR.fix.model.evsLen]) t
  have hold := Rv64mc.ProofF.Layout.BuildLayout.FReserve.bufH_old hbuf (by decide)
  generalize hnc : max (max (2 * Cut.capT v.bus (v.evs.take t)) (Cut.lenT v.bus (v.evs.take t) + nv v t)) 4 = nc
    at hN hc1
  have ecI : Cut.capIn v t = nc := by
    rw [← hnc]; unfold Cut.capIn; unfold nv at hroom; simp only [show ¬ _ ≤ _ from Nat.not_le.2 hroom, ↓reduceIte]
    rfl
  have hnv : 0 < nv v t := by omega
  have hH := hR.heap
  rw [hbs, hold] at hH
  have hHp := hH
  obtain ⟨hp, hfrs, hnd, -, -⟩ := hHp
  -- the blocks the grow keeps
  have hlvp : ∀ b ∈ k.toM ++ ebs.flatten ++ V.live, b ∈ lv ∧
      b ∉ oldBlocks (Cut.capT v.bus (v.evs.take t)) (M.getMem (Cut.sl V.R0 0x330)).toNat 48 := fun b hb => by
    refine ⟨hp.symm.subset ?_, fun ho => ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_append.1 hb with hb | hb
        · exact List.mem_append_left _ (List.mem_append_left _ hb)
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb))
      · exact List.mem_append_right _ hb
    · rcases List.mem_append.1 hb with hb | hb
      · have := List.nodup_append.1 hnd
        rcases List.mem_append.1 hb with hb | hb
        · exact this.2.2 b hb b (List.mem_append_left _ ho) rfl
        · exact (List.nodup_append.1 this.2.1).2.2 b ho b hb rfl
      · exact (hfrs b (List.mem_append_right _ (List.mem_append_left _ ho))).1 hb
  have hf := growW_ws7 hO hRg hk hlvp
  have hsl : ∀ o, o < 0x620 → o ≠ 808 → o ≠ 816 → m1.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) :=
    fun o ho h1 h3 => by rw [hO.sl_eq]; exact hk _ (hO.notGrow7 hRg ho h1 h3)
  have hF := hO.fix7_keep hR.fix hR.heap (fun b hb => List.mem_append_left _ hb) hf (fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ hb)
    · exact List.mem_append_right _ hb) h2 hst hcd
  have hBK : BK M m1 (k.toM ++ ebs.flatten) := bk7 hO hH hf
    (fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ (List.mem_append_right _ hb))
    (fun b hb => List.mem_append_left _ hb)
  -- the header's new words
  have e816 : (V.sp + 816#64).toNat = (V.sp + 808#64).toNat + 8 := by
    rw [hO.sl_toNat (by decide), hO.sl_toNat (by decide)]
  have hQ : (m1.getMem (Cut.sl V.R0 0x330)).toNat = q := by
    rw [hO.sl_eq, ← hq1, memNat_word e816]
  have hhi := hN.hi
  have hal := le_alignSize (48 * nc)
  have hnc4 : 4 ≤ nc := by omega
  have hncl : Cut.lenT v.bus (v.evs.take t) + nv v t ≤ nc := by omega
  have hncc : Cut.capT v.bus (v.evs.take t) ≤ nc := by omega
  have hcap : m1.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 nc := by
    apply BitVec.eq_of_toNat_eq
    rw [hO.sl_eq, ← memNat_word rfl, hc1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hp8 : Cut.capT v.bus (v.evs.take t) ≠ 0 → (M.getMem (Cut.sl V.R0 0x330)).toNat % 8 = 0 := fun h0 => by
    have := (hfrs ⟨(M.getMem (Cut.sl V.R0 0x330)).toNat, alignSize (48 * Cut.capT v.bus (v.evs.take t))⟩
      (List.mem_append_right _ (List.mem_append_left _ (by simp [oldBlocks, h0])))).2
    exact this.2.2
  have hCB := ClaimBuf.grow7 (m1 := m1) (Q := m1.getMem (Cut.sl V.R0 0x330)) (nc := nc) hle hpl hel hE hp8
    (by rw [hQ]; exact hN.al8) (by omega) (by omega) (by rw [hQ]; omega) (by omega) hncc (by rw [hQ]; exact hcp)
    fun b hb y h1 h3 => hBK y ⟨b, List.mem_append_right _ hb, h1, h3⟩
  rw [hQ] at hCB
  -- the row's word `s1` reads
  have e318 : Cut.sl V.R0 0x310 + 8#64 = Cut.sl V.R0 792 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  have hIn := rowIn7 (o := 32) hR.fix.md.evs.1 (t := t) ht' (by decide)
  rw [e318] at hIn
  obtain ⟨b, hb, hm⟩ := hIn
  have hIn' : InBlocks (k.toM ++ ebs.flatten)
      (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + 32#64) :=
    ⟨b, by simp only [Cut.Bk.toM, List.mem_append]; exact .inl (.inr hb), hm⟩
  have e48 : ∀ x : Word, x <<< 5 + x <<< 4 = x * 48#64 := fun x => BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega)
  have h824 : m1.getMem (V.sp + 824#64) = BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take t)) := by
    rw [← hO.sl_eq, hsl 0x338 (by decide) (by decide) (by decide)]; exact hlw
  have hle7 := Cut.ocTables_le hR.fix.model (t := t) (j := 1) (by omega) (by unfold nv at hnv; omega)
  have h1 := ocTables_oc7 v t 0
  simp only [Nat.zero_add] at h1
  have hrB : reserveB GenF.Layouts.ColumnClaim.byteSize (Cut.capT v.bus (v.evs.take t))
      (Cut.lenT v.bus (v.evs.take t)) (nv v t) = alignSize (48 * nc) := by
    rw [← hnc]; unfold reserveB; simp only [show ¬ _ ≤ _ from Nat.not_le.2 hroom, ↓reduceIte]
  refine ⟨{ k with bC := ⟨q, alignSize (48 * nc)⟩ :: ebs.flatten },
    growLive lv (Cut.capT v.bus (v.evs.take t)) (M.getMem (Cut.sl V.R0 0x330)).toNat 48 q nc,
    hF.bC7, ⟨ht, by rw [hsl 0xc0 (by decide) (by decide) (by decide)]; exact hc0,
      by rw [h21, hsl 0x318 (by decide) (by decide) (by decide)]; exact h21', hnv⟩,
    ⟨?_, by rw [ecI]; exact hcap⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    heapAt_grow7 (O := k.toM) hH hbud hN (by unfold oc7; omega) (by unfold oc7 at h1 ⊢; omega)⟩
  · have er0 : Cut.rowClaims v t 0 = [] := by simp [Cut.rowClaims]
    rw [ecI, er0, List.append_nil]; exact hCB
  · rw [h24, h824, Nat.add_zero]
  · rw [h19, h824, e48, BitVec.add_assoc, ← hO.sl_eq]
    refine congrArg (m1.getMem (Cut.sl V.R0 816) + ·) ?_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  · rw [h18, g18, Nat.add_zero]
  · rw [h25, g25, Nat.sub_zero]
  · rw [h9, g9, h21, h21', hBK _ hIn']

/-- **The reserve's charge**: `oc7` at value `0` is the tables' before `t` and the grown buffer, within `walk`'s
own buffers. -/
theorem R700.charge7 {v : Cut.V} {k : Cut.Bk} {t : Nat} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hR : R700 V v k t lv r M) (hn : 0 < nv v t) :
    Cut.ocTables v.bus v.evs t 0 + alignSize (48 * max (max (2 * Cut.capT v.bus (v.evs.take t))
      (Cut.lenT v.bus (v.evs.take t) + nv v t)) 4) = oc7 v t 0 ∧ oc7 v t 0 ≤ walkOwnP V.bc V.pi V.pf := by
  have h1 := ocTables_oc7 v t 0
  simp only [Nat.zero_add] at h1
  have hle7 := Cut.ocTables_le hR.fix.model (t := t) (j := 1) (by have := hR.idx.1; omega) (by unfold nv at hn; omega)
  have hrB : reserveB GenF.Layouts.ColumnClaim.byteSize (Cut.capT v.bus (v.evs.take t))
      (Cut.lenT v.bus (v.evs.take t)) (nv v t) = alignSize (48 * max (max (2 * Cut.capT v.bus (v.evs.take t))
        (Cut.lenT v.bus (v.evs.take t) + nv v t)) 4) := by
    unfold reserveB; simp only [show ¬ _ ≤ _ from Nat.not_le.2 hR.room.1, ↓reduceIte]
  unfold oc7 at h1 ⊢
  rw [hrB] at h1 ⊢
  omega

set_option rv_sym.heap true in
/-- **Labels 700 to 708, 654 to 660**: from `R700`, the reserve to value `0`'s clone, at the new claims' blocks. -/
theorem seg700 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t : Nat} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hR : R700 V v k t lv r M)
    (k674 : ∀ (k' : Cut.Bk) lv' r' M', S674 V v k' t 0 lv' r' M' → At V 1348 r' M') : At V 1400 r M := by
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hR.fix.md.fr
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hCx.win.after hfr.code
  have hae := hCx.hae
  obtain ⟨τc, ⟨g, hA, -, hτ⟩, hbud⟩ := hR.heap.budget
  obtain ⟨nR, hres, hnR⟩ := hO.callees.reserve
  obtain ⟨hroom, hlt, hnv⟩ := hR.room
  obtain ⟨g24, g25, -, -⟩ := hR.rg
  obtain ⟨c, hc, hcw, hlw, hB⟩ := Cut.ClaimBuf.of_vec7 hR.claims.1
  have ec : c = Cut.capT v.bus (v.evs.take t) := by
    have h := congrArg BitVec.toNat (hcw.symm.trans hR.claims.2)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hlt] at h
  subst ec
  have e8 : Cut.sl V.R0 0x328 + 8#64 = Cut.sl V.R0 0x330 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  rw [e8] at hB
  obtain ⟨buf, ebs, hle, -, -, hbuf, -, -, hbs⟩ := hB
  rw [Cut.claims_length7 v (by rw [hR.fix.model.evsLen]) t] at hle
  have hold := Rv64mc.ProofF.Layout.BuildLayout.FReserve.bufH_old hbuf (by decide)
  have hg := hres.siteHdr hae (g := g) (lv := lv) hτ (a := V.sp + 808#64) (cap := Cut.capT v.bus (v.evs.take t))
    (ptr := (M.getMem (Cut.sl V.R0 0x330)).toNat) (s := 48)
    (n := max (max (2 * Cut.capT v.bus (v.evs.take t)) (Cut.lenT v.bus (v.evs.take t) + nv v t)) 4) hold.symm
  have e808 : (V.sp + 808#64).toNat = V.sp.toNat + 808 := hO.sl_toNat (by decide)
  have e816 : (V.sp + 816#64).toNat = (V.sp + 808#64).toNat + 8 := by
    rw [hO.sl_toNat (by decide), e808]
  obtain ⟨hch, hchw⟩ := hR.charge7 (by omega)
  have hbl : ∀ b ∈ buf, b ∈ lv := fun b hb => hR.heap.perm.symm.subset
    (List.mem_append_left _ (List.mem_append_right _ (by rw [hbs]; exact List.mem_append_left _ hb)))
  unfold At Layout.Frame.At
  have hR' := h2
  rv_introT hR'
  rv_symTH hp stop [1348] through [1308] with [hL, hnR] using [hg]
  all_goals try exact hfr.static
  all_goals try exact AllocAtS.intro hA
  all_goals try exact .inl ⟨by rw [e808]; omega, by rw [e808]; omega⟩
  · refine ⟨rfl, ?_, ?_, rfl, ?_⟩
    · show memNat M (V.sp + 808#64).toNat = _
      rw [memNat_word rfl, ← hO.sl_eq, hR.claims.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    · show memNat M ((V.sp + 808#64).toNat + 8) = _
      rw [memNat_word e816, ← hO.sl_eq]
    · show max (max (2 * memNat M (V.sp + 808#64).toNat) ((r .x24).toNat + (r .x25).toNat)) 4 = _
      rw [memNat_word rfl, ← hO.sl_eq, hR.claims.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, g24, g25,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hnv]
  · -- the reserve's stop: `halt`, only without room
    rintro fr st r' m' ⟨h10, hnr⟩ hacc
    refine hO.hstop fr st r' m' ⟨h10, .inl fun hRm => ?_⟩ hacc
    -- Budget note: `do_reserve_and_handle` stops only without `Room` for the new buffer's
    -- `alignSize (48 nc)` above `τc`, which `Cut.budget_own` at `j = 8` (own `ocTables t 0`) bounds by `walkP`
    -- above the entry's `τ`: the grow is charged in `oc7 v t 0` (`reserveB`), within `walkOwnP` (`ocTables_le`).
    have hb := Cut.budget_own (own := Cut.ocTables v.bus v.evs t 0) hbud (by rw [hch]; exact hchw)
    exact hnr (by unfold Room at hRm ⊢; omega)
  · -- the reserve done: value `0`'s clone
    obtain ⟨q, g', hN, hc1, hq1, hcp⟩ := hret1_16
    rw [hold] at hret1_14
    obtain ⟨k', lv', hS⟩ := R700.fin7 hO hR hbud (Rg := _) rfl hret1_14 hret1_15 hret1_17 hN hc1 hq1 hcp
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x9 ..)
    exact k674 _ _ _ _ hS

/-- info: 'Rv64mc.ProofF.Walk.Ok.notGrow7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.notGrow7

/-- info: 'Rv64mc.ProofF.Walk.growW_ws7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.growW_ws7

/-- info: 'Rv64mc.ProofF.Walk.ClaimBuf.grow7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ClaimBuf.grow7

/-- info: 'Rv64mc.ProofF.Walk.heapAt_grow7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_grow7

/-- info: 'Rv64mc.ProofF.Walk.R700.fin7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.R700.fin7

/-- info: 'Rv64mc.ProofF.Walk.R700.charge7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.R700.charge7

/-- info: 'Rv64mc.ProofF.Walk.seg700' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg700

end Rv64mc.ProofF.Walk
