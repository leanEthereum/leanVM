/-
  Rv64mcFaithful.ProofF.Walk.P8CB

  **The public claims' loop, claim `n`'s push and `next`** (labels 784 to 806): from `S784c`, the claim's six words
  stored at the claims' slot `len` (the clone's header, the column, the value's limbs), the count stored (`P800c`),
  then the zip's `next` (800) on the public claims: to `C8` at claim `n + 1` while one is left, to `C8x` past the
  last.

  ## Main definitions

  * `ms8c`, `P800c`, `Z800c`

  ## Main results

  * `ms8c_keep`, `ms8c_get`, `e48_8c`, `perm8c`, `S784c.push8c`, `P800c.next8c`, `post8c`, `c8_next8c`
  * `seg8cB1`, `seg8cB2`, `seg8cB`
-/

import Rv64mcFaithful.ProofF.Walk.P8CCommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)
open Rv64mc.ProofF.Layout (InBlocks)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Claim `n`'s six stores** at `a` (labels 792 to 798): the clone's header words `w0`, `w1`, `w2`, the column `c`,
the value's limbs `v0`, `v1`. -/
def ms8c (M : MachineState) (a w0 w1 w2 c v0 v1 : Word) : MachineState :=
  (((((M.setMem a w0).setMem (a + 8#64) w1).setMem (a + 16#64) w2).setMem (a + 24#64) c).setMem (a + 32#64) v0).setMem
    (a + 40#64) v1

/-- The stores write the 48 bytes from `a` only. -/
theorem ms8c_keep {M : MachineState} {a w0 w1 w2 c v0 v1 y : Word} (ha : a.toNat + 48 ≤ 2 ^ 64)
    (hy : ¬ (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 48)) : (ms8c M a w0 w1 w2 c v0 v1).getMem y = M.getMem y := by
  have e : ∀ k : Nat, k < 48 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ k : Nat, k < 48 → y ≠ a + BitVec.ofNat 64 k := fun k hk h => by
    have := congrArg BitVec.toNat h; rw [e k hk] at this; omega
  unfold ms8c
  rw [MachineState.getMem_setMem_ne (ne 40 (by omega)), MachineState.getMem_setMem_ne (ne 32 (by omega)),
    MachineState.getMem_setMem_ne (ne 24 (by omega)), MachineState.getMem_setMem_ne (ne 16 (by omega)),
    MachineState.getMem_setMem_ne (ne 8 (by omega)),
    MachineState.getMem_setMem_ne (by simpa using ne 0 (by omega))]

/-- The stores' six words. -/
theorem ms8c_get {M : MachineState} {a w0 w1 w2 c v0 v1 : Word} (ha : a.toNat + 48 ≤ 2 ^ 64) (j : Nat) (hj : j < 6) :
    (ms8c M a w0 w1 w2 c v0 v1).getMem (a + BitVec.ofNat 64 (8 * j)) = [w0, w1, w2, c, v0, v1][j]! := by
  have e : ∀ k : Nat, k < 48 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ j k : Nat, j < 48 → k < 48 → j ≠ k → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k :=
    fun j k hj hk hjk h => by have := congrArg BitVec.toNat h; rw [e j hj, e k hk] at this; omega
  unfold ms8c
  interval_cases j <;> simp [MachineState.getMem_setMem_ne, ne]

/-- **Label 800**: claim `n` pushed, before `next`: `C8`'s frame, model, point and registers, the claims (`bQ` their
blocks) the first `n + 1` public claims' at `capTo` of their count, both pushes and clones charged. -/
structure P800c (V : Ent) (v : Cut.V) (k : Cut.Bk) (n : Nat) (bQ lv : List Hole) (r : Reg → Word)
    (M : MachineState) : Prop where
  fix : Fix8 V v k r M
  model : Cut.RunP V.bc V.pi V.pf v
  idx : n < 2
  slotReg : r .x23 = V.R0 .x10
  point : Cut.PubPt V.R0 M v k.bP ∧ r .x20 = M.getMem (Cut.sl V.R0 0x348) ∧
    r .x26 = BitVec.ofNat 64 v.m0p.variableCount ∧ (r .x24, r .x27) = Model.limbs v.pc ∧
    r .x21 = M.getMem (Cut.sl V.R0 0x58)
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) (cs8c v (n + 1)) bQ ∧
    M.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len8c v (n + 1)))
  transcript : Cut.Tr V.env V.pbs V.R0 M v.t6
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ bQ ++ k.bP) 8
    (Cut.ocPub v.bus v.evs v.m0p.variableCount (n + 1) (n + 1))

/-- The byte offset of claim `x` (48 bytes each), as the code's two shifts compute it. -/
theorem e48_8c (x : Nat) : BitVec.ofNat 64 x <<< 5 + BitVec.ofNat 64 x <<< 4 = BitVec.ofNat 64 (48 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The blocks after a push: the clone's block with the claims'. -/
theorem perm8c (T Q P : List Hole) (b : Hole) : (T ++ Q ++ P ++ [b]).Perm (T ++ (Q ++ [b]) ++ P) := by
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

/-- **Claim `n` pushed** (labels 784 to 799): its six stores at slot `|claims|` of the claims' buffer, inside the
buffer's block, the count stored at `sp + 0x338`; to `P800c` with the clone's block now the claims'. -/
theorem S784c.push8c (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ : List Hole} {b : Hole}
    {lv : List Hole} {r : Reg → Word} {M : MachineState} (hS : S784c V v k n bQ b lv r M) {a : Word}
    (ha : a = M.getMem (V.sp + 816#64) + (BitVec.ofNat 64 (len8c v n) <<< 5 + BitVec.ofNat 64 (len8c v n) <<< 4))
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h26 : r' .x26 = r .x26) (h27 : r' .x27 = r .x27) :
    (V.env.alloc.bottom ≤ a.toNat ∧ a.toNat + 48 ≤ V.env.alloc.top ∧ a.toNat % 8 = 0) ∧
    (∀ o, o + 8 ≤ 0x620 → o ≠ 824 →
      ((ms8c M a (M.getMem (V.sp + 888#64)) (M.getMem (V.sp + 896#64)) (M.getMem (V.sp + 904#64))
        (BitVec.ofNat 64 n) (r .x19) (r .x18)).setMem (V.sp + 824#64)
          (BitVec.ofNat 64 (len8c v n) + 1#64)).getMem (V.sp + BitVec.ofNat 64 o) =
        M.getMem (V.sp + BitVec.ofNat 64 o)) ∧
    P800c V v k n (bQ ++ [b]) lv r'
      ((ms8c M a (M.getMem (V.sp + 888#64)) (M.getMem (V.sp + 896#64)) (M.getMem (V.sp + 904#64))
        (BitVec.ofNat 64 n) (r .x19) (r .x18)).setMem (V.sp + 824#64) (BitVec.ofNat 64 (len8c v n) + 1#64)) := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have hm := hS.model
  have hn2 := hS.idx
  have hlen := hm.cs8c_length (n := n) (by omega)
  obtain ⟨hcv, hcw, hlt⟩ := hS.claims
  have hb60 := cap8c hm (by omega) hcv (m := len8c v n + 1) (by omega)
  obtain ⟨c, hc64, hc0, hl0, hB⟩ := Cut.ClaimBuf.of_vec8 hcv
  have ec : c = capTo (Cut.capT v.bus v.evs) (len8c v n + 1) := by
    have h := congrArg BitVec.toNat (hc0.symm.trans hcw)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt (by omega)] at h
  subst ec
  have e8 : Cut.sl V.R0 0x328 + 8#64 = V.sp + 816#64 := by rw [hO.sl_eq, BitVec.add_assoc]; rfl
  have e16 : Cut.sl V.R0 0x328 + 16#64 = V.sp + 824#64 := by rw [hO.sl_eq, BitVec.add_assoc]; rfl
  rw [e8] at hB
  obtain ⟨P, hP⟩ : ∃ P, M.getMem (V.sp + 816#64) = P := ⟨_, rfl⟩
  rw [hP] at hB ha
  rw [e48_8c] at ha
  have hB' := hB
  obtain ⟨buf, ebs, hle, -, hpl, hbf, -, -, hbs⟩ := hB'
  rw [hlen] at hle
  simp only [GenF.Layouts.ColumnClaim.byteSize] at hpl hbf
  rcases hbf with ⟨h0, -⟩ | ⟨-, bb, rfl, hba, hbsz⟩
  · omega
  have hal := le_alignSize (48 * capTo (Cut.capT v.bus v.evs) (len8c v n + 1))
  have hat : a.toNat = P.toNat + 48 * len8c v n := by rw [ha]; exact toNat_add_ofNat (by omega)
  -- the claims' block holds the slot
  have hown : ∀ x ∈ bQ, x ∈ k.toM ++ bQ ++ k.bP ++ [b] := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  have hbbQ : bb ∈ bQ := by rw [hbs]; simp
  obtain ⟨hbl, hbI⟩ := hS.heap.fresh bb (hown bb hbbQ)
  unfold InHeapB at hbI
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  set M1 := ms8c M a (M.getMem (V.sp + 888#64)) (M.getMem (V.sp + 896#64)) (M.getMem (V.sp + 904#64))
    (BitVec.ofNat 64 n) (r .x19) (r .x18) with hM1
  have ha48 : a.toNat + 48 ≤ 2 ^ 64 := by omega
  have e824 := esl 824 (by decide)
  have hfr0 : FrameW (fun y => a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 48) M M1 := fun y hy => ms8c_keep ha48 hy
  have hfr1 : FrameW (fun y => y = V.sp + 824#64) M1 (M1.setMem (V.sp + 824#64) (BitVec.ofNat 64 (len8c v n) + 1#64)) :=
    fun y hy => MachineState.getMem_setMem_ne hy
  have hfr2 : FrameW (fun y => (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 48) ∨ y = V.sp + 824#64) M
      (M1.setMem (V.sp + 824#64) (BitVec.ofNat 64 (len8c v n) + 1#64)) := fun y hy =>
    (hfr1 y fun h => hy (.inr h)).trans (hfr0 y fun h => hy (.inl h))
  -- the blocks: the slot inside `bb`, apart from every other block
  have hD := heapAt_disj8 hS.heap
  have hnd := hS.heap.nodup
  have hlvown : ∀ x ∈ k.toM ++ bQ ++ k.bP ++ [b], x ∈ lv := fun x hx => heapAt_mem8 hS.heap hx
  have hbbl := hlvown bb (hown bb hbbQ)
  have hslot : ∀ y : Word, a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 48 → bb.Mem y.toNat := fun y hy => by
    simp only [Hole.Mem, Hole.stop]; omega
  have hnb : ∀ x ∈ k.toM ++ bQ ++ k.bP ++ [b], x ≠ bb → ∀ y : Word, x.addr ≤ y.toNat → y.toNat < x.stop →
      ¬ ((a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 48) ∨ y = V.sp + 824#64) := fun x hx hne y h1 h3 => by
    have hi := (hS.heap.fresh x hx).2
    unfold InHeapB at hi
    rintro (hs | rfl)
    · exact hne (hD x (hlvown x hx) bb hbbl y.toNat ⟨h1, h3⟩ (hslot y hs))
    · simp only [Hole.stop] at h3; rw [e824] at h1 h3; omega
  have hndT : (k.toM ++ bQ).Nodup := (List.nodup_append.1 (List.nodup_append.1 hnd).1).1
  have hbbT : ∀ x ∈ k.toM, x ≠ bb := fun x hx => (List.nodup_append.1 hndT).2.2 x hx bb hbbQ
  have hbbP : ∀ x ∈ k.bP, x ≠ bb := fun x hx =>
    ((List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 bb (List.mem_append_right _ hbbQ) x hx).symm
  have hbbB : b ≠ bb := ((List.nodup_append.1 hnd).2.2 bb
    (List.mem_append_left _ (List.mem_append_right _ hbbQ)) b (List.mem_singleton_self _)).symm
  -- the new claim at the slot
  have hg : ∀ j, j < 6 → M1.getMem (a + BitVec.ofNat 64 (8 * j)) =
      [M.getMem (V.sp + 888#64), M.getMem (V.sp + 896#64), M.getMem (V.sp + 904#64), BitVec.ofNat 64 n, r .x19,
        r .x18][j]! := fun j hj => ms8c_get ha48 j hj
  have ea2 : ∀ i j : Nat, a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := fun i j => by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hcl : ColumnClaimAtH M1 a ⟨n, Cut.pubPoint v.m0p.variableCount v.pc, Cut.pubV8 V.pi v.pc n⟩ [b] := by
    refine ⟨?_, show n < 2 ^ 64 by omega, ?_, ?_, ?_⟩
    · refine EVecAtH.move hS.clone (fun o ho => ?_) fun x hx y h1 h3 => hfr0 y fun hs => ?_
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
        rw [ea2, hO.sl_eq, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        rcases ho with rfl | rfl | rfl
        · exact hg 0 (by decide)
        · exact hg 1 (by decide)
        · exact hg 2 (by decide)
      · rw [List.mem_singleton] at hx
        subst hx
        exact hbbB (hD _ (hlvown _ (List.mem_append_right _ (List.mem_singleton_self _))) bb hbbl y.toNat ⟨h1, h3⟩
          (hslot y hs))
    · exact hg 3 (by decide)
    · rw [ea2]; exact (hg 4 (by decide)).trans (congrArg Prod.fst hS.rg.2.1)
    · rw [ea2]; exact (hg 5 (by decide)).trans (congrArg Prod.snd hS.rg.2.1)
  -- the claims one longer
  have hDQ : ∀ x ∈ bQ, ∀ x' ∈ bQ, ∀ y : Nat, x.Mem y → x'.Mem y → x = x' := fun x hx x' hx' =>
    hD x (hlvown x (hown x hx)) x' (hlvown x' (hown x' hx'))
  have hndQ : bQ.Nodup := (List.nodup_append.1 hndT).2.1
  have hcl' : ColumnClaimAtH M1 (P + BitVec.ofNat 64 (48 * (cs8c v n).length))
      ⟨n, Cut.pubPoint v.m0p.variableCount v.pc, Cut.pubV8 V.pi v.pc n⟩ [b] := by
    rw [hlen, ← ha]; exact hcl
  have hpush := hB.push8 (by rw [hlen]; omega) (fun y hy => hfr0 y (by rw [hat, ← hlen]; exact hy)) hDQ hndQ hcl'
  have ecs : cs8c v (n + 1) = cs8c v n ++ [⟨n, Cut.pubPoint v.m0p.variableCount v.pc, Cut.pubV8 V.pi v.pc n⟩] := by
    show _ ++ v.pcs.take (n + 1) = (_ ++ v.pcs.take n) ++ _
    rw [hm.pcs_take8 hn2]; simp only [List.append_assoc]
  rw [← ecs] at hpush
  have hBK : BK M1 (M1.setMem (V.sp + 824#64) (BitVec.ofNat 64 (len8c v n) + 1#64)) (bQ ++ [b]) :=
    fun y ⟨x, hx, hmx⟩ => hfr1 y fun h => by
      have hi := (hS.heap.fresh x (by
        rcases List.mem_append.1 hx with hx | hx
        · exact hown x hx
        · exact List.mem_append_right _ hx)).2
      unfold InHeapB at hi
      simp only [Hole.Mem, Hole.stop] at hmx
      rw [h, e824] at hmx
      omega
  set M2 := M1.setMem (V.sp + 824#64) (BitVec.ofNat 64 (len8c v n) + 1#64) with hM2
  -- the frame's words
  have nW : ∀ o, o + 8 ≤ 0x620 → o ≠ 824 →
      ¬ ((a.toNat ≤ (V.sp + BitVec.ofNat 64 o).toNat ∧ (V.sp + BitVec.ofNat 64 o).toNat < a.toNat + 48) ∨
        V.sp + BitVec.ofNat 64 o = V.sp + 824#64) := fun o h1 h3 => by
    rintro (h | h)
    · rw [esl o (by omega)] at h; omega
    · exact hO.sl_ne (by omega) (by decide) h3 h
  have kw : ∀ o, o + 8 ≤ 0x620 → o ≠ 824 →
      M2.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) := fun o h1 h3 =>
    hfr2 _ (nW o h1 h3)
  -- the heap
  have hH1 := heapAt_blk8 hS.heap hfr0 fun y hy => ⟨bb, hown bb hbbQ, hslot y hy⟩
  have hH2 := heapAt_stk hH1 hfr1 fun y hy => by rw [hy, e824]; omega
  have hH3 := heapAt_perm6 hH2 (perm8c k.toM bQ k.bP b)
  -- `Fix8`
  have hfw : FrameW (WS V (k.toM ++ V.live) (fun y => V.sp.toNat + 824 ≤ y.toNat ∧ y.toNat < V.sp.toNat + 832))
      M M2 := fun y hy => hfr2 y fun hs => by
    rcases hs with hs | rfl
    · refine hy (.inr (.inr (.inr ⟨by omega, by omega, ?_⟩)))
      rintro ⟨x, hx, -, hmx⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hbbT x hx (hD x (hlvown x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
          bb hbbl _ hmx (hslot y hs))
      · exact hbl ((hD x (heapAt_sub hS.heap x hx) bb hbbl _ hmx (hslot y hs)) ▸ hx)
    · exact hy (.inr (.inl ⟨by rw [e824], by rw [e824]; omega⟩))
  have hst : V.env.Static M2 := V.env.static_setMem_stack
    (V.env.static_frameW hS.fix.md.fr.static hfr0 fun y hy => .inl (by omega)) (by rw [e824]; omega)
  have hcd : M2.code = M.code := by simp only [hM2, hM1, ms8c, MachineState.code_setMem]
  have hF := hO.fix8_keep hS.fix hS.heap
    (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))) hfw
    (fun y hy => by unfold O8; omega) (fun x hx => hx) h2 hst hcd
  obtain ⟨⟨hpt, hpc, hpc0⟩, g20, g26, g2427, g21⟩ := hS.point
  refine ⟨kw, hF, hm, hn2, h23.trans hS.slotReg, ⟨⟨?_, ?_, ?_⟩, ?_, h26.trans g26, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, hH3⟩
  -- the point
  · refine EVecAtH.keep hpt hfr2 ⟨?_, ?_, ?_⟩ fun x hx y h1 h3 => hnb x
      (List.mem_append_left _ (List.mem_append_right _ hx)) (hbbP x hx) y h1 h3
    all_goals rw [hO.sl_eq, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact nW _ (by decide) (by decide)
  · rw [hO.sl_eq, kw 832 (by decide) (by decide), ← hO.sl_eq]; exact hpc
  · rw [hO.sl_eq, hO.sl_eq, kw 192 (by decide) (by decide), kw 840 (by decide) (by decide), ← hO.sl_eq,
      ← hO.sl_eq]; exact hpc0
  · rw [h20, g20, hO.sl_eq, kw 840 (by decide) (by decide)]
  · rw [h24, h27]; exact g2427
  · rw [h21, g21, hO.sl_eq, kw 88 (by decide) (by decide)]
  -- the claims
  · refine Cut.ClaimBuf.to_vec8 (hpush.keep8 hBK) ?_ ?_ ?_
    · rw [hO.sl_eq, kw 808 (by decide) (by decide), ← hO.sl_eq]; exact hc0
    · rw [e8, kw 816 (by decide) (by decide)]; exact hP
    · rw [e16, hM2, MachineState.getMem_setMem_eq, hm.cs8c_length (by omega)]
      exact (BitVec.ofNat_add _ 1).symm
  · rw [hO.sl_eq, kw 808 (by decide) (by decide), ← hO.sl_eq]; exact hc0
  -- the transcript
  · exact hO.tr_ws (fun y hy => by omega)
      (fun y hy => by simp only [GenF.Layouts.Transcript.byteSize]; omega) hS.transcript hfw
      (fun x hx => List.mem_append_right _ hx)

/-- **`P800c` past `next`** (labels 800 to 803): `next` writes its item and the zip's two starts only. -/
theorem P800c.next8c (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hP : P800c V v k n bQ lv r M) {m2 : MachineState}
    (hf : FrameW (StackW V.env V.sp (Zo8 V.sp)) M m2) (hst : V.env.Static m2) (hcd : m2.code = M.code)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h26 : r' .x26 = r .x26) (h27 : r' .x27 = r .x27) :
    P800c V v k n bQ lv r' m2 := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have hW : FrameW (WS V lv (Zo8 V.sp)) M m2 := fun y hy => hf y fun h => hy (by
    rcases h with h | h
    · exact .inl h
    · exact .inr (.inl h))
  have hlvp : ∀ x ∈ k.toM ++ V.live, x ∈ lv := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact heapAt_mem8 hP.heap (List.mem_append_left _ (List.mem_append_left _ hx))
    · exact heapAt_sub hP.heap x hx
  have hF := hO.fix8_keep hP.fix hP.heap (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)) hW
    (fun y hy => by unfold Zo8 at hy; unfold O8; omega) hlvp h2 hst hcd
  have nS : ∀ o, o + 8 ≤ 0x620 → (o + 8 ≤ 0x358 ∨ (0x378 ≤ o ∧ o + 8 ≤ 0x418) ∨ (0x420 ≤ o ∧ o + 8 ≤ 0x438) ∨
      0x440 ≤ o) → ¬ StackW V.env V.sp (Zo8 V.sp) (V.sp + BitVec.ofNat 64 o) := fun o h1 h3 h => by
    unfold StackW Zo8 at h; rw [esl o (by omega)] at h; omega
  have kz : ∀ o, o + 8 ≤ 0x620 → (o + 8 ≤ 0x358 ∨ (0x378 ≤ o ∧ o + 8 ≤ 0x418) ∨ (0x420 ≤ o ∧ o + 8 ≤ 0x438) ∨
      0x440 ≤ o) → m2.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) := fun o h1 h3 =>
    hf _ (nS o h1 h3)
  have nB : ∀ x ∈ k.toM ++ bQ ++ k.bP, ∀ y : Word, x.addr ≤ y.toNat → y.toNat < x.addr + x.size →
      ¬ StackW V.env V.sp (Zo8 V.sp) y := fun x hx y h1 h3 h => by
    have hi := (hP.heap.fresh x hx).2
    unfold InHeapB at hi
    unfold StackW Zo8 at h
    omega
  obtain ⟨⟨hpt, hpc, hpc0⟩, g20, g26, g2427, g21⟩ := hP.point
  obtain ⟨hcl, hcw⟩ := hP.claims
  refine ⟨hF, hP.model, hP.idx, h23.trans hP.slotReg, ⟨⟨?_, ?_, ?_⟩, ?_, h26.trans g26, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine EVecAtH.keep hpt hf ⟨?_, ?_, ?_⟩ fun x hx y h1 h3 => nB x (List.mem_append_right _ hx) y h1 h3
    all_goals rw [hO.sl_eq, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact nS _ (by decide) (by decide)
  · rw [hO.sl_eq, kz 832 (by decide) (by decide), ← hO.sl_eq]; exact hpc
  · rw [hO.sl_eq, hO.sl_eq, kz 192 (by decide) (by decide), kz 840 (by decide) (by decide), ← hO.sl_eq,
      ← hO.sl_eq]; exact hpc0
  · rw [h20, g20, hO.sl_eq, kz 840 (by decide) (by decide)]
  · rw [h24, h27]; exact g2427
  · rw [h21, g21, hO.sl_eq, kz 88 (by decide) (by decide)]
  · rw [hO.sl_eq] at hcl ⊢
    refine claims_keep8 hcl (kz 808 (by decide) (by decide)) ?_ ?_ fun y ⟨x, hx, hm⟩ => hf y (nB x
      (List.mem_append_left _ (List.mem_append_right _ hx)) y hm.1 hm.2)
    · rw [BitVec.add_assoc]; exact kz 816 (by decide) (by decide)
    · rw [BitVec.add_assoc]; exact kz 824 (by decide) (by decide)
  · rw [hO.sl_eq, kz 808 (by decide) (by decide), ← hO.sl_eq]; exact hcw
  · exact hO.tr_ws (fun y hy => by unfold Zo8 at hy; omega)
      (fun y hy => by unfold Zo8 at hy; simp only [GenF.Layouts.Transcript.byteSize]; omega) hP.transcript hW
      (fun x hx => hlvp x (List.mem_append_right _ hx))
  · exact heapAt_stk hP.heap hf fun y hy => by unfold StackW Zo8 at hy; omega

/-- **`next`'s result** on the zip past claim `n` (`ZipNextPost` at `a0 = sp + 0x358`, `a1 = sp + 0x418`, as the
executor leaves it): after claim `0`, `Some (1, (word 1, word 3))`, both starts advanced; after claim `1`, `None`. -/
theorem post8c {Mz m' : MachineState} {sp : Word} {n : Nat} (hn : n < 2) {w1 w3 : Word}
    (z0 : Mz.getMem (sp + 1048#64) = BitVec.ofNat 64 (n + 1)) (z1 : Mz.getMem (sp + 1056#64) = 2#64)
    (z3 : Mz.getMem (sp + 1072#64) = 1#64) (z4 : Mz.getMem (sp + 1080#64) = BitVec.ofNat 64 (n + 1))
    (z5 : Mz.getMem (sp + 1088#64) = 2#64) (z8 : Mz.getMem (sp + 1112#64) = w1)
    (z9 : Mz.getMem (sp + 1120#64) = w3)
    (h : if Mz.getMem (sp + 1048#64) = Mz.getMem (sp + 1048#64 + 8#64) then
        m'.getMem (sp + 856#64) = 0#64 ∧ m'.getMem (sp + 1048#64) = Mz.getMem (sp + 1048#64) ∧
          m'.getMem (sp + 1048#64 + 32#64) = Mz.getMem (sp + 1048#64 + 32#64)
      else if Mz.getMem (sp + 1048#64 + 32#64) = Mz.getMem (sp + 1048#64 + 40#64) then
        m'.getMem (sp + 856#64) = 0#64 ∧ m'.getMem (sp + 1048#64) = Mz.getMem (sp + 1048#64) + 1#64 ∧
          m'.getMem (sp + 1048#64 + 32#64) = Mz.getMem (sp + 1048#64 + 32#64)
      else
        m'.getMem (sp + 856#64) = 1#64 ∧
          m'.getMem (sp + 856#64 + 8#64) = Mz.getMem
            (sp + 1048#64 + BitVec.ofNat 64 (16 + 8 * (Mz.getMem (sp + 1048#64)).toNat)) ∧
          m'.getMem (sp + 856#64 + 16#64) = Mz.getMem
            (sp + 1048#64 + BitVec.ofNat 64 (48 + 16 * (Mz.getMem (sp + 1048#64 + 32#64)).toNat)) ∧
          m'.getMem (sp + 856#64 + 24#64) = Mz.getMem
            (sp + 1048#64 + BitVec.ofNat 64 (56 + 16 * (Mz.getMem (sp + 1048#64 + 32#64)).toNat)) ∧
          m'.getMem (sp + 1048#64) = Mz.getMem (sp + 1048#64) + 1#64 ∧
          m'.getMem (sp + 1048#64 + 32#64) = Mz.getMem (sp + 1048#64 + 32#64) + 1#64) :
    (n = 0 → m'.getMem (sp + 856#64) = 1#64 ∧ m'.getMem (sp + 864#64) = 1#64 ∧ m'.getMem (sp + 872#64) = w1 ∧
      m'.getMem (sp + 880#64) = w3 ∧ m'.getMem (sp + 1048#64) = 2#64 ∧ m'.getMem (sp + 1080#64) = 2#64) ∧
    (n = 1 → m'.getMem (sp + 856#64) = 0#64) := by
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · simp only [Nat.zero_add] at z0 z4
    simp only [BitVec.add_assoc, BitVec.reduceAdd, z0, z1, z4, z5, BitVec.reduceEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd] at h
    refine ⟨fun _ => ?_, fun h' => absurd h' (by decide)⟩
    obtain ⟨h0, h8, h16, h24, hz, hz2⟩ := h
    exact ⟨h0, h8.trans z3, h16.trans z8, h24.trans z9, hz, hz2⟩
  · simp only [Nat.reduceAdd] at z0 z4
    simp only [z0, z1, BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte] at h
    exact ⟨fun h' => absurd h' (by decide), fun _ => h.1⟩

/-- **Past `next`** (labels 804 to 806): after claim `0`, `next`'s `Some` and `C8` at claim `1`; after claim `1`,
`None` and `C8x` with the claims' blocks `bQ`. -/
theorem c8_next8c (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ lv : List Hole} {r : Reg → Word}
    {Mz : MachineState} (hP : P800c V v k n bQ lv r Mz)
    (z0 : Mz.getMem (V.sp + 1048#64) = BitVec.ofNat 64 (n + 1)) (z1 : Mz.getMem (V.sp + 1056#64) = 2#64)
    (z2 : Mz.getMem (V.sp + 1064#64) = 0#64) (z3 : Mz.getMem (V.sp + 1072#64) = 1#64)
    (z4 : Mz.getMem (V.sp + 1080#64) = BitVec.ofNat 64 (n + 1)) (z5 : Mz.getMem (V.sp + 1088#64) = 2#64)
    (z6 : Mz.getMem (V.sp + 1096#64) = Cut.pw V.pi 0) (z7 : Mz.getMem (V.sp + 1104#64) = Cut.pw V.pi 2)
    (z8 : Mz.getMem (V.sp + 1112#64) = Cut.pw V.pi 1) (z9 : Mz.getMem (V.sp + 1120#64) = Cut.pw V.pi 3)
    {m1 : MachineState} (hf : FrameW (StackW V.env V.sp (Zo8 V.sp)) Mz m1) (hst : V.env.Static m1)
    (hcd : m1.code = Mz.code)
    (hpost : if Mz.getMem (V.sp + 1048#64) = Mz.getMem (V.sp + 1048#64 + 8#64) then
        m1.getMem (V.sp + 856#64) = 0#64 ∧ m1.getMem (V.sp + 1048#64) = Mz.getMem (V.sp + 1048#64) ∧
          m1.getMem (V.sp + 1048#64 + 32#64) = Mz.getMem (V.sp + 1048#64 + 32#64)
      else if Mz.getMem (V.sp + 1048#64 + 32#64) = Mz.getMem (V.sp + 1048#64 + 40#64) then
        m1.getMem (V.sp + 856#64) = 0#64 ∧ m1.getMem (V.sp + 1048#64) = Mz.getMem (V.sp + 1048#64) + 1#64 ∧
          m1.getMem (V.sp + 1048#64 + 32#64) = Mz.getMem (V.sp + 1048#64 + 32#64)
      else
        m1.getMem (V.sp + 856#64) = 1#64 ∧
          m1.getMem (V.sp + 856#64 + 8#64) = Mz.getMem
            (V.sp + 1048#64 + BitVec.ofNat 64 (16 + 8 * (Mz.getMem (V.sp + 1048#64)).toNat)) ∧
          m1.getMem (V.sp + 856#64 + 16#64) = Mz.getMem
            (V.sp + 1048#64 + BitVec.ofNat 64 (48 + 16 * (Mz.getMem (V.sp + 1048#64 + 32#64)).toNat)) ∧
          m1.getMem (V.sp + 856#64 + 24#64) = Mz.getMem
            (V.sp + 1048#64 + BitVec.ofNat 64 (56 + 16 * (Mz.getMem (V.sp + 1048#64 + 32#64)).toNat)) ∧
          m1.getMem (V.sp + 1048#64) = Mz.getMem (V.sp + 1048#64) + 1#64 ∧
          m1.getMem (V.sp + 1048#64 + 32#64) = Mz.getMem (V.sp + 1048#64 + 32#64) + 1#64)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h26 : r' .x26 = r .x26) (h27 : r' .x27 = r .x27) :
    (n = 0 → m1.getMem (V.sp + 856#64) ≠ 0#64 ∧ V.on Cut.C8 lv r' m1 v k (n + 1) bQ) ∧
    (n = 1 → m1.getMem (V.sp + 856#64) = 0#64 ∧ V.on Cut.C8x lv r' m1 v { k with bC := bQ }) := by
  have hfrn := hO.frn
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have hP' := hP.next8c hO hf hst hcd h2 h20 h21 h23 h24 h26 h27
  have hpo := post8c hP.idx z0 z1 z3 z4 z5 z8 z9 hpost
  have kz : ∀ o, o + 8 ≤ 0x620 → (0x378 ≤ o ∧ o + 8 ≤ 0x418 ∨ 0x420 ≤ o ∧ o + 8 ≤ 0x438 ∨ 0x440 ≤ o) →
      m1.getMem (V.sp + BitVec.ofNat 64 o) = Mz.getMem (V.sp + BitVec.ofNat 64 o) := fun o h1 h3 =>
    hf _ fun h => by unfold StackW Zo8 at h; rw [esl o (by omega)] at h; omega
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · subst hn
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hpo.1 rfl
    refine ⟨by rw [p0]; decide, hP'.fix.md, hP'.fix.root, hP'.model, by decide, hP'.slotReg, hP'.fix.ood, hP'.point,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hP'.claims, hP'.transcript, hP'.heap⟩
    · rw [hO.sl_eq]; exact p4
    · rw [hO.sl_eq, kz 1056 (by decide) (by decide)]; exact z1
    · rw [hO.sl_eq, kz 1064 (by decide) (by decide)]; exact z2
    · rw [hO.sl_eq, kz 1072 (by decide) (by decide)]; exact z3
    · rw [hO.sl_eq]; exact p5
    · rw [hO.sl_eq, kz 1088 (by decide) (by decide)]; exact z5
    · rw [hO.sl_eq, kz 1096 (by decide) (by decide)]; exact z6
    · rw [hO.sl_eq, kz 1104 (by decide) (by decide)]; exact z7
    · rw [hO.sl_eq, kz 1112 (by decide) (by decide)]; exact z8
    · rw [hO.sl_eq, kz 1120 (by decide) (by decide)]; exact z9
    · rw [hO.sl_eq]; exact p0
    · rw [hO.sl_eq]; exact p1
    · rw [hO.sl_eq]; exact p2
    · rw [hO.sl_eq]; exact p3
  · subst hn
    refine ⟨hpo.2 rfl, ?_⟩
    have hF := hP'.fix.bk8 bQ k.bP
    have hcl := hP'.claims.1
    unfold cs8c at hcl
    rw [List.take_of_length_le hP'.model.pcs_length8.le] at hcl
    exact ⟨hF.md, hF.root, hP'.model, hF.ood, hP'.point.1, ⟨hcl, hP'.claims.2⟩, hP'.point.2.2.2.2,
      hP'.transcript, hP'.heap⟩

-- The symbolic run with the six heap stores and `next`'s call; `ZipNextPost`'s unfolded `if` over the stores nests
-- deeper than the default recursion depth.
/-- **The zip's words at label 800** past claim `n`, from `sp`: `next`'s two indices and lengths, and the public
input's four words it reads. -/
structure Z800c (V : Ent) (n : Nat) (M : MachineState) : Prop where
  z0 : M.getMem (V.sp + 1048#64) = BitVec.ofNat 64 (n + 1)
  z1 : M.getMem (V.sp + 1056#64) = 2#64
  z2 : M.getMem (V.sp + 1064#64) = 0#64
  z3 : M.getMem (V.sp + 1072#64) = 1#64
  z4 : M.getMem (V.sp + 1080#64) = BitVec.ofNat 64 (n + 1)
  z5 : M.getMem (V.sp + 1088#64) = 2#64
  z6 : M.getMem (V.sp + 1096#64) = Cut.pw V.pi 0
  z7 : M.getMem (V.sp + 1104#64) = Cut.pw V.pi 2
  z8 : M.getMem (V.sp + 1112#64) = Cut.pw V.pi 1
  z9 : M.getMem (V.sp + 1120#64) = Cut.pw V.pi 3

set_option rv_sym.heap true in
/-- **Labels 784 to 799**: from `S784c`, claim `n`'s six words and the count stored; to `P800c` at label 800 with
the zip's words. -/
theorem seg8cB1 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ : List Hole} {b : Hole}
    {lv : List Hole} {r : Reg → Word} {M : MachineState} (hS : S784c V v k n bQ b lv r M)
    (k800 : ∀ r' M', r' .x2 = V.sp → P800c V v k n (bQ ++ [b]) lv r' M' → Z800c V n M' → At V 1600 r' M') :
    At V 1568 r M := by
  have hfr := hS.fix.md.fr
  have hp := hO.fx.ctx.hp
  have hfrn := hO.frn
  have hly := V.env.layout
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  obtain ⟨⟨hlo, hhi, hal8⟩, kw, -⟩ := hS.push8c hO rfl (r' := r) h2 rfl rfl rfl rfl rfl rfl
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := hS.zip
  rw [hO.sl_eq] at z0 z1 z2 z3 z4 z5 z6 z7 z8 z9
  have hZ := Z800c.mk ((kw 1048 (by decide) (by decide)).trans z0) ((kw 1056 (by decide) (by decide)).trans z1)
    ((kw 1064 (by decide) (by decide)).trans z2) ((kw 1072 (by decide) (by decide)).trans z3)
    ((kw 1080 (by decide) (by decide)).trans z4) ((kw 1088 (by decide) (by decide)).trans z5)
    ((kw 1096 (by decide) (by decide)).trans z6) ((kw 1104 (by decide) (by decide)).trans z7)
    ((kw 1112 (by decide) (by decide)).trans z8) ((kw 1120 (by decide) (by decide)).trans z9) (V := V)
  clear kw
  have hkey : ∀ x : Word, (x = M.getMem (V.sp + 816#64) + (BitVec.ofNat 64 (len8c v n) <<< 5 +
      BitVec.ofNat 64 (len8c v n) <<< 4) ∨ ∃ o, o + 8 ≤ 48 ∧ o % 8 = 0 ∧ x = M.getMem (V.sp + 816#64) +
        (BitVec.ofNat 64 (len8c v n) <<< 5 + BitVec.ofNat 64 (len8c v n) <<< 4) + BitVec.ofNat 64 o) →
      inWindow x 8 = true ∧ x.toNat % 8 = 0 ∧ ∀ m' : MachineState, m'.code = M.code → noCodeAt m' x 8 = true := by
    intro x hx
    have e : x.toNat + 8 ≤ (M.getMem (V.sp + 816#64) + (BitVec.ofNat 64 (len8c v n) <<< 5 +
        BitVec.ofNat 64 (len8c v n) <<< 4)).toNat + 48 ∧ (M.getMem (V.sp + 816#64) +
        (BitVec.ofNat 64 (len8c v n) <<< 5 + BitVec.ofNat 64 (len8c v n) <<< 4)).toNat ≤ x.toNat ∧ x.toNat % 8 = 0 := by
      rcases hx with rfl | ⟨o, h1, h3, rfl⟩
      · omega
      · rw [toNat_add_ofNat (by omega)]; omega
    have hw : inWindow x 8 = true := hWs.heap (by omega) (by omega)
    exact ⟨hw, e.2.2, fun m' hc => (hWs.after hc).noCodeAt hw (by decide)⟩
  unfold At Layout.Frame.At
  have hR := And.intro h2 hS.rg
  rv_introT hR
  rv_symTH hp stop [1600]
  exact k800 _ _ (Tactic.rf_get_x2 ..) (hS.push8c hO rfl (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..)
    (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x27 ..)).2.2 hZ

set_option rv_sym.heap true in
/-- **Labels 800 to 806**: from `P800c`, `next`; to `C8` at claim `n + 1` (label 756) or, past the last claim, to
`C8x` (label 840). -/
theorem seg8cB2 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hP : P800c V v k n bQ lv r M) (hZ : Z800c V n M) (h2 : r .x2 = V.sp)
    (hK : n + 1 < 2 → K8 V v (n + 1)) (hX : n + 1 = 2 → K8x V v) : At V 1600 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nZ, hzc, hnZ⟩ := hO.callees.next
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have hn2 := hP.idx
  have hWsp : WindowsH V.env V.sp M := (hO.fx.ctx.win.after hP.fix.md.fr.code).callee (by omega)
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := hZ
  unfold At Layout.Frame.At
  have hR := h2
  rv_introT hR
  rv_symTH hp stop [1512, 1680] with [hL, hnZ] using [hzc]
  · exact hP.fix.md.fr.static
  · exact hO.readOk (o := 1048) (n := 80) (by decide) (by decide)
  all_goals try (simp only [y0, y1, y4, y5, BitVec.toNat_ofNat]; omega)
  all_goals
    have hf' : FrameW (StackW V.env V.sp (Zo8 V.sp)) M m1 := fun a ha => hret1_14 a fun h => ha (by
      unfold StackW Helpers.ZipNextOut at h
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, Tactic.rf_get_x11] at h
      unfold StackW Zo8
      rw [esl 856 (by decide), esl 1048 (by decide)] at h
      omega)
    have hpo := post8c hn2 y0 y1 y3 y4 y5 y8 y9 hret1_16
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact hK (by decide) k bQ lv _ _ ((c8_next8c hO hP y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 hf' hret1_15 hret1_17 hret1_16
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)).1 rfl).2
  · exact absurd (hpo.2 rfl) hc
  · exact absurd (hc.symm.trans (hpo.1 rfl).1) (by decide)
  · exact hX rfl { k with bC := bQ } lv _ _ ((c8_next8c hO hP y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 hf' hret1_15 hret1_17
      hret1_16 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)).2 rfl).2

/-- **Labels 784 to 806**: `seg8cB1`, then `seg8cB2`. -/
theorem seg8cB (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {n : Nat} {bQ : List Hole} {b : Hole}
    {lv : List Hole} {r : Reg → Word} {M : MachineState} (hS : S784c V v k n bQ b lv r M)
    (hK : n + 1 < 2 → K8 V v (n + 1)) (hX : n + 1 = 2 → K8x V v) : At V 1568 r M :=
  seg8cB1 hO hS fun _ _ h2 hP hZ => seg8cB2 hO hP hZ h2 hK hX

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.ms8c_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ms8c_keep

/-- info: 'Rv64mc.ProofF.Walk.ms8c_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ms8c_get

/-- info: 'Rv64mc.ProofF.Walk.e48_8c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms e48_8c

/-- info: 'Rv64mc.ProofF.Walk.perm8c' depends on axioms: [propext] -/
#guard_msgs in #print axioms perm8c

/-- info: 'Rv64mc.ProofF.Walk.S784c.push8c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S784c.push8c

/-- info: 'Rv64mc.ProofF.Walk.P800c.next8c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P800c.next8c

/-- info: 'Rv64mc.ProofF.Walk.post8c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms post8c

/-- info: 'Rv64mc.ProofF.Walk.c8_next8c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c8_next8c

/-- info: 'Rv64mc.ProofF.Walk.seg8cB1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg8cB1

/-- info: 'Rv64mc.ProofF.Walk.seg8cB2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg8cB2

/-- info: 'Rv64mc.ProofF.Walk.seg8cB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg8cB

end Rv64mc.ProofF.Walk
