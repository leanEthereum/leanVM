/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.Block

  **`block_members`' second half** in `Bytecode::new` (labels 577 to 758 and 773 to 801, regions R12 to R16), from
  the grouping's end (`GrpOut`, a group at least, or `ZeroOut`, none) to the block's exit (`BlkOut`, label 759):
  `order`, the second `counting_sort` (`starts`, the counts, the prefix sums, `sorted`, the placement, `starts`
  freed), the result by the map loop, then `sorted`, `order`, `members`' elements and buffer dropped. The result is
  the Model's `blockMembersRust`, the heap the block's model trace `blockMembersT` exactly, the blocks left in use the
  result's buffer and the positions' buffers (`keptOf`); the run stops (`a0 = 2`) only where that trace fails.

  ## Main results

  * `members_ok`, `members_zero_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Members.Glue

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.Proof.Bytecode.BlockMembersW (orderOf orderOf_perm orderOf_length orderOf_lt grp_le grp_pos)
open Rv64mc.ProofF.Alloc.Hyps (RustAllocSpecT)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

theorem opsO_pos {d : Nat} (h : 0 < d) : opsO d = [.alloc kOrder (8 * d) 8] := by
  simp only [opsO, allocV]; rw [ite_eq_right_iff.2 (fun h' => by omega)]

/-- A block in use lies in the heap, 8-aligned. -/
theorem blk_in {ae : AllocEnv} {M : MachineState} {g : LHeap} {lv : List Hole} {X : Hole} (hA : AllocAt ae M g lv)
    (hX : X ∈ lv) : ae.bottom ≤ X.addr ∧ X.addr + X.size ≤ ae.top ∧ X.addr % 8 = 0 := by
  have hb := hA.1.2.2.1.block X hX
  rw [hA.1.1, hA.1.2.1] at hb
  exact ⟨hb.2.2.2.1, hb.2.2.2.2, Nat.mod_eq_zero_of_dvd hb.2.1⟩

/-- Two distinct blocks in use are apart. -/
theorem blk_apart {ae : AllocEnv} {M : MachineState} {g : LHeap} {lv : List Hole} {X Y : Hole}
    (hA : AllocAt ae M g lv) (hX : X ∈ lv) (hY : Y ∈ lv) (hne : Y ≠ X) :
    X.addr + X.size ≤ Y.addr ∨ Y.addr + Y.size ≤ X.addr :=
  live_disj (List.pairwise_append.1 hA.1.2.2.1.disj).2.1 hX hY hne

theorem fm_eq {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.filterMap f = l.map g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, h x (List.mem_cons_self ..), List.map_cons,
      fm_eq fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **A member moved**: its four words copied from `a` to `a'`, its positions' block kept. -/
theorem member_move {M M' : MachineState} {a a' : Word} {x : Word × List (BitVec 16)} {b : Hole}
    (h : MemberAtH M a x b) (h0 : M'.getMem a' = M.getMem a) (h8 : M'.getMem (a' + 8#64) = M.getMem (a + 8#64))
    (h16 : M'.getMem (a' + 16#64) = M.getMem (a + 16#64)) (h24 : M'.getMem (a' + 24#64) = M.getMem (a + 24#64))
    (hb8 : b.addr % 8 = 0) (hb64 : b.addr + b.size < 2 ^ 64)
    (hk : ∀ y : Word, b.Mem y.toNat → M'.getMem y = M.getMem y) : MemberAtH M' a' x b := by
  obtain ⟨e0, c, e8, e16, e24, hlc, hsz, hhf, hhv⟩ := h
  have hsz2 : 2 * x.2.length ≤ b.size := by rw [hsz]; unfold alignSize alignUp minSize; omega
  refine ⟨h0.trans e0, c, h8.trans e8, h16.trans e16, h24.trans e24, hlc, hsz, hhf, fun k hk' => ?_⟩
  rw [← hhv k hk']
  have hbt : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hbyte : ∀ j, j < 2 * x.2.length → M'.getByte (BitVec.ofNat 64 b.addr + BitVec.ofNat 64 j) =
      M.getByte (BitVec.ofNat 64 b.addr + BitVec.ofNat 64 j) := fun j hj => by
    simp only [MachineState.getByte]
    congr 1
    apply hk
    rw [toNat_alignToDword, toNat_add_ofNat (by omega), hbt]
    simp only [Hole.Mem, Hole.stop]
    omega
  rw [hbyte (2 * k + 1) (by omega), hbyte (2 * k) (by omega)]

/-- **The block's result in memory**: the members `ms` (words in `M8`) in the order `xs`, copied to `Rs` by the map
loop (`ResT` in `M9`), each with its positions' block, kept to `M13`. -/
theorem res_final {M8 M9 M13 : MachineState} {q Rs : Word} {d : Nat} {ms : List (Word × List (BitVec 16))}
    {pbs : List Hole} {xs : List Nat} {Rb : Hole} (hRb : Rb = ⟨Rs.toNat, alignSize (32 * d)⟩) (hd : d ≤ 16384)
    (hRt : Rs.toNat + alignSize (32 * d) ≤ 0x78000000) (hmsl : ms.length = d) (hpl : pbs.length = d)
    (hxl : xs.length = d) (hxd : ∀ x ∈ xs, x < d) (hRes8 : ResultAt M8 q ms pbs)
    (hrt9 : ResT M9 Rs xs (fun g => M8.getMem (q + BitVec.ofNat 64 (32 * g)))
      (fun g => M8.getMem (q + BitVec.ofNat 64 (32 * g) + 8#64))
      (fun g => M8.getMem (q + BitVec.ofNat 64 (32 * g) + 16#64))
      (fun g => M8.getMem (q + BitVec.ofNat 64 (32 * g) + 24#64)))
    (hpb : ∀ Y ∈ pbs, Y.addr % 8 = 0 ∧ Y.addr + Y.size ≤ 0x78000000)
    (hk913 : ∀ Y ∈ Rb :: pbs, ∀ y : Word, Y.Mem y.toNat → M13.getMem y = M9.getMem y)
    (hk89 : ∀ Y ∈ pbs, ∀ y : Word, Y.Mem y.toNat → M9.getMem y = M8.getMem y) :
    ResultAt M13 Rs (xs.map fun x => ms.getD x (0, [])) (xs.map fun x => pbs.getD x Rb) := by
  have hla := Shared.le_alignSize (32 * d)
  have hRm : ∀ t o, t < d → o < 32 → Rb.Mem (Rs + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 o).toNat :=
    fun t o ht ho => by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      rw [hRb]; simp only [Hole.Mem, Hole.stop]; omega
  have hR0 : ∀ t, t < d → Rb.Mem (Rs + BitVec.ofNat 64 (32 * t)).toNat := fun t ht => by
    rw [toNat_add_ofNat (by omega), hRb]; simp only [Hole.Mem, Hole.stop]; omega
  refine ⟨by simp [hxl], by simp only [List.length_map, hxl]; omega, fun r hr hr' => ?_⟩
  simp only [List.length_map] at hr
  have hx := hxd _ (List.getElem_mem hr)
  have hx' : xs[r] < ms.length := by rw [hmsl]; exact hx
  have hxp : xs[r] < pbs.length := by rw [hpl]; exact hx
  have hm8 := hRes8.2.2 _ hx' hxp
  have e1 : (xs.map fun x => ms.getD x (0, []))[r] = ms[xs[r]] := by
    simp only [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
  have e2 : (xs.map fun x => pbs.getD x Rb)[r] = pbs[xs[r]] := by
    simp only [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxp, Option.getD_some]
  rw [e1, e2]
  obtain ⟨w0, w8, w16, w24⟩ := hrt9 r hr
  have hpb' := hpb _ (List.getElem_mem hxp)
  refine member_move hm8 ?_ ?_ ?_ ?_ hpb'.1 (by omega) fun y hy => by
    rw [hk913 _ (List.mem_cons_of_mem _ (List.getElem_mem hxp)) y hy, hk89 _ (List.getElem_mem hxp) y hy]
  · rw [hk913 Rb (List.mem_cons_self ..) _ (hR0 r (by omega)), w0]
  · rw [hk913 Rb (List.mem_cons_self ..) _ (hRm r 8 (by omega) (by omega)), w8]
  · rw [hk913 Rb (List.mem_cons_self ..) _ (hRm r 16 (by omega) (by omega)), w16]
  · rw [hk913 Rb (List.mem_cons_self ..) _ (hRm r 24 (by omega) (by omega)), w24]

/-- **`block_members`' second half, a group at least** (labels 577 to 758, 773 to 801). -/
theorem members_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needA : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp) (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hstkA : env.stackLimit.toNat + needA ≤ sp.toNat) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0) {res base bp : Word} {ws : List Word}
    {bi : Nat} {E : List Hole} {h₀ : LHeap} (hstop : Stp p Q (blk ws bi) h₀)
    (hx : ∀ R M, BlkOut env sp res base bp ws bi E h₀ M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1518, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GrpOut env sp res base bp ws bi E h₀ M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1154, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨hd0, r2, r9, r8, r19, r21, s20, ⟨⟨s40, s30, s50⟩, s38, s58⟩, hFr, hIn, q, pbs, l0, e0, pk0, u0, r20, hRes,
    hrun0, hkM, hkP, hA0, hF0, hSt0, hcode0⟩ := hI
  have hC0 : Cm env sp res base bp ws bi E M0 R M := ⟨r2, r9, r8, r19, hFr, s40, s30, s38, hIn, hF0, hSt0, hcode0⟩
  have hal := F.al
  have htop := F.top
  have hsl := hw.stackLimit_ge
  have hstk := F.stk
  have hle := hw.heapEnd_le
  have hlay := env.layout
  have hdL := groups_le (blk ws bi)
  have hL16 := blk_length_le ws bi
  obtain ⟨d, hd⟩ : ∃ d, (Model.groupByWordRust (blk ws bi)).length = d := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, (blk ws bi).length = n := ⟨_, rfl⟩
  rw [hd] at hd0 r21 s20 hA0 hkM hdL
  rw [hn] at hdL hL16 s50 s58
  have hrun : run (P0 (counts (blk ws bi))) h₀.list (fun _ => none) = some (l0, e0, pk0) := hrun0
  clear hrun0
  have hsuf : ∀ a c : List Op, a ++ c = opsO d ++ opsK n d ++ opsR d ++ opsD →
      run (P0 (counts (blk ws bi)) ++ a) h₀.list (fun _ => none) = none → blockMembersT (blk ws bi) h₀.list = none :=
    fun a c hc h => bm_none (a := a) (c := c) (by rw [hd, hn]; exact hc) h
  set Mq : Hole := ⟨q.toNat, alignSize (32 * memCap d)⟩ with hMq
  -- `order`
  refine ord_run F hra hstkA hw (g := ⟨l0, u0⟩) (lv := Mq :: pbs ++ E) hd0 (by omega) r2 r21 hA0 hSt0 hcode0
    (fun hn' fr st r' m' h2 hacc => hstop fr st r' m' h2 (hsuf (opsO d) (opsK n d ++ opsR d ++ opsD)
      (by simp only [List.append_assoc]) (by rw [opsO_pos hd0]; exact tr_none hrun hn')) hacc) ?_
  intro O g1 R1 M1 hga1 ⟨r1_11, r1_23, r1_10, r1_2, r1_8, r1_9, r1_19, r1_20, r1_21, r1_22, r1_18⟩ hA1 hfr1 hOb hOt hO8
    hF1 hSt1 hc1
  set Ob : Hole := ⟨O, alignSize (8 * d)⟩ with hObd
  have hla8 := Shared.le_alignSize (8 * d)
  have hw1 : WindowsH env sp M1 := hw.after (hc1.trans hcode0)
  obtain ⟨pk1, hrun1⟩ := tr_alloc (k := kOrder) hrun hga1
  rw [← opsO_pos hd0] at hrun1
  have hE1 : ∀ b ∈ E, b ∈ Ob :: Mq :: pbs ++ E := fun b hb => by simp [hb]
  have hC1 := hC0.keep hF1 (fun a ha => wr_step (fun b hb => by simp [hb]) (by omega) ha) hal htop
    r1_2 (r1_9.trans r9) (r1_8.trans r8) (r1_19.trans r19) hSt1 hc1
  have hsk1 := (step_frame hA0 hF1 (by omega))
  -- the fill loop
  refine fill_ok F.hp F.hL (O := R1 .x11) (d := d) (R0 := R1) (Me := M1) ⟨by omega, by omega, by omega⟩ (by omega)
    hw1 ?_ (d - 1) R1 M1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, r1_21.trans r21, rfl, r1_23, 0, by omega, r1_10,
      by rw [r1_11]; omega, fun t ht => absurd ht (by omega), FrameW.refl _ _, hSt1, rfl⟩
  intro R2 M2 ⟨r2_2, r2_8, r2_9, r2_18, r2_19, r2_20, r2_21, r2_22, r2_23, r2_26, hwd2, hF2, hSt2, hc2⟩
  rw [r1_11] at hF2
  obtain ⟨hA2, -, hk2⟩ := blk_frame (sp := sp) hA1 (List.mem_cons_self ..) hfr1
    (fun b hb => List.mem_cons_of_mem _ hb)
    (by omega) (n := 8 * d) (by simp only [hObd]; omega) hF2
  have hOE : Ob ∉ E := fun h => hfr1 (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hC2 := hC1.keep hF2 (fun a ha => wr_blk hA1 (List.mem_cons_self ..) hOE hE1 (by omega)
    (by unfold blkW at ha; simp only [hObd, Hole.Mem, Hole.stop]; omega)) hal htop (r2_2.trans r1_2) (r2_9.trans hC1.r9)
    (r2_8.trans hC1.r8) (r2_19.trans hC1.r19) hSt2 hc2
  -- the members, the order and the slots at `M2`
  have hMqL : Mq ∈ Ob :: Mq :: pbs ++ E := by simp
  have hpbL : ∀ b ∈ pbs, b ∈ Ob :: Mq :: pbs ++ E := fun b hb => by simp [hb]
  have hcap := members_in (memCap_ge d)
  have sub1 : ∀ b ∈ Mq :: pbs, b ∈ Mq :: pbs ++ E := fun b hb => by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hRes2 : ResultAt M2 q (Model.groupByWordRust (blk ws bi)) pbs := by
    refine res_keep (sz := alignSize (32 * memCap d)) (res_keep (sz := alignSize (32 * memCap d)) hRes hA0 sub1
      (by rw [hd]; exact hcap) fun Y hY => hsk1.1 Y (sub1 Y hY))
      hA1 (fun b hb => List.mem_cons_of_mem _ (sub1 b hb)) (by rw [hd]; exact hcap) fun Y hY => hk2 Y
        (List.mem_cons_of_mem _ (sub1 Y hY)) fun e => hfr1 (e ▸ sub1 Y hY)
  have hsp : sp.toNat + 0xb0 < 2 ^ 64 := by omega
  have k1 : ∀ o, o < 0xb0 → M1.getMem (sp + BitVec.ofNat 64 o) = M.getMem (sp + BitVec.ofNat 64 o) :=
    fun o ho => lo_keep hF1 (fun a ha => .inl (stepW_lt ha (by omega))) ho hsp
  have k2 : ∀ o, o < 0xb0 → M2.getMem (sp + BitVec.ofNat 64 o) = M1.getMem (sp + BitVec.ofNat 64 o) :=
    fun o ho => lo_keep hF2 (fun a ha => .inl (heap_lt (env := env) (by omega)
      (show a.toNat < env.alloc.top by unfold blkW at ha; omega))) ho hsp
  have hx18 : R2 .x18 = BitVec.ofNat 64 n := by
    rw [r2_18, r1_18, ← s58]; exact (hsk1.2 _ (by rw [toNat_add_ofNat (by omega)]; omega))
  -- `starts`
  refine starts_run F hw (R := R2) (M := M2) (g := g1) (lv := Ob :: Mq :: pbs ++ E) (n := n) (by omega)
    ⟨r2_2.trans r1_2, hC2.r9, hC2.r8, hx18⟩ hA2 hSt2 (hc2.trans (hc1.trans hcode0))
    (fun hn' fr st r' m' h2 hacc => hstop fr st r' m' h2 (hsuf (opsO d ++ [.alloc kStarts (8 * (n + 2)) 8])
      (allocV kSorted (8 * d) 8 ++ [.free kStarts] ++ opsR d ++ opsD) (by simp only [opsK, List.append_assoc,
        List.cons_append, List.nil_append])
      (by rw [← List.append_assoc]; exact tr_none hrun1 hn')) hacc) ?_
    (fun _ _ _ _ _ _ hz => absurd r2_26 hz)
  intro S g2 R3 M3 hga2 ⟨r3_27, r3_24, r3_25, r3_11, r3_12, r3_2, r3_8, r3_9, r3_18, r3_19, r3_20, r3_21, r3_22, r3_23,
    r3_26, hA3, hfr3, hSb, hSt3', hS8, hst3, hF3, hSt3, hc3⟩ hz3
  set Sb : Hole := ⟨S.toNat, alignSize (8 * (n + 2))⟩ with hSbd
  have hla2 := Shared.le_alignSize (8 * (n + 2))
  obtain ⟨pk2, hrun2⟩ := tr_alloc (k := kStarts) hrun1 hga2
  have hE2 : ∀ b ∈ E, b ∈ Sb :: Ob :: Mq :: pbs ++ E := fun b hb => by simp [hb]
  have hC3 := hC2.keep hF3 (fun a ha => wr_slots hE1 (by omega) ha) hal htop r3_2 (r3_9.trans hC2.r9)
    (r3_8.trans hC2.r8) (r3_19.trans hC2.r19) hSt3 hc3
  have hl3 := frame_live hA2 hF3 (fun a ha => ha.imp (fun h => by have := h.1; omega) id) (by omega)
  have k3 : ∀ o, o < 0xb0 → M3.getMem (sp + BitVec.ofNat 64 o) = M2.getMem (sp + BitVec.ofNat 64 o) :=
    fun o ho => lo_keep hF3 (fun a ha => by rcases ha with h | h; exact .inr h.1; exact .inl (stepW_lt h (by omega)))
      ho hsp
  have hRes3 : ResultAt M3 q (Model.groupByWordRust (blk ws bi)) pbs :=
    res_keep (sz := alignSize (32 * memCap d)) hRes2 hA2 (fun b hb => List.mem_cons_of_mem _ (sub1 b hb))
      (by rw [hd]; exact hcap) fun Y hY => hl3 Y (List.mem_cons_of_mem _ (sub1 Y hY))
  have hwd3 : ∀ t, t < d → M3.getMem (R1 .x11 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t := fun t ht => by
    have hm : Ob.Mem (R1 .x11 + BitVec.ofNat 64 (8 * t)).toNat := by
      rw [toNat_add_ofNat (by omega), r1_11]; simp only [hObd, Hole.Mem, Hole.stop]; omega
    rw [hl3 Ob (List.mem_cons_self ..) _ hm, hwd2 t ht]
  obtain ⟨hqb, hqt, hq8⟩ := blk_in hA3 (show Mq ∈ Sb :: Ob :: Mq :: pbs ++ E by simp)
  obtain ⟨hSb', hSt'', hS8'⟩ := blk_in hA3 (List.mem_cons_self ..)
  have hfrS : ∀ Y ∈ Ob :: Mq :: pbs ++ E, Y ≠ Sb := fun Y hY e => hfr3 (e ▸ hY)
  have hqS := blk_apart hA3 (List.mem_cons_self ..) (show Mq ∈ Sb :: Ob :: Mq :: pbs ++ E by simp)
    (hfrS Mq hMqL)
  have hOS := blk_apart hA3 (List.mem_cons_self ..) (show Ob ∈ Sb :: Ob :: Mq :: pbs ++ E by simp)
    (hfrS Ob (List.mem_cons_self ..))
  simp only [hMq, hObd, hSbd] at hqb hqt hq8 hSb' hSt'' hS8' hqS hOS
  have hw3 : WindowsH env sp M3 := hw.after (hc3.trans (hc2.trans (hc1.trans hcode0)))
  have hky : ∀ x, x < d → M3.getMem (q + BitVec.ofNat 64 (32 * x) + 24#64) =
      BitVec.ofNat 64 (ordKey (Model.groupByWordRust (blk ws bi)) x) ∧
      ordKey (Model.groupByWordRust (blk ws bi)) x ≤ n := fun x hx => by
    obtain ⟨hl, -, hm⟩ := hRes3
    have hx' : x < (Model.groupByWordRust (blk ws bi)).length := by rw [hd]; exact hx
    obtain ⟨-, c, -, -, h24, -⟩ := hm x hx' (by rw [hl]; exact hx')
    have hk : ordKey (Model.groupByWordRust (blk ws bi)) x = (Model.groupByWordRust (blk ws bi))[x].2.length := by
      unfold ordKey; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    refine ⟨by rw [hk]; exact h24, ?_⟩
    rw [hk, ← hn]; exact grp_le (List.getElem_mem hx')
  have r3_18' : R3 .x18 = BitVec.ofNat 64 n := r3_18.trans hx18
  have r3_20' : R3 .x20 = q := r3_20.trans (r2_20.trans (r1_20.trans r20))
  have r3_21' : R3 .x21 = BitVec.ofNat 64 d := r3_21.trans r2_21
  -- the count loop
  refine cnt2_ok F.hp F.hL (O := R1 .x11) (q := q) (d := d) (n := n)
    (ky := ordKey (Model.groupByWordRust (blk ws bi))) (R0 := R3) (Me := M3) r3_18' r3_20' r3_21' (by omega)
    (by omega) ⟨by rw [r1_11]; omega, by rw [r1_11]; omega, by rw [r1_11]; omega⟩ ⟨hqb, by omega, hq8⟩
    ⟨by rw [r3_27]; omega, by rw [r3_27]; omega, by rw [r3_27]; omega⟩ (by rw [r1_11, r3_27]; omega)
    (by rw [r3_27]; omega) hwd3 hky hw3 ?_ (d - 1) R3 M3
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, 0, by omega,
      by rw [r3_11, r2_22, r1_22, show d - 1 + 1 = d by omega], by rw [r3_12, r2_23]; omega,
      by rw [r3_27]; exact hst3.congr fun b _ => (cntG_zero _ b).symm, FrameW.refl _ _, hSt3, rfl⟩
  intro R4 M4 ⟨hK4, r4_18, hst4, hF4, hSt4, hc4⟩
  -- the prefix sums
  have k4 : ∀ o, o < 0xb0 → M4.getMem (sp + BitVec.ofNat 64 o) = M3.getMem (sp + BitVec.ofNat 64 o) :=
    fun o ho => lo_keep hF4 (fun a ha => .inl (heap_lt (env := env) (by omega)
      (show a.toNat < env.alloc.top by unfold blkW at ha; rw [r3_27] at ha; omega))) ho hsp
  have h50 : M4.getMem (sp + 80#64) = BitVec.ofNat 64 (8 * n) := by
    rw [k4 80 (by omega), k3 80 (by omega), k2 80 (by omega), k1 80 (by omega)]; exact s50
  refine pre2_ok F.hp F.hL (n := n) (N := d) (f := fk (ordKey (Model.groupByWordRust (blk ws bi))) (List.range d))
    (R0 := R3) (Me := M3) (sp := sp) (by omega) (by omega) htop hal
    ⟨by rw [r3_27]; omega, by rw [r3_27]; omega, by rw [r3_27]; omega⟩ hw3 ?_ R4 M4 hK4 (hK4.1.trans r3_2)
    (r4_18.trans r3_18') h50 hst4 hF4 hSt4 hc4
  intro R5 M5 ⟨hK5, r5_18, hst5, hF5, hSt5, hc5⟩
  -- `sorted`
  have hSOE : Sb ∉ E := fun h => hfr3 (by simp [h])
  rw [r3_27] at hF4 hF5
  obtain ⟨hA5, -, hk5⟩ := blk_frame (sp := sp) hA3 (List.mem_cons_self ..) hSOE hE2 (by omega) (n := 8 * (n + 2))
    (by simp only [hSbd]; omega) hF5
  have hC5 := hC3.keep hF5 (fun a ha => wr_blk hA3 (List.mem_cons_self ..) hSOE hE2
    (by omega) (by unfold blkW at ha; simp only [hSbd, Hole.Mem, Hole.stop]; omega)) hal htop (hK5.1.trans r3_2)
    (hK5.2.2.1.trans hC3.r9) (hK5.2.1.trans hC3.r8) (hK5.2.2.2.1.trans hC3.r19) hSt5 hc5
  have hfrS' : ∀ Y ∈ Sb :: Ob :: Mq :: pbs ++ E, Y ≠ Sb → Y ∈ Ob :: Mq :: pbs ++ E := fun Y hY hne => by
    rcases List.mem_cons.1 hY with h | h
    · exact absurd h hne
    · exact h
  have hl5 : ∀ Y ∈ Ob :: Mq :: pbs ++ E, ∀ y : Word, Y.Mem y.toNat → M5.getMem y = M3.getMem y :=
    fun Y hY y hy => hk5 Y (List.mem_cons_of_mem _ hY) (hfrS Y hY) y hy
  have hO5 : ∀ t, t < d → M5.getMem (R1 .x11 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t := fun t ht => by
    have hm : Ob.Mem (R1 .x11 + BitVec.ofNat 64 (8 * t)).toNat := by
      rw [toNat_add_ofNat (by omega), r1_11]; simp only [hObd, Hole.Mem, Hole.stop]; omega
    rw [hl5 Ob (List.mem_cons_self ..) _ hm, hwd3 t ht]
  have hRes5 : ResultAt M5 q (Model.groupByWordRust (blk ws bi)) pbs :=
    res_keep (sz := alignSize (32 * memCap d)) hRes3 hA3 (fun b hb => List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (sub1 b hb))) (by rw [hd]; exact hcap)
      fun Y hY => hl5 Y (List.mem_cons_of_mem _ (sub1 Y hY))
  have hObL : (⟨(R1 .x11).toNat, alignSize (8 * d)⟩ : Hole) ∈ Sb :: Ob :: Mq :: pbs ++ E := by
    rw [r1_11]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hz5 : R5 .x26 = 0#64 := hK5.2.2.2.2.2.2.2.2.2.2.1.trans (r3_26.trans r2_26)
  refine srt_some F hra hstkA hw (g := g2) (lv := Sb :: Ob :: Mq :: pbs ++ E) (d := d) (O := R1 .x11) hd0 (by omega)
    (hK5.1.trans r3_2) (hK5.2.2.2.2.2.2.1.trans (r3_22.trans (r2_22.trans r1_22)))
    (hK5.2.2.2.2.2.2.2.1.trans (r3_23.trans r2_23)) hz5 hA5 hObL hSt5 (hc5.trans hC3.code)
    (fun hn' fr st r' m' h2 hacc => hstop fr st r' m' h2 (hsuf (opsO d ++ [.alloc kStarts (8 * (n + 2)) 8,
      .alloc kSorted (8 * d) 8]) ([.free kStarts] ++ opsR d ++ opsD) (by
        simp only [opsK, allocV, List.append_assoc, List.cons_append, List.nil_append]
        rw [ite_eq_right_iff.2 (fun h' => by omega)]; rfl)
      (by have h := tr_none (k := kSorted) hrun2 hn'
          simp only [List.append_assoc, List.cons_append, List.nil_append] at h ⊢; exact h)) hacc) ?_
  intro D g3 R6 M6 hga3 ⟨r6_26, r6_12, r6_13, r6_2, r6_8, r6_9, r6_18, r6_19, r6_20, r6_21, r6_22, r6_23, r6_24,
    r6_25, r6_27⟩ hA6 hfr6 hDb hDt hD8 hwd6 hF6 h88 hSt6 hc6
  set Db : Hole := ⟨D.toNat, alignSize (8 * d)⟩ with hDbd
  obtain ⟨pk3, hrun3⟩ := tr_alloc (k := kSorted) hrun2 hga3
  have hlv2 : ∀ b ∈ E, b ∈ Sb :: Ob :: Mq :: pbs ++ E := hE2
  have hC6 := hC5.keep hF6 (fun a ha => wr_slot (o := 0x58) (by omega) hlv2 (by omega) ha) hal htop r6_2
    (r6_9.trans hC5.r9) (r6_8.trans hC5.r8) (r6_19.trans hC5.r19) hSt6 hc6
  have hl6 := frame_live hA5 hF6 (fun a ha => ha.imp (fun h => by omega) id) (by omega)
  have hRes6 : ResultAt M6 q (Model.groupByWordRust (blk ws bi)) pbs :=
    res_keep (sz := alignSize (32 * memCap d)) hRes5 hA5 (fun b hb => List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (sub1 b hb))) (by rw [hd]; exact hcap)
      fun Y hY => hl6 Y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub1 Y hY)))
  have hO6 : ∀ t, t < d → M6.getMem (R1 .x11 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t := fun t ht => by
    have hm : Ob.Mem (R1 .x11 + BitVec.ofNat 64 (8 * t)).toNat := by
      rw [toNat_add_ofNat (by omega), r1_11]; simp only [hObd, Hole.Mem, Hole.stop]; omega
    rw [hl6 Ob (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ hm, hO5 t ht]
  have hst6 : StartsAt (n + 1) M6 S (plcG (fk (ordKey (Model.groupByWordRust (blk ws bi))) (List.range d)) d 0) := by
    rw [← r3_27]
    refine hst5.keep fun c hc => hl6 Sb (List.mem_cons_self ..) _ ?_
    rw [r3_27, toNat_add_ofNat (by omega)]; simp only [hSbd, Hole.Mem, Hole.stop]; omega
  have hky6 : ∀ x, x < d → M6.getMem (q + BitVec.ofNat 64 (32 * x) + 24#64) =
      BitVec.ofNat 64 (ordKey (Model.groupByWordRust (blk ws bi)) x) ∧
      ordKey (Model.groupByWordRust (blk ws bi)) x ≤ n := fun x hx => by
    obtain ⟨hl, -, hm⟩ := hRes6
    have hx' : x < (Model.groupByWordRust (blk ws bi)).length := by rw [hd]; exact hx
    obtain ⟨-, c, -, -, h24, -⟩ := hm x hx' (by rw [hl]; exact hx')
    have hk : ordKey (Model.groupByWordRust (blk ws bi)) x = (Model.groupByWordRust (blk ws bi))[x].2.length := by
      unfold ordKey; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    refine ⟨by rw [hk]; exact h24, ?_⟩
    rw [hk, ← hn]; exact grp_le (List.getElem_mem hx')
  have hDE : ∀ Y ∈ Sb :: Ob :: Mq :: pbs ++ E, Y ≠ Db := fun Y hY e => hfr6 (e ▸ hY)
  have hDO := blk_apart hA6 (List.mem_cons_self ..) (show Ob ∈ Db :: Sb :: Ob :: Mq :: pbs ++ E by simp)
    (hDE Ob (by simp))
  have hDq := blk_apart hA6 (List.mem_cons_self ..) (show Mq ∈ Db :: Sb :: Ob :: Mq :: pbs ++ E by simp)
    (hDE Mq (by simp))
  have hDS := blk_apart hA6 (List.mem_cons_self ..) (show Sb ∈ Db :: Sb :: Ob :: Mq :: pbs ++ E by simp)
    (hDE Sb (by simp))
  simp only [hMq, hObd, hSbd, hDbd] at hDO hDq hDS
  have hw6 : WindowsH env sp M6 := hw.after (hc6.trans hC5.code)
  have r6_27' : R6 .x27 = S := r6_27.trans (hK5.2.2.2.2.2.2.2.2.2.2.2.trans r3_27)
  -- the placement
  refine plc2_ok F.hp F.hL (O := R1 .x11) (q := q) (d := d) (n := n)
    (ky := ordKey (Model.groupByWordRust (blk ws bi))) (R0 := R6) (Me := M6) (r6_18.trans r5_18)
    (r6_20.trans (hK5.2.2.2.2.1.trans r3_20')) (r6_21.trans (hK5.2.2.2.2.2.1.trans r3_21')) (by omega) (by omega)
    ⟨by rw [r1_11]; omega, by rw [r1_11]; omega, by rw [r1_11]; omega⟩ ⟨hqb, by omega, hq8⟩
    ⟨by rw [r6_26]; omega, by rw [r6_26]; omega, by rw [r6_26]; omega⟩
    ⟨by rw [r6_27']; omega, by rw [r6_27']; omega, by rw [r6_27']; omega⟩ (by rw [r1_11, r6_27']; omega)
    (by rw [r6_27']; omega) (by rw [r1_11, r6_26]; omega) (by rw [r6_26]; omega) (by rw [r6_26, r6_27']; omega)
    hO6 hky6 hw6 ?_ (d - 1) R6 M6
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, 0, by omega,
      by rw [r6_12, hK5.2.2.2.2.2.2.1, r3_22, r2_22, r1_22, show d - 1 + 1 = d by omega], by rw [r6_13]; omega,
      by rw [r6_27']; exact hst6, fun t ht => by
        simp only [place_zero, List.length_range] at ht
        simp only [place_zero, List.getElem_range]
        rw [r6_26, hwd6 t ht, hO5 t ht], FrameW.refl _ _, hSt6, rfl⟩
  intro R7 M7 ⟨r7_2, r7_8, r7_9, r7_19, r7_20, r7_21, r7_22, r7_23, r7_24, r7_25, r7_26, r7_27, r7_18, hsd7, hF7,
    hSt7, hc7⟩
  -- `starts` freed, the result's buffer
  have hlv3 : ∀ b ∈ E, b ∈ Db :: Sb :: Ob :: Mq :: pbs ++ E := fun b hb => by simp [hb]
  have hDE' : Db ∉ E := fun h => hfr6 (by simp [h])
  have hSE' : Sb ∉ E := hSOE
  have hW7 : ∀ a, plcW (R6 .x26).toNat (R6 .x27).toNat d n a →
      Db.Mem a.toNat ∨ Sb.Mem a.toNat := fun a ha => by
    rcases ha with h | h <;> unfold blkW at h
    · left; rw [r6_26] at h; simp only [hDbd, Hole.Mem, Hole.stop]; omega
    · right; rw [r6_27'] at h; simp only [hSbd, Hole.Mem, Hole.stop]; omega
  have hA7 := allocAt_keep' hA6 hF7 fun a ha => by
    rcases hW7 a ha with h | h
    · obtain ⟨-, -, h3, h4, -⟩ := in_blk (sp := sp) hA6 (List.mem_cons_self ..) hDE' hlv3 (by omega) h
      exact ⟨h3, h4⟩
    · obtain ⟨-, -, h3, h4, -⟩ := in_blk (sp := sp) hA6 (show Sb ∈ Db :: Sb :: Ob :: Mq :: pbs ++ E by simp)
        hSE' hlv3 (by omega) h
      exact ⟨h3, h4⟩
  have hC7 := hC6.keep hF7 (fun a ha => by
      rcases hW7 a ha with h | h
      · exact wr_blk hA6 (List.mem_cons_self ..) hDE' hlv3 (by omega) h
      · exact wr_blk hA6 (show Sb ∈ Db :: Sb :: Ob :: Mq :: pbs ++ E by simp) hSE' hlv3 (by omega) h)
    hal htop (r7_2.trans r6_2) (r7_9.trans hC6.r9) (r7_8.trans hC6.r8) (r7_19.trans hC6.r19) hSt7 hc7
  have hkS : Function.update (Function.update (Function.update e0 kOrder (some ⟨O, alignSize (8 * d)⟩)) kStarts
      (some ⟨S.toNat, alignSize (8 * (n + 2))⟩)) kSorted (some ⟨D.toNat, alignSize (8 * d)⟩) kStarts =
      some Sb := by simp [Function.update, kStarts, kSorted, hSbd]
  have hT4 : ∀ l', g3.list.deallocate S.toNat (alignSize (8 * (n + 2))) = some l' → ∃ pk,
      run (P0 (counts (blk ws bi)) ++ opsO d ++ [.alloc kStarts (8 * (n + 2)) 8] ++ [.alloc kSorted (8 * d) 8] ++
        [.free kStarts]) h₀.list (fun _ => none) = some (l', Function.update (Function.update (Function.update
          (Function.update e0 kOrder (some ⟨O, alignSize (8 * d)⟩)) kStarts (some ⟨S.toNat, alignSize (8 * (n + 2))⟩))
          kSorted (some ⟨D.toNat, alignSize (8 * d)⟩)) kStarts none, pk) := fun l' hd' =>
    tr_free hrun3 hkS hd'
  have r7_24' : R7 .x24 = BitVec.ofNat 64 (8 * (n + 2)) :=
    r7_24.trans (r6_24.trans (hK5.2.2.2.2.2.2.2.2.1.trans r3_24))
  refine drop_run F hra hstkA hw (g := g3) (lv := Db :: Ob :: Mq :: pbs ++ E) (d := d) (n := n) (S := S) (by omega)
    (by omega) ⟨r7_2.trans r6_2, hC7.r9, hC7.r8, r7_27.trans r6_27', r7_24', r7_25.trans (r6_21.trans
      (hK5.2.2.2.2.2.1.trans r3_21'))⟩ hC7.fr.cmax (AllocAt.perm hA7 (List.Perm.swap _ _ _)) hSt7
    (hc7.trans hC6.code) ?_ (fun _ _ _ h0 => absurd h0 (by omega)) ?_
  · intro l' _ hd' hn' fr st r' m' h2 hacc
    obtain ⟨pk4, hrun4⟩ := hT4 l' hd'
    refine hstop fr st r' m' h2 (hsuf (opsO d ++ [.alloc kStarts (8 * (n + 2)) 8, .alloc kSorted (8 * d) 8,
      .free kStarts, .alloc kResult (32 * d) 8]) opsD ?_ ?_) hacc
    · simp only [opsK, opsR, allocV, List.append_assoc, List.cons_append, List.nil_append]
      rw [ite_eq_right_iff.2 (fun h' => by omega), ite_eq_right_iff.2 (fun h' => by omega)]; rfl
    · have h := tr_none (k := kResult) hrun4 hn'
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h ⊢; exact h
  intro l' Rs g4 R8 M8 _ hd' hga4 ⟨r8_2, r8_8, r8_9, r8_19, r8_20, r8_21, r8_22, r8_23, r8_25, r8_26, r8_18, r8_24,
    r8_27, r8_11, r8_12, r8_13⟩ h50' hA8 hfr8 hRb hRt hR8 hF8 hSt8 hc8
  set Rb : Hole := ⟨Rs.toNat, alignSize (32 * d)⟩ with hRbd
  obtain ⟨pk4, hrun4⟩ := hT4 l' hd'
  obtain ⟨pk5, hrun5⟩ := tr_alloc (k := kResult) hrun4 hga4
  have hlv4 : ∀ b ∈ E, b ∈ Db :: Ob :: Mq :: pbs ++ E := fun b hb => by simp [hb]
  have hC8 := hC7.keep hF8 (fun a ha => wr_slot (o := 0x50) (by omega) hlv4 (by omega) ha) hal htop r8_2
    (r8_9.trans hC7.r9) (r8_8.trans hC7.r8) (r8_19.trans hC7.r19) hSt8 hc8
  have hla32 := Shared.le_alignSize (32 * d)
  have hRE : ∀ Y ∈ Db :: Ob :: Mq :: pbs ++ E, Y ≠ Rb := fun Y hY e => hfr8 (e ▸ hY)
  have hRq := blk_apart hA8 (List.mem_cons_self ..) (show Mq ∈ Rb :: Db :: Ob :: Mq :: pbs ++ E by simp)
    (hRE Mq (by simp))
  have hRD := blk_apart hA8 (List.mem_cons_self ..) (show Db ∈ Rb :: Db :: Ob :: Mq :: pbs ++ E by simp)
    (hRE Db (by simp))
  simp only [hMq, hDbd, hRbd] at hRq hRD
  have hl8 := frame_liveG hA8.1 hF8 (lv' := Db :: Ob :: Mq :: pbs ++ E)
    (fun a ha => ha.imp (fun h => by omega) id) (by omega)
  have hmem3 : ∀ Y ∈ Mq :: pbs, Y ∈ Db :: Sb :: Ob :: Mq :: pbs ++ E := fun Y hY =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub1 Y hY)))
  have hk7 : ∀ Y ∈ Mq :: pbs, ∀ y : Word, Y.Mem y.toNat → M7.getMem y = M6.getMem y := fun Y hY y hy =>
    hF7 y fun hw => by
      have hY1 := sub1 Y hY
      rcases hW7 y hw with h | h
      · exact (in_blk (sp := sp) hA6 (List.mem_cons_self ..) hDE' hlv3 (by omega) h).2.2.2.2 Y (hmem3 Y hY)
          (fun e => hfr6 (by rw [← e]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hY1))) hy
      · exact (in_blk (sp := sp) hA6 (show Sb ∈ Db :: Sb :: Ob :: Mq :: pbs ++ E by simp) hSE' hlv3 (by omega)
          h).2.2.2.2 Y (hmem3 Y hY) (fun e => hfr3 (by rw [← e]; exact List.mem_cons_of_mem _ hY1)) hy
  have m8a : ∀ Y ∈ Mq :: pbs, Y ∈ Rb :: Db :: Ob :: Mq :: pbs ++ E := fun Y hY =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub1 Y hY)))
  have m8b : ∀ Y ∈ Mq :: pbs, Y ∈ Db :: Ob :: Mq :: pbs ++ E := fun Y hY =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub1 Y hY))
  have hRes8 : ResultAt M8 q (Model.groupByWordRust (blk ws bi)) pbs :=
    res_keep (sz := alignSize (32 * memCap d)) hRes6 hA6 hmem3 (by rw [hd]; exact hcap) fun Y hY y hy => by
      rw [hl8 Y (m8a Y hY) (m8b Y hY) y hy, hk7 Y hY y hy]
  -- the map loop
  have hxl : (orderOf (blk ws bi)).length = d := by rw [orderOf_length, hd]
  have hxd : ∀ x ∈ orderOf (blk ws bi), x < d := fun x hx => by
    rw [← hd]; exact List.mem_range.1 ((orderOf_perm _).subset hx)
  have hxs : orderOf (blk ws bi) = Model.countingSortRust (List.range d) (n + 1)
      (ordKey (Model.groupByWordRust (blk ws bi))) := by rw [orderOf_eq', hd, hn]
  have hwd8 : ∀ t (h : t < (orderOf (blk ws bi)).length), M8.getMem (D + BitVec.ofNat 64 (8 * t)) =
      BitVec.ofNat 64 (orderOf (blk ws bi))[t] := fun t ht => by
    have hm : Db.Mem (D + BitVec.ofNat 64 (8 * t)).toNat := by
      rw [toNat_add_ofNat (by omega)]; simp only [hDbd, Hole.Mem, Hole.stop]; omega
    rw [hl8 Db (by simp) (by simp) _ hm, ← r6_26]
    have := hsd7 t (by rw [← hxs]; exact ht)
    simp only [← hxs] at this
    exact this
  have hw8 : WindowsH env sp M8 := hw.after (hc8.trans hC7.code)
  have e11 : (R8 .x11).toNat = Rs.toNat + 8 + 32 * 0 := by rw [r8_11, toNat_add_ofNat (by omega)]
  refine map_ok F.hp F.hL (q := q) (Rs := Rs) (D := D) (d := d) (xs := orderOf (blk ws bi))
    (mw0 := fun g => M8.getMem (q + BitVec.ofNat 64 (32 * g)))
    (mw1 := fun g => M8.getMem (q + BitVec.ofNat 64 (32 * g) + 8#64))
    (mw2 := fun g => M8.getMem (q + BitVec.ofNat 64 (32 * g) + 16#64))
    (mw3 := fun g => M8.getMem (q + BitVec.ofNat 64 (32 * g) + 24#64)) (R0 := R8) (Me := M8) r8_18
    (r8_20.trans (r7_20.trans (r6_20.trans (hK5.2.2.2.2.1.trans r3_20'))))
    (r8_21.trans (r7_21.trans (r6_21.trans (hK5.2.2.2.2.2.1.trans r3_21')))) (by omega) hxl (orderOf_nodup _) hxd
    ⟨hqb, by omega, hq8⟩ ⟨hRb, by omega, hR8⟩ ⟨hDb, by omega, hD8⟩ (by omega) (by omega) (by omega) hwd8 hw8 ?_
    (d - 1) R8 M8 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, 0, by omega, r8_24,
      by rw [r8_12, show d - 1 + 1 = d by omega], by rw [r8_13, r7_26, r6_26]; omega, e11,
      fun g _ => by simp, fun t ht => absurd ht (by simp),
      FrameW.refl _ _, hSt8, rfl⟩
  intro R9 M9 ⟨hK9, r9_24, hmt9, hrt9, hF9, hSt9, hc9⟩
  obtain ⟨k9_2, k9_8, k9_9, k9_18, k9_19, k9_20, k9_21, k9_22, k9_23, k9_25, k9_26, k9_27⟩ := id hK9
  obtain ⟨k5_2, k5_8, k5_9, k5_19, k5_20, k5_21, k5_22, k5_23, k5_24, k5_25, k5_26, k5_27⟩ := id hK5
  -- `sorted` freed
  have hRE' : Rb ∉ E := fun h => hfr8 (by simp [h])
  have hqE : Mq ∉ E := fun h => (List.nodup_cons.1 (Heap.canon_nodup hA0.1.2.2.1)).1 (List.mem_append_right _ h)
  have hW9 : ∀ a, mapW q.toNat Rs.toNat d a → Mq.Mem a.toNat ∨ Rb.Mem a.toNat := fun a ha => by
    rcases ha with h | h <;> unfold blkW at h
    · left; simp only [hMq, Hole.Mem, Hole.stop]; omega
    · right; simp only [hRbd, Hole.Mem, Hole.stop]; omega
  have hlv8 : ∀ b ∈ E, b ∈ Rb :: Db :: Ob :: Mq :: pbs ++ E := fun b hb => by simp [hb]
  have hMqL8 : Mq ∈ Rb :: Db :: Ob :: Mq :: pbs ++ E := by simp
  have hA9 := allocAt_keep' hA8 hF9 fun a ha => by
    rcases hW9 a ha with h | h
    · obtain ⟨-, -, h3, h4, -⟩ := in_blk (sp := sp) hA8 hMqL8 hqE hlv8 (by omega) h
      exact ⟨h3, h4⟩
    · obtain ⟨-, -, h3, h4, -⟩ := in_blk (sp := sp) hA8 (List.mem_cons_self ..) hRE' hlv8 (by omega) h
      exact ⟨h3, h4⟩
  have hC9 := hC8.keep hF9 (fun a ha => by
      rcases hW9 a ha with h | h
      · exact wr_blk hA8 hMqL8 hqE hlv8 (by omega) h
      · exact wr_blk hA8 (List.mem_cons_self ..) hRE' hlv8 (by omega) h)
    hal htop (hK9.1.trans r8_2) (hK9.2.2.1.trans hC8.r9) (hK9.2.1.trans hC8.r8) (hK9.2.2.2.2.1.trans hC8.r19)
    hSt9 hc9
  have r9_26 : R9 .x26 = D := hK9.2.2.2.2.2.2.2.2.2.2.1.trans (r8_26.trans (r7_26.trans r6_26))
  refine sfree_run F hw (g := g4) (lv := Rb :: Db :: Ob :: Mq :: pbs ++ E) (d := d) (D := D) (by omega)
    ⟨hK9.1.trans r8_2, hC9.r9, hC9.r8, r9_26, hK9.2.2.2.2.2.2.2.2.2.2.2.trans r8_27⟩ hA9
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hSt9
    (hc9.trans hC8.code) ?_
  intro l5 R10 M10 hd5 ⟨r10_2, r10_8, r10_9, r10_18, r10_19, r10_20, r10_21, r10_22, r10_23, r10_24, r10_25, r10_26,
    r10_27⟩ hA10 hF10 hSt10 hc10
  -- `order` freed
  have hne1 : Rb ≠ Db := fun e => hRE Db (by simp) e.symm
  have hle1 : (Rb :: Db :: Ob :: Mq :: pbs ++ E).erase Db = Rb :: Ob :: Mq :: pbs ++ E := by
    simp only [List.cons_append]
    rw [List.erase_cons_tail (by simpa using hne1), List.erase_cons_head]
  rw [← hDbd, hle1] at hA10 hF10
  have hkD : Function.update (Function.update (Function.update (Function.update (Function.update e0 kOrder
      (some ⟨O, alignSize (8 * d)⟩)) kStarts (some ⟨S.toNat, alignSize (8 * (n + 2))⟩)) kSorted
      (some ⟨D.toNat, alignSize (8 * d)⟩)) kStarts none) kResult (some ⟨Rs.toNat, alignSize (32 * d)⟩) kSorted =
      some Db := by simp [Function.update, kStarts, kSorted, kResult, hDbd]
  obtain ⟨pk6, hrun6⟩ := tr_free hrun5 hkD hd5
  have hlv10 : ∀ b ∈ E, b ∈ Rb :: Ob :: Mq :: pbs ++ E := fun b hb => by simp [hb]
  have hC10 := hC9.keep hF10 (fun a ha => wr_step hlv10 (by omega) ha) hal htop r10_2 (r10_9.trans hC9.r9)
    (r10_8.trans hC9.r8) (r10_19.trans hC9.r19) hSt10 hc10
  have h58 : M10.getMem (sp + 88#64) = 0#64 := by
    rw [lo_keep hF10 (fun a ha => .inl (stepW_lt ha (by omega))) (o := 88) (by omega) hsp,
      lo_keep hF9 (fun a ha => .inl (heap_lt (env := env) (by omega) (by
        rcases hW9 a ha with h | h <;> simp only [hMq, hRbd, Hole.Mem, Hole.stop] at h <;> omega))) (o := 88)
        (by omega) hsp,
      slot_k hF8 (o := 88) (by omega) (fun a ha => by
        rcases ha with h | h
        · omega
        · have := stepW_lt h (by omega); omega),
      lo_keep hF7 (fun a ha => .inl (heap_lt (env := env) (by omega) (by
        rcases hW7 a ha with h | h <;> simp only [hDbd, hSbd, Hole.Mem, Hole.stop] at h <;> omega))) (o := 88)
        (by omega) hsp]
    exact h88.trans hz5
  have r10_23' : R10 .x23 = R1 .x11 := r10_23.trans (k9_23.trans (r8_23.trans (r7_23.trans (r6_23.trans
    (k5_23.trans (r3_23.trans r2_23))))))
  have r10_22' : R10 .x22 = BitVec.ofNat 64 (8 * d) := r10_22.trans (k9_22.trans (r8_22.trans (r7_22.trans
    (r6_22.trans (k5_22.trans (r3_22.trans (r2_22.trans r1_22)))))))
  have r10_20' : R10 .x20 = q := r10_20.trans (k9_20.trans (r8_20.trans (r7_20.trans (r6_20.trans
    (k5_20.trans r3_20')))))
  have r10_21' : R10 .x21 = BitVec.ofNat 64 d := r10_21.trans (k9_21.trans (r8_21.trans (r7_21.trans
    (r6_21.trans (k5_21.trans r3_21')))))
  refine ofree_run F hw (g := ⟨l5, g4.used - alignSize (8 * d)⟩) (lv := Rb :: Ob :: Mq :: pbs ++ E) (d := d)
    (O := R1 .x11) (q := q) (by omega) ⟨r10_2, hC10.r9, hC10.r8, r10_23', r10_22', r10_20', r10_21'⟩ h58 hA10
    (by rw [r1_11]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) hSt10 (hc10.trans hC9.code) ?_
  intro l6 R11 M11 hd6 ⟨r11_2, r11_8, r11_9, r11_19, r11_20, r11_24, r11_25, r11_27, r11_18, r11_21, r11_12,
    r11_26⟩ hA11 hF11 hSt11 hc11
  -- the elements' drop
  have hne2 : Rb ≠ Ob := fun e => hRE Ob (by simp) e.symm
  have hle2 : (Rb :: Ob :: Mq :: pbs ++ E).erase Ob = Rb :: Mq :: pbs ++ E := by
    simp only [List.cons_append]
    rw [List.erase_cons_tail (by simpa using hne2), List.erase_cons_head]
  rw [r1_11, ← hObd, hle2] at hA11 hF11
  rw [r1_11] at hd6
  have hkO : Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update e0 kOrder (some ⟨O, alignSize (8 * d)⟩)) kStarts (some ⟨S.toNat, alignSize (8 * (n + 2))⟩))
      kSorted (some ⟨D.toNat, alignSize (8 * d)⟩)) kStarts none) kResult (some ⟨Rs.toNat, alignSize (32 * d)⟩))
      kSorted none kOrder = some Ob := by simp [Function.update, kStarts, kSorted, kResult, kOrder, hObd]
  obtain ⟨pk7, hrun7⟩ := tr_free hrun6 hkO hd6
  have hlv11 : ∀ b ∈ E, b ∈ Rb :: Mq :: pbs ++ E := fun b hb => by simp [hb]
  have hC11 := hC10.keep hF11 (fun a ha => wr_step hlv11 (by omega) ha) hal htop r11_2 (r11_9.trans hC10.r9)
    (r11_8.trans hC10.r8) (r11_19.trans hC10.r19) hSt11 hc11
  have hcap11 : ∀ g, g < d → M11.getMem (q + BitVec.ofNat 64 (32 * g) + 8#64) = 0#64 := fun g hg => by
    have hm : Mq.Mem (q + BitVec.ofNat 64 (32 * g) + 8#64).toNat := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      simp only [hMq, Hole.Mem, Hole.stop]; omega
    rw [frame_liveG hA11.1 hF11 (fun a ha => .inr ha) (by omega) Mq (by simp) (by simp) _ hm,
      frame_liveG hA10.1 hF10 (fun a ha => .inr ha) (by omega) Mq (by simp) (by simp) _ hm]
    have := (hmt9 g hg).2.1
    have hgm : g ∈ orderOf (blk ws bi) := (orderOf_perm _).mem_iff.2 (List.mem_range.2 (by rw [hd]; exact hg))
    simp only [hgm, ite_true] at this
    exact this
  have hw11 : WindowsH env sp M11 := hw.after (hc11.trans hC10.code)
  refine elem_ok F.hp F.hL (q := q) (d := d) (R0 := R11) (M := M11) (by omega) ⟨hqb, by omega, hq8⟩ r11_21 hcap11
    hw11 ?_ (d - 1) R11 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, 0, by omega,
      by rw [r11_18, toNat_add_ofNat (by omega)], rfl⟩
  intro R12 r12_2 r12_8 r12_9 r12_12 r12_19 r12_20 r12_24 r12_25 r12_26 r12_27
  -- `members`' buffer freed
  have h20 : M11.getMem (sp + 32#64) = BitVec.ofNat 64 (memCap d) := by
    rw [lo_keep hF11 (fun a ha => .inl (stepW_lt ha (by omega))) (o := 32) (by omega) hsp,
      lo_keep hF10 (fun a ha => .inl (stepW_lt ha (by omega))) (o := 32) (by omega) hsp,
      lo_keep hF9 (fun a ha => .inl (heap_lt (env := env) (by omega) (by
        rcases hW9 a ha with h | h <;> simp only [hMq, hRbd, Hole.Mem, Hole.stop] at h <;> omega))) (o := 32)
        (by omega) hsp,
      slot_k hF8 (o := 32) (by omega) (fun a ha => by
        rcases ha with h | h
        · omega
        · have := stepW_lt h (by omega); omega),
      lo_keep hF7 (fun a ha => .inl (heap_lt (env := env) (by omega) (by
        rcases hW7 a ha with h | h <;> simp only [hDbd, hSbd, Hole.Mem, Hole.stop] at h <;> omega))) (o := 32)
        (by omega) hsp,
      slot_k hF6 (o := 32) (by omega) (fun a ha => by
        rcases ha with h | h
        · omega
        · have := stepW_lt h (by omega); omega),
      lo_keep hF5 (fun a ha => .inl (heap_lt (env := env) (by omega) (by unfold blkW at ha; omega))) (o := 32)
        (by omega) hsp, k3 32 (by omega), k2 32 (by omega), k1 32 (by omega)]
    exact s20
  have hcmd := memCap_ge d
  have hcml := memCap_le d
  refine mfree_run F hw (g := ⟨l6, g4.used - alignSize (8 * d) - alignSize (8 * d)⟩) (lv := Rb :: Mq :: pbs ++ E)
    (cm := memCap d) (q := q) (by omega) ⟨r12_2.trans r11_2, r12_9.trans hC11.r9, r12_8.trans hC11.r8,
      r12_20.trans r11_20⟩ h20 hA11 hSt11 (hc11.trans hC10.code) (fun h0 => absurd h0 (by omega)) ?_
    (fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..))
  intro _ _ l7 R13 M13 hd7 ⟨r13_2, r13_8, r13_9, r13_19, r13_24, r13_25, r13_26, r13_27, r13_12⟩ hA13 hF13 hSt13
    hc13
  -- the block's exit
  have hne3 : Rb ≠ Mq := fun e => hRE Mq (by simp) e.symm
  have hle3 : (Rb :: Mq :: pbs ++ E).erase Mq = Rb :: pbs ++ E := by
    simp only [List.cons_append]
    rw [List.erase_cons_tail (by simpa using hne3), List.erase_cons_head]
  rw [← hMq, hle3] at hA13 hF13
  have hlv13 : ∀ b ∈ E, b ∈ Rb :: pbs ++ E := fun b hb => by simp [hb]
  have hC13 := hC11.keep hF13 (fun a ha => wr_step hlv13 (by omega) ha) hal htop r13_2
    (r13_9.trans (r12_9.trans hC11.r9)) (r13_8.trans (r12_8.trans hC11.r8)) (r13_19.trans (r12_19.trans hC11.r19))
    hSt13 hc13
  have hkM' : Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update e0 kOrder (some ⟨O, alignSize (8 * d)⟩)) kStarts (some ⟨S.toNat, alignSize (8 * (n + 2))⟩))
      kSorted (some ⟨D.toNat, alignSize (8 * d)⟩)) kStarts none) kResult (some ⟨Rs.toNat, alignSize (32 * d)⟩))
      kSorted none) kOrder none kMembers = some Mq := by
    simp only [Function.update, kStarts, kSorted, kResult, kOrder]; simpa [kMembers] using hkM
  obtain ⟨pk8, hrun8⟩ := tr_free hrun7 hkM' hd7
  -- the result's representation
  have hpl : pbs.length = d := by rw [hRes8.1, hd]
  have hpm8 : ∀ Y ∈ pbs, Y ∈ Rb :: Db :: Ob :: Mq :: pbs ++ E := fun Y hY => by simp [hY]
  have hk89 : ∀ Y ∈ pbs, ∀ y : Word, Y.Mem y.toNat → M9.getMem y = M8.getMem y := fun Y hY y hy => hF9 y fun hw => by
    rcases hW9 y hw with h | h
    · exact (in_blk (sp := sp) hA8 hMqL8 hqE hlv8 (by omega) h).2.2.2.2 Y (hpm8 Y hY)
        (fun e => (List.nodup_cons.1 (Heap.canon_nodup hA0.1.2.2.1)).1 (by rw [← e]; simp [hY])) hy
    · exact (in_blk (sp := sp) hA8 (List.mem_cons_self ..) hRE' hlv8 (by omega) h).2.2.2.2 Y (hpm8 Y hY)
        (fun e => hRE Y (by simp [hY]) e) hy
  have hk913 : ∀ Y ∈ Rb :: pbs, ∀ y : Word, Y.Mem y.toNat → M13.getMem y = M9.getMem y := fun Y hY y hy => by
    have h1 : Y ∈ Rb :: Ob :: Mq :: pbs ++ E := by
      rcases List.mem_cons.1 hY with h | h <;> simp [h]
    have h2 : Y ∈ Rb :: Mq :: pbs ++ E := by
      rcases List.mem_cons.1 hY with h | h <;> simp [h]
    have h3 : Y ∈ Rb :: pbs ++ E := by
      rcases List.mem_cons.1 hY with h | h <;> simp [h]
    rw [frame_liveG hA13.1 hF13 (fun a ha => .inr ha) (by omega) Y h3 h3 y hy,
      frame_liveG hA11.1 hF11 (fun a ha => .inr ha) (by omega) Y h2 h2 y hy,
      frame_liveG hA10.1 hF10 (fun a ha => .inr ha) (by omega) Y h1 h1 y hy]
  have hR27 : R13 .x27 = Rs := by
    rw [r13_27, r12_27, r11_27, r10_27, lo_keep hF10 (fun a ha => .inl (stepW_lt ha (by omega))) (o := 80)
      (by omega) hsp, lo_keep hF9 (fun a ha => .inl (heap_lt (env := env) (by omega) (by
        rcases hW9 a ha with h | h <;> simp only [hMq, hRbd, Hole.Mem, Hole.stop] at h <;> omega))) (o := 80)
        (by omega) hsp]
    exact h50'
  have hRmem : ∀ t o, t < d → o < 32 → Rb.Mem (Rs + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 o).toNat :=
    fun t o ht ho => by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      simp only [hRbd, Hole.Mem, Hole.stop]; omega
  have hR0 : ∀ t, t < d → Rb.Mem (Rs + BitVec.ofNat 64 (32 * t)).toNat := fun t ht => by
    rw [toNat_add_ofNat (by omega)]; simp only [hRbd, Hole.Mem, Hole.stop]; omega
  have hpb : ∀ Y ∈ pbs, Y.addr % 8 = 0 ∧ Y.addr + Y.size ≤ 0x78000000 := fun Y hY => by
    have := blk_in hA8 (hpm8 Y hY); exact ⟨this.2.2, by omega⟩
  have hbml : (Model.blockMembersRust (blk ws bi)).length = d := by
    rw [Rv64mc.Proof.Bytecode.BlockMembersW.bm_length, hd]
  have hres := res_final (Rb := Rb) hRbd (by omega) (by omega) hd hpl hxl hxd hRes8 hrt9 hpb hk913 hk89
  rw [← bm_map] at hres
  -- the keys left and the blocks in use
  have hk6 : ∀ g, ∀ k ∈ [kOrder, kStarts, kSorted, kResult, kMembers], kPos g ≠ k := by
    intro g k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp only [kPos, kOrder, kStarts, kSorted, kResult, kMembers] <;>
      omega
  set f : Nat → Hole := fun x => pbs.getD x Rb with hf
  have hfp : ∀ g (h : g < pbs.length), f g = pbs[g] := fun g h => by
    simp only [hf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  have hpbs : pbs = (List.range d).map f := by
    apply List.ext_getElem (by simp [hpl])
    intro g h1 h2
    rw [List.getElem_map, List.getElem_range, hfp g h1]
  have hperm : ((orderOf (blk ws bi)).map f).Perm ((List.range d).map f) := by
    rw [← hd]; exact (orderOf_perm _).map f
  set e8 := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update e0 kOrder (some ⟨O, alignSize (8 * d)⟩)) kStarts
      (some ⟨S.toNat, alignSize (8 * (n + 2))⟩)) kSorted (some ⟨D.toNat, alignSize (8 * d)⟩)) kStarts none) kResult
      (some ⟨Rs.toNat, alignSize (32 * d)⟩)) kSorted none) kOrder none) kMembers none with he8
  have hkept : keptOf e8 d = Rb :: (List.range d).map f := by
    unfold keptOf
    rw [he8]
    rw [List.filterMap_cons]
    simp only [Function.update_of_ne (show kResult ≠ kMembers by decide),
      Function.update_of_ne (show kResult ≠ kOrder by decide), Function.update_of_ne (show kResult ≠ kSorted by decide),
      Function.update_self]
    rw [List.filterMap_map]
    refine congrArg _ (fm_eq fun g hg => ?_)
    have hg' : g < pbs.length := by rw [hpl]; exact List.mem_range.1 hg
    simp only [Function.comp_apply]
    rw [Function.update_of_ne (hk6 g _ (by simp)), Function.update_of_ne (hk6 g _ (by simp)),
      Function.update_of_ne (hk6 g _ (by simp)), Function.update_of_ne (hk6 g _ (by simp)),
      Function.update_of_ne (hk6 g _ (by simp)), Function.update_of_ne (hk6 g _ (by simp)),
      Function.update_of_ne (hk6 g _ (by simp)), Function.update_of_ne (hk6 g _ (by simp)), hkP g hg', hfp g hg']
  have hBM : blockMembersT (blk ws bi) h₀.list = some (l7, e8, pk8) := by
    rw [bm_split, hd, hn]
    have e : P0 (counts (blk ws bi)) ++ opsO d ++ opsK n d ++ opsR d ++ opsD = P0 (counts (blk ws bi)) ++ opsO d ++
        [.alloc kStarts (8 * (n + 2)) 8] ++ [.alloc kSorted (8 * d) 8] ++ [.free kStarts] ++
        [.alloc kResult (32 * d) 8] ++ [.free kSorted] ++ [.free kOrder] ++ [.free kMembers] := by
      simp only [opsK, opsR, opsD, allocV, List.append_assoc, List.cons_append, List.nil_append]
      rw [ite_eq_right_iff.2 (fun h' => by omega), ite_eq_right_iff.2 (fun h' => by omega)]; rfl
    rw [e]; exact hrun8
  have hp2 : pbs.Perm ((orderOf (blk ws bi)).map f) := by
    have h := hperm.symm
    rw [← hpbs] at h
    exact h
  have hpermL : (Rb :: pbs ++ E).Perm (Rb :: (orderOf (blk ws bi)).map f ++ E) :=
    (List.Perm.append_right E hp2).cons Rb
  refine hx R13 M13 ⟨r13_2, r13_9.trans (r12_9.trans hC11.r9), r13_8.trans (r12_8.trans hC11.r8),
    r13_19.trans (r12_19.trans hC11.r19), r13_12.trans hC13.fr.len, ?_, ?_, ?_, hC13.s40, hC13.s30, hC13.s38,
    hC13.fr, hC13.inp, l7, e8, pk8, Rb :: (orderOf (blk ws bi)).map f, _, hBM,
    .inr ⟨Rb, _, rfl, by rw [hR27], by rw [hbml], by rw [hR27]; exact hres⟩, ?_, AllocAt.perm hA13 hpermL,
    hC13.frm, hC13.st, hC13.code⟩
  · rw [hd, r13_24, r12_24, r11_24, r10_24]; exact r9_24
  · rw [hd, r13_25, r12_25, r11_25, r10_25, k9_25, r8_25, r7_25, r6_21, k5_21]; exact r3_21'
  · rw [r13_26, r12_26, r11_26]; exact hC10.s30
  · rw [hd, hkept]; exact hperm.cons Rb











/-- **`block_members`' second half, no nonzero word** (labels 594 to 602, 603 to 625, 641 to 656, 687 to 700, 741 to
748): no order, `starts` allocated, zeroed, summed and freed, the empty result. -/
theorem members_zero_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needA : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp) (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hstkA : env.stackLimit.toNat + needA ≤ sp.toNat) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0) {res base bp : Word} {ws : List Word}
    {bi : Nat} {E : List Hole} {h₀ : LHeap} (hstop : Stp p Q (blk ws bi) h₀)
    (hx : ∀ R M, BlkOut env sp res base bp ws bi E h₀ M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1518, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ZeroOut env sp res base bp ws bi E h₀ M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1188, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨hz, r2, r9, r8, r19, r21, r23, -, -, -, ⟨⟨s40, s30, s50⟩, s38, s58⟩, hFr, hIn, l0, e0, pk0, u0, hrun0, hA0,
    hF0, hSt0, hcode0⟩ := hI
  have hC0 : Cm env sp res base bp ws bi E M0 R M := ⟨r2, r9, r8, r19, hFr, s40, s30, s38, hIn, hF0, hSt0, hcode0⟩
  have hal := F.al
  have htop := F.top
  have hsl := hw.stackLimit_ge
  have hstk := F.stk
  have hle := hw.heapEnd_le
  have hlay := env.layout
  have hsp : sp.toNat + 0xb0 < 2 ^ 64 := by omega
  have hL16 := blk_length_le ws bi
  have hg0 := zero_groups hz
  have he0 := zero_env hrun0
  subst he0
  obtain ⟨n, hn⟩ : ∃ n, (blk ws bi).length = n := ⟨_, rfl⟩
  rw [hn] at hL16 s50 s58
  have hcs : BlockMembers.counts (blk ws bi) = [] := by unfold BlockMembers.counts; rw [hg0]; rfl
  have hrun : run (P0 (counts (blk ws bi))) h₀.list (fun _ => none) = some (l0, fun _ => none, pk0) := by
    rw [hcs, P0_nil]; exact hrun0
  have hsuf : ∀ a c : List Op, a ++ c = opsO 0 ++ opsK n 0 ++ opsR 0 ++ opsD →
      run (P0 (counts (blk ws bi)) ++ a) h₀.list (fun _ => none) = none → blockMembersT (blk ws bi) h₀.list = none :=
    fun a c hc h => bm_none (a := a) (c := c) (by rw [hg0, hn]; exact hc) h
  have e32 : (sp + 32#64).toNat = sp.toNat + 32 := toNat_add_ofNat (by omega)
  -- `s6 = 0`, `members`' capacity `0`, the flag
  refine zero_run F.hp F.hL hw hal htop (by omega) r2 hcode0 ?_
  intro R1 r1_2 r1_8 r1_9 r1_19 r1_21 r1_22 r1_20 r1_26 r1_23 r1_18
  have hF1 : FrameW (fun a => a.toNat = sp.toNat + 32) M (M.setMem (sp + 32#64) 0#64) :=
    (FrameW.refl _ M).setMem e32
  have hA1 := allocAt_keep' hA0 hF1 fun a ha => by
    refine ⟨by rw [ha]; have := env.stat_le_stack; omega, fun c hc hm => ?_⟩
    have := hA0.1.2.2.1.hole c hc
    rw [hA0.1.2.1] at this
    simp only [Hole.Mem, Hole.stop] at hm this; rw [ha] at hm; have := env.layout; omega
  have hC1 := hC0.keep hF1 (fun a ha => wr_slot (lv := E) (o := 0x20) (by omega) (fun b hb => hb) (by omega)
    (.inl ha)) hal htop r1_2 (r1_9.trans r9) (r1_8.trans r8) (r1_19.trans r19) (EnvH.static_setMem_stack hSt0
    (by omega)) (by rw [MachineState.code_setMem])
  have hx18 : R1 .x18 = BitVec.ofNat 64 n := r1_18.trans s58
  -- `starts`
  refine starts_run F hw (R := R1) (M := M.setMem (sp + 32#64) 0#64) (g := ⟨l0, u0⟩) (lv := E) (n := n) (by omega)
    ⟨r1_2, hC1.r9, hC1.r8, hx18⟩ hA1 hC1.st (by rw [MachineState.code_setMem]; exact hcode0)
    (fun hn' fr st r' m' h2 hacc => hstop fr st r' m' h2 (hsuf [.alloc kStarts (8 * (n + 2)) 8]
      ([.free kStarts] ++ opsR 0 ++ opsD) (by simp [opsO, opsK, opsR, opsD, allocV])
      (tr_none hrun hn')) hacc) (fun _ _ _ _ _ _ h0 => absurd (r1_26.symm.trans h0) (by decide)) ?_
  intro S g2 R3 M3 hga2 ⟨r3_27, r3_24, r3_25, r3_11, r3_12, r3_2, r3_8, r3_9, r3_18, r3_19, r3_20, r3_21, r3_22, r3_23,
    r3_26, hA3, hfr3, hSb, hSt3', hS8, hst3, hF3, hSt3, hc3⟩ _
  set Sb : Hole := ⟨S.toNat, alignSize (8 * (n + 2))⟩ with hSbd
  have hla2 := Shared.le_alignSize (8 * (n + 2))
  obtain ⟨pk2, hrun2⟩ := tr_alloc (k := kStarts) hrun hga2
  have hE2 : ∀ b ∈ E, b ∈ Sb :: E := fun b hb => List.mem_cons_of_mem _ hb
  have hC3 := hC1.keep hF3 (fun a ha => wr_slots (fun b hb => hb) (by omega) ha) hal htop r3_2 (r3_9.trans hC1.r9)
    (r3_8.trans hC1.r8) (r3_19.trans hC1.r19) hSt3 hc3
  have k3 : ∀ o, o < 0xb0 → M3.getMem (sp + BitVec.ofNat 64 o) =
      (M.setMem (sp + 32#64) 0#64).getMem (sp + BitVec.ofNat 64 o) :=
    fun o ho => lo_keep hF3 (fun a ha => by rcases ha with h | h; exact .inr h.1; exact .inl (stepW_lt h (by omega)))
      ho hsp
  have h50 : M3.getMem (sp + 80#64) = BitVec.ofNat 64 (8 * n) := by
    rw [k3 80 (by omega), MachineState.getMem_setMem_ne (fun h => by
      have := congrArg BitVec.toNat h; rw [toNat_add_ofNat (by omega), e32] at this; omega)]
    exact s50
  have hw3 : WindowsH env sp M3 := hw.after (hc3.trans (by rw [MachineState.code_setMem]; exact hcode0))
  obtain ⟨hSb', hSt'', hS8'⟩ := blk_in hA3 (List.mem_cons_self ..)
  simp only [hSbd] at hSb' hSt'' hS8'
  -- the prefix sums
  refine pre2_ok F.hp F.hL (n := n) (N := 0) (f := fun _ => 0) (R0 := R3) (Me := M3) (sp := sp) (by omega) (by omega)
    htop hal ⟨by rw [r3_27]; omega, by rw [r3_27]; omega, by rw [r3_27]; omega⟩ hw3 ?_ R3 M3
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ r3_2 (r3_18.trans hx18) h50
    (by rw [r3_27]; exact hst3.congr fun b _ => (cntG_zero _ b).symm) (FrameW.refl _ _) hSt3 rfl
  intro R5 M5 ⟨hK5, r5_18, hst5, hF5, hSt5, hc5⟩
  obtain ⟨k5_2, k5_8, k5_9, k5_19, k5_20, k5_21, k5_22, k5_23, k5_24, k5_25, k5_26, k5_27⟩ := id hK5
  have hSOE : Sb ∉ E := hfr3
  rw [r3_27] at hF5
  obtain ⟨hA5, -, -⟩ := blk_frame (sp := sp) hA3 (List.mem_cons_self ..) hSOE hE2 (by omega) (n := 8 * (n + 2))
    (by simp only [hSbd]; omega) hF5
  have hC5 := hC3.keep hF5 (fun a ha => wr_blk hA3 (List.mem_cons_self ..) hSOE hE2
    (by omega) (by unfold blkW at ha; simp only [hSbd, Hole.Mem, Hole.stop]; omega)) hal htop (k5_2.trans r3_2)
    (k5_9.trans hC3.r9) (k5_8.trans hC3.r8) (k5_19.trans hC3.r19) hSt5 hc5
  have hz5 : ¬ R5 .x26 = 0#64 := by rw [k5_26, r3_26, r1_26]; decide
  -- no `sorted`
  refine srt_zero F.hp F.hL hw hal htop (by omega) (k5_2.trans r3_2) hz5 (hc5.trans hC3.code) ?_
  intro R6 r6_2 r6_8 r6_9 r6_18 r6_19 r6_20 r6_21 r6_22 r6_23 r6_24 r6_27 r6_25 r6_26
  have e88 : (sp + 88#64).toNat = sp.toNat + 88 := toNat_add_ofNat (by omega)
  have hF6 : FrameW (fun a => a.toNat = sp.toNat + 88) M5 (M5.setMem (sp + 88#64) (R5 .x26)) :=
    (FrameW.refl _ M5).setMem e88
  have hA6 := allocAt_keep' hA5 hF6 fun a ha => by
    refine ⟨by rw [ha]; have := env.stat_le_stack; omega, fun c hc hm => ?_⟩
    have := hA5.1.2.2.1.hole c hc
    rw [hA5.1.2.1] at this
    simp only [Hole.Mem, Hole.stop] at hm this; rw [ha] at hm; have := env.layout; omega
  have hC6 := hC5.keep hF6 (fun a ha => wr_slot (lv := E) (o := 0x58) (by omega) (fun b hb => hb) (by omega)
    (.inl ha)) hal htop r6_2 (r6_9.trans hC5.r9) (r6_8.trans hC5.r8) (r6_19.trans hC5.r19)
    (EnvH.static_setMem_stack hSt5 (by omega)) (by rw [MachineState.code_setMem])
  -- `starts` freed, the empty result
  have hkS : Function.update (fun _ => none) kStarts (some ⟨S.toNat, alignSize (8 * (n + 2))⟩) kStarts = some Sb := by
    simp [hSbd]
  refine drop_run F hra hstkA hw (g := g2) (lv := E) (d := 0) (n := n) (S := S) (by omega) (by omega)
    ⟨r6_2, hC6.r9, hC6.r8, r6_27.trans (k5_27.trans r3_27), r6_24.trans (k5_24.trans r3_24), r6_25⟩ hC6.fr.cmax
    hA6 hC6.st (hC6.code) (fun _ h0 => absurd h0 (by omega)) ?_ (fun _ _ _ _ _ h0 => absurd h0 (by omega))
  intro l' R7 M7 _ hd' ⟨r7_2, r7_8, r7_9, r7_19, r7_20, r7_21, r7_22, r7_23, r7_25, r7_26, r7_18, r7_24, r7_27⟩ hA7 hF7
    hSt7 hc7
  obtain ⟨pk4, hrun4⟩ := tr_free hrun2 hkS hd'
  have hC7 := hC6.keep hF7 (fun a ha => wr_step (fun b hb => hb) (by omega) ha) hal htop r7_2 (r7_9.trans hC6.r9)
    (r7_8.trans hC6.r8) (r7_19.trans hC6.r19) hSt7 hc7
  have h58 : ¬ M7.getMem (sp + 88#64) = 0#64 := by
    rw [lo_keep hF7 (fun a ha => .inl (stepW_lt ha (by omega))) (o := 88) (by omega) hsp,
      MachineState.getMem_setMem_eq]; exact hz5
  -- no `members`' buffer
  refine tail_zero F.hp F.hL hw hal htop (by omega) r7_2 h58 ?_
  intro R8 r8_2 r8_8 r8_9 r8_19 r8_20 r8_24 r8_25 r8_27 r8_12 r8_26
  have h20 : M7.getMem (sp + 32#64) = BitVec.ofNat 64 0 := by
    rw [lo_keep hF7 (fun a ha => .inl (stepW_lt ha (by omega))) (o := 32) (by omega) hsp,
      MachineState.getMem_setMem_ne (fun h => by
        have := congrArg BitVec.toNat h; rw [e88, toNat_add_ofNat (by omega)] at this; omega),
      lo_keep hF5 (fun a ha => .inl (heap_lt (env := env) (by omega) (by unfold blkW at ha; omega))) (o := 32)
        (by omega) hsp, k3 32 (by omega)]
    exact MachineState.getMem_setMem_eq
  refine mfree_run F hw (g := ⟨l', g2.used - alignSize (8 * (n + 2))⟩) (lv := E) (cm := 0) (q := R8 .x20) (by omega)
    ⟨r8_2, r8_9.trans hC7.r9, r8_8.trans hC7.r8, rfl⟩ h20 hA7 hSt7 hC7.code ?_ (fun h0 => absurd h0 (by omega))
    (fun h0 => absurd h0 (by omega))
  intro _ R9 r9_2 r9_8 r9_9 r9_19 r9_24 r9_25 r9_26 r9_27 r9_12
  obtain ⟨pkF, hBM⟩ : ∃ pk, blockMembersT (blk ws bi) h₀.list = some (l', Function.update (Function.update
      (Function.update (Function.update (Function.update (fun _ => none) kStarts
      (some ⟨S.toNat, alignSize (8 * (n + 2))⟩)) kStarts none) kSorted none) kOrder none) kMembers none, pk) := by
    rw [bm_split, hg0, hn, List.length_nil]
    have h1 := run_app hrun4 (run_free1 (k := kSorted) (freeK_none (by simp [Function.update, kStarts, kSorted])))
    obtain ⟨pk5, h1⟩ := h1
    have h2 := run_app h1 (run_free1 (k := kOrder) (freeK_none (by simp [Function.update, kStarts, kSorted, kOrder])))
    obtain ⟨pk6, h2⟩ := h2
    have h3 := run_app h2 (run_free1 (k := kMembers)
      (freeK_none (by simp [Function.update, kStarts, kSorted, kOrder, kMembers])))
    obtain ⟨pk7, h3⟩ := h3
    have e : P0 (BlockMembers.counts (blk ws bi)) ++ opsO 0 ++ opsK n 0 ++
        opsR 0 ++ opsD = P0 (BlockMembers.counts (blk ws bi)) ++ [.alloc kStarts (8 * (n + 2)) 8] ++
        [.free kStarts] ++ [.free kSorted] ++ [.free kOrder] ++ [.free kMembers] := by
      simp [opsO, opsK, opsR, opsD, allocV]
    rw [e]; exact ⟨_, h3⟩
  have hbm0 : Model.blockMembersRust (blk ws bi) = [] := by
    have := (Model.blockMembersRust_perm (blk ws bi)).length_eq
    rw [hg0] at this; exact List.length_eq_zero_iff.1 this
  refine hx R9 M7 ⟨r9_2, r9_9.trans (r8_9.trans hC7.r9), r9_8.trans (r8_8.trans hC7.r8),
    r9_19.trans (r8_19.trans hC7.r19), r9_12.trans (r8_12.trans hC7.fr.len), ?_, ?_, ?_, hC7.s40, hC7.s30, hC7.s38,
    hC7.fr, hC7.inp, l', _, pkF, [], _, hBM, .inl ⟨hbm0, by rw [r9_27, r8_27, r7_27], rfl⟩, ?_, by simpa using hA7,
    hC7.frm, hC7.st, hC7.code⟩
  · rw [r9_24, r8_24, r7_24, hg0]; rfl
  · rw [r9_25, r8_25, r7_25, r6_25, hg0]; rfl
  · rw [r9_26, r8_26]; exact hC7.s30
  · rw [hg0]; simp [keptOf, Function.update, kResult, kStarts, kSorted, kOrder, kMembers]


end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.members_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.members_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.members_zero_ok' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rv64mc.ProofF.BytecodeNew.Members.members_zero_ok
