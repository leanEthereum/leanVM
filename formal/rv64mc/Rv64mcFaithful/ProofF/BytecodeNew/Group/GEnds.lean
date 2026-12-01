/-
  Rv64mcFaithful.ProofF.BytecodeNew.Group.GEnds

  **The grouping loop's two ends** in `Bytecode::new`: the entry (labels 498 to 507, `gentry_ok`) from the pilot's sort
  loop's exit (`Ex`) to the loop's head with `members` empty (`GSt` at 0), and the drop of the sorted pairs (labels 562
  to 576, `gfree_ok`) from the last pair grouped to `Cut.GrpOut`, `HoleList::deallocate` exact, the trace completed by
  `opsF` and recast as the block's (`gOps_full`, from `groupOpsP_eq`).

  ## Main results

  * `gentry_ok`, `gOps_full`, `slots_keep20`, `gfree_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Group.GDefs
import Rv64mc.Heap.BlockMembers.NewTSpec

namespace Rv64mc.ProofF.BytecodeNew.Grp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.Heap.BlockMembers
open Rv64mc.Model (groupStep groupByWordRust wordPairs chunksW)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Spec.Walk (HalvesAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

set_option rv_sym.heap true in
/-- **The grouping loop's entry** (labels 498 to 507): `members` empty (`(0, 8, 0)` at `sp + 0x80`), the cursor at
the first pair, to the loop's head with no pair grouped. -/
theorem gentry_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap}
    (hx : ∀ N R M, GSt env sp res base bp ws ib E h₀ M0 N 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, M⟩) :
    ∀ (Mh : MachineState) (N : Word) (l : HoleList) (u : Nat) R M,
      Ex env sp Mh E (sortedPairs (blk ws ib)) N l u R M → (sortedPairs (blk ws ib)).length ≤ 16384 →
      Slots sp res base bp ws ib M → InputAt env sp E M base ws → FrameW (WrN env sp E) M0 M →
      M.code = M0.code →
      (∃ e pk, run (gOps (blk ws ib) 0) h₀.list (fun _ => none) = some (l, e, pk) ∧
        e kPairs = some ⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ ∧ ∀ k, k ≠ kPairs → e k = none) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 996, ret, top⟩ :: rest, R, M⟩ := by
  intro Mh N l u R M hI hm hSl hIn hF hcode hrun
  have hp := F.hp
  have hL := F.hL
  obtain ⟨h2, h9, h8, h18, h19, h21, h22, h23, hA, hArr, -, hSt, -⟩ := id hI
  have hlay := env.layout
  have hle := hw.heapEnd_le
  have hstk := F.stk
  have hal16 := F.al
  have htop := F.top
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  set m := (sortedPairs (blk ws ib)).length with hm_def
  have hcan := hA.1.2.2.1
  have hNb := hcan.block _ (List.mem_cons_self ..)
  have hm0 : 0 < m := by have := hNb.1; simp only [minSize] at this; omega
  simp only [Hole.stop] at hNb
  have hbot := hA.1.1
  have htp := hA.1.2.1
  dsimp only at hbot htp hNb
  have hN8 := Nat.mod_eq_zero_of_dvd hNb.2.1
  have hNt : N.toNat + 16 * m ≤ env.alloc.top := by rw [← htp]; exact hNb.2.2.2.2
  have hsz : (BitVec.ofNat 64 m <<< 4) = BitVec.ofNat 64 (16 * m) :=
    BitVec.eq_of_toNat_eq (by rw [shl4_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hm0' : BitVec.ofNat 64 m ≠ 0#64 := fun e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this; omega
  have hK := Bag.mk (And.intro hA (And.intro hArr (And.intro hSl (And.intro hIn (And.intro hF hrun)))))
  clear hA hArr hSl hIn hF hrun hI hcan
  have hI' : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x19 = 2056#64 ∧ R .x23 = N ∧
      R .x22 = N ∧ R .x21 = BitVec.ofNat 64 m ∧ R .x18 = BitVec.ofNat 64 (16 * m) :=
    ⟨h2, h9, h19, h23, h22, h21, by rw [h18, hsz]⟩
  rv_introT hI'
  rv_symT hp stop [1036] with [hL]
  all_goals obtain ⟨hA, hArr, hSl, hIn, hF, e, pk, hrun, ek, eo⟩ := hK.get
  · exact (hw.after hcode).noCodeAt (hw.stackObj (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)) (by omega)
  · exact (hw.after (by simp only [MachineState.code_setMem, hcode])).noCodeAt
      (hw.stackObj (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)) (by omega)
  · exact (hw.after (by simp only [MachineState.code_setMem, hcode])).noCodeAt
      (hw.stackObj (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)) (by omega)
  · exact absurd hc hm0'
  · exact absurd hc hm0'
  -- the loop's head with no pair grouped
  have es : ∀ o : Nat, o < 0xb0 → (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  have e128 := es 128 (by norm_num)
  have e136 := es 136 (by norm_num)
  have e144 := es 144 (by norm_num)
  have hFS : FrameW (fun a => sp.toNat + 0x80 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x98) M
      (((M.setMem (sp + 128#64) 0#64).setMem (sp + 136#64) 8#64).setMem (sp + 144#64) 0#64) :=
    (((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem
      ⟨by omega, by omega⟩).setMem
      ⟨by omega, by omega⟩
  have hW : ∀ a : Word, sp.toNat + 0x80 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x98 → WrN env sp E a :=
    fun a ⟨h1, h2⟩ => .inl ⟨by omega, by omega⟩
  have hgo : gOps (blk ws ib) 0 = opsC m ++ opsS m ++ groupOpsP [] := by simp [gOps, hm_def]
  refine hx N _ _ ⟨by omega, hm0, hm, 8#64, [], ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    by show N = N + BitVec.ofNat 64 (16 * 0); simp, rfl, rfl⟩, ?_⟩
  have hms : msOf (blk ws ib) 0 = [] := rfl
  refine ⟨Fm.keep ⟨hSl, hIn, hArr, hF, hSt, hcode⟩ hFS hW (fun a h h' => by omega) (fun a h h' => by omega)
      (EnvH.static_setMem_stack (EnvH.static_setMem_stack (EnvH.static_setMem_stack hSt (by omega))
        (by omega)) (by omega))
      (by simp only [MachineState.code_setMem]) (by omega) (by omega) hN8 (by omega), ?_, ?_, ?_, fun _ => rfl,
    ⟨rfl, by simp [hms], fun r hr => absurd hr (by simp [hms])⟩, fun r hr => absurd hr (by simp [hms]), l, e, pk, u,
    hrun, ek, by rw [hms]; exact eo kMembers (by unfold kMembers kPairs; omega), fun g hg => absurd hg (by simp), ?_⟩
  · rw [hms, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]; rfl
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [hms]; exact MachineState.getMem_setMem_eq
  · rw [hms]
    simp only [mbOf, membersBuf, ite_true, List.head?_nil, Option.toList_none, List.append_nil]
    exact allocAt_keep' hA hFS fun a ⟨h1, h2⟩ => ⟨fun h => by omega, fun g hg hgm => by
      have := hA.1.2.2.1.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega⟩

/-- **The grouping trace complete is the block's**: the per-pair grouping of all the sorted pairs is `groupOps` on
the groups' counts (`groupOpsP_eq`), whose sum is the pairs' count. -/
theorem gOps_full (b : List Word) :
    gOps b (sortedPairs b).length ++ opsF = opsC (counts b).sum ++ opsS (counts b).sum ++ groupOps 0 0 (counts b) ++
      opsF := by
  rw [gOps, List.take_length, groupOpsP_eq, counts_sum]
  rfl

/-- `slots_keep` where the frame keeps every slot but `sp + 0x20` (`members`' capacity's copy, label 573). -/
theorem slots_keep20 {sp res base bp : Word} {ws : List Word} {ib : Nat} {M M' : MachineState}
    (h : Slots sp res base bp ws ib M) (hal : sp.toNat % 8 = 0) (hsp : sp.toNat + 0x80 < 2 ^ 64)
    (hk : ∀ o, o < 0x80 → o ≠ 0x20 → M'.getMem (sp + BitVec.ofNat 64 o) = M.getMem (sp + BitVec.ofNat 64 o)) :
    Slots sp res base bp ws ib M' := by
  obtain ⟨hF, ⟨h40, h30, h50⟩, h38, h58⟩ := h
  refine ⟨hF.keep hal hsp fun o ho => hk o ?_ ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  · rw [← h40]; exact hk 0x40 (by norm_num) (by norm_num)
  · rw [← h30]; exact hk 0x30 (by norm_num) (by norm_num)
  · rw [← h50]; exact hk 0x50 (by norm_num) (by norm_num)
  · rw [← h38]; exact hk 0x38 (by norm_num) (by norm_num)
  · rw [← h58]; exact hk 0x58 (by norm_num) (by norm_num)

-- measured 332k (`#count_heartbeats`, `Elab.async false`): one run with `deallocate`
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **The drop of the sorted pairs** (labels 562 to 576), after the last pair grouped: `deallocate` of the pairs
(`HoleList::deallocate`, exact), `used` lowered, `members`' header read back, its capacity copied to `sp + 0x20`; the
trace becomes the block's up to `opsF` (`groupOpsP_eq`: the per-pair grouping is `groupOps` on the counts). -/
theorem gfree_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap} {N : Word}
    (hx : ∀ R M, GrpOut env sp res base bp ws ib E h₀ M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1154, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GSt env sp res base bp ws ib E h₀ M0 N (sortedPairs (blk ws ib)).length R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1124, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  obtain ⟨-, hm0, hm, q, pbs, ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25⟩, hG⟩ := id hI
  obtain ⟨hFm, h80, h88, h90, hq8, hRA, hCA, l, e, pk, u, hrun, ek, emb, epb, hA⟩ := id hG
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  have hstk := F.stk
  have hal16 := F.al
  have htop := F.top
  have I := img_of F.hae
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  have hok := env.alloc_ok
  have hheap := I.heap
  have hstat := I.stat
  have hok' : env.alloc.heap + env.alloc.statSize ≤ env.staticLo.toNat ∨ env.staticHi.toNat ≤ env.alloc.heap :=
    hok.2.2.2.2
  set m := (sortedPairs (blk ws ib)).length with hm_def
  have hmsg : msOf (blk ws ib) m = groupByWordRust (blk ws ib) := by
    rw [msOf, hm_def, List.take_length, groupByWordRust_eq]
  have hd0 : 0 < (msOf (blk ws ib) m).length := by
    rw [hmsg]
    have h1 := counts_sum (blk ws ib)
    rcases hg : groupByWordRust (blk ws ib) with _ | ⟨g, gs⟩
    · simp [counts, hg] at h1; omega
    · simp
  have hne : msOf (blk ws ib) m ≠ [] := fun h => by rw [h] at hd0; simp at hd0
  have hmb : mbOf (msOf (blk ws ib) m) q = some ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) m).length)⟩ := by
    simp [mbOf, membersBuf, hne]
  rw [hmb] at hA emb
  set E' := (⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) m).length)⟩ : Hole) :: pbs ++ E with hE'
  have hA0 : AllocAt env.alloc M ⟨l, u⟩ (⟨N.toNat, 16 * m⟩ :: E') := by
    simpa [hE', List.cons_append] using hA
  clear hA
  have hA' := hA0
  obtain ⟨⟨hbot, htp, hcan, hused⟩, hfs, hpo, hbo, hto, huo, hHA0⟩ := hA'
  dsimp only at hbot htp hcan hused huo hHA0
  simp only [List.map_cons, List.sum_cons] at hused
  have hbN := hcan.block _ (List.mem_cons_self ..)
  simp only [Hole.stop] at hbN
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hHA : HolesAt (memNat M) 0 8 ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 8) l.holes := by
    rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + env.alloc.firstNextOff by rw [I.fn]]
    rw [I.so, I.no] at hHA0; exact hHA0
  have hHO := holesOk_of_canon hcan
  have hsz : (BitVec.ofNat 64 (16 * m)).toNat = 16 * m := by rw [BitVec.toNat_ofNat]; omega
  have halS : alignSize (16 * m) = 16 * m := alignSize_eq ⟨2 * m, by omega⟩ (by simp only [minSize]; omega)
  have hl := (List.pairwise_append.1 hcan.disj).2.1
  have hXmem : (⟨N.toNat, 16 * m⟩ : Hole) ∈ (⟨N.toNat, 16 * m⟩ :: E' : List Hole) := List.mem_cons_self ..
  obtain ⟨l', hd4, hc4, hb4, ht4⟩ := deallocate_canon _ _ _ hcan hXmem
  rw [List.erase_cons_head] at hc4
  rw [hbot] at hb4
  rw [htp] at ht4
  have hd4' : l.deallocate N.toNat (alignSize (BitVec.ofNat 64 (16 * m)).toNat) = some l' := by
    rw [hsz, halS]; exact hd4
  have hPne := hcan.addr_ne (List.mem_append_right _ hXmem)
  have hPc : N.toNat = l.bottom ∨ l.bottom + 16 ≤ N.toNat := by
    have hb8 := hcan.align.1
    have hbx' := hbN
    dsimp only at hb8 hbx' hPne
    omega
  have e32 : (sp + 32#64).toNat = sp.toNat + 32 := toNat_add_ofNat (by omega)
  have hd := F.hdea l
  have hSt := hFm.static
  have hcode := hFm.code
  have hK := Bag.mk (And.intro hRA (And.intro hCA (And.intro hrun (And.intro hFm (And.intro ek (And.intro emb
    (And.intro epb (And.intro hG (And.intro hmsg (And.intro hmb (And.intro hne hd0)))))))))))
  have hI' : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x19 = 2056#64 ∧ R .x23 = N ∧
      R .x18 = BitVec.ofNat 64 (16 * m) ∧ R .x21 = BitVec.ofNat 64 (msOf (blk ws ib) m).length ∧ R .x25 = q :=
    ⟨h2, h9, h19, h23, h18, h21, h25⟩
  clear hRA hCA hrun hFm ek emb epb hG hI hmsg hmb hne hd0
  have hK2 := Bag.mk (And.intro hm_def hE')
  clear_value m E'
  clear hm_def hE'
  rv_introT hI'
  rv_symT hp stop [1154] with [hL] using [hd]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | (show N.toNat + alignSize (BitVec.ofNat 64 (16 * m)).toNat ≤ l.top; rw [hsz, halS]; omega)
    | (show ∀ g ∈ l.holes, Disj g ⟨N.toNat, alignSize (BitVec.ofNat 64 (16 * m)).toNat⟩
       rw [hsz, halS]; exact fun g hg => hcan.hole_live hg hXmem)
    | (intro fr st r' m' hs' _
       exfalso
       have h3 : l.deallocate N.toNat (alignSize (BitVec.ofNat 64 (16 * m)).toNat) = none := hs'.2
       rw [hd4'] at h3; exact absurd h3 (by simp))
    | exact hw.after hcode
    | exact hw.alloc (by omega) (by omega) (by omega)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17, hcode])).noCodeAt
        (hw.stackObj (by omega) (by omega))
        (by omega)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17, hcode])).noCodeAt
        (hw.alloc (by omega) (by omega) (by omega)) (by omega)
    | (show memNat M ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 16) = l.bottom
       rw [e8, show env.alloc.heap + 8 + 16 = env.alloc.heap + env.alloc.bottomOff by rw [I.bo]]; rw [hbo, hbot])
    | (show memNat M ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 24) = l.top
       rw [e8, show env.alloc.heap + 8 + 24 = env.alloc.heap + env.alloc.topOff by rw [I.tpo]]; rw [hto, htp])
    | (show (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat % 8 = 0; omega)
    | (show N.toNat % 8 = 0; exact Nat.mod_eq_zero_of_dvd hbN.2.1)
    | omega
  obtain ⟨hRA, hCA, hrun, hFm, ek, emb, epb, -, hmsg, -, -, hd0⟩ := hK.get
  obtain ⟨hm_def, hE'⟩ := hK2.get
  simp only [hd4'] at hret1_16
  obtain ⟨hH4, -, hx11⟩ := hret1_16
  rw [hsz, halS] at hx11
  -- the step's write set
  let W : Word → Prop := fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
    a.toNat = env.alloc.heap + 16 ∨ (∃ g ∈ l.holes, g.Mem a.toNat) ∨
    (⟨N.toNat, 16 * m⟩ : Hole).Mem a.toNat ∨ (∃ g ∈ l'.holes, g.Mem a.toNat)
  have hkD : FrameW W M m1 := fun a ha => hret1_14 a fun hw' => ha (by
    rcases deallocW_sub rfl rfl e8 (by omega) hw' with h3 | h3 | h3 | h3 | ⟨l'', hl', h3⟩
    · exact .inl h3
    · exact .inr (.inl h3)
    · exact .inr (.inr (.inl h3))
    · have h4 : (⟨N.toNat, alignSize (BitVec.ofNat 64 (16 * m)).toNat⟩ : Hole).Mem a.toNat := h3
      rw [hsz, halS] at h4
      exact .inr (.inr (.inr (.inl h4)))
    · have : l.deallocate N.toNat (alignSize (BitVec.ofNat 64 (16 * m)).toNat) = some l'' := hl'
      rw [hd4'] at this
      cases this
      exact .inr (.inr (.inr (.inr h3))))
  have hWE : ∀ a, W a → ∀ b ∈ E', ¬ b.Mem a.toNat := by
    rintro a (⟨h3, h4⟩ | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨g, hg, hgm⟩) b hb hbm
    · have := hcan.block b (List.mem_cons_of_mem _ hb); simp only [Hole.Mem, Hole.stop] at hbm this; omega
    · have := hcan.block b (List.mem_cons_of_mem _ hb); simp only [Hole.Mem, Hole.stop] at hbm this; omega
    · exact (hcan.hole_live hg (List.mem_cons_of_mem _ hb)).not_mem hgm hbm
    · have hd' := (List.pairwise_cons.1 hl).1 b hb
      simp only [Disj, Hole.stop, Hole.Mem] at hd' hbm h3; omega
    · exact (hc4.hole_live hg hb).not_mem hgm hbm
  have hW1 : ∀ a, W a → WrN env sp E a := by
    intro a hw'
    rcases hw' with ⟨h3, h4⟩ | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨g, hg, hgm⟩
    · exact .inl ⟨h3, by omega⟩
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · have := hcan.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      exact .inr (.inr ⟨by omega, by omega, fun b hb => hWE a (.inr (.inr (.inl ⟨g, hg, hgm⟩))) b
        (by rw [hE']; simp [hb])⟩)
    · simp only [Hole.Mem, Hole.stop] at h3
      exact .inr (.inr ⟨by omega, by omega, fun b hb => hWE a (.inr (.inr (.inr (.inl h3)))) b
        (by rw [hE']; simp [hb])⟩)
    · have := hc4.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      exact .inr (.inr ⟨by omega, by omega, fun b hb => hWE a (.inr (.inr (.inr (.inr ⟨g, hg, hgm⟩)))) b
        (by rw [hE']; simp [hb])⟩)
  -- the two stores
  let W2 : Word → Prop := fun a => W a ∨ a = sp + 32#64 ∨ a = BitVec.ofNat 64 env.alloc.heap
  have hF2 : FrameW W2 M ((MachineState.setMem m1 (sp + 32#64) (MachineState.getMem m1 (sp + 128#64))).setMem
      (BitVec.ofNat 64 env.alloc.heap) (MachineState.getMem m1 (BitVec.ofNat 64 env.alloc.heap) - r1 .x11)) :=
    ((hkD.mono fun a h => Or.inl h).setMem (.inr (.inl rfl))).setMem (.inr (.inr rfl))
  have hW2 : ∀ a, W2 a → WrN env sp E a := by
    rintro a (h | rfl | rfl)
    · exact hW1 a h
    · exact .inl ⟨by rw [e32]; omega, by rw [e32]; omega⟩
    · exact .inr (.inl ⟨by rw [eH], by rw [eH]; omega⟩)
  have hW2E : ∀ a, W2 a → ∀ b ∈ E', ¬ b.Mem a.toNat := by
    rintro a (h | rfl | rfl) b hb hbm
    · exact hWE a h b hb hbm
    · have := hcan.block b (List.mem_cons_of_mem _ hb); simp only [Hole.Mem, Hole.stop] at hbm this; rw [e32] at hbm
      omega
    · have := hcan.block b (List.mem_cons_of_mem _ hb); simp only [Hole.Mem, Hole.stop] at hbm this; rw [eH] at hbm
      omega
  have hlow : ∀ o, o < 0x80 → o ≠ 0x20 → MachineState.getMem ((MachineState.setMem m1 (sp + 32#64)
      (MachineState.getMem m1 (sp + 128#64))).setMem (BitVec.ofNat 64 env.alloc.heap)
      (MachineState.getMem m1 (BitVec.ofNat 64 env.alloc.heap) - r1 .x11)) (sp + BitVec.ofNat 64 o) =
      M.getMem (sp + BitVec.ofNat 64 o) := fun o h1 h2 => hF2 _ fun hw' => by
    have e : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := toNat_add_ofNat (by omega)
    rcases hw' with (⟨h3, h4⟩ | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨g, hg, hgm⟩) | h3 | h3
    · rw [e] at h4; omega
    · rw [e] at h3; omega
    · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; rw [e] at hgm; omega
    · simp only [Hole.Mem, Hole.stop] at h3; rw [e] at h3; omega
    · have := hc4.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; rw [e] at hgm; omega
    · have := congrArg BitVec.toNat h3; rw [e, e32] at this; omega
    · have := congrArg BitVec.toNat h3; rw [e, eH] at this; omega
  have hkS : ∀ o, 0x80 ≤ o → o < 0xa0 → MachineState.getMem m1 (sp + BitVec.ofNat 64 o) =
      M.getMem (sp + BitVec.ofNat 64 o) := fun o h1 h2 => hkD _ fun hw' => by
    have e : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := toNat_add_ofNat (by omega)
    rcases hw' with ⟨h3, h4⟩ | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨g, hg, hgm⟩
    · rw [e] at h4; omega
    · rw [e] at h3; omega
    · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; rw [e] at hgm; omega
    · simp only [Hole.Mem, Hole.stop] at h3; rw [e] at h3; omega
    · have := hc4.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; rw [e] at hgm; omega
  -- the allocator after `used -=`
  have hM1 : ∀ x, x < 2 ^ 64 → x ≠ sp.toNat + 32 →
      memNat (m1.setMem (sp + 32#64) (m1.getMem (sp + 128#64))) x = memNat m1 x := fun x hx hne =>
    memNat_setMem_ne hx (by rw [e32]; exact hne)
  have hkeep : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat (m1.setMem (sp + 32#64) (m1.getMem (sp + 128#64))) (env.alloc.heap + o) =
        memNat M (env.alloc.heap + o) := by
    intro o ho
    rw [I.fs, I.bo, I.tpo, I.po] at ho
    have ho' : o = 8 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by simpa using ho
    rw [hM1 _ (by omega) (by omega)]
    unfold memNat
    rw [hkD _ ?_]
    dsimp only [W]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rintro (⟨h3, -⟩ | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨g, hg, hgm⟩)
    · omega
    · omega
    · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
    · simp only [Hole.Mem, Hole.stop] at h3; omega
    · have := hc4.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
  have hHA4 : HolesAt (memNat (m1.setMem (sp + 32#64) (m1.getMem (sp + 128#64)))) env.alloc.sizeOff
      env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff) l'.holes := by
    rw [I.so, I.no, I.fn]; rw [e8] at hH4
    refine holesAt_congr hH4 (hM1 _ (by omega) (by omega)) fun g hg => ?_
    have := hc4.hole g hg
    simp only [Hole.stop, minSize] at this
    exact ⟨hM1 _ (by omega) (by omega), hM1 _ (by omega) (by omega)⟩
  have hu0 : (m1.getMem (BitVec.ofNat 64 env.alloc.heap)).toNat = u := by
    rw [hkD _ ?_, ← memNat_word eH]
    · have := huo
      rw [I.uo, Nat.add_zero] at this
      exact this
    dsimp only [W]
    rw [eH]
    rintro (⟨h3, -⟩ | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨g, hg, hgm⟩)
    · omega
    · omega
    · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
    · simp only [Hole.Mem, Hole.stop] at h3; omega
    · have := hc4.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
  have hv : (m1.getMem (BitVec.ofNat 64 env.alloc.heap) - r1 .x11).toNat = u - (⟨N.toNat, 16 * m⟩ : Hole).size := by
    rw [BitVec.toNat_sub, hu0, hx11]; simp only; omega
  obtain ⟨hA4, -⟩ := dealloc_step (M1 := m1.setMem (sp + 32#64) (m1.getMem (sp + 128#64)))
    (own := [⟨N.toNat, 16 * m⟩]) (τ := 0) hA0 (List.mem_singleton_self _)
    (fun b hb => by rw [List.mem_singleton.1 hb]; exact hXmem)
    (by show l.deallocate N.toNat (alignSize (16 * m)) = some l'; rw [halS]; exact hd4)
    hHA4 hkeep I.uo eH hv
  rw [List.erase_cons_head] at hA4
  -- the trace
  obtain ⟨pk1, hr1⟩ := run_free1 (l := l) (k := kPairs) (e := e) ek hd4
  obtain ⟨pk2, hr2⟩ := run_app_some hrun hr1
  rw [hm_def] at hr2
  change (run (gOps (blk ws ib) (sortedPairs (blk ws ib)).length ++ opsF) _ _) = _ at hr2
  rw [gOps_full] at hr2
  have hFm' := hFm
  obtain ⟨hSl, hIn, -, hF0, -, -⟩ := hFm'
  have hal8 : sp.toNat % 8 = 0 := by omega
  refine hx _ _ ?_
  dsimp only [GrpOut]
  rw [← hmsg]
  refine ⟨hd0, rfl, rfl, rfl, rfl, ?_, ?_, (slots_keep20 hSl hal8 (by omega) hlow).2,
    (slots_keep20 hSl hal8 (by omega) hlow).1, hIn.keep (fun _ h => h) (hF2.mono hW2), q, pbs, l', _, pk2,
    u - 16 * m, ?_, ?_, hr2, ?_, fun g hg => ?_, ?_, hF0.trans hF2 hW2, ?_, ?_⟩
  · show MachineState.getMem m1 (sp + 144#64) = _
    rw [hkS 0x90 (by norm_num) (by norm_num)]; exact h90
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e32, eH]; omega)), MachineState.getMem_setMem_eq,
      hkS 0x80 (by norm_num) (by norm_num)]
    exact h80
  · show MachineState.getMem m1 (sp + 136#64) = _
    rw [hkS 0x88 (by norm_num) (by norm_num)]; exact h88
  · have hb8 : ∀ b ∈ pbs, b.addr % 8 = 0 ∧ b.addr < 2 ^ 64 := fun b hb => by
      have := hcan.block b (by rw [hE']; simp [hb])
      simp only [Hole.stop] at this
      exact ⟨Nat.mod_eq_zero_of_dvd this.2.1, by omega⟩
    refine hRA.keep hb8 fun y hy => hF2 y fun hw' => ?_
    rcases hy with ⟨h1, h2⟩ | ⟨b, hb, hbm⟩
    · have := memCap_ge (msOf (blk ws ib) m).length
      have : 32 * memCap (msOf (blk ws ib) m).length ≤ alignSize (32 * memCap (msOf (blk ws ib) m).length) := by
        unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
      have hfq := hRA.2.1
      exact hW2E y hw' ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) m).length)⟩ (by rw [hE']; simp)
        ⟨h1, by simp only [Hole.stop]; omega⟩
    · exact hW2E y hw' b (by rw [hE']; simp [hb]) hbm
  · rw [Function.update_of_ne (by unfold kMembers kPairs; omega)]; exact emb
  · rw [Function.update_of_ne (by unfold kPos kPairs; omega)]; exact epb g hg
  · rw [hE'] at hA4; simpa using hA4
  · exact EnvH.static_setMem (EnvH.static_setMem_stack hret1_15 (by omega)) (by rw [eH]; omega)
  · simp only [MachineState.code_setMem, hret1_17, hcode]


end Rv64mc.ProofF.BytecodeNew.Grp

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.gentry_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.gentry_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.gOps_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.gOps_full

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.gfree_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.gfree_ok
