/-
  Rv64mcFaithful.ProofF.BytecodeNew.Group.GPush

  **The grouping loop's two stores** in `Bytecode::new` (`group_by_word`'s `for (word, position) in pairs`): a new
  group pushed onto `members` (labels 508 to 517, `members.push((word, vec![position]))` with the vector already
  allocated and `members` already grown, `PushSt`), and a position pushed onto the last group's vector (labels 528 to
  536, the vector already grown where it was full, `RepSt`). Each ends the pair: back to the loop's head (label 518)
  with `GSt` for `t + 1` pairs, or, after the last pair, to the drop of the pairs (label 562).

  The memory halves (`push_gmem`, `rep_gmem`) take the stores' memory as an explicit term and give `GMem` for `t + 1`:
  the groups `msOf b (t + 1)` (the Model's `groupStep`) with their capacities, the heap unchanged (`run` already
  covered `gOps b (t + 1)` in `PushSt`/`RepSt`), the frame (`Fm.keep`): the stores lie in blocks in use that are not
  the caller's `E`, nor the pairs, nor the fixed slots. Neither step calls anything nor stops.

  ## Main results

  * `push_gmem`, `gpush_ok`: the new group's push
  * `rep_gmem`, `grep_exit`, `grep_ok`: the position's push
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Group.GDefs

namespace Rv64mc.ProofF.BytecodeNew.Grp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.Heap.BlockMembers
open Rv64mc.Model (groupStep groupByWordRust wordPairs chunksW)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Spec.Walk (HalvesAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **The new group's push on memory** (labels 508 to 515): its four words at `q + 32 |ms|`, the length at
`sp + 0x90`; the groups after `t + 1` pairs. -/
theorem push_gmem {env : EnvH} {sp res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap}
    {M0 M : MachineState} {N q : Word} {t : Nat} {pbs : List Hole} {pn : Nat} {x : Word × BitVec 16}
    (hsl : env.stackLimit.toNat ≤ sp.toNat) (hal : sp.toNat % 8 = 0) (htop : sp.toNat + 0xc8 ≤ 0xc0000000)
    (hle : env.alloc.top ≤ 0x78000000) (hst0 : 0xa0000000 ≤ env.stackLimit.toNat)
    (hHt : env.alloc.top ≤ env.alloc.heap)
    (hsucc : msOf (blk ws ib) (t + 1) = msOf (blk ws ib) t ++
      [(x.1, [x.2])])
    (hFm : Fm env sp res base bp ws ib E M0 N M)
    (h80 : M.getMem (sp + 0x80#64) = BitVec.ofNat 64 (memCap ((msOf (blk ws ib) t).length + 1)))
    (h88 : M.getMem (sp + 0x88#64) = q)
    (hRA : ResultAt M q (msOf (blk ws ib) t) pbs) (hCA : CapsAt M q (msOf (blk ws ib) t))
    (hH : HalvesAt M (BitVec.ofNat 64 pn) [x.2])
    (hHp : Hp env E h₀ N (sortedPairs (blk ws ib)).length (gOps (blk ws ib) (t + 1))
      (some ⟨q.toNat, alignSize (32 * memCap ((msOf (blk ws ib) t).length + 1))⟩) (pbs ++ [⟨pn, 16⟩]) M) :
    GMem env sp res base bp ws ib E h₀ M0 N (t + 1) q (pbs ++ [⟨pn, 16⟩])
      (((((M.setMem (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length)) x.1).setMem
        (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 8#64) 1#64).setMem
        (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 16#64) (BitVec.ofNat 64 pn)).setMem
        (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 24#64) 1#64).setMem
        (sp + 144#64) (BitVec.ofNat 64 (msOf (blk ws ib) t).length + 1#64)) := by
  have hss := env.stat_le_stack
  set n := (msOf (blk ws ib) t).length with hn_def
  set m := (sortedPairs (blk ws ib)).length with hm_def
  have hnt : n ≤ t := (msOf_length (blk ws ib) t).trans (min_le_left _ _)
  obtain ⟨l, e, pk, u, hrun, ek, emb, epb, hA⟩ := hHp
  have hcan := hA.1.2.2.1
  have hbot : l.bottom = env.alloc.bottom := hA.1.1
  have htp : l.top = env.alloc.top := hA.1.2.1
  set S := alignSize (32 * memCap (n + 1)) with hS
  have hpw := (List.pairwise_append.1 hcan.disj).2.1
  simp only [Option.toList_some, List.cons_append, List.append_assoc] at hpw
  obtain ⟨hdN, hpw⟩ := List.pairwise_cons.1 hpw
  obtain ⟨hdq, -⟩ := List.pairwise_cons.1 hpw
  have hqb := hcan.block ⟨q.toNat, S⟩ (by simp)
  simp only [Hole.stop] at hqb
  have hq8 := Nat.mod_eq_zero_of_dvd hqb.2.1
  have hmc := memCap_ge (n + 1)
  have hSge : 32 * memCap (n + 1) ≤ S := by
    rw [hS]; unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hqt : q.toNat + S ≤ env.alloc.top := by rw [← htp]; exact hqb.2.2.2.2
  have hqbot : env.alloc.bottom ≤ q.toNat := by rw [← hbot]; exact hqb.2.2.2.1
  have hlive : ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (⟨q.toNat, S⟩ : Hole) :: (pbs ++ ([⟨pn, 16⟩] ++ E))),
      env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧ b.addr % 8 = 0 := fun b hb => by
    have := hcan.block b (by
      simp only [Option.toList_some, List.cons_append, List.append_assoc]; exact hb)
    exact ⟨by rw [← hbot]; exact this.2.2.2.1, by rw [← htp]; exact this.2.2.2.2,
      Nat.mod_eq_zero_of_dvd this.2.1⟩
  -- the member's slot is apart from every other block in use
  have hslot : ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (pbs ++ ([⟨pn, 16⟩] ++ E))), ∀ y, q.toNat ≤ y →
      y < q.toNat + S → ¬ b.Mem y := by
    intro b hb y h1 h2 hby
    rcases List.mem_cons.1 hb with rfl | hb
    · exact (hdN ⟨q.toNat, S⟩ (List.mem_cons_self ..)).not_mem hby ⟨h1, h2⟩
    · exact (hdq b hb).not_mem ⟨h1, h2⟩ hby
  have e0 : (q + BitVec.ofNat 64 (32 * n)).toNat = q.toNat + 32 * n := toNat_add_ofNat (by omega)
  have eo : ∀ o : Nat, o < 32 → (q + BitVec.ofNat 64 (32 * n) + BitVec.ofNat 64 o).toNat = q.toNat + 32 * n + o :=
    fun o ho => by rw [toNat_add_ofNat (by omega), e0]
  have e8 := eo 8 (by norm_num)
  have e16 := eo 16 (by norm_num)
  have e24 := eo 24 (by norm_num)
  have e144 : (sp + 144#64).toNat = sp.toNat + 144 := toNat_add_ofNat (by omega)
  let W : Word → Prop := fun y =>
    (q.toNat + 32 * n ≤ y.toNat ∧ y.toNat < q.toNat + 32 * n + 32) ∨ y = sp + 144#64
  have hF : FrameW W M (((((M.setMem (q + BitVec.ofNat 64 (32 * n)) x.1).setMem
        (q + BitVec.ofNat 64 (32 * n) + 8#64) 1#64).setMem
        (q + BitVec.ofNat 64 (32 * n) + 16#64) (BitVec.ofNat 64 pn)).setMem
        (q + BitVec.ofNat 64 (32 * n) + 24#64) 1#64).setMem (sp + 144#64) (BitVec.ofNat 64 n + 1#64)) :=
    ((((((FrameW.refl _ _).setMem (.inl ⟨by omega, by omega⟩)).setMem (.inl ⟨by omega, by omega⟩)).setMem
      (.inl ⟨by omega, by omega⟩)).setMem (.inl ⟨by omega, by omega⟩)).setMem (.inr rfl))
  have hWl : ∀ y, W y → ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (pbs ++ ([⟨pn, 16⟩] ++ E))), ¬ b.Mem y.toNat := by
    rintro y (⟨h1, h2⟩ | rfl) b hb hby
    · exact hslot b hb y.toNat (by omega) (by omega) hby
    · have hb' : b ∈ (⟨N.toNat, 16 * m⟩ :: (⟨q.toNat, S⟩ : Hole) :: (pbs ++ ([⟨pn, 16⟩] ++ E))) := by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
      have := (hlive b hb').2.1
      simp only [Hole.Mem, Hole.stop] at hby this; rw [e144] at hby; omega
  have hNb := hlive _ (List.mem_cons_self ..)
  simp only [Hole.stop] at hNb
  have hpb := hlive ⟨pn, 16⟩ (by simp)
  simp only [Hole.stop] at hpb
  have hkL : ∀ y : Word, (∃ b ∈ (⟨N.toNat, 16 * m⟩ :: (pbs ++ ([⟨pn, 16⟩] ++ E))), b.Mem y.toNat) →
      _ := fun y ⟨b, hb, hbm⟩ => hF y fun hw' => hWl y hw' b hb hbm
  have hkq : ∀ y : Word, q.toNat ≤ y.toNat → y.toNat < q.toNat + 32 * n → _ := fun y h1 h2 => hF y fun hw' => by
    rcases hw' with ⟨h3, h4⟩ | rfl
    · omega
    · rw [e144] at h1; omega
  have hkS : ∀ o, o < 0x90 → _ := fun o (ho : o < 0x90) => hF (sp + BitVec.ofNat 64 o) fun hw' => by
    have e : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := toNat_add_ofNat (by omega)
    rcases hw' with ⟨h3, h4⟩ | h3
    · rw [e] at h3 h4; omega
    · have := congrArg BitVec.toNat h3; rw [e, e144] at this; omega
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h => Tactic.ne_of_toNat h
  have hsp144 : sp.toNat + 144 < q.toNat ∨ q.toNat + S ≤ sp.toNat := by omega
  have hpn64 : (BitVec.ofNat 64 pn).toNat = pn := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hHn : HalvesAt (((((M.setMem (q + BitVec.ofNat 64 (32 * n)) x.1).setMem
        (q + BitVec.ofNat 64 (32 * n) + 8#64) 1#64).setMem
        (q + BitVec.ofNat 64 (32 * n) + 16#64) (BitVec.ofNat 64 pn)).setMem
        (q + BitVec.ofNat 64 (32 * n) + 24#64) 1#64).setMem (sp + 144#64) (BitVec.ofNat 64 n + 1#64))
      (BitVec.ofNat 64 pn) [x.2] := by
    rw [halvesAt_iff (by rw [hpn64]; omega) (by simp; omega)] at hH ⊢
    intro k hk
    simp only [List.length_singleton] at hk
    obtain rfl : k = 0 := by omega
    rw [getHalfword_keep hF (b := BitVec.ofNat 64 pn + BitVec.ofNat 64 (2 * 0)) ?_]
    · exact hH 0 hk
    · intro hw'
      have ea : (alignToDword (BitVec.ofNat 64 pn + BitVec.ofNat 64 (2 * 0))).toNat = pn := by
        rw [toNat_alignToDword, toNat_add_ofNat (by rw [hpn64]; omega), hpn64]; omega
      exact hWl _ hw' ⟨pn, 16⟩ (by simp) ⟨by rw [ea], by rw [ea]; simp only [Hole.stop]; omega⟩
  have hfit := hRA.2.1
  refine ⟨hFm.keep hF (fun y hw' => ?_) (fun y hw' => ?_) (fun y hw' hy => ?_) ?_ ?_ hal (by omega)
    hNb.2.2 (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hw' with ⟨h1, h2⟩ | rfl
    · exact .inr (.inr ⟨by omega, by omega, fun b hb => hWl y (.inl ⟨h1, h2⟩) b (by simp [hb])⟩)
    · exact .inl ⟨by rw [e144]; omega, by rw [e144]; omega⟩
  · rintro ⟨h3, h4⟩
    rcases hw' with ⟨h1, h2⟩ | rfl
    · omega
    · rw [e144] at h3 h4; omega
  · exact hWl y hw' _ (List.mem_cons_self ..) ⟨hy.1, by simp only [Hole.stop]; exact hy.2⟩
  · exact EnvH.static_setMem_stack (static_heap (static_heap (static_heap (static_heap hFm.static
      (by omega)) (by omega)) (by omega)) (by omega)) (by rw [e144]; omega)
  · simp only [MachineState.code_setMem]
  · rw [hsucc, List.length_append, List.length_singleton]
    exact (hkS 0x80 (by norm_num)).trans h80
  · exact (hkS 0x88 (by norm_num)).trans h88
  · rw [hsucc, List.length_append, List.length_singleton, show (0x90#64 : Word) = 144#64 from rfl,
      MachineState.getMem_setMem_eq, ← Rv64mc.Proof.Bytecode.StartsB.add_ofNat]
  · rw [hsucc]; simp
  · have hb8 : ∀ b ∈ pbs, b.addr % 8 = 0 ∧ b.addr < 2 ^ 64 := fun b hb => by
      have := hlive b (by simp [hb])
      simp only [Hole.stop] at this
      exact ⟨this.2.2, by omega⟩
    rw [hsucc]
    refine resultAt_snoc (hRA.keep hb8 fun y hy => ?_) ?_ (by omega)
    · rcases hy with ⟨h1, h2⟩ | ⟨b, hb, hbm⟩
      · exact hkq y h1 h2
      · exact hkL y ⟨b, by simp [hb], hbm⟩
    · refine ⟨?_, 1, ?_, ?_, ?_, le_rfl, show (16 : Nat) = alignSize (2 * 1) by decide, hHn⟩
      · rw [MachineState.getMem_setMem_ne (hne _ _ (by rw [e0, e144]; omega)),
          MachineState.getMem_setMem_ne (hne _ _ (by rw [e0, e24]; omega)),
          MachineState.getMem_setMem_ne (hne _ _ (by rw [e0, e16]; omega)),
          MachineState.getMem_setMem_ne (hne _ _ (by rw [e0, e8]; omega)), MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne (hne _ _ (by rw [e8, e144]; omega)),
          MachineState.getMem_setMem_ne (hne _ _ (by rw [e8, e24]; omega)),
          MachineState.getMem_setMem_ne (hne _ _ (by rw [e8, e16]; omega)), MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne (hne _ _ (by rw [e16, e144]; omega)),
          MachineState.getMem_setMem_ne (hne _ _ (by rw [e16, e24]; omega)), MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne (hne _ _ (by rw [e24, e144]; omega)), MachineState.getMem_setMem_eq]; rfl
  · rw [hsucc]
    refine capsAt_snoc (capsAt_keep hCA fun r hr => hkq _ ?_ ?_) ?_
    · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
    · have hr' : r < n := hr
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
    · rw [MachineState.getMem_setMem_ne (hne _ _ (by rw [e8, e144]; omega)),
        MachineState.getMem_setMem_ne (hne _ _ (by rw [e8, e24]; omega)),
        MachineState.getMem_setMem_ne (hne _ _ (by rw [e8, e16]; omega)), MachineState.getMem_setMem_eq]; rfl
  · rw [hsucc]
    have hmb : mbOf (msOf (blk ws ib) t ++ [(x.1, [x.2])]) q = some ⟨q.toNat, S⟩ := by
      simp [mbOf, membersBuf, hS, hn_def]
    rw [hmb]
    refine ⟨l, e, pk, u, hrun, ek, emb, epb, allocAt_keep' hA hF fun y hw' => ⟨?_, fun g hg hgm => ?_⟩⟩
    · rcases hw' with ⟨h1, h2⟩ | rfl
      · omega
      · rw [e144]; omega
    · rcases hw' with ⟨h1, h2⟩ | rfl
      · have hm' : (⟨q.toNat, S⟩ : Hole).Mem y.toNat := by simp only [Hole.Mem, Hole.stop]; omega
        exact (hcan.hole_live hg (b := ⟨q.toNat, S⟩) (by simp)).not_mem hgm hm'
      · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; rw [e144] at hgm; omega

-- measured 984k (`#count_heartbeats`, `Elab.async false`): one executor run, the new group's four stores
set_option maxHeartbeats 1500000 in
set_option rv_sym.heap true in
/-- **The new group's push** (labels 508 to 517): from `PushSt` to the loop's head with `GSt (t + 1)`, or, after the
last pair, to label 562. -/
theorem gpush_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap} {N : Word} {t : Nat}
    (hloop : t + 1 < (sortedPairs (blk ws ib)).length →
      ∀ R M, GSt env sp res base bp ws ib E h₀ M0 N (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, M⟩)
    (hexit : t + 1 = (sortedPairs (blk ws ib)).length →
      ∀ R M, GSt env sp res base bp ws ib E h₀ M0 N (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1124, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PushSt env sp res base bp ws ib E h₀ M0 N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1016, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  obtain ⟨ht, hm, hsucc, hFm, q, pbs, pn, ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25⟩, h20, h27, h8, h80, h88,
    h90,
    hRA, hCA, hH, hHp⟩ := id hI
  have hI' : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x19 = 2056#64 ∧ R .x23 = N ∧
      R .x18 = BitVec.ofNat 64 (16 * (sortedPairs (blk ws ib)).length) ∧
      R .x22 = N + BitVec.ofNat 64 (16 * (sortedPairs (blk ws ib)).length) ∧
      R .x24 = N + BitVec.ofNat 64 (16 * t) ∧
      R .x21 = BitVec.ofNat 64 (msOf (blk ws ib) t).length ∧ R .x25 = q ∧
      R .x20 = (sortedPairs (blk ws ib))[t].1 ∧
      R .x27 = BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) ∧ R .x8 = BitVec.ofNat 64 pn :=
    ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25, h20, h27, h8⟩
  have hle := hw.heapEnd_le
  have hst0 := hw.stackLimit_ge
  have hstk := F.stk
  have hal16 := F.al
  have htop := F.top
  have I := img_of F.hae
  have hHt : env.alloc.top ≤ env.alloc.heap := by rw [I.heap]; omega
  have hnt : (msOf (blk ws ib) t).length ≤ t := (msOf_length _ _).trans (min_le_left _ _)
  have hHp' := hHp
  obtain ⟨l, e, pk, u, -, -, -, -, hA⟩ := hHp'
  have hcan := hA.1.2.2.1
  have hbot : l.bottom = env.alloc.bottom := hA.1.1
  have htp : l.top = env.alloc.top := hA.1.2.1
  have hqb := hcan.block ⟨q.toNat, alignSize (32 * memCap ((msOf (blk ws ib) t).length + 1))⟩ (by simp)
  have hNb := hcan.block ⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ (by simp)
  simp only [Hole.stop] at hqb hNb
  have hmc := memCap_ge ((msOf (blk ws ib) t).length + 1)
  have hSge : 32 * memCap ((msOf (blk ws ib) t).length + 1) ≤
      alignSize (32 * memCap ((msOf (blk ws ib) t).length + 1)) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hqt : q.toNat + 32 * ((msOf (blk ws ib) t).length + 1) ≤ env.alloc.top := by
    rw [← htp]; omega
  have hqbot : env.alloc.bottom ≤ q.toNat := by rw [← hbot]; exact hqb.2.2.2.1
  have hq8 := Nat.mod_eq_zero_of_dvd hqb.2.1
  have hNt : N.toNat + 16 * (sortedPairs (blk ws ib)).length ≤ env.alloc.top := by rw [← htp]; exact hNb.2.2.2.2
  clear hA hcan hqb hNb hSge hmc
  have eo : ∀ o : Nat, o < 32 → (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + BitVec.ofNat 64 o).toNat =
      q.toNat + 32 * (msOf (blk ws ib) t).length + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e0 : (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length)).toNat =
      q.toNat + 32 * (msOf (blk ws ib) t).length := toNat_add_ofNat (by omega)
  have e144 : (sp + 144#64).toNat = sp.toNat + 144 := toNat_add_ofNat (by omega)
  have wq : ∀ a : Word, q.toNat + 32 * (msOf (blk ws ib) t).length ≤ a.toNat →
      a.toNat + 8 ≤ q.toNat + 32 * ((msOf (blk ws ib) t).length + 1) → inWindow a 8 = true :=
    fun a h1 h2 => hw.heap (by omega) (by omega)
  have hnc : ∀ (X : MachineState) (a : Word), X.code = M0.code → inWindow a 8 = true → noCodeAt X a 8 = true :=
    fun X a hc hwin => (hw.after hc).noCodeAt hwin (by omega)
  have w144 : inWindow (sp + 144#64) 8 = true := hw.stackObj (by rw [e144]; omega) (by rw [e144]; omega)
  have hK := Bag.mk (And.intro hsucc (And.intro hFm (And.intro hRA (And.intro hCA (And.intro hH hHp)))))
  have hSt := hFm.static
  have hcode := hFm.code
  clear hsucc hFm hRA hCA hH hHp hI
  rv_introT hI'
  rv_symT hp stop [1036, 1124] with [hL]
  · exact wq _ (by rw [e0]) (by rw [e0]; omega)
  · exact hnc _ _ hcode (wq _ (by rw [e0]) (by rw [e0]; omega))
  · exact wq _ (by rw [eo 8 (by norm_num)]; omega) (by rw [eo 8 (by norm_num)]; omega)
  · exact hnc _ _ (by simp only [MachineState.code_setMem, hcode])
      (wq _ (by rw [eo 8 (by norm_num)]; omega) (by rw [eo 8 (by norm_num)]; omega))
  · exact wq _ (by rw [eo 16 (by norm_num)]; omega) (by rw [eo 16 (by norm_num)]; omega)
  · exact hnc _ _ (by simp only [MachineState.code_setMem, hcode])
      (wq _ (by rw [eo 16 (by norm_num)]; omega) (by rw [eo 16 (by norm_num)]; omega))
  · exact wq _ (by rw [eo 24 (by norm_num)]; omega) (by rw [eo 24 (by norm_num)]; omega)
  · exact hnc _ _ (by simp only [MachineState.code_setMem, hcode])
      (wq _ (by rw [eo 24 (by norm_num)]; omega) (by rw [eo 24 (by norm_num)]; omega))
  · exact hnc _ _ (by simp only [MachineState.code_setMem, hcode]) w144
  all_goals obtain ⟨hsucc, hFm, hRA, hCA, hH, hHp⟩ := hK.get
  all_goals
    have hG := push_gmem (x := (sortedPairs (blk ws ib))[t]) (by omega) (by omega) htop hle hst0 hHt
      hsucc hFm h80 h88 hRA hCA hH hHp
    have e24' : N + BitVec.ofNat 64 (16 * t) + 16#64 = N + BitVec.ofNat 64 (16 * (t + 1)) := by
      rw [BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
        Rv64mc.Proof.Bytecode.StartsB.add_ofNat, show 16 * t + 16 = 16 * (t + 1) by ring]
    have e21' : BitVec.ofNat 64 (msOf (blk ws ib) t).length + 1#64 =
        BitVec.ofNat 64 (msOf (blk ws ib) (t + 1)).length := by
      rw [hsucc, List.length_append, List.length_singleton, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
        Rv64mc.Proof.Bytecode.StartsB.add_ofNat]
  · -- the last pair
    have ht1 : t + 1 = (sortedPairs (blk ws ib)).length := by
      have := congrArg BitVec.toNat hc
      rw [e24', toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
      omega
    refine hexit ht1 _ _ ?_
    exact ⟨by omega, by omega, hm, q, pbs ++ [⟨pn, 16⟩], ⟨rfl, rfl, rfl, rfl, rfl, rfl, e24', e21', rfl⟩,
      hG⟩
  · have ht1 : t + 1 < (sortedPairs (blk ws ib)).length := by
      rcases Nat.lt_or_ge (t + 1) (sortedPairs (blk ws ib)).length with h | h
      · exact h
      · exact absurd (by rw [e24', show t + 1 = (sortedPairs (blk ws ib)).length by omega]) hc
    refine hloop ht1 _ _ ?_
    exact ⟨by omega, by omega, hm, q, pbs ++ [⟨pn, 16⟩], ⟨rfl, rfl, rfl, rfl, rfl, rfl, e24', e21', rfl⟩,
      hG⟩


/-- **A position's push on memory** (labels 528 to 533): the halfword at the last group's vector's end, its length
raised; the groups after `t + 1` pairs. -/
theorem rep_gmem {env : EnvH} {sp res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap}
    {M0 M : MachineState} {N q : Word} {t : Nat} {pbs₀ : List Hole} {b' : Hole} {c' : Nat}
    {x : Word × BitVec 16} {ms₀ : List (Word × List (BitVec 16))} {pos : List (BitVec 16)}
    (hal : sp.toNat % 8 = 0) (htop : sp.toNat + 0xc8 ≤ 0xc0000000)
    (hle : env.alloc.top ≤ 0x78000000)
    (hHt : env.alloc.top ≤ env.alloc.heap) (hsl : env.stackLimit.toNat ≤ sp.toNat)
    (hms : msOf (blk ws ib) t = ms₀ ++ [(x.1, pos)])
    (hsucc : msOf (blk ws ib) (t + 1) = ms₀ ++ [(x.1, pos ++ [x.2])])
    (hFm : Fm env sp res base bp ws ib E M0 N M)
    (h80 : M.getMem (sp + 0x80#64) = BitVec.ofNat 64 (memCap (msOf (blk ws ib) t).length))
    (h88 : M.getMem (sp + 0x88#64) = q)
    (h90 : M.getMem (sp + 0x90#64) = BitVec.ofNat 64 (msOf (blk ws ib) t).length)
    (hR0 : ResultAt M q ms₀ pbs₀) (hC0 : CapsAt M q ms₀)
    (hw0 : M.getMem (q + BitVec.ofNat 64 (32 * ms₀.length)) = x.1)
    (hc8 : M.getMem (q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64) = BitVec.ofNat 64 c')
    (hp16 : M.getMem (q + BitVec.ofNat 64 (32 * ms₀.length) + 16#64) = BitVec.ofNat 64 b'.addr)
    (hlt : pos.length < c') (hcp : c' = posCap (pos.length + 1)) (hsz : b'.size = alignSize (2 * c'))
    (hH : HalvesAt M (BitVec.ofNat 64 b'.addr) pos) (hfit : q.toNat + 32 * (msOf (blk ws ib) t).length < 2 ^ 64)
    (hHp : Hp env E h₀ N (sortedPairs (blk ws ib)).length (gOps (blk ws ib) (t + 1)) (mbOf (msOf (blk ws ib) t) q)
      (pbs₀ ++ [b']) M) :
    GMem env sp res base bp ws ib E h₀ M0 N (t + 1) q (pbs₀ ++ [b'])
      ((M.setHalfword (BitVec.ofNat 64 b'.addr + BitVec.ofNat 64 (2 * pos.length)) x.2).setMem
        (q + BitVec.ofNat 64 (32 * ms₀.length) + 24#64) (BitVec.ofNat 64 pos.length + 1#64)) := by
  have hss := env.stat_le_stack
  have hn : (msOf (blk ws ib) t).length = ms₀.length + 1 := by rw [hms]; simp
  have hn' : (msOf (blk ws ib) (t + 1)).length = ms₀.length + 1 := by rw [hsucc]; simp
  set k := ms₀.length with hk_def
  set m := (sortedPairs (blk ws ib)).length with hm_def
  have hne : msOf (blk ws ib) t ≠ [] := by rw [hms]; simp
  set S := alignSize (32 * memCap (k + 1)) with hS
  have hmb : mbOf (msOf (blk ws ib) t) q = some ⟨q.toNat, S⟩ := by simp [mbOf, membersBuf, hne, hn, hS]
  obtain ⟨l, e, pk, u, hrun, ek, emb, epb, hA⟩ := hHp
  rw [hmb] at hA emb
  have hcan := hA.1.2.2.1
  have hbot : l.bottom = env.alloc.bottom := hA.1.1
  have htp : l.top = env.alloc.top := hA.1.2.1
  have hpw := (List.pairwise_append.1 hcan.disj).2.1
  simp only [Option.toList_some, List.cons_append, List.append_assoc, List.nil_append] at hpw
  obtain ⟨hdN, hpw⟩ := List.pairwise_cons.1 hpw
  obtain ⟨hdq, hpw⟩ := List.pairwise_cons.1 hpw
  obtain ⟨-, hpw2, hdP⟩ := List.pairwise_append.1 hpw
  obtain ⟨hdb, -⟩ := List.pairwise_cons.1 hpw2
  have hblk : ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (some (⟨q.toNat, S⟩ : Hole)).toList ++ (pbs₀ ++ [b']) ++ E),
      env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧ b.addr % 8 = 0 := fun b hb => by
    have := hcan.block b hb
    exact ⟨by rw [← hbot]; exact this.2.2.2.1, by rw [← htp]; exact this.2.2.2.2,
      Nat.mod_eq_zero_of_dvd this.2.1⟩
  have hqb := hblk ⟨q.toNat, S⟩ (by simp)
  have hbb := hblk b' (by simp)
  have hNb := hblk _ (List.mem_cons_self ..)
  simp only [Hole.stop] at hqb hbb hNb
  have hmc := memCap_ge (k + 1)
  have hSge : 32 * memCap (k + 1) ≤ S := by
    rw [hS]; unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have h2c : 2 * c' ≤ b'.size := by
    rw [hsz]; unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hb64 : (BitVec.ofNat 64 b'.addr).toNat = b'.addr := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eA : (BitVec.ofNat 64 b'.addr + BitVec.ofNat 64 (2 * pos.length)).toNat = b'.addr + 2 * pos.length := by
    rw [toNat_add_ofNat (by rw [hb64]; omega), hb64]
  have eL : (q + BitVec.ofNat 64 (32 * k) + 24#64).toNat = q.toNat + 32 * k + 24 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have eAl : (alignToDword (BitVec.ofNat 64 b'.addr + BitVec.ofNat 64 (2 * pos.length))).toNat ≤
      b'.addr + 2 * pos.length ∧ b'.addr ≤ (alignToDword (BitVec.ofNat 64 b'.addr +
        BitVec.ofNat 64 (2 * pos.length))).toNat := by
    rw [toNat_alignToDword, eA]; omega
  let W : Word → Prop := fun y => (b'.addr ≤ y.toNat ∧ y.toNat < b'.addr + b'.size) ∨
    (q.toNat + 32 * k + 24 ≤ y.toNat ∧ y.toNat < q.toNat + 32 * k + 32)
  have hsh : ∀ (X : MachineState) (a : Word) (h : BitVec 16), X.setHalfword a h =
      X.setMem (alignToDword a) (replaceHalfword (X.getMem (alignToDword a)) (byteOffset a / 2) h) :=
    fun _ _ _ => rfl
  have hF : FrameW W M ((M.setHalfword (BitVec.ofNat 64 b'.addr + BitVec.ofNat 64 (2 * pos.length)) x.2).setMem
        (q + BitVec.ofNat 64 (32 * k) + 24#64) (BitVec.ofNat 64 pos.length + 1#64)) := by
    rw [hsh]
    exact ((FrameW.refl _ _).setMem (.inl ⟨by omega, by omega⟩)).setMem (.inr ⟨by omega, by omega⟩)
  -- what the step writes is apart from the other blocks in use
  have hWl : ∀ y, W y → ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (pbs₀ ++ E)), ¬ b.Mem y.toNat := by
    rintro y (⟨h1, h2⟩ | ⟨h1, h2⟩) b hb hby
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact (hdN b' (by simp)).not_mem hby ⟨h1, h2⟩
      · rcases List.mem_append.1 hb with hb | hb
        · exact (hdP b hb b' (by simp)).not_mem hby ⟨h1, h2⟩
        · exact (hdb b hb).not_mem ⟨h1, h2⟩ hby
    · have hqm : (⟨q.toNat, S⟩ : Hole).Mem y.toNat := by simp only [Hole.Mem, Hole.stop]; omega
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (hdN _ (List.mem_cons_self ..)).not_mem hby hqm
      · exact (hdq b (by rcases List.mem_append.1 hb with hb | hb <;> simp [hb])).not_mem hqm hby
  have hqb' : ∀ y, (b'.addr ≤ y ∧ y < b'.addr + b'.size) → ¬ (⟨q.toNat, S⟩ : Hole).Mem y := fun y hy hm' =>
    (hdq b' (by simp)).not_mem hm' hy
  have hWE : ∀ y, W y → WrN env sp E y := by
    intro y hw'
    have hb : ∀ b ∈ E, ¬ b.Mem y.toNat := fun b hb => hWl y hw' b (by simp [hb])
    rcases hw' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr (.inr ⟨by omega, by omega, hb⟩)
    · exact .inr (.inr ⟨by omega, by omega, hb⟩)
  have hkS : ∀ o, o < 0x98 → _ := fun o (ho : o < 0x98) => hF (sp + BitVec.ofNat 64 o) fun hw' => by
    have e : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := toNat_add_ofNat (by omega)
    rcases hw' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [e] at h3 h4 <;> omega
  have hkO : ∀ y : Word, ((∃ b ∈ (⟨N.toNat, 16 * m⟩ :: (pbs₀ ++ E)), b.Mem y.toNat) ∨
      (q.toNat ≤ y.toNat ∧ y.toNat < q.toNat + 32 * k)) → _ := fun y hy => hF y fun hw' => by
    rcases hy with ⟨b, hb, hbm⟩ | ⟨h1, h2⟩
    · exact hWl y hw' b hb hbm
    · rcases hw' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hqb' y.toNat ⟨h3, h4⟩ ⟨h1, by simp only [Hole.stop]; omega⟩
      · omega
  have hhalf : HalvesAt ((M.setHalfword (BitVec.ofNat 64 b'.addr + BitVec.ofNat 64 (2 * pos.length)) x.2).setMem
        (q + BitVec.ofNat 64 (32 * k) + 24#64) (BitVec.ofNat 64 pos.length + 1#64))
      (BitVec.ofNat 64 b'.addr) (pos ++ [x.2]) := by
    have hL : ∀ a : Word, (alignToDword a).toNat ≠ (q + BitVec.ofNat 64 (32 * k) + 24#64).toNat →
        ((M.setHalfword (BitVec.ofNat 64 b'.addr + BitVec.ofNat 64 (2 * pos.length)) x.2).setMem
          (q + BitVec.ofNat 64 (32 * k) + 24#64) (BitVec.ofNat 64 pos.length + 1#64)).getHalfword a =
        (M.setHalfword (BitVec.ofNat 64 b'.addr + BitVec.ofNat 64 (2 * pos.length)) x.2).getHalfword a :=
      fun a ha => getHalfword_keep (W := fun y => y = q + BitVec.ofNat 64 (32 * k) + 24#64)
        ((FrameW.refl _ _).setMem rfl) fun h => ha (congrArg BitVec.toNat h)
    refine halves_push (by rw [hb64]; omega) (by rw [hb64]; omega) hH ?_ fun j hj => ?_
    · rw [hL _ (by
        have := eAl; rw [eL]
        intro h
        exact hqb' (alignToDword (BitVec.ofNat 64 b'.addr + BitVec.ofNat 64 (2 * pos.length))).toNat
          ⟨by omega, by omega⟩ (by simp only [Hole.Mem, Hole.stop]; omega))]
      exact getHalfword_setHalfword_eq _ _ _
    · have ej : (BitVec.ofNat 64 b'.addr + BitVec.ofNat 64 (2 * j)).toNat = b'.addr + 2 * j :=
        by rw [toNat_add_ofNat (by rw [hb64]; omega), hb64]
      rw [hL _ (by
        rw [toNat_alignToDword, ej, eL]
        intro h; exact hqb' (b'.addr + 2 * j - (b'.addr + 2 * j) % 8) ⟨by omega, by omega⟩
          (by simp only [Hole.Mem, Hole.stop]; omega))]
      exact getHalfword_setHalfword_ne (by rw [eA]; omega) (by rw [ej]; omega)
        (fun h => by have := congrArg BitVec.toNat h; rw [eA, ej] at this; omega)
  have hb8 : ∀ b ∈ pbs₀, b.addr % 8 = 0 ∧ b.addr < 2 ^ 64 := fun b hb => by
    have := hblk b (by simp [hb])
    simp only [Hole.stop] at this
    exact ⟨this.2.2, by omega⟩
  have hRk := hR0.keep hb8 fun y hy => hkO y (by
    rcases hy with ⟨h1, h2⟩ | ⟨b, hb, hbm⟩
    · exact .inr ⟨h1, h2⟩
    · exact .inl ⟨b, by simp [hb], hbm⟩)
  have hfR := hR0.2.1
  have e0 : (q + BitVec.ofNat 64 (32 * k)).toNat = q.toNat + 32 * k := toNat_add_ofNat (by omega)
  have eo : ∀ o : Nat, o < 32 → (q + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 o).toNat = q.toNat + 32 * k + o :=
    fun o ho => by rw [toNat_add_ofNat (by omega), e0]
  have hk0 : ∀ o : Nat, o < 24 → _ := fun o (ho : o < 24) => hF (q + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 o)
    fun hw' => by
      rcases hw' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [eo o (by omega)] at h3 h4
      · exact hqb' _ ⟨h3, h4⟩ (by simp only [Hole.Mem, Hole.stop]; omega)
      · omega
  refine ⟨hFm.keep hF hWE (fun y hw' hy => ?_) (fun y hw' hy => ?_) ?_ ?_ hal (by omega) hNb.2.2 (by omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hw' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · exact hWl y hw' _ (List.mem_cons_self ..) ⟨hy.1, by simp only [Hole.stop]; exact hy.2⟩
  · rw [hsh]
    exact static_heap (static_heap hFm.static (by have := eAl; omega)) (by rw [eL]; omega)
  · simp only [MachineState.code_setMem, MachineState.code_setHalfword]
  · rw [hn']; rw [hn] at h80; exact (hkS 0x80 (by norm_num)).trans h80
  · exact (hkS 0x88 (by norm_num)).trans h88
  · rw [hn']; rw [hn] at h90; exact (hkS 0x90 (by norm_num)).trans h90
  · rw [hsucc]; simp
  · rw [hsucc]
    refine resultAt_snoc hRk ⟨?_, c', ?_, ?_, ?_, by simp; omega, hsz, hhalf⟩ (by rw [hn] at hfit; omega)
    · have h0 := hk0 0 (by norm_num)
      rw [BitVec.add_zero] at h0
      rw [h0]; exact hw0
    · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hk0 8 (by norm_num)]; exact hc8
    · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hk0 16 (by norm_num)]; exact hp16
    · rw [MachineState.getMem_setMem_eq]
      show _ = BitVec.ofNat 64 (pos ++ [x.2]).length
      rw [List.length_append, List.length_singleton, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
        Rv64mc.Proof.Bytecode.StartsB.add_ofNat]
  · rw [hsucc]
    refine capsAt_snoc (capsAt_keep hC0 fun r hr => hkO _ (.inr ?_)) ?_
    · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
    · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hk0 8 (by norm_num), hc8, hcp]; simp
  · have hmb' : mbOf (msOf (blk ws ib) (t + 1)) q = some ⟨q.toNat, S⟩ := by
      rw [hsucc]; simp [mbOf, membersBuf, hS, hk_def]
    rw [hmb']
    refine ⟨l, e, pk, u, hrun, ek, emb, epb, allocAt_keep' hA hF fun y hw' => ⟨?_, fun g hg hgm => ?_⟩⟩
    · rcases hw' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rcases hw' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hcan.hole_live hg (b := b') (by simp)).not_mem hgm ⟨h1, h2⟩
      · have hm' : (⟨q.toNat, S⟩ : Hole).Mem y.toNat := by simp only [Hole.Mem, Hole.stop]; omega
        exact (hcan.hole_live hg (b := ⟨q.toNat, S⟩) (by simp)).not_mem hgm hm'

-- measured 233k (`#count_heartbeats`, `Elab.async false`): `rep_gmem` and the groups' step; the pair is `x`, not
-- `(sortedPairs _)[t]`, whose bound proof is costly to elaborate in each term that names it
set_option maxHeartbeats 350000 in
/-- **The position's push's two exits** (labels 535, 536): from the run's final registers and memory, `GSt (t + 1)`
handed to the loop's head, or after the last pair to label 562. -/
theorem grep_exit {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {sp : Word} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {M0 M : MachineState}
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap} {N q : Word} {t : Nat}
    {ms₀ : List (Word × List (BitVec 16))} {pos : List (BitVec 16)} {pbs₀ : List Hole} {b' : Hole} {c' : Nat}
    {x : Word × BitVec 16}
    (hloop : t + 1 < (sortedPairs (blk ws ib)).length →
      ∀ R M, GSt env sp res base bp ws ib E h₀ M0 N (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, M⟩)
    (hexit : t + 1 = (sortedPairs (blk ws ib)).length →
      ∀ R M, GSt env sp res base bp ws ib E h₀ M0 N (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1124, ret, top⟩ :: rest, R, M⟩)
    (ht : t < (sortedPairs (blk ws ib)).length) (hm : (sortedPairs (blk ws ib)).length ≤ 16384)
    (hx : (sortedPairs (blk ws ib))[t]'ht = x)
    (hal : sp.toNat % 8 = 0) (htop : sp.toNat + 0xc8 ≤ 0xc0000000) (hle : env.alloc.top ≤ 0x78000000)
    (hHt : env.alloc.top ≤ env.alloc.heap) (hsl : env.stackLimit.toNat ≤ sp.toNat)
    (hNt : N.toNat + 16 * (sortedPairs (blk ws ib)).length ≤ env.alloc.top)
    (hms : msOf (blk ws ib) t = ms₀ ++ [(x.1, pos)])
    (hFm : Fm env sp res base bp ws ib E M0 N M)
    (h80 : M.getMem (sp + 0x80#64) = BitVec.ofNat 64 (memCap (msOf (blk ws ib) t).length))
    (h88 : M.getMem (sp + 0x88#64) = q)
    (h90 : M.getMem (sp + 0x90#64) = BitVec.ofNat 64 (msOf (blk ws ib) t).length)
    (hR0 : ResultAt M q ms₀ pbs₀) (hC0 : CapsAt M q ms₀)
    (hw0 : M.getMem (q + BitVec.ofNat 64 (32 * ms₀.length)) = x.1)
    (hc8 : M.getMem (q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64) = BitVec.ofNat 64 c')
    (hp16 : M.getMem (q + BitVec.ofNat 64 (32 * ms₀.length) + 16#64) = BitVec.ofNat 64 b'.addr)
    (hlt : pos.length < c') (hcp : c' = posCap (pos.length + 1)) (hsz : b'.size = alignSize (2 * c'))
    (hH : HalvesAt M (BitVec.ofNat 64 b'.addr) pos) (hfit : q.toNat + 32 * (msOf (blk ws ib) t).length < 2 ^ 64)
    (hHp : Hp env E h₀ N (sortedPairs (blk ws ib)).length (gOps (blk ws ib) (t + 1)) (mbOf (msOf (blk ws ib) t) q)
      (pbs₀ ++ [b']) M)
    {R' : Reg → Word} {M' : MachineState} (r2 : R' .x2 = sp) (r9 : R' .x9 = BitVec.ofNat 64 env.alloc.heap)
    (r19 : R' .x19 = 2056#64) (r23 : R' .x23 = N)
    (r18 : R' .x18 = BitVec.ofNat 64 (16 * (sortedPairs (blk ws ib)).length))
    (r22 : R' .x22 = N + BitVec.ofNat 64 (16 * (sortedPairs (blk ws ib)).length))
    (r24 : R' .x24 = N + BitVec.ofNat 64 (16 * t) + 16#64)
    (r21 : R' .x21 = BitVec.ofNat 64 (msOf (blk ws ib) t).length) (r25 : R' .x25 = q)
    (hM' : (M.setHalfword (BitVec.ofNat 64 b'.addr + BitVec.ofNat 64 (2 * pos.length)) x.2).setMem
      (q + BitVec.ofNat 64 (32 * ms₀.length) + 24#64) (BitVec.ofNat 64 pos.length + 1#64) = M') {pc : Nat}
    (hpc : pc = if N + BitVec.ofNat 64 (16 * t) + 16#64 = N + BitVec.ofNat 64 (16 * (sortedPairs (blk ws ib)).length)
      then 1124 else 1036) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R', M'⟩ := by
  have hsucc : msOf (blk ws ib) (t + 1) = ms₀ ++ [(x.1, pos ++ [x.2])] := by
    rw [msOf_succ ht, hms, hx]; simp [groupStep]
  have hG := rep_gmem hal htop hle hHt hsl hms hsucc hFm
    h80 h88 h90 hR0 hC0 hw0 hc8 hp16 hlt hcp hsz hH hfit hHp
  rw [hM'] at hG
  have e24' : N + BitVec.ofNat 64 (16 * t) + 16#64 = N + BitVec.ofNat 64 (16 * (t + 1)) := by
    rw [BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
      Rv64mc.Proof.Bytecode.StartsB.add_ofNat, show 16 * t + 16 = 16 * (t + 1) by ring]
  have e21' : BitVec.ofNat 64 (msOf (blk ws ib) t).length = BitVec.ofNat 64 (msOf (blk ws ib) (t + 1)).length := by
    rw [hms, hsucc]; simp
  have hS : GSt env sp res base bp ws ib E h₀ M0 N (t + 1) R' M' :=
    ⟨by omega, by omega, hm, q, pbs₀ ++ [b'],
      ⟨r2, r9, r19, r23, r18, r22, r24.trans e24', r21.trans e21', r25⟩, hG⟩
  by_cases hc : N + BitVec.ofNat 64 (16 * t) + 16#64 = N + BitVec.ofNat 64 (16 * (sortedPairs (blk ws ib)).length)
  · simp only [hc, ↓reduceIte] at hpc; subst hpc
    refine hexit ?_ _ _ hS
    have := congrArg BitVec.toNat hc
    rw [e24', toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
    omega
  · simp only [hc, ↓reduceIte] at hpc; subst hpc
    refine hloop ?_ _ _ hS
    rcases Nat.lt_or_ge (t + 1) (sortedPairs (blk ws ib)).length with h | h
    · exact h
    · exact absurd (by rw [e24', show t + 1 = (sortedPairs (blk ws ib)).length by omega]) hc

set_option rv_sym.heap true in
/-- **The position's push** (labels 528 to 536): from `RepSt` to the loop's head with `GSt (t + 1)`, or, after the
last pair, to label 562. -/
theorem grep_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap} {N : Word} {t : Nat}
    (hloop : t + 1 < (sortedPairs (blk ws ib)).length →
      ∀ R M, GSt env sp res base bp ws ib E h₀ M0 N (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, M⟩)
    (hexit : t + 1 = (sortedPairs (blk ws ib)).length →
      ∀ R M, GSt env sp res base bp ws ib E h₀ M0 N (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1124, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RepSt env sp res base bp ws ib E h₀ M0 N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1056, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  obtain ⟨ht, hm, ms₀, pos, hms, hFm, q, pbs₀, b', c', ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25⟩, h8, h20,
    h26,
    h80, h88, h90, hR0, hC0, hw0, hc8, hp16, hl24, hlt, hcp, hsz, hH, hfit, hHp⟩ := id hI
  have hI' : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x19 = 2056#64 ∧ R .x23 = N ∧
      R .x18 = BitVec.ofNat 64 (16 * (sortedPairs (blk ws ib)).length) ∧
      R .x22 = N + BitVec.ofNat 64 (16 * (sortedPairs (blk ws ib)).length) ∧
      R .x24 = N + BitVec.ofNat 64 (16 * t) ∧
      R .x21 = BitVec.ofNat 64 (msOf (blk ws ib) t).length ∧ R .x25 = q ∧
      R .x8 = q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) ∧
      R .x20 = BitVec.ofNat 64 pos.length ∧ R .x26 = BitVec.zeroExtend 64 (sortedPairs (blk ws ib))[t].2 :=
    ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25, h8, h20, h26⟩
  have hle := hw.heapEnd_le
  have hst0 := hw.stackLimit_ge
  have hstk := F.stk
  have hal16 := F.al
  have htop := F.top
  have I := img_of F.hae
  have hHt : env.alloc.top ≤ env.alloc.heap := by rw [I.heap]; omega
  have hn : (msOf (blk ws ib) t).length = ms₀.length + 1 := by rw [hms]; simp
  have hne : msOf (blk ws ib) t ≠ [] := by rw [hms]; simp
  have hHp' := hHp
  obtain ⟨l, e, pk, u, -, -, -, -, hA⟩ := hHp'
  rw [show mbOf (msOf (blk ws ib) t) q =
    some ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ by simp [mbOf, membersBuf, hne]] at hA
  have hcan := hA.1.2.2.1
  have htp : l.top = env.alloc.top := hA.1.2.1
  have hbot : l.bottom = env.alloc.bottom := hA.1.1
  have hqb := hcan.block ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ (by simp)
  have hbb := hcan.block b' (by simp)
  have hNb := hcan.block ⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ (by simp)
  simp only [Hole.stop] at hqb hbb hNb
  have hNt : N.toNat + 16 * (sortedPairs (blk ws ib)).length ≤ env.alloc.top := by rw [← htp]; exact hNb.2.2.2.2
  have hmc := memCap_ge (msOf (blk ws ib) t).length
  have hSge : 32 * memCap (msOf (blk ws ib) t).length ≤ alignSize (32 * memCap (msOf (blk ws ib) t).length) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have h2c : 2 * c' ≤ b'.size := by
    rw [hsz]; unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hqt : q.toNat + 32 * (msOf (blk ws ib) t).length ≤ env.alloc.top := by rw [← htp]; omega
  have hqbot : env.alloc.bottom ≤ q.toNat := by rw [← hbot]; exact hqb.2.2.2.1
  have hq8 := Nat.mod_eq_zero_of_dvd hqb.2.1
  have hbt : b'.addr + b'.size ≤ env.alloc.top := by rw [← htp]; exact hbb.2.2.2.2
  have hbbot : env.alloc.bottom ≤ b'.addr := by rw [← hbot]; exact hbb.2.2.2.1
  have hb8 := Nat.mod_eq_zero_of_dvd hbb.2.1
  clear hA hcan hqb hbb hSge hmc hNb
  have hb64 : (BitVec.ofNat 64 b'.addr).toNat = b'.addr := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e0 : (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length)).toNat =
      q.toNat + 32 * (msOf (blk ws ib) t).length := toNat_add_ofNat (by omega)
  have e16 : q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 18446744073709551600#64 =
      q + BitVec.ofNat 64 (32 * ms₀.length) + 16#64 := BitVec.eq_of_toNat_eq (by
    rw [Rv64mc.Proof.Runtime.CloneT.toNat_add_neg (k := 16) rfl (by rw [e0]; omega), e0,
      toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega)
  have e24 : q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 18446744073709551608#64 =
      q + BitVec.ofNat 64 (32 * ms₀.length) + 24#64 := BitVec.eq_of_toNat_eq (by
    rw [Rv64mc.Proof.Runtime.CloneT.toNat_add_neg (k := 8) rfl (by rw [e0]; omega), e0,
      toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega)
  have ehw : M.getMem (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 18446744073709551600#64) +
      BitVec.ofNat 64 pos.length <<< 1 = BitVec.ofNat 64 b'.addr + BitVec.ofNat 64 (2 * pos.length) := by
    have hs1 : BitVec.ofNat 64 pos.length <<< 1 = BitVec.ofNat 64 (2 * pos.length) := by
      apply BitVec.eq_of_toNat_eq; rw [shl1_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [e16, hp16, hs1]
  have eA : (BitVec.ofNat 64 b'.addr + BitVec.ofNat 64 (2 * pos.length)).toNat = b'.addr + 2 * pos.length := by
    rw [toNat_add_ofNat (by rw [hb64]; omega), hb64]
  have e16n : (q + BitVec.ofNat 64 (32 * ms₀.length) + 16#64).toNat = q.toNat + 32 * ms₀.length + 16 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e24n : (q + BitVec.ofNat 64 (32 * ms₀.length) + 24#64).toNat = q.toNat + 32 * ms₀.length + 24 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hnc : ∀ (X : MachineState) (a : Word) (w : Nat), X.code = M0.code → inWindow a w = true → 0 < w →
      noCodeAt X a w = true := fun X a w hc hwin hw0 => (hw.after hc).noCodeAt hwin hw0
  have w16 : inWindow (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 18446744073709551600#64) 8 = true :=
    by rw [e16]; exact hw.heap (by rw [e16n]; omega) (by rw [e16n]; omega)
  have a16 : (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 18446744073709551600#64).toNat % 8 = 0 := by
    rw [e16, e16n]; omega
  have wH : inWindow (M.getMem (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 18446744073709551600#64) +
      BitVec.ofNat 64 pos.length <<< 1) 2 = true := by
    rw [ehw]; exact hw.heap (by rw [eA]; omega) (by rw [eA]; omega)
  have aH : (M.getMem (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 18446744073709551600#64) +
      BitVec.ofNat 64 pos.length <<< 1).toNat % 2 = 0 := by rw [ehw, eA]; omega
  have w24 : inWindow (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 18446744073709551608#64) 8 = true :=
    by rw [e24]; exact hw.heap (by rw [e24n]; omega) (by rw [e24n]; omega)
  have a24 : (q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 18446744073709551608#64).toNat % 8 = 0 := by
    rw [e24, e24n]; omega
  have hK := Bag.mk (And.intro hms (And.intro hFm (And.intro hR0 (And.intro hC0 (And.intro hH hHp)))))
  have hSt := hFm.static
  have hcode := hFm.code
  clear hms hFm hR0 hC0 hH hHp hI
  rv_introT hI'
  rv_symT hp stop [1036, 1124] with [hL]
  · exact w16
  · exact wH
  · exact hnc _ _ _ hcode wH (by norm_num)
  · exact w24
  · exact hnc _ _ _ (by simp only [MachineState.code_setHalfword, hcode]) w24 (by norm_num)
  all_goals obtain ⟨hms, hFm, hR0, hC0, hH, hHp⟩ := hK.get
  all_goals
    exact grep_exit hloop hexit ht hm rfl (by omega) htop hle hHt (by omega) hNt hms hFm h80 h88 h90 hR0 hC0 hw0 hc8
      hp16 hlt hcp hsz hH hfit hHp (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by rw [ehw, e24, Rv64mc.Proof.Bytecode.GroupByWordB.trunc_zext]) (by simp only [hc, ↓reduceIte])

end Rv64mc.ProofF.BytecodeNew.Grp

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.gpush_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Grp.gpush_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.grep_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Grp.grep_exit

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.grep_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Grp.grep_ok
