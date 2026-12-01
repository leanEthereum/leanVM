/-
  Rv64mcFaithful.ProofF.BytecodeNew.Group.GGrow

  **The grouping loop's two `grow_one` call sites** in `Bytecode::new` (`group_by_word`, labels 552 to 561), each
  through its contract (`Alloc.Hyps.GrowOneSpecT`) as stated, the heap's step exact (`growStep`, the trace's `.grow`).

  * `gnewB_ok` (labels 552 to 557): after a new group's `vec![position]`, `members.push`'s growth where `members` is
    full (`RawVec<(K, Vec<u16>)>::grow_one` on the header at `sp + 0x80`), to the push (label 508, `PushSt`).
  * `grow16_ok` (labels 558 to 561): a full group's position vector grown (`RawVec<u16>::grow_one` on the header inside
    `members`' buffer, `HdrOk`'s second case), to the position's push (label 528, `RepSt`).

  Each stops (`a0 = 2`) only where the model's `.grow` fails (`run (gOps b (t + 1)) = none`): the contract's
  overflow is refuted by the sizes (at most `32 (2 * 16384 + 2)` bytes).

  ## Main results

  * `mb_old`, `mb_key`, `growLive_perm`, `growLive16_perm`, `msOf_elem_le`
  * `gnewB_ok`, `grow16_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Group.GNew

namespace Rv64mc.ProofF.BytecodeNew.Grp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.Heap.BlockMembers
open Rv64mc.Model (groupStep groupByWordRust wordPairs chunksW)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Spec.Walk (HalvesAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)
open Rv64mc.Proof.Bytecode.StartsB (add_ofNat)

/-- `members`' buffer as the block a grow frees. -/
theorem mb_old (ms : List (Word × List (BitVec 16))) (q : Word) :
    (mbOf ms q).toList = Rv64mc.ProofF.Alloc.Hyps.oldBlocks (memCap ms.length) q.toNat 32 := by
  unfold mbOf membersBuf Rv64mc.ProofF.Alloc.Hyps.oldBlocks
  by_cases h : ms = []
  · subst h; rfl
  · have := memCap_pos (List.length_pos_iff.mpr h)
    simp [h, show memCap ms.length ≠ 0 by omega]

/-- `members`' buffer as the key a grow frees. -/
theorem mb_key (ms : List (Word × List (BitVec 16))) (q : Word) :
    mbOf ms q = oldKey (memCap ms.length) q.toNat 32 := by
  unfold mbOf membersBuf oldKey
  by_cases h : ms = []
  · subst h; rfl
  · have := memCap_pos (List.length_pos_iff.mpr h)
    simp [h, show memCap ms.length ≠ 0 by omega]

/-- **A grow's live set in the state's order**: the new block for the old one (none before). -/
theorem growLive_perm {a x : Hole} {mb : Option Hole} {rest : List Hole} {cap ptr nc : Nat}
    (hmb : mb.toList = Rv64mc.ProofF.Alloc.Hyps.oldBlocks cap ptr 32)
    (hx : x ∉ a :: mb.toList ++ rest) (hxn : x = ⟨x.addr, alignSize (32 * nc)⟩) :
    (Rv64mc.ProofF.Alloc.Hyps.growLive (a :: mb.toList ++ rest) cap ptr 32 x.addr nc).Perm
      (a :: [x] ++ rest) := by
  unfold Rv64mc.ProofF.Alloc.Hyps.growLive
  rw [← hxn]
  unfold Rv64mc.ProofF.Alloc.Hyps.oldBlocks at hmb
  by_cases hc : cap = 0
  · simp only [hc, ite_true] at hmb ⊢
    rw [hmb]
    exact List.Perm.swap a x rest
  · simp only [hc, ite_false] at hmb ⊢
    rw [hmb]
    set o : Hole := ⟨ptr, alignSize (32 * cap)⟩
    have hxo : x ≠ o := fun e => hx (by rw [hmb, e]; simp)
    rw [List.erase_cons_tail (by simpa using hxo)]
    simp only [List.cons_append]
    refine List.Perm.cons x ?_ |>.trans (List.Perm.swap a x rest)
    have h1 : (a :: o :: rest).Perm (o :: (a :: o :: rest).erase o) := List.perm_cons_erase (by simp)
    exact List.Perm.cons_inv (h1.symm.trans (List.Perm.swap o a rest))

-- measured 791k (`#count_heartbeats`, `Elab.async false`): one executor run through a `grow_one` call, two paths
set_option maxHeartbeats 1200000 in
set_option rv_sym.heap true in
/-- **`members.push`'s growth** (labels 552 to 557): where `members` is full, `grow_one` to `newCap` (the trace's
`.grow kMembers`, exact), the groups moved; to the new group's push. -/
theorem gnewB_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needM : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp)
    (hgM : Rv64mc.ProofF.Alloc.Hyps.GrowOneSpecT env 8 32 p L.rawVecFoldRound_GrowOne.idx needM)
    (hstkM : env.stackLimit.toNat + needM ≤ sp.toNat) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap} {N : Word} {t : Nat}
    (hstop : ∀ fr st r' m', r' .x10 = 2 → run (gOps (blk ws ib) (t + 1)) h₀.list (fun _ => none) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ R M, PushSt env sp res base bp ws ib E h₀ M0 N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1016, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, NewB env sp res base bp ws ib E h₀ M0 N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1104, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  obtain ⟨ht, hm, hop, hsucc, hFm, q, pbs, pn, ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25⟩, h20, h27, h8, h12,
    h80, h88, h90, hq8, hRA, hCA, hH, l, e, pk, u, hrun, ek, emb, epb, hA⟩ := id hI
  have hle := hw.heapEnd_le
  have hlay := env.layout
  have hstk := F.stk
  have hal := F.al
  have hal' : sp.toNat % 8 = 0 := by omega
  have htop := F.top
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  have I := img_of F.hae
  have hheap := I.heap
  have hstat := I.stat
  have hSt := hFm.static
  have hcode := hFm.code
  set n := (msOf (blk ws ib) t).length with hn_def
  set m := (sortedPairs (blk ws ib)).length with hm_def
  have hn : n ≤ m := (msOf_length (blk ws ib) t).trans (min_le_right _ _)
  have hmc := memCap_le n
  have hpl : pbs.length = n := hRA.1
  have hfq : q.toNat + 32 * n < 2 ^ 64 := hRA.2.1
  have e128 : (sp + 128#64).toNat = sp.toNat + 128 := toNat_add_ofNat (by omega)
  have e136 : (sp + 136#64).toNat = sp.toNat + 136 := toNat_add_ofNat (by omega)
  have e144 : (sp + 144#64).toNat = sp.toNat + 144 := toNat_add_ofNat (by omega)
  have hcapv : memNat M (sp + 128#64).toNat = memCap n := by
    rw [memNat_word rfl, h80, BitVec.toNat_ofNat]; omega
  have hptrv : memNat M ((sp + 128#64).toNat + 8) = q.toNat := by
    rw [memNat_word (a := sp + 136#64) (by omega), h88]
  have hold := mb_old (msOf (blk ws ib) t) q
  have hkey := mb_key (msOf (blk ws ib) t) q
  have hA' := hA
  obtain ⟨⟨hbot, htp, hcan, hused⟩, hfs, hpo, hbo, hto, huo, hHA0⟩ := hA'
  have hd := hgM F.hae ⟨l, u⟩ (⟨N.toNat, 16 * m⟩ ::
    (mbOf (msOf (blk ws ib) t) q).toList ++ (pbs ++ [⟨pn, 16⟩]) ++ E)
  have hI' : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x19 = 2056#64 ∧ R .x23 = N ∧
      R .x21 = BitVec.ofNat 64 n ∧ R .x25 = q ∧ R .x12 = BitVec.ofNat 64 (memCap n) :=
    ⟨h2, h9, h19, h23, h21, h25, h12⟩
  have hK := Bag.mk (And.intro hop (And.intro hsucc (And.intro hrun (And.intro hRA (And.intro hCA
    (And.intro hFm (And.intro ek (And.intro emb (And.intro epb hH)))))))))
  rv_introT hI'
  clear hop hsucc hrun hRA hCA hFm ek emb epb hH hI
  rv_symT hp stop [1016] with [hL] using [hd]
  all_goals obtain ⟨hop, hsucc, hrun, hRA, hCA, hFm, ek, emb, epb, hH⟩ := hK.get
  · -- room in `members`: no growth
    have hnm : n ≠ memCap n := fun e' => hc (by rw [← e'])
    have hn0 : 0 < n := by rcases Nat.eq_zero_or_pos n with h0 | h0
                           · exact absurd (by rw [h0]; rfl) hnm
                           · exact h0
    have hmc1 : memCap (n + 1) = memCap n := by
      show (if n = memCap n then newCap (memCap n) else memCap n) = _; rw [ite_eq_right_of_eq_false _ _ (eq_false hnm)]
    have hne : msOf (blk ws ib) t ≠ [] := fun e' => by
      have : n = 0 := by rw [hn_def, e']; rfl
      omega
    have hmbs : mbOf (msOf (blk ws ib) t) q = some ⟨q.toNat, alignSize (32 * memCap (n + 1))⟩ := by
      rw [hmc1]; simp only [mbOf, membersBuf, hne, ite_false, List.head?_cons]; rfl
    rw [hmbs] at hA emb
    refine hx _ _ ?_
    refine ⟨ht, hm, hsucc, hFm, q, pbs, pn, ⟨rfl, rfl, rfl, rfl, h18, h22, h24, rfl, rfl⟩, h20, h27, h8,
      by rw [hmc1]; exact h80, h88, h90, hRA, hCA, hH, l, e, pk, u, ?_, ek, emb, epb, hA⟩
    rw [gOps_succ ht, hop, newMemberOps, ite_eq_right_of_eq_false _ _ (eq_false hnm)]
    exact hrun
  · exact hSt
  · exact ⟨1, rfl⟩
  · exact .inl ⟨by omega, by omega⟩
  · intro b hb
    simp only [Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10, reduceCtorEq, ite_false,
      hcapv, hptrv] at hb
    rw [← hold] at hb
    simp only [Option.mem_toList] at hb
    simp [hb]
  · exact hw.after hcode
  · -- the growth's stop: no overflow, so the model's step fails
    intro fr st r' m' hS hacc
    obtain ⟨h2', hov⟩ := hS
    simp only [Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10, reduceCtorEq, ite_false,
      hcapv, hptrv] at hov
    refine hstop fr st r' m' h2' ?_ hacc
    have hnm : n = memCap n := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hnc : max (2 * memCap n) 4 = newCap (memCap n) := by unfold newCap; omega
    rw [hnc] at hov
    rcases hov with hov | hov
    · unfold Alloc.Hyps.GrowOvf at hov; omega
    · have hg := run_grow1_none (k := kMembers) (e := e) (by rw [emb, hkey]) hov
      rw [gOps_succ ht, hop, newMemberOps, ite_eq_left_of_eq_true _ _ (eq_true hnm),
        show ∀ (A : List Op) (o o' : Op), A ++ (o :: ([o'] : List Op)) = (A ++ [o]) ++ [o'] by simp]
      exact run_app_none hrun hg
  · -- `members` full: grown to `newCap`
    simp only [Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10, reduceCtorEq, ite_false,
      hcapv, hptrv] at hret1_16 hret1_17
    have hnm : n = memCap n := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hnc : max (2 * memCap n) 4 = newCap (memCap n) := by unfold newCap; omega
    have hmc1 : memCap (n + 1) = newCap (memCap n) := by
      show (if n = memCap n then newCap (memCap n) else memCap n) = _; rw [ite_eq_left_of_eq_true _ _ (eq_true hnm)]
    rw [hnc] at hret1_17
    rcases hgs : Alloc.Hyps.growStep ⟨l, u⟩ (memCap n) q.toNat (newCap (memCap n)) 8 32 with _ | ⟨qn, h'⟩
    · simp only [hgs] at hret1_17
    simp only [hgs] at hret1_17
    obtain ⟨hn1, hq, hAM, hcp⟩ := hret1_17
    have hq' : (MachineState.getMem m1 (sp + 136#64)).toNat = qn := by
      rw [← memNat_word (a := sp + 136#64) (x := (sp + 128#64).toNat + 8) (by omega)]; exact hq
    obtain ⟨hgo, -, hnot⟩ := Alloc.Hyps.growStep_post (own := Alloc.Hyps.oldBlocks (memCap n) q.toNat 32)
      (τ := l.hi) hA.1 le_rfl ⟨1, rfl⟩
      (fun b hb => by rw [← hold] at hb; simp only [Option.mem_toList] at hb ⊢; simp [hb])
      (fun _ hb => hb) hgs
    have hperm := growLive_perm (a := ⟨N.toNat, 16 * m⟩) (x := ⟨qn, alignSize (32 * newCap (memCap n))⟩)
      (rest := pbs ++ [⟨pn, 16⟩] ++ E) hold (by simpa [List.append_assoc] using hnot) rfl
    have hA2 : AllocAt env.alloc m1 h' (⟨N.toNat, 16 * m⟩ :: [⟨qn, alignSize (32 * newCap (memCap n))⟩] ++
        (pbs ++ [⟨pn, 16⟩]) ++ E) :=
      AllocAt.perm ⟨hgo, hAM⟩ (by simpa only [List.append_assoc] using hperm)
    have hcan2 := hA2.1.2.2.1
    have hbq := hcan2.block ⟨qn, alignSize (32 * newCap (memCap n))⟩ (by simp)
    have htp2 := hA2.1.2.1
    simp only [Hole.stop] at hbq
    have hqt : qn + alignSize (32 * newCap (memCap n)) ≤ env.alloc.top := by rw [← htp2]; exact hbq.2.2.2.2
    have hq8' : qn % 8 = 0 := Nat.mod_eq_zero_of_dvd hbq.2.1
    have hnd := Rv64mc.ProofF.Heap.canon_nodup hcan
    have hsub : ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (pbs ++ [⟨pn, 16⟩]) ++ E : List Hole),
        b ∈ (⟨N.toNat, 16 * m⟩ :: (mbOf (msOf (blk ws ib) t) q).toList ++ (pbs ++ [⟨pn, 16⟩]) ++ E) := by
      intro b hb
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
      rcases hb with h | h | h
      · exact .inl h
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr h)
    -- the blocks a grow keeps: every block in use but `members`' old buffer
    have hnold : ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (pbs ++ [⟨pn, 16⟩]) ++ E),
        b ∉ Alloc.Hyps.oldBlocks (memCap n) q.toNat 32 := by
      intro b hb hbo
      rw [← hold] at hbo
      have hp : (((⟨N.toNat, 16 * m⟩ : Hole) :: (mbOf (msOf (blk ws ib) t) q).toList ++
          (pbs ++ [(⟨pn, 16⟩ : Hole)]) ++ E)).Perm ((mbOf (msOf (blk ws ib) t) q).toList ++
          ((⟨N.toNat, 16 * m⟩ : Hole) :: (pbs ++ [(⟨pn, 16⟩ : Hole)]) ++ E)) := by
        simp only [List.cons_append, List.append_assoc]
        exact (List.perm_middle).symm.trans (by simp)
      have hnd' := (hp.nodup_iff.1 hnd)
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 b hbo b hb rfl
    have hlive : ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (mbOf (msOf (blk ws ib) t) q).toList ++ (pbs ++ [⟨pn, 16⟩]) ++ E),
        env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧ b.addr % 8 = 0 := fun b hb => by
      have := hcan.block b hb
      exact ⟨by rw [← hbot]; exact this.2.2.2.1, by rw [← htp]; exact this.2.2.2.2, Nat.mod_eq_zero_of_dvd this.2.1⟩
    -- the grow's write set
    have hF : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨ a = sp + 128#64 ∨
        a = sp + 128#64 + 8 ∨ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
        (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (pbs ++ [⟨pn, 16⟩]) ++ E),
          ¬ b.Mem a.toNat)) M m1 := fun a ha => hret1_14 a fun hw' => ha (by
      simp only [Alloc.Hyps.GrowW, HeapW, MayWriteH, updReg_apply, Tactic.rf_get_x2, Tactic.rf_get_x10,
        reduceCtorEq, ite_false, Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, hcapv, hptrv] at hw'
      rcases hw' with h3 | (h3 | h3) | h3 | ⟨h3, h4, hp'⟩
      · exact .inl h3
      · exact .inr (.inl h3)
      · exact .inr (.inr (.inl h3))
      · exact .inr (.inr (.inr (.inl h3)))
      · exact .inr (.inr (.inr (.inr ⟨h3, h4, fun b hb hbm => hp' ⟨b, hsub b hb, hnold b hb, hbm⟩⟩))))
    have t8 : (8 : Word).toNat = 8 := rfl
    have e136' : (sp + 128#64 + 8).toNat = sp.toNat + 136 := by rw [BitVec.toNat_add, e128, t8]; omega
    have hNl := hlive _ (List.mem_cons_self ..)
    simp only [Hole.stop] at hNl
    have hWE : ∀ a, ((env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨ a = sp + 128#64 ∨
        a = sp + 128#64 + 8 ∨ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
        (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (pbs ++ [⟨pn, 16⟩]) ++ E),
          ¬ b.Mem a.toNat)) → WrN env sp E a ∧ ¬ (sp.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0x80) ∧
          ¬ (N.toNat ≤ a.toNat ∧ a.toNat < N.toNat + 16 * m) := by
      rintro a (h | rfl | rfl | h | ⟨h1, h2, h3⟩)
      · exact ⟨.inl ⟨h.1, by omega⟩, by omega, by omega⟩
      · exact ⟨.inl ⟨by omega, by omega⟩, by omega, by omega⟩
      · exact ⟨.inl ⟨by omega, by omega⟩, by omega, by omega⟩
      · exact ⟨.inr (.inl h), by omega, by omega⟩
      · refine ⟨.inr (.inr ⟨h1, h2, fun b hb => h3 b (by simp [hb])⟩), by omega, fun ⟨h4, h5⟩ => ?_⟩
        exact h3 _ (List.mem_cons_self ..) ⟨h4, by simp only [Hole.stop]; omega⟩
    have hkeep : ∀ y : Word, (∃ b ∈ (⟨N.toNat, 16 * m⟩ :: (pbs ++ [⟨pn, 16⟩]) ++ E : List Hole), b.Mem y.toNat) →
        MachineState.getMem m1 y = M.getMem y := by
      rintro y ⟨b, hb, hbm⟩
      have hl := hlive b (hsub b hb)
      simp only [Hole.Mem, Hole.stop] at hbm hl
      refine hF y ?_
      rintro (h | rfl | rfl | h | ⟨-, -, h3⟩)
      · omega
      · omega
      · omega
      · omega
      · exact h3 b hb ⟨hbm.1, by simp only [Hole.stop]; omega⟩
    have hmc0 : n ≤ memCap n := memCap_ge n
    have hq0 : q.toNat % 8 = 0 := by
      by_cases hn0 : n = 0
      · have hms : msOf (blk ws ib) t = [] := List.length_eq_zero_iff.mp hn0
        rw [hq8 hms]; rfl
      · have hne : msOf (blk ws ib) t ≠ [] := fun e' => hn0 (by rw [hn_def, e']; rfl)
        have hmbs : mbOf (msOf (blk ws ib) t) q = some ⟨q.toNat, alignSize (32 * memCap n)⟩ := by
          simp only [mbOf, membersBuf, hne, ite_false, List.head?_cons]; rfl
        have := hlive ⟨q.toNat, alignSize (32 * memCap n)⟩ (by rw [hmbs]; simp)
        exact this.2.2
    have hqw : MachineState.getMem m1 (sp + 136#64) = BitVec.ofNat 64 qn :=
      BitVec.eq_of_toNat_eq (by rw [hq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    have hal32 : 32 * newCap (memCap n) ≤ alignSize (32 * newCap (memCap n)) := by
      unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
    have hnc4 : memCap n ≤ newCap (memCap n) := by unfold newCap; omega
    have hb8 : ∀ b ∈ pbs, b.addr % 8 = 0 ∧ b.addr < 2 ^ 64 := fun b hb => by
      have := hlive b (by simp [hb])
      simp only [Hole.stop] at this
      exact ⟨this.2.2, by omega⟩
    obtain ⟨hRA', hCA'⟩ := resultAt_copy hRA hCA hq0 (by rw [hq']; exact hq8') (by rw [hq']; omega)
      (fun k hk => by
        rw [hqw, add_ofNat, show q + BitVec.ofNat 64 k = BitVec.ofNat 64 (q.toNat + k) by
          rw [← add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
        exact hcp k (by omega)) hb8
      (fun y ⟨b, hb, hbm⟩ => hkeep y ⟨b, by simp [hb], hbm⟩)
    have hpnl := hlive ⟨pn, 16⟩ (by simp)
    simp only [Hole.stop] at hpnl
    have hH' : HalvesAt m1 (BitVec.ofNat 64 pn) [(sortedPairs (blk ws ib))[t].2] := by
      obtain ⟨hf, hv⟩ := hH
      refine ⟨hf, fun k hk => ?_⟩
      rw [← hv k hk]
      have hby : ∀ j, j < 2 → m1.getByte (BitVec.ofNat 64 pn + BitVec.ofNat 64 j) =
          M.getByte (BitVec.ofNat 64 pn + BitVec.ofNat 64 j) := fun j hj => by
        simp only [MachineState.getByte]
        rw [hkeep (alignToDword (BitVec.ofNat 64 pn + BitVec.ofNat 64 j)) ⟨⟨pn, 16⟩, by simp, ?_⟩]
        rw [toNat_alignToDword, add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [Hole.Mem, Hole.stop]; omega
      simp only [List.length_singleton] at hk
      obtain rfl : k = 0 := by omega
      rw [hby 1 (by norm_num), hby 0 (by norm_num)]
    obtain ⟨pk1, hg1⟩ := run_grow1 (k := kMembers) (e := e) (by rw [emb, hkey]) hgs
    obtain ⟨pk', hr'⟩ := run_app_some hrun hg1
    refine hx _ _ ?_
    refine ⟨ht, hm, hsucc, hFm.keep hF (fun a ha => (hWE a ha).1) (fun a ha => (hWE a ha).2.1)
      (fun a ha => (hWE a ha).2.2) hret1_15 hret1_18 hal' (by omega) (Nat.mod_eq_zero_of_dvd ?_) (by omega),
      MachineState.getMem m1 (sp + 136#64), pbs, pn, ⟨rfl, rfl, rfl, rfl, h18, h22, h24, rfl, rfl⟩, h20, h27, h8,
      ?_, rfl, ?_, hRA', hCA', hH', h'.list,
      Function.update e kMembers (some ⟨qn, alignSize (32 * newCap (memCap n))⟩), pk', h'.used, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hcan.block _ (List.mem_cons_self ..)).2.1
    · apply BitVec.eq_of_toNat_eq
      rw [← memNat_word (a := sp + 128#64) rfl, hn1, BitVec.toNat_ofNat, hmc1,
        Nat.mod_eq_of_lt (by unfold newCap; omega)]
    · refine (hF _ ?_).trans h90
      rintro (h | h | h | h | ⟨h1, h2, -⟩)
      · rw [e144] at h; omega
      · have := congrArg BitVec.toNat h; rw [e144, e128] at this; omega
      · have := congrArg BitVec.toNat h; rw [e144, e136'] at this; omega
      · rw [e144] at h; omega
      · rw [e144] at h2; omega
    · rw [gOps_succ ht, hop, newMemberOps, ite_eq_left_of_eq_true _ _ (eq_true hnm),
        show ∀ (A : List Op) (o o' : Op), A ++ (o :: ([o'] : List Op)) = (A ++ [o]) ++ [o'] by simp]
      exact hr'
    · rw [Function.update_of_ne (by unfold kPairs kMembers; omega)]; exact ek
    · rw [Function.update_self, hq', hmc1]
    · intro g hg
      rw [Function.update_of_ne (by unfold kPos kMembers; omega)]; exact epb g hg
    · rw [hq', hmc1]; exact hA2


/-- A group holds at most the pairs grouped. -/
theorem msOf_elem_le {b : List Word} {t : Nat} {g : Word × List (BitVec 16)} (hg : g ∈ msOf b t) :
    g.2.length ≤ (sortedPairs b).length := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun g : Word × List (BitVec 16) => g.2.length) hg)
  have h2 := Rv64mc.Model.pairsOf_foldl_groupStep ((sortedPairs b).take t) []
  have h3 : ((msOf b t).map fun g => g.2.length).sum = (Rv64mc.Model.pairsOf (msOf b t)).length := by
    generalize msOf b t = ms
    induction ms with
    | nil => rfl
    | cons g ms ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      show _ = (g.2.map _ ++ Rv64mc.Model.pairsOf ms).length
      simp
  unfold msOf at h3 this
  rw [h3, h2] at this
  simp [Rv64mc.Model.pairsOf] at this
  omega

/-- **A u16 grow's live set in the state's order**: the new vector for the last group's old one. -/
theorem growLive16_perm {a x o : Hole} {mb : List Hole} {pbs₀ E : List Hole} {cap ptr nc : Nat}
    (hc : cap ≠ 0) (ho : o = ⟨ptr, alignSize (2 * cap)⟩) (hx : x ∉ a :: mb ++ (pbs₀ ++ [o]) ++ E)
    (hxn : x = ⟨x.addr, alignSize (2 * nc)⟩) :
    (Rv64mc.ProofF.Alloc.Hyps.growLive (a :: mb ++ (pbs₀ ++ [o]) ++ E) cap ptr 2 x.addr nc).Perm
      (a :: mb ++ (pbs₀ ++ [x]) ++ E) := by
  unfold Rv64mc.ProofF.Alloc.Hyps.growLive
  simp only [hc, ite_false]
  rw [← hxn, ← ho]
  have hxo : x ≠ o := fun e => hx (by rw [e]; simp)
  rw [List.erase_cons_tail (by simpa using hxo)]
  have h1 : (a :: mb ++ (pbs₀ ++ [o]) ++ E).Perm (o :: (a :: mb ++ pbs₀ ++ E)) := by
    simp only [List.cons_append, List.append_assoc]
    exact List.Perm.cons a (by simpa [List.append_assoc] using
      (@List.perm_middle _ o (mb ++ pbs₀) E))  |>.trans (List.Perm.swap o a _)
  have h2 : ((a :: mb ++ (pbs₀ ++ [o]) ++ E).erase o).Perm (a :: mb ++ pbs₀ ++ E) :=
    List.Perm.cons_inv ((List.perm_cons_erase (h1.mem_iff.2 (List.mem_cons_self ..))).symm.trans h1)
  refine (List.Perm.cons x h2).trans ?_
  simp only [List.cons_append, List.append_assoc]
  exact (List.Perm.swap a x _).trans (List.Perm.cons a (by simpa [List.append_assoc] using
    (@List.perm_middle _ x (mb ++ pbs₀) E).symm))

-- measured 499k (`#count_heartbeats`, `Elab.async false`): one executor run through a `grow_one` call
set_option maxHeartbeats 750000 in
set_option rv_sym.heap true in
/-- **A full position vector's growth** (labels 558 to 561): `grow_one` on the last group's `Vec<u16>` header inside
`members`' buffer (the trace's `.grow (kPos (d - 1))`, exact), the positions moved; to the position's push. -/
theorem grow16_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needP : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp)
    (hgP : Rv64mc.ProofF.Alloc.Hyps.GrowOneSpecT env 2 2 p L.rawVecU16_GrowOne.idx needP)
    (hstkP : env.stackLimit.toNat + needP ≤ sp.toNat) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap} {N : Word} {t : Nat}
    (hstop : ∀ fr st r' m', r' .x10 = 2 → run (gOps (blk ws ib) (t + 1)) h₀.list (fun _ => none) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ R M, RepSt env sp res base bp ws ib E h₀ M0 N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1056, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GrowSt env sp res base bp ws ib E h₀ M0 N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1116, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  obtain ⟨ht, hm, ms₀, pos, hms, hlen, h8, h20, h26, q, pbs, ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25⟩,
    hFm, h80, h88, h90, hq8, hRA, hCA, l, e, pk, u, hrun, ek, emb, epb, hA⟩ := id hI
  have hle := hw.heapEnd_le
  have hlay := env.layout
  have hstk := F.stk
  have hal := F.al
  have hal' : sp.toNat % 8 = 0 := by omega
  have htop := F.top
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  have I := img_of F.hae
  have hheap := I.heap
  have hstat := I.stat
  have hSt := hFm.static
  have hcode := hFm.code
  have hn1 : (msOf (blk ws ib) t).length = ms₀.length + 1 := by rw [hms]; simp
  have hlast : ((sortedPairs (blk ws ib))[t].1, pos) ∈ msOf (blk ws ib) t := by rw [hms]; simp
  have hpl16 : pos.length ≤ 16384 := (msOf_elem_le hlast).trans hm
  have hpos1 : 1 ≤ pos.length := List.length_pos_iff.mpr (msOf_ne _ _ _ hlast)
  have hnm : (msOf (blk ws ib) t).length ≤ (sortedPairs (blk ws ib)).length :=
    (msOf_length (blk ws ib) t).trans (min_le_right _ _)
  have hmc := memCap_ge (msOf (blk ws ib) t).length
  have hmc2 := memCap_le (msOf (blk ws ib) t).length
  have hfq : q.toNat + 32 * (msOf (blk ws ib) t).length < 2 ^ 64 := hRA.2.1
  rw [hms] at hRA hCA
  have hcap := hCA ms₀.length (by simp)
  rw [List.getElem_append_right (by omega)] at hcap
  simp only [Nat.sub_self, List.getElem_cons_zero] at hcap
  obtain ⟨pbs₀, b', rfl, hR0, hmb⟩ := resultAt_split hRA
  obtain ⟨hw0, c, hc8, hc16, hc24, hlc, hsz, hhv⟩ := hmb
  have hne : msOf (blk ws ib) t ≠ [] := by rw [hms]; simp
  have hmbs : mbOf (msOf (blk ws ib) t) q = some ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ := by
    simp only [mbOf, membersBuf, hne, ite_false, List.head?_cons]
  have hA2 : AllocAt env.alloc M ⟨l, u⟩ (⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ ::
      ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ :: (pbs₀ ++ [b'] ++ E)) := by
    rw [hmbs] at hA; simpa only [Option.toList_some, List.cons_append, List.singleton_append,
      List.append_assoc, List.nil_append] using hA
  have hcan := hA2.1.2.2.1
  have hbot := hA2.1.1
  have htp := hA2.1.2.1
  have hlive : ∀ b ∈ (⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ ::
      ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ :: (pbs₀ ++ [b'] ++ E) : List Hole),
      env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 := fun b hb => by
    have := hcan.block b hb
    exact ⟨by rw [← hbot]; exact this.2.2.2.1, by rw [← htp]; exact this.2.2.2.2, Nat.mod_eq_zero_of_dvd this.2.1⟩
  have hql := hlive _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hbl := hlive b' (by simp)
  dsimp only at hql hbl
  have hal32 : 32 * memCap (msOf (blk ws ib) t).length ≤ alignSize (32 * memCap (msOf (blk ws ib) t).length) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hcs : 2 * c ≤ alignSize (2 * c) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hpc := posCap_le pos.length
  have hceq : c = pos.length := by
    have := congrArg BitVec.toNat (hcap.symm.trans hc8)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  subst hceq
  have hb'eq : b' = ⟨b'.addr, alignSize (2 * pos.length)⟩ := by rw [← hsz]
  -- the header of the last group's vector
  have ea : (q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64).toNat = q.toNat + 32 * ms₀.length + 8 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have ha : q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) + 18446744073709551592#64 =
      q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64 :=
    BitVec.eq_of_toNat_eq (by
      rw [Rv64mc.Proof.Runtime.CloneT.toNat_add_neg (k := 24) rfl (by rw [toNat_add_ofNat (by omega)]; omega),
        toNat_add_ofNat (by omega), ea]; omega)
  have e16 : (q + BitVec.ofNat 64 (32 * ms₀.length) + 16#64).toNat = q.toNat + 32 * ms₀.length + 16 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hcapv : memNat M (q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64).toNat = pos.length := by
    rw [memNat_word rfl, hc8, BitVec.toNat_ofNat]; omega
  have hptrv : memNat M ((q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64).toNat + 8) = b'.addr := by
    rw [memNat_word (a := q + BitVec.ofNat 64 (32 * ms₀.length) + 16#64) (by rw [e16, ea]), hc16,
      BitVec.toNat_ofNat]; omega
  have hop : groupOp1 (msOf (blk ws ib) t) (sortedPairs (blk ws ib))[t] =
      [.grow (kPos ms₀.length) (2 * newCap pos.length) 2] := by
    rw [hms]; simp [groupOp1, ← hlen]
  have hkp : e (kPos ms₀.length) = oldKey pos.length b'.addr 2 := by
    have := epb ms₀.length (by simp [hR0.1])
    rw [List.getElem_append_right (by rw [hR0.1])] at this
    simp only [hR0.1, Nat.sub_self, List.getElem_cons_zero] at this
    rw [this, hb'eq]; simp [oldKey, show pos.length ≠ 0 by omega]
  have hnd := Rv64mc.ProofF.Heap.canon_nodup hcan
  have hmbne : (⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ : Hole) ≠ b' := fun e' =>
    (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 (by rw [e']; simp)
  have hold1 : Alloc.Hyps.oldBlocks pos.length b'.addr 2 = [b'] := by
    simp only [Alloc.Hyps.oldBlocks, show pos.length ≠ 0 by omega, ite_false]; rw [← hb'eq]
  have hd := hgP F.hae ⟨l, u⟩ (⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ ::
      ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ :: (pbs₀ ++ [b'] ++ E))
  have hI' : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x19 = 2056#64 ∧ R .x23 = N ∧
      R .x25 = q ∧ R .x8 = q + BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) :=
    ⟨h2, h9, h19, h23, h25, by rw [h8, h25]⟩
  have hK := Bag.mk (And.intro hms (And.intro hrun (And.intro hR0 (And.intro hCA (And.intro hFm
    (And.intro ek (And.intro emb (And.intro epb (And.intro hhv (And.intro hop (And.intro hkp
    (And.intro hmbs (And.intro hA hRA)))))))))))))
  rv_introT hI'
  clear hms hrun hR0 hCA hFm ek emb epb hhv hop hkp hmbs hA hRA hI hlast hcap
  rv_symT hp stop [1056] with [hL] using [hd]
  all_goals obtain ⟨hms, hrun, hR0, hCA, hFm, ek, emb, epb, hhv, hop, hkp, hmbs, hA, hRA⟩ := hK.get
  · exact hSt
  · exact hA2.1.2.2.2
  · exact hA2.2.2.2.2.2.1
  · exact hA2.2.2.2.2.2.2
  · exact ⟨4, rfl⟩
  · simp only [Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10, reduceCtorEq, ite_false, ha,
      hcapv, hptrv, hold1]
    refine .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simpa using hmbne, ?_, ?_⟩
    · show q.toNat ≤ _; rw [ea]; omega
    · show _ ≤ q.toNat + alignSize (32 * memCap (msOf (blk ws ib) t).length); rw [ea]; omega
  · intro b hb
    simp only [Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10, reduceCtorEq, ite_false, ha,
      hcapv, hptrv, hold1, List.mem_singleton] at hb
    rw [hb]; simp
  · exact hw.after hcode
  · -- the growth's stop: no overflow, so the model's step fails
    intro fr st r' m' hS hacc
    obtain ⟨h2', hov⟩ := hS
    simp only [Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10, reduceCtorEq, ite_false, ha,
      hcapv, hptrv] at hov
    refine hstop fr st r' m' h2' ?_ hacc
    have hnc : max (2 * pos.length) 4 = newCap pos.length := by unfold newCap; omega
    rw [hnc] at hov
    rcases hov with hov | hov
    · unfold Alloc.Hyps.GrowOvf at hov; unfold newCap at hov; omega
    · have hg := run_grow1_none (k := kPos ms₀.length) (e := e) hkp hov
      rw [gOps_succ ht, hop]
      exact run_app_none hrun hg
  · -- the vector grown to `newCap`
    simp only [Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, updReg_apply, Tactic.rf_get_x10, reduceCtorEq, ite_false, ha,
      hcapv, hptrv] at hret1_16 hret1_17 hret1_14
    have hnc : max (2 * pos.length) 4 = newCap pos.length := by unfold newCap; omega
    rw [hnc] at hret1_17
    rcases hgs : Alloc.Hyps.growStep ⟨l, u⟩ pos.length b'.addr (newCap pos.length) 2 2 with _ | ⟨qn, h'⟩
    · simp only [hgs] at hret1_17
    simp only [hgs] at hret1_17
    obtain ⟨hn1, hq, hAM, hcp⟩ := hret1_17
    obtain ⟨hgo, -, hnot⟩ := Alloc.Hyps.growStep_post (own := [b']) (τ := l.hi) hA2.1 le_rfl ⟨4, rfl⟩
      (fun b hb => by rw [List.mem_singleton.1 hb]; simp) (fun b hb => by rw [hold1] at hb; exact hb) hgs
    have hperm := growLive16_perm (a := ⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩)
      (mb := [⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩]) (pbs₀ := pbs₀) (E := E)
      (x := ⟨qn, alignSize (2 * newCap pos.length)⟩) (show pos.length ≠ 0 by omega) hb'eq
      (by simpa only [List.cons_append, List.singleton_append, List.append_assoc, List.nil_append] using hnot) rfl
    have hA3 : AllocAt env.alloc m1 h' (⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ ::
        ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ ::
        (pbs₀ ++ [⟨qn, alignSize (2 * newCap pos.length)⟩] ++ E)) :=
      AllocAt.perm ⟨hgo, hAM⟩ (by
        simpa only [List.cons_append, List.singleton_append, List.append_assoc, List.nil_append] using hperm)
    have hqb := hA3.1.2.2.1.block ⟨qn, alignSize (2 * newCap pos.length)⟩ (by simp)
    have htp3 := hA3.1.2.1
    simp only [Hole.stop] at hqb
    have hqt : qn + alignSize (2 * newCap pos.length) ≤ env.alloc.top := by rw [← htp3]; exact hqb.2.2.2.2
    have hal2 : 2 * newCap pos.length ≤ alignSize (2 * newCap pos.length) := by
      unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
    -- the blocks kept: all in use but the old vector
    have hpermK : ((⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ : Hole) ::
        ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ :: (pbs₀ ++ [b'] ++ E)).Perm
        (b' :: ⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ ::
          ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ :: (pbs₀ ++ E)) := by
      have h1 := @List.perm_middle _ b' pbs₀ E
      simp only [List.append_assoc, List.singleton_append] at h1 ⊢
      exact (List.Perm.cons _ (List.Perm.cons _ h1)).trans
        ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
    have hbK := (List.nodup_cons.1 (hpermK.nodup_iff.1 hnd)).1
    have hFm' : FrameW (fun x => (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < sp.toNat) ∨
        x = q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64 ∨ x = q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64 + 8 ∨
        (env.alloc.heap ≤ x.toNat ∧ x.toNat < env.alloc.heap + env.alloc.statSize) ∨
        (env.alloc.bottom ≤ x.toNat ∧ x.toNat < env.alloc.top ∧
          ∀ c ∈ ((⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ : Hole) ::
            ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ :: (pbs₀ ++ E)), ¬ c.Mem x.toNat))
        M m1 := fun x hx => hret1_14 x fun hw' => hx (by
      simp only [Alloc.Hyps.GrowW, HeapW, MayWriteH, updReg_apply, Tactic.rf_get_x2, Tactic.rf_get_x10,
        reduceCtorEq, ite_false, Alloc.Hyps.hdrCap, Alloc.Hyps.hdrPtr, hcapv, hptrv, hold1] at hw'
      rcases hw' with h3 | (h3 | h3) | h3 | ⟨h3, h4, hp'⟩
      · exact .inl h3
      · exact .inr (.inl h3)
      · exact .inr (.inr (.inl h3))
      · exact .inr (.inr (.inr (.inl h3)))
      · refine .inr (.inr (.inr (.inr ⟨h3, h4, fun c hc hcm => hp' ⟨c, (hpermK.mem_iff.2
          (List.mem_cons_of_mem _ hc)), fun e' => hbK (by rw [List.mem_singleton.1 e'] at hc; exact hc), hcm⟩⟩))))
    have t8 : (8 : Word).toNat = 8 := rfl
    have eA8 : (q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64 + 8).toNat = q.toNat + 32 * ms₀.length + 16 := by
      rw [BitVec.toNat_add, ea, t8]; omega
    have hNl := hlive _ (List.mem_cons_self ..)
    dsimp only at hNl
    have hmbApart : ∀ x, q.toNat ≤ x → x < q.toNat + alignSize (32 * memCap (msOf (blk ws ib) t).length) →
        ∀ c ∈ ((⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ : Hole) :: (pbs₀ ++ [b'] ++ E)), ¬ c.Mem x :=
      fun x h1 h2 => (canon_apart (hcan.perm (List.Perm.swap _ _ _)) (x := x) ⟨h1, h2⟩).2
    have hWE : ∀ x, ((env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < sp.toNat) ∨
        x = q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64 ∨ x = q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64 + 8 ∨
        (env.alloc.heap ≤ x.toNat ∧ x.toNat < env.alloc.heap + env.alloc.statSize) ∨
        (env.alloc.bottom ≤ x.toNat ∧ x.toNat < env.alloc.top ∧
          ∀ c ∈ ((⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ : Hole) ::
            ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ :: (pbs₀ ++ E)), ¬ c.Mem x.toNat)) →
        WrN env sp E x ∧ ¬ (sp.toNat ≤ x.toNat ∧ x.toNat < sp.toNat + 0x80) ∧
          ¬ (N.toNat ≤ x.toNat ∧ x.toNat < N.toNat + 16 * (sortedPairs (blk ws ib)).length) := by
      rintro x (h | rfl | rfl | h | ⟨h1, h2, h3⟩)
      · exact ⟨.inl ⟨h.1, by omega⟩, by omega, by omega⟩
      · rw [ea]
        have hap := hmbApart (q.toNat + 32 * ms₀.length + 8) (by omega) (by omega)
        refine ⟨.inr (.inr ⟨by omega, by omega, fun c hc => by rw [ea]; exact hap c (by simp [hc])⟩), by omega,
          fun ⟨h4, h5⟩ => ?_⟩
        exact hap _ (List.mem_cons_self ..) ⟨h4, by simp only [Hole.stop]; omega⟩
      · rw [eA8]
        have hap := hmbApart (q.toNat + 32 * ms₀.length + 16) (by omega) (by omega)
        refine ⟨.inr (.inr ⟨by omega, by omega, fun c hc => by rw [eA8]; exact hap c (by simp [hc])⟩), by omega,
          fun ⟨h4, h5⟩ => ?_⟩
        exact hap _ (List.mem_cons_self ..) ⟨h4, by simp only [Hole.stop]; omega⟩
      · exact ⟨.inr (.inl h), by omega, by omega⟩
      · refine ⟨.inr (.inr ⟨h1, h2, fun c hc => h3 c (by simp [hc])⟩), by omega, fun ⟨h4, h5⟩ => ?_⟩
        exact h3 _ (List.mem_cons_self ..) ⟨h4, by simp only [Hole.stop]; omega⟩
    -- what the grow keeps
    have hkeep : ∀ y : Word, (∃ c ∈ ((⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ : Hole) ::
          ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ :: (pbs₀ ++ E)), c.Mem y.toNat) →
        y.toNat ≠ q.toNat + 32 * ms₀.length + 8 → y.toNat ≠ q.toNat + 32 * ms₀.length + 16 →
        MachineState.getMem m1 y = M.getMem y := by
      rintro y ⟨c, hc, hcm⟩ hy1 hy2
      have hl := hlive c (hpermK.mem_iff.2 (List.mem_cons_of_mem _ hc))
      simp only [Hole.Mem, Hole.stop] at hcm hl
      refine hFm' y ?_
      rintro (h | rfl | rfl | h | ⟨-, -, h3⟩)
      · omega
      · exact hy1 ea
      · exact hy2 eA8
      · omega
      · exact h3 c hc ⟨hcm.1, by simp only [Hole.stop]; omega⟩
    have hR0l : pbs₀.length = ms₀.length := hR0.1
    have e24 : (q + BitVec.ofNat 64 (32 * ms₀.length) + 24#64).toNat = q.toNat + 32 * ms₀.length + 24 := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have e0 : (q + BitVec.ofNat 64 (32 * ms₀.length)).toNat = q.toNat + 32 * ms₀.length := toNat_add_ofNat (by omega)
    have hmbM : ∀ y : Word, q.toNat ≤ y.toNat → y.toNat < q.toNat + 32 * (msOf (blk ws ib) t).length →
        ∃ c ∈ ((⟨N.toNat, 16 * (sortedPairs (blk ws ib)).length⟩ : Hole) ::
          ⟨q.toNat, alignSize (32 * memCap (msOf (blk ws ib) t).length)⟩ :: (pbs₀ ++ E)), c.Mem y.toNat :=
      fun y h1 h2 => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1, by simp only [Hole.stop]; omega⟩
    have hkS : ∀ o, 0x80 ≤ o → o < 0xb0 → MachineState.getMem m1 (sp + BitVec.ofNat 64 o) =
        M.getMem (sp + BitVec.ofNat 64 o) := fun o h1 h2 => hFm' _ fun hw' => by
      have e : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := toNat_add_ofNat (by omega)
      rcases hw' with ⟨h3, h4⟩ | h3 | h3 | ⟨h3, h4⟩ | ⟨h3, h4, -⟩
      · rw [e] at h4; omega
      · have := congrArg BitVec.toNat h3; rw [e, ea] at this; omega
      · have := congrArg BitVec.toNat h3; rw [e, eA8] at this; omega
      · rw [e] at h3; omega
      · rw [e] at h4; omega
    have hb8 : ∀ c ∈ pbs₀, c.addr % 8 = 0 ∧ c.addr < 2 ^ 64 := fun c hc => by
      have := hlive c (by simp [hc])
      exact ⟨this.2.2, by omega⟩
    have hpbM : ∀ y : Word, (∃ c ∈ pbs₀, c.Mem y.toNat) → MachineState.getMem m1 y = M.getMem y := by
      rintro y ⟨c, hc, hcm⟩
      have hapc : ∀ x, q.toNat ≤ x → x < q.toNat + alignSize (32 * memCap (msOf (blk ws ib) t).length) →
          ¬ c.Mem x := fun x h1 h2 => hmbApart x h1 h2 c (by simp [hc])
      refine hkeep y ⟨c, by simp [hc], hcm⟩ (fun e' => hapc _ (by omega) (by omega) (e' ▸ hcm))
        (fun e' => hapc _ (by omega) (by omega) (e' ▸ hcm))
    obtain ⟨pk1, hg1⟩ := run_grow1 (k := kPos ms₀.length) (e := e) hkp hgs
    obtain ⟨pk', hr'⟩ := run_app_some hrun hg1
    refine hx _ _ ?_
    refine ⟨ht, hm, ms₀, pos, hms, hFm.keep hFm' (fun x hx' => (hWE x hx').1) (fun x hx' => (hWE x hx').2.1)
      (fun x hx' => (hWE x hx').2.2) hret1_15 hret1_18 hal' (by omega) hNl.2.2 (by omega), q, pbs₀,
      ⟨qn, alignSize (2 * newCap pos.length)⟩, newCap pos.length, ⟨rfl, rfl, rfl, rfl, h18, h22, h24, h21, rfl⟩,
      rfl, h20, h26, (hkS 0x80 (by norm_num) (by norm_num)).trans h80, (hkS 0x88 (by norm_num) (by norm_num)).trans h88,
      (hkS 0x90 (by norm_num) (by norm_num)).trans h90, ?_, ?_, ?_, ?_, ?_, ?_, by unfold newCap; omega, ?_, rfl, ?_,
      hfq, h'.list, Function.update e (kPos ms₀.length) (some ⟨qn, alignSize (2 * newCap pos.length)⟩), pk', h'.used,
      by rw [gOps_succ ht, hop]; exact hr', ?_, ?_, ?_, ?_⟩
    · exact hR0.keep hb8 fun y hy => by
        rcases hy with ⟨h1, h2⟩ | hy
        · exact hkeep y (hmbM y h1 (by omega)) (by omega) (by omega)
        · exact hpbM y hy
    · refine capsAt_keep (capsAt_init hCA) fun r hr => ?_
      have er : (q + BitVec.ofNat 64 (32 * r) + 8#64).toNat = q.toNat + 32 * r + 8 := by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      exact hkeep _ (hmbM _ (by rw [er]; omega) (by rw [er]; omega)) (by rw [er]; omega) (by rw [er]; omega)
    · exact (hkeep _ (hmbM _ (by rw [e0]; omega) (by rw [e0]; omega)) (by rw [e0]; omega)
        (by rw [e0]; omega)).trans hw0
    · apply BitVec.eq_of_toNat_eq
      rw [← memNat_word rfl, hn1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold newCap; omega)]
    · apply BitVec.eq_of_toNat_eq
      rw [← memNat_word (a := q + BitVec.ofNat 64 (32 * ms₀.length) + 16#64)
        (x := (q + BitVec.ofNat 64 (32 * ms₀.length) + 8#64).toNat + 8) (by rw [e16, ea]), hq,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only; omega)]
    · exact (hkeep _ (hmbM _ (by rw [e24]; omega) (by rw [e24]; omega)) (by rw [e24]; omega)
        (by rw [e24]; omega)).trans hc24
    · rw [posCap_succ hpos1, ite_eq_left_of_eq_true _ _ (eq_true hlen), ← hlen]
    · have h2s : 2 * pos.length ≤ alignSize (2 * pos.length) := by
        unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
      have hbs := hbl.2.1
      rw [hsz] at hbs
      have hn2 : pos.length ≤ newCap pos.length := by unfold newCap; omega
      exact halves_copy hhv (by omega) (by dsimp only; omega) le_rfl hcp
    · rw [Function.update_of_ne (by unfold kPairs kPos; omega)]; exact ek
    · rw [Function.update_of_ne (by unfold kMembers kPos; omega)]; exact emb
    · intro g hg
      simp only [List.length_append, List.length_singleton] at hg
      rcases Nat.lt_or_ge g pbs₀.length with h1 | h1
      · rw [Function.update_of_ne (by unfold kPos; omega), List.getElem_append_left h1]
        have := epb g (by simp; omega)
        rwa [List.getElem_append_left h1] at this
      · have : g = ms₀.length := by omega
        subst this
        rw [List.getElem_append_right (by omega)]
        simp [hR0l]
    · rw [hmbs]
      simpa only [Option.toList_some, List.cons_append, List.singleton_append, List.append_assoc,
        List.nil_append] using hA3

end Rv64mc.ProofF.BytecodeNew.Grp

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.gnewB_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Grp.gnewB_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.grow16_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Grp.grow16_ok
