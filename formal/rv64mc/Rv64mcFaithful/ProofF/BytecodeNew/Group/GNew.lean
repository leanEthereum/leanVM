/-
  Rv64mcFaithful.ProofF.BytecodeNew.Group.GNew

  **A new group's position vector** in `Bytecode::new`'s grouping loop (labels 537 to 551): `vec![position]`, the
  inlined `GlobalAlloc::alloc(2, 2)` (`allocate_first_fit` by `AffSpecT`, `halt` on `Err`, `used` raised), the
  position stored, to label 552 (`NewB`). Exact: the heap is the model's `run` of the trace with the new
  `.alloc (kPos |ms|) 2 2`, the run halts only where that allocation (`galloc`) is `none`.

  ## Main definitions

  * `NewB`

  ## Main results

  * `perm_new`, `aff_err`, `gnewA_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Group.GDefs

namespace Rv64mc.ProofF.BytecodeNew.Grp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.Heap.BlockMembers
open Rv64mc.Model (groupStep groupByWordRust wordPairs chunksW)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Spec.Walk (HalvesAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)

/-- **A new group's vector allocated** (label 552): `vec![position]` at `pn` (16 bytes) holding the position, the
trace `gOps b t` and the allocation, `members`' capacity in `a2`. -/
def NewB (env : EnvH) (sp res base bp : Word) (ws : List Word) (ib : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (N : Word) (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let b := blk ws ib
  let ps := sortedPairs b
  let ms := msOf b t
  ∃ ht : t < ps.length, ps.length ≤ 16384 ∧
    groupOp1 ms ps[t] = newMemberOps ms.length (memCap ms.length) ∧ msOf b (t + 1) = ms ++ [(ps[t].1, [ps[t].2])] ∧
    Fm env sp res base bp ws ib E M0 N M ∧
    ∃ q pbs pn, GReg env sp N ps.length t ms.length q R ∧ R .x20 = ps[t].1 ∧
      R .x27 = BitVec.ofNat 64 (32 * ms.length) ∧ R .x8 = BitVec.ofNat 64 pn ∧
      R .x12 = BitVec.ofNat 64 (memCap ms.length) ∧
      M.getMem (sp + 0x80#64) = BitVec.ofNat 64 (memCap ms.length) ∧ M.getMem (sp + 0x88#64) = q ∧
      M.getMem (sp + 0x90#64) = BitVec.ofNat 64 ms.length ∧ (ms = [] → q = 8#64) ∧
      ResultAt M q ms pbs ∧ CapsAt M q ms ∧ HalvesAt M (BitVec.ofNat 64 pn) [ps[t].2] ∧
      Hp env E h₀ N ps.length (gOps b t ++ [.alloc (kPos ms.length) 2 2]) (mbOf ms q) (pbs ++ [⟨pn, 16⟩]) M

/-- A new block moved from the front to after the groups' vectors. -/
theorem perm_new {α : Type} (x a : α) (mb pbs E : List α) :
    (x :: (a :: mb ++ pbs ++ E)).Perm (a :: mb ++ (pbs ++ [x]) ++ E) := by
  simp only [List.cons_append, List.append_assoc]
  exact (List.Perm.swap a x _).trans (List.Perm.cons a (by
    have := @List.perm_middle α x (mb ++ pbs) E
    simpa [List.append_assoc] using this.symm))

/-- `alloc_site_err` with the call's register file pinned by its frame. -/
theorem aff_err {M m1 : MachineState} {g : LHeap} {regs r' : Reg → Word} {s8 : Word}
    (_hf : FrameW (AffW g.list.holes regs M) M m1) (hpost : AffPost g.list.holes regs M r' m1)
    (hal : (regs .x12).toNat ∣ 8) (hs8 : s8.toNat = (regs .x10).toNat + 8) (hz : m1.getMem s8 = 0) :
    galloc g (regs .x13).toNat (regs .x12).toNat = none :=
  Rv64mc.ProofF.Heap.alloc_site_err hal hpost hs8 hz

-- measured 2530k (`#count_heartbeats`, `Elab.async false`): one run, the inlined allocation and the halt
set_option maxHeartbeats 3800000 in
set_option rv_sym.heap true in
/-- **A new group's vector** (labels 537 to 551): allocated and holding the position; halts only where the model's
allocation fails. -/
theorem gnewA_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap} {N : Word} {t : Nat}
    (hstop : ∀ fr st r' m', r' .x10 = 2 → run (gOps (blk ws ib) (t + 1)) h₀.list (fun _ => none) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ R M, NewB env sp res base bp ws ib E h₀ M0 N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1104, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, NewSt env sp res base bp ws ib E h₀ M0 N t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1074, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  obtain ⟨ht, hm, hop, hsucc, h20, h26, h27, q, pbs, ⟨h2, h9, h19, h23, h18, h22, h24, h21, h25⟩, hG⟩ := id hI
  have hG' := hG
  obtain ⟨hFm, h80, h88, h90, hq8, hRA, hCA, l, e, pk, u, hrun, ek, emb, epb, hA⟩ := hG'
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  have hstk := F.stk
  have hal := F.al
  have hal' : sp.toNat % 8 = 0 := by omega
  have htop := F.top
  have I := img_of F.hae
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  have hok := env.alloc_ok
  have hu63 := GhostOk.used_lt hA.1 hle
  have hA' := hA
  obtain ⟨⟨hbot, htp, hcan, hused⟩, hfs, hpo, hbo, hto, huo, hHA0⟩ := hA'
  dsimp only at hbot htp hcan hused huo hu63 hHA0
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hHO := holesOk_of_canon hcan
  rw [hbot, htp] at hHO
  have hHA : HolesAt (memNat M) 0 8 ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 8) l.holes := by
    rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + env.alloc.firstNextOff by rw [I.fn]]
    rw [I.so, I.no] at hHA0; exact hHA0
  have e176 : (sp + 176#64).toNat = sp.toNat + 176 := toNat_add_ofNat (by omega)
  have e184 : (sp + 184#64).toNat = sp.toNat + 184 := toNat_add_ofNat (by omega)
  have e192 : (sp + 192#64).toNat = sp.toNat + 192 := toNat_add_ofNat (by omega)
  have ha := F.haff l.holes
  have hhalt := F.hhalt
  have hheap := I.heap
  have hstat := I.stat
  have hok' : env.alloc.heap + env.alloc.statSize ≤ env.staticLo.toNat ∨ env.staticHi.toNat ≤ env.alloc.heap :=
    hok.2.2.2.2
  have hI' : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x19 = 2056#64 ∧ R .x23 = N ∧
      R .x21 = BitVec.ofNat 64 (msOf (blk ws ib) t).length ∧ R .x25 = q ∧
      R .x27 = BitVec.ofNat 64 (32 * (msOf (blk ws ib) t).length) :=
    ⟨h2, h9, h19, h23, h21, h25, h27⟩
  rv_introT hI'
  have hO := offs_of_image F.hae
  have k184 : (sp + 184#64).toNat = (sp + 176#64).toNat + 8 := by rw [e184, e176]
  have k192 : (sp + 192#64).toNat = (sp + 176#64).toNat + 16 := by rw [e192, e176]
  have k176 : env.stackLimit.toNat ≤ (sp + 176#64).toNat := by rw [e176]; omega
  have k200 : (sp + 176#64).toNat + 24 ≤ (sp + 200#64).toNat := by rw [e176, toNat_add_ofNat (by omega)]
  have hSt := hFm.static
  have hcode := hFm.code
  have hK := Bag.mk (And.intro hop (And.intro hsucc (And.intro hrun (And.intro hRA (And.intro hCA
    (And.intro hFm (And.intro ek (And.intro emb (And.intro epb hG)))))))))
  clear hop hsucc hrun hRA hCA hFm ek emb epb hG hI
  rv_symT hp stop [1104] with [hL] using [ha, hhalt]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨4, rfl⟩
    | exact hSt
    | exact hw.after hcode
    | exact hw.alloc (by omega) (by omega) (by omega)
    | omega
  all_goals obtain ⟨hop, hsucc, hrun, hRA, hCA, hFm, ek, emb, epb, hG⟩ := hK.get
  -- the halt: the model's allocation fails
  · exact hw.after (hret1_17.trans hcode)
  · intro fr st r' m' h2' hacc
    refine hstop fr st r' m' h2' ?_ hacc
    have hn := aff_err (g := ⟨l, u⟩) (r' := r1) hret1_14 hret1_16 ⟨4, rfl⟩ (s8 := sp + 184#64)
      (by exact k184) hc
    rw [gOps_succ ht, hop, newMemberOps, show ∀ (o : Op) (os : List Op), o :: os = [o] ++ os from fun _ _ => rfl]
    exact run_app_none hrun (run_append_none _ (run_alloc1_none hn))
  -- the allocation succeeds
  all_goals
    obtain ⟨pn, g', hga, hpn, hA2, hfresh, -, ⟨hpb, hpt, hp8⟩, -⟩ :=
      alloc_site (sp := sp + 200#64) (r' := r1) hO hA le_rfl
      (by exact e8) (by exact k176) (by exact k200) ⟨4, rfl⟩ hret1_14 hret1_16
      (s8 := sp + 184#64) (by exact k184) (by assumption) eH (s := sp + 192#64) (by exact k192) rfl
    simp only [updReg_apply, Tactic.rf_get_x13, Tactic.rf_get_x12, Tactic.rf_get_x10, reduceCtorEq, ite_false,
      show (2#64 : Word).toNat = 2 from rfl,
      show alignSize 2 = 16 by decide] at hpt hA2 hfresh hpn hga
    have hpn' : MachineState.getMem m1 (sp + 176#64) = BitVec.ofNat 64 pn := by
      apply BitVec.eq_of_toNat_eq; rw [hpn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcan2 := hA2.1.2.2.1
    have hbn := hcan2.block _ (List.mem_cons_self ..)
    have htp2 := hA2.1.2.1
    simp only [Hole.stop] at hbn
    have hpt2 : pn + 16 ≤ env.alloc.top := by rw [← htp2]; exact hbn.2.2.2.2
  all_goals try first
    | exact (hw.after (hret1_17.trans hcode)).noCodeAt (hw.alloc (by omega) (by rw [eH]) (by rw [eH]; omega))
        (by omega)
    | exact hw.heap (by rw [hpn]; omega) (by rw [hpn]; omega)
    | (rw [hpn]; omega)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17, hcode])).noCodeAt
        (hw.heap (by rw [hpn]; omega) (by rw [hpn]; omega)) (by omega)
  -- the continuation: `vec![position]` at `pn`
  set n := (msOf (blk ws ib) t).length with hn_def
  set m := (sortedPairs (blk ws ib)).length with hm_def
  have hpl : pbs.length = n := hRA.1
  have hfq : q.toNat + 32 * n < 2 ^ 64 := hRA.2.1
  have hNb := hcan.block _ (List.mem_cons_self ..)
  simp only [Hole.stop] at hNb
  have hN8 := Nat.mod_eq_zero_of_dvd hNb.2.1
  have hNn : N.toNat + 16 * m ≤ env.alloc.top := by rw [← htp]; exact hNb.2.2.2.2
  have hNb' : env.alloc.bottom ≤ N.toNat := by rw [← hbot]; exact hNb.2.2.2.1
  -- the new block is apart from every block in use
  have hnew : ∀ x, pn ≤ x → x < pn + 16 →
      ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (mbOf (msOf (blk ws ib) t) q).toList ++ pbs ++ E), ¬ b.Mem x :=
    fun x h1 h2 => (canon_apart hcan2 (x := x) ⟨h1, h2⟩).2
  have hlive : ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (mbOf (msOf (blk ws ib) t) q).toList ++ pbs ++ E),
      env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧ b.addr % 8 = 0 := fun b hb => by
    have := hcan.block b hb
    exact ⟨by rw [← hbot]; exact this.2.2.2.1, by rw [← htp]; exact this.2.2.2.2, Nat.mod_eq_zero_of_dvd this.2.1⟩
  -- the step's write set
  let W : Word → Prop := fun a => (sp.toNat + 176 ≤ a.toNat ∧ a.toNat < sp.toNat + 200) ∨
    (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
    (∃ g ∈ l.holes, g.Mem a.toNat) ∨ (pn ≤ a.toNat ∧ a.toNat < pn + 16)
  have hsh : ∀ (X : MachineState) (a : Word) (h : BitVec 16), X.setHalfword a h =
      X.setMem (alignToDword a) (replaceHalfword (X.getMem (alignToDword a)) (byteOffset a / 2) h) :=
    fun _ _ _ => rfl
  have hal8 : (alignToDword (MachineState.getMem m1 (sp + 176#64))).toNat = pn := by
    rw [toNat_alignToDword, hpn]; omega
  have hFM : FrameW W M ((MachineState.setMem m1 (BitVec.ofNat 64 env.alloc.heap)
      (MachineState.getMem m1 (BitVec.ofNat 64 env.alloc.heap) + MachineState.getMem m1 (sp + 192#64))).setHalfword
        (MachineState.getMem m1 (sp + 176#64)) (BitVec.truncate 16 (R .x26))) := by
    rw [hsh]
    refine ((FrameW.mono hret1_14 fun a hw' => ?_).setMem (.inr (.inl ⟨by rw [eH], by rw [eH]; omega⟩))).setMem
      (.inr (.inr (.inr ⟨by rw [hal8], by rw [hal8]; omega⟩)))
    rcases affW_sub rfl rfl e176 (by omega) (by omega) hw' with h | h | h
    · exact .inl h
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl h))
  -- what it keeps
  have hWl : ∀ a, W a → ∀ b ∈ (⟨N.toNat, 16 * m⟩ :: (mbOf (msOf (blk ws ib) t) q).toList ++ pbs ++ E),
      ¬ b.Mem a.toNat := by
    rintro a (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨g, hg, hgm⟩ | ⟨h1, h2⟩) b hb hbm
    · have := (hlive b hb).2.1; simp only [Hole.Mem, Hole.stop] at hbm this; omega
    · have := (hlive b hb).2.1; simp only [Hole.Mem, Hole.stop] at hbm this; omega
    · exact (hcan.hole_live hg hb).not_mem hgm hbm
    · exact hnew _ h1 h2 b hb hbm
  have hWE : ∀ a, W a → WrN env sp E a := by
    intro a hw'
    rcases hw' with ⟨h1, h2⟩ | h | ⟨g, hg, hgm⟩ | ⟨h1, h2⟩
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl h)
    · have := hcan.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      exact .inr (.inr ⟨by omega, by omega, fun b hb => hWl a (.inr (.inr (.inl ⟨g, hg, hgm⟩))) b (by simp [hb])⟩)
    · exact .inr (.inr ⟨by omega, by omega, fun b hb => hWl a (.inr (.inr (.inr ⟨h1, h2⟩))) b (by simp [hb])⟩)
  have hWlow : ∀ a, W a → ¬ (sp.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0x80) := by
    rintro a (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨g, hg, hgm⟩ | ⟨h1, h2⟩) ⟨h3, h4⟩
    · omega
    · omega
    · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
    · omega
  have hWN : ∀ a, W a → ¬ (N.toNat ≤ a.toNat ∧ a.toNat < N.toNat + 16 * m) := fun a hw' ⟨h1, h2⟩ =>
    hWl a hw' _ (List.mem_cons_self ..) ⟨h1, by simp only [Hole.stop]; omega⟩
  have hkL : ∀ y : Word, (∃ b ∈ (⟨N.toNat, 16 * m⟩ :: (mbOf (msOf (blk ws ib) t) q).toList ++ pbs ++ E),
      b.Mem y.toNat) → _ := fun y ⟨b, hb, hbm⟩ => hFM y fun hw' => hWl y hw' b hb hbm
  have hkS : ∀ o, 0x80 ≤ o → o < 0xb0 → MachineState.getMem ((MachineState.setMem m1 (BitVec.ofNat 64 env.alloc.heap)
      (MachineState.getMem m1 (BitVec.ofNat 64 env.alloc.heap) + MachineState.getMem m1 (sp + 192#64))).setHalfword
        (MachineState.getMem m1 (sp + 176#64)) (BitVec.truncate 16 (R .x26))) (sp + BitVec.ofNat 64 o) =
        M.getMem (sp + BitVec.ofNat 64 o) := fun o h1 h2 => hFM _ fun hw' => by
    have e : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := toNat_add_ofNat (by omega)
    rcases hw' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨g, hg, hgm⟩ | ⟨h3, h4⟩ <;> rw [e] at *
    · omega
    · omega
    · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
    · omega
  have hNb8 : N.toNat + 16 * m < 2 ^ 64 := by omega
  have hmemb : ∀ y : Word, q.toNat ≤ y.toNat → y.toNat < q.toNat + 32 * n →
      ∃ b ∈ (⟨N.toNat, 16 * m⟩ :: (mbOf (msOf (blk ws ib) t) q).toList ++ pbs ++ E), b.Mem y.toNat := by
    intro y h1 h2
    have hne : msOf (blk ws ib) t ≠ [] := fun e' => by
      have : n = 0 := by rw [hn_def, e']; rfl
      omega
    refine ⟨⟨q.toNat, alignSize (32 * memCap n)⟩, by simp [mbOf, membersBuf, hne]; exact Or.inr (Or.inl rfl),
      h1, ?_⟩
    have := memCap_ge n
    have : 32 * memCap n ≤ alignSize (32 * memCap n) := by
      unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
    simp only [Hole.stop]; omega
  -- the allocator after the halfword store
  have hA3 : AllocAt env.alloc ((MachineState.setMem m1 (BitVec.ofNat 64 env.alloc.heap)
      (MachineState.getMem m1 (BitVec.ofNat 64 env.alloc.heap) + MachineState.getMem m1 (sp + 192#64))).setHalfword
        (MachineState.getMem m1 (sp + 176#64)) (BitVec.truncate 16 (R .x26))) g'
      (⟨N.toNat, 16 * m⟩ :: (mbOf (msOf (blk ws ib) t) q).toList ++ (pbs ++ [⟨pn, 16⟩]) ++ E) := by
    refine AllocAt.perm ?_ (perm_new _ _ _ _ _)
    rw [hsh]
    refine allocAt_keep' hA2 ((FrameW.refl _ _).setMem (W := fun a => pn ≤ a.toNat ∧ a.toNat < pn + 16)
      ⟨by rw [hal8], by rw [hal8]; omega⟩) fun a (ha : pn ≤ a.toNat ∧ a.toNat < pn + 16) =>
        ⟨fun h => by omega, fun g hg hgm => ?_⟩
    exact (canon_apart hcan2 (x := a.toNat) ha).1 g hg hgm
  have hHn : HalvesAt ((MachineState.setMem m1 (BitVec.ofNat 64 env.alloc.heap)
      (MachineState.getMem m1 (BitVec.ofNat 64 env.alloc.heap) + MachineState.getMem m1 (sp + 192#64))).setHalfword
        (MachineState.getMem m1 (sp + 176#64)) (BitVec.truncate 16 (R .x26))) (BitVec.ofNat 64 pn)
        [(sortedPairs (blk ws ib))[t].2] := by
    have hpb' : (BitVec.ofNat 64 pn).toNat = pn := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [halvesAt_iff (by rw [hpb']; omega) (by simp; omega)]
    intro k hk
    simp only [List.length_singleton] at hk
    obtain rfl : k = 0 := by omega
    simp only [Nat.mul_zero, List.getElem_cons_zero]
    rw [show BitVec.ofNat 64 pn + BitVec.ofNat 64 0 = MachineState.getMem m1 (sp + 176#64) by
      rw [hpn']; simp, getHalfword_setHalfword_eq, h26]
    exact Rv64mc.Proof.Bytecode.GroupByWordB.trunc_zext _
  refine hx _ _ ?_
  refine ⟨ht, hm, hop, hsucc, hFm.keep hFM hWE hWlow hWN ?_ ?_ hal' (by omega) hN8 hNb8,
    q, pbs, pn, ⟨rfl, rfl, rfl, rfl, h18, h22, h24, rfl, rfl⟩, h20, rfl, hpn', ?_, ?_, ?_, ?_, hq8, ?_, ?_, hHn, ?_⟩
  · rw [hsh]
    exact static_heap (EnvH.static_setMem hret1_15 (by rw [eH]; omega)) (by rw [hal8]; omega)
  · simp only [MachineState.code_setHalfword, MachineState.code_setMem, hret1_17]
  · show MachineState.getMem m1 (sp + 128#64) = _
    rw [← h80]
    refine hret1_14 _ fun hw' => ?_
    have e : (sp + 128#64).toNat = sp.toNat + 128 := toNat_add_ofNat (by omega)
    rcases affW_sub rfl rfl e176 (by omega) (by omega) hw' with h | h | ⟨g, hg, hgm⟩ <;> rw [e] at *
    · omega
    · omega
    · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
  · exact (hkS 0x80 (by norm_num) (by norm_num)).trans h80
  · exact (hkS 0x88 (by norm_num) (by norm_num)).trans h88
  · exact (hkS 0x90 (by norm_num) (by norm_num)).trans h90
  · have hb8 : ∀ b ∈ pbs, b.addr % 8 = 0 ∧ b.addr < 2 ^ 64 := fun b hb => by
      have := hlive b (by simp [hb])
      simp only [Hole.stop] at this
      exact ⟨this.2.2, by omega⟩
    refine hRA.keep hb8 fun y hy => hkL y ?_
    rcases hy with ⟨h1, h2⟩ | ⟨b, hb, hbm⟩
    · exact hmemb y h1 h2
    · exact ⟨b, by simp [hb], hbm⟩
  · refine capsAt_keep hCA fun r hr => hkL _ (hmemb _ ?_ ?_)
    all_goals have hr' : r < n := hr
    · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  · obtain ⟨pk1, h1⟩ := run_alloc1 (k := kPos n) (e := e) hga
    rw [show alignSize 2 = 16 by decide] at h1
    obtain ⟨pk', hr'⟩ := run_app_some hrun h1
    refine ⟨g'.list, _, pk', g'.used, hr', ?_, ?_, fun g hg => ?_, hA3⟩
    · rw [Function.update_of_ne (by unfold kPairs kPos; omega)]; exact ek
    · rw [Function.update_of_ne (by unfold kMembers kPos; omega)]; exact emb
    · simp only [List.length_append, List.length_singleton] at hg
      rcases Nat.lt_or_ge g pbs.length with h1 | h1
      · rw [Function.update_of_ne (by simp [kPos]; omega), List.getElem_append_left h1]; exact epb g h1
      · have : g = n := by omega
        subst this
        rw [List.getElem_append_right (by omega)]
        simp [hpl]

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.aff_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.aff_err

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.gnewA_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.gnewA_ok
