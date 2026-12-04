/-
  Rv64mcFaithful.ProofF.BytecodeNew.Front.Whole

  **`Bytecode::new`'s whole-function contract** in its exact-stop form (`Cut.NewContractT`), composed from the
  regions: the prologue and the validation (`Pro.valid_ok`), `Err` and the epilogue (`Tail.err_ok`), the IV and the
  outer vector (`IvStmt`, the statement `Iv.iv_ok` proves), the outer loop (`outer_ok`: `Outer.head_ok`, one block
  `BlockStmt`, `Outer.push_ok`), `Ok` and the epilogue (`Tail.end_ok`).

  **One block** (labels 327 to 758, packages P-B and P-C) is taken as the hypothesis `BlockStmt`, stated as the
  composition of their regions gives it: from `BlkIn` (label 327) to `BlkOut` (label 759), stopping (`a0 = 2`) only
  where the block's trace `blockMembersT` fails from the block's entry list. `NewContract` follows from
  `newContractT` by `Cut.newContract_of_exact`.

  ## Main definitions

  * `BlockStmt`, `IvStmt`

  ## Main results

  * `outer_ok`, `newContractT`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Front.Iv

namespace Rv64mc.ProofF.BytecodeNew.Front

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.ProofF.BytecodeNew Rv64mc.Model Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **One block of `Bytecode::new`** (labels 327 to 758, function `i` of `p`): from the block's entry `BlkIn` (the
allocator in memory at `h₀` with `E` in use) the run reaches the block's exit `BlkOut` (label 759) with the block's
trace `blockMembersT` from `h₀.list`, or stops (`a0 = 2`) only where that trace is `none`. The stack below `sp`
holds `needB` bytes for the callees. -/
def BlockStmt (env : EnvH) (p : Lprog (Op Reg) Reg) (i needB : Nat) : Prop :=
  ∀ (sp res base bp : Word) (ws : List Word) (bi : Nat) (E : List Hole) (h₀ : LHeap) (Q : State rvIsa → Prop)
    (ret top : Word) (rest : List Frame) (R : Reg → Word) (M : MachineState),
    validEncodingRust ws = true → env.stackLimit.toNat + needB ≤ sp.toNat → sp.toNat + 0x130 ≤ 0xc0000000 →
    sp.toNat % 16 = 0 → WindowsH env sp M →
    (∀ fr st r' m', r' .x10 = 2 → blockMembersT (blk ws bi) h₀.list = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    (∀ R' M', BlkOut env sp res base bp ws bi E h₀ M R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1518, ret, top⟩ :: rest, R', M'⟩) →
    BlkIn env sp res base bp ws bi E h₀ R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 654, ret, top⟩ :: rest, R, M⟩

/-- **The IV and the outer vector** (labels 255 to 316, function `i` of `p`): from `VOk` with the allocator in
memory at `h₀`, the run reaches the outer loop's head with nothing done (`OutHd 0`, the outer vector `o` of
`alignSize (24 nb)` bytes), or stops (`a0 = 2`) only where `newHeadT` is `none`. -/
def IvStmt (env : EnvH) (p : Lprog (Op Reg) Reg) (i needI : Nat) : Prop :=
  ∀ (sp res base : Word) (ws : List Word) (E : List Hole) (h₀ : LHeap) (M0 : MachineState)
    (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (R : Reg → Word) (M : MachineState),
    VOk env sp res base ws M0 R M → AllocAt env.alloc M h₀ E → InputAt env sp E M base ws →
    WindowsH env sp M →
    env.stackLimit.toNat + needI ≤ sp.toNat → sp.toNat + 0x130 ≤ 0xc0000000 → sp.toNat % 16 = 0 →
    (∀ fr st r' m', r' .x10 = 2 → newHeadT ws h₀.list = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    (∀ bp R' M', OutHd env sp res base bp ws E h₀ M0 0 R' M' →
      (∃ l₁ o pk₀, newHeadT ws h₀.list = some (l₁, o, pk₀) ∧
        o.size = alignSize (24 * (chunksW 16384 ws).length)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 634, ret, top⟩ :: rest, R', M'⟩) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 510, ret, top⟩ :: rest, R, M⟩

/-- **The outer loop** from block `bi` with `k + 1` blocks left: to the result (label 804, `OutEnd`), or a stop only
where the whole trace `newFullT` fails. -/
theorem outer_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {needB : Nat} (hblk : BlockStmt env p i needB) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {sp res base bp : Word} {ws : List Word} {E : List Hole} {h₀ : LHeap} {M0 : MachineState}
    (hsl : env.stackLimit.toNat + needB ≤ sp.toNat) (hsp : sp.toNat + 0x130 ≤ 0xc0000000)
    (hal : sp.toNat % 16 = 0) (hw : WindowsH env sp M0)
    (hos : ∃ l₁ o pk₀, newHeadT ws h₀.list = some (l₁, o, pk₀) ∧
      o.size = alignSize (24 * (chunksW 16384 ws).length))
    (hstop : ∀ fr st r' m', r' .x10 = 2 → newFullT ws h₀.list = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hend : ∀ R' M', OutEnd env sp res bp ws E h₀ M0 R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1608, ret, top⟩ :: rest, R', M'⟩) :
    ∀ k bi R M, bi + k + 1 = (chunksW 16384 ws).length → OutHd env sp res base bp ws E h₀ M0 bi R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 634, ret, top⟩ :: rest, R, M⟩ := by
  have hsl0 : env.stackLimit.toNat ≤ sp.toNat := by omega
  have one : ∀ bi R M, OutHd env sp res base bp ws E h₀ M0 bi R M →
      (∀ R' M', OutHd env sp res base bp ws E h₀ M0 (bi + 1) R' M' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 634, ret, top⟩ :: rest, R', M'⟩) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 634, ret, top⟩ :: rest, R, M⟩ := by
    intro bi R M hO hnext
    have hv := hO.1
    have hi := hO.2.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hInE, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcO⟩ := id hO
    refine head_ok hp hO hsl0 hsp hal (hw.after hcO) fun l₁ o pk₀ l kb pk bbs u R' M' hh ho hb hB hP hF hc hBI => ?_
    obtain ⟨l₁', o', pk₀', hh', hos'⟩ := hos
    rw [hh] at hh'
    obtain ⟨rfl, rfl, rfl⟩ : l₁ = l₁' ∧ o = o' ∧ pk₀ = pk₀' := by simpa using hh'
    refine hblk sp res base bp ws bi (o :: kb ++ E) ⟨l, u⟩ Q ret top rest R' M' hv hsl hsp hal (hw.after hc)
      (fun fr st r' m' h2 hn ha => hstop fr st r' m' h2 (newFullT_none_blk hv hi hh hb hn) ha)
      (fun R2 M2 hX => by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc2⟩ := id hX
        exact push_ok hp hv hi hh ho hos' hb hB hP hF hc hInE hX hsl0 hsp hal (hw.after (by rw [hc2, hc]))
          hnext hend) hBI
  intro k
  induction k with
  | zero =>
    intro bi R M hk hO
    exact one bi R M hO fun R' M' hO' => absurd hO'.2.1 (by omega)
  | succ k ih =>
    intro bi R M hk hO
    exact one bi R M hO fun R' M' hO' => ih (bi + 1) R' M' (by omega) hO'

/-- The function body's write set within the contract's. -/
theorem wrN_heapW {env : EnvH} {sp : Word} {live : List Hole} {regs : Reg → Word} {m : MachineState} {a : Word}
    (h2 : (regs .x2).toNat = sp.toNat + 0x130) (h : WrN env sp live a) :
    HeapW env live [] (fun regs _ a => NewOut regs a) regs m a := by
  rcases h with h | h | ⟨h1, h2', h3⟩
  · exact HeapW.stack h.1 (by omega)
  · exact HeapW.static h.1 h.2
  · exact HeapW.free h1 h2' h3

/-- **`Bytecode::new`'s exact-stop contract** (`NewContractT`), from one block's (`BlockStmt`) and the IV's
(`IvStmt`) statements: the result two-sided and exact, the heap the trace `newFullT`'s, a stop only where
`newFullT` fails. -/
theorem newContractT {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needB needI needC need : Nat} (hblk : BlockStmt env p i needB) (hiv : IvStmt env p i needI)
    (hcpy : MemcpyGH env p L.memcpy.idx needC) (hneed : 0x130 + max needB (max needI needC) ≤ need) :
    NewContractT env p i need := by
  intro ws live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  obtain ⟨hown, h12, hres8, hres1, hres2, hb8, hbfit, hwords, hprot⟩ := hP
  obtain ⟨h₀, hA, -, hτ⟩ := hH
  subst hown
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hlay := env.layout
  have hok' := env.alloc_ok
  -- the frame
  have ht0 : 0x130 ≤ top.toNat := by omega
  have esp : (top - 0x130#64).toNat = top.toNat - 0x130 := by
    rw [BitVec.toNat_sub]; simp only [show (0x130#64 : Word).toNat = 0x130 from rfl]; omega
  have h2 : regs .x2 = top - 0x130#64 + 0x130#64 := by rw [hsp, BitVec.sub_add_cancel]
  have htop : top - 0x130#64 + 304#64 = top := BitVec.sub_add_cancel _ _
  have hsl : env.stackLimit.toNat ≤ (top - 0x130#64).toNat := by omega
  have hspc : (top - 0x130#64).toNat + 0x130 ≤ 0xc0000000 := by omega
  have hsp16 : (top - 0x130#64).toNat % 16 = 0 := by omega
  have hWs : WindowsH env (top - 0x130#64) m := hW.callee (by omega)
  have htx : (regs .x2).toNat = (top - 0x130#64).toNat + 0x130 := by rw [hsp]; omega
  -- the words
  have hWI : WordsIn env (top - 0x130#64) m (regs .x11) ws :=
    ⟨hb8, hbfit, fun k hk => (hwords k hk).2, fun k hk => (hwords k hk).1, fun a h1 h2' hs =>
      (hprot a h1 h2').1 ⟨hs.1, by omega⟩⟩
  have hInp : ∀ M, (∀ a : Word, (regs .x11).toNat ≤ a.toNat → a.toNat < (regs .x11).toNat + 8 * ws.length →
      M.getMem a = m.getMem a) → InputAt env (top - 0x130#64) live M (regs .x11) ws := fun M hMk =>
    ⟨hb8, hbfit, fun k hk => (hwords k hk).2, fun k hk => by
      rw [hMk _ (by rw [toNat_off (by omega)]; omega) (by rw [toNat_off (by omega)]; omega)]
      exact (hwords k hk).1, fun a h1 h2' hw' => by
      obtain ⟨hs1, -, hs3, hs4⟩ := hprot a h1 h2'
      rcases hw' with h | h | ⟨h3, h4, h5⟩
      · exact hs1 ⟨h.1, by omega⟩
      · exact hs3 h
      · obtain ⟨b, hb', hm⟩ := hs4 h3 h4
        exact h5 b hb' hm⟩
  have hnone : ∀ fr st r' m', r' .x10 = 2 → newFullT ws h₀.list = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩ := fun fr st r' m' h2' hn ha =>
    hstop fr st r' m' ⟨h2', fun h hAh => by rw [AllocAt.unique env.bottom_pos hAh hA]; exact hn⟩ ha
  have hWst : ∀ a : Word, (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := fun a ha => ⟨by omega, by omega⟩
  refine valid_ok hp hL h2 rfl rfl h12 hWI hWs hsl hspc hsp16 hst ?_ ?_
  · -- `Err(BytecodeShape)`
    intro M0 R M hPF hE
    obtain ⟨hvF, x2, x10, hVF, hStM, hcM⟩ := hE
    have hF1 := hPF.1.trans hVF (fun a (ha : env.stackLimit.toNat ≤ a.toNat ∧
      a.toNat < (top - 0x130#64).toNat + 0xc8) => ⟨ha.1, by omega⟩)
    have hFm : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m M :=
      hF1.mono fun a ha => ⟨ha.1, by omega⟩
    have hSv : Saved (top - 0x130#64) regs M := Saved.frame hPF.2.1 hVF (fun a ha => .inl ha.2) (by omega)
    refine err_ok hp x2 x10 hSv hra htop (hWs.after (by rw [hcM, hPF.2.2.2])) hsl hspc hsp16 (by omega) hres2 hres8
      fun r' hr => hk r' _ ⟨⟨hr, ?_, ?_, ?_⟩, by simp only [MachineState.code_setMem, hcM, hPF.2.2.2]⟩
    · have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_off (by omega)
      refine ((hFm.mono fun a ha => HeapW.stack ha.1 (by rw [hsp]; exact ha.2)).setMem (HeapW.out ?_)).setMem
        (HeapW.out ?_)
      · exact ⟨le_rfl, by omega⟩
      · show (regs .x10).toNat ≤ (regs .x10 + 8#64).toNat ∧ _; rw [e8]; omega
    · exact EnvH.static_setMem_stack (EnvH.static_setMem_stack hStM (by omega)) (by rw [toNat_off (by omega)]; omega)
    · have hFm' : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ∨
          ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 64)) m
          ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) 30#64) :=
        ((hFm.mono fun a ha => .inl ha).setMem (.inr ⟨le_rfl, by omega⟩)).setMem
          (.inr ⟨by rw [toNat_off (by omega)]; omega, by rw [toNat_off (by omega)]; omega⟩)
      have hkA : ∀ h, AllocAt env.alloc m h live →
          AllocAt env.alloc ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) 30#64) h live :=
        fun h hAh => allocAt_keep hAh hFm' fun a ha => by rcases ha with ha | ha <;> exact ⟨by omega, by omega⟩
      refine ⟨h₀, live, hkA h₀ hA, ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, ?_⟩
      have hnr : newRust ws = none := by simp [newRust, hvF]
      simp only [NewPost, hnr, true_and]
      refine ⟨?_, ?_, hkA⟩
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_off (by omega)]; omega)),
          MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_eq]
  · -- the IV, the outer vector, the blocks, `Ok`
    intro M0 R M hPF hO
    have hvO := hO.1
    obtain ⟨-, -, -, -, -, -, -, hVF, hStM, hcM⟩ := id hO
    have hF1 := hPF.1.trans hVF (fun a (ha : env.stackLimit.toNat ≤ a.toNat ∧
      a.toNat < (top - 0x130#64).toNat + 0xc8) => ⟨ha.1, by omega⟩)
    have hFm : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m M :=
      hF1.mono fun a ha => ⟨ha.1, by omega⟩
    have hAM : AllocAt env.alloc M h₀ live := allocAt_keep hA hFm hWst
    have hInM := hInp M fun a h1 h2' => hFm a fun hs => (hprot a h1 h2').1 ⟨hs.1, by rw [hsp]; exact hs.2⟩
    refine hiv _ _ _ ws live h₀ M0 Q ret top rest R M hO hAM hInM (hWs.after (by rw [hcM, hPF.2.2.2])) (by omega)
      hspc hsp16 (fun fr st r' m' h2' hn ha => hnone fr st r' m' h2' (newFullT_none_head hvO hn) ha) ?_
    intro bp R' M' hOut hos
    refine outer_ok hp hblk (by omega) hspc hsp16 (hWs.after hPF.2.2.2) hos hnone ?_
      ((chunksW 16384 ws).length - 1) 0 R' M' (by have := hOut.2.1; omega) hOut
    intro R2 M2 hE
    obtain ⟨hv, x2, x23, x12, hFr, l, o, kb, pk, bbs, u, hnf, ho, hos', hAe, hBe, hPe, hFe, hSte, hce⟩ := hE
    have hSv : Saved (top - 0x130#64) regs M2 := Saved.frame hPF.2.1 hFe (fun a ha => by
      rcases ha with ha | ha | ha <;> omega) (by omega)
    refine end_ok hp hL hcpy x2 x23 x12 hFr.nb hFr.res hFr.bp hFr.iv hSv hra htop
      (hWs.after (by rw [hce, hPF.2.2.2])) hSte (by omega) hspc hsp16 (by omega) hres2 hres8 ?_
    intro r' m' hr hF3 g0 g8 g16 g24 hiv' hSt' hc'
    have hW3 : ∀ a : Word, ((env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (top - 0x130#64).toNat) ∨
        ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 64)) →
        ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
        ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := fun a ha => by
      rcases ha with ha | ha <;> exact ⟨by omega, by omega⟩
    have hAm : AllocAt env.alloc m' ⟨l, u⟩ (o :: kb ++ live) := allocAt_keep hAe hF3 hW3
    have hcan := hAe.1.2.2.1
    have htp := hAe.1.2.1
    have hfr : FrameW (HeapW env live [] (fun regs _ a => NewOut regs a) regs m) m m' := by
      refine ((hPF.1.mono fun a ha => HeapW.stack ha.1 (by omega)).trans
        (hFe.mono fun a ha => wrN_heapW htx ha) fun _ h => h).trans
        (hF3.mono fun a ha => ?_) fun _ h => h
      rcases ha with ha | ha
      · exact HeapW.stack ha.1 (by omega)
      · exact HeapW.out ha
    refine hk r' m' ⟨⟨hr, hfr, hSt', ?_⟩, by rw [hc', hce, hPF.2.2.2]⟩
    refine ⟨⟨l, u⟩, o :: kb ++ live, hAm, ⟨fun b hb _ => List.mem_cons_of_mem _ (List.mem_append_right _ hb),
      fun b hb _ => ?_⟩, ?_⟩
    · have := (hcan.block b hb).2.2.2.2; rw [htp] at this; omega
    have hnr : newRust ws = some ⟨ws.length, fiatShamirIvRust ws, (chunksW 16384 ws).map blockMembersRust⟩ := by
      simp [newRust, hv, blockLog]
    simp only [NewPost, hnr]
    have hkb : ∀ b ∈ bbs.flatten, b ∈ o :: kb ++ live := fun b hb' =>
      List.mem_cons_of_mem _ (List.mem_append_left _ (hPe.mem_iff.1 hb'))
    have hob := hcan.block o (List.mem_cons_self ..)
    have hosz : 24 * (chunksW 16384 ws).length ≤ o.size := hos' ▸ Shared.le_alignSize _
    have hbp : bp.toNat + o.size ≤ env.alloc.top := by
      have := hob.2.2.2.2; simp only [Hole.stop] at this; rw [htp] at this; omega
    have hnodup := Rv64mc.ProofF.Heap.canon_nodup hcan
    refine ⟨o :: bbs.flatten, ⟨g24, hiv', by rw [g0, List.length_map], by rw [g16, List.length_map],
      ⟨o, bbs, by rw [g8, ho], by rw [List.length_map]; exact hos', ?_, rfl⟩, ?_⟩,
      ((hPe.symm.append_right live).cons o), fun h hAh => ?_⟩
    · rw [g8]
      refine BlocksAt.keep hBe (fun b hb' => ?_) (fun j hj c hc' => hF3 _ fun ha => ?_) fun y hy => hF3 _ fun ha => ?_
      · have := hcan.block b (hkb b hb')
        have h2'' := this.2.2.2.2; simp only [Hole.stop] at h2''; rw [htp] at h2''
        exact ⟨Nat.mod_eq_zero_of_dvd this.2.1, by omega⟩
      · simp only [List.length_map] at hj
        have hc8 : c ≤ 16 := by simp at hc'; omega
        have eh : (bp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c).toNat = bp.toNat + 24 * j + c := by
          rw [toNat_off (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]
        dsimp only at ha; rw [eh] at ha; rcases ha with ha | ha <;> omega
      · obtain ⟨b, hb', hm⟩ := hy
        have := (hcan.block b (hkb b hb')).2.2.2.2
        simp only [Hole.Mem, Hole.stop] at hm this; rw [htp] at this
        dsimp only at ha; rcases ha with ha | ha <;> omega
    · have h1 : (o :: kb).Nodup := (List.Sublist.nodup (List.sublist_append_left _ _) hnodup)
      exact (List.Perm.nodup_iff (hPe.cons o)).2 h1
    · rw [AllocAt.unique env.bottom_pos hAh hA]
      exact ⟨l, o :: kb, pk, u, hnf, hPe.symm.cons o, hAm⟩

/-- **`Bytecode::new`'s contract** (`NewContract`: no abort under `Room` for `newP`), from `newContractT` by
`Cut.newContract_of_exact`. -/
theorem newContract {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needB needI needC need : Nat} (hblk : BlockStmt env p i needB) (hiv : IvStmt env p i needI)
    (hcpy : MemcpyGH env p L.memcpy.idx needC) (hneed : 0x130 + max needB (max needI needC) ≤ need) :
    NewContract env p i need :=
  newContract_of_exact (newContractT hp hL hblk hiv hcpy hneed)

/-- **The IV's statement holds** (`Iv.iv_ok`), from the callees' contracts and the image's static data: `TAG`'s two
doublewords in `env.data`, between the heap's end and the stack limit. -/
theorem ivStmt {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (htag0 : (L.d_c9_3a1b317b.addr, 0x762d6d766e61656c#64) ∈ env.data)
    (htag1 : (L.d_c9_3a1b317b.addr + 8#64, 0x31#64) ∈ env.data)
    (htagR : env.alloc.top ≤ L.d_c9_3a1b317b.addr.toNat ∧ L.d_c9_3a1b317b.addr.toNat + 16 ≤ env.stackLimit.toNat)
    {needA needC needK needD : Nat} (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hcpy : MemcpyGH env p L.memcpy.idx needC) (hkec : KeccakH env p L.keccakHash.idx needK)
    (hdea : Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx needD) :
    IvStmt env p i (max needA (max needC (max needK needD))) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hO hA hIn hw hsl hsp hal hstop hk =>
    iv_ok hp hL hae hD htag0 htag1 htagR hra hcpy hkec hdea hO hA hIn hw hsl hsp hal hstop hk

/-- **`Bytecode::new`'s exact-stop contract** from one block's statement (`BlockStmt`, packages P-B and P-C), the
callees' contracts and the image's static data. -/
theorem newContractT_of_block {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (htag0 : (L.d_c9_3a1b317b.addr, 0x762d6d766e61656c#64) ∈ env.data)
    (htag1 : (L.d_c9_3a1b317b.addr + 8#64, 0x31#64) ∈ env.data)
    (htagR : env.alloc.top ≤ L.d_c9_3a1b317b.addr.toNat ∧ L.d_c9_3a1b317b.addr.toNat + 16 ≤ env.stackLimit.toNat)
    {needA needC needK needD needB need : Nat} (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hcpy : MemcpyGH env p L.memcpy.idx needC) (hkec : KeccakH env p L.keccakHash.idx needK)
    (hdea : Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx needD)
    (hblk : BlockStmt env p i needB)
    (hneed : 0x130 + max needB (max (max needA (max needC (max needK needD))) needC) ≤ need) :
    NewContractT env p i need :=
  newContractT hp hL hblk (ivStmt hp hL hae hD htag0 htag1 htagR hra hcpy hkec hdea) hcpy hneed

/-- **`Bytecode::new`'s contract** (no abort under `Room`) from one block's statement. -/
theorem newContract_of_block {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (htag0 : (L.d_c9_3a1b317b.addr, 0x762d6d766e61656c#64) ∈ env.data)
    (htag1 : (L.d_c9_3a1b317b.addr + 8#64, 0x31#64) ∈ env.data)
    (htagR : env.alloc.top ≤ L.d_c9_3a1b317b.addr.toNat ∧ L.d_c9_3a1b317b.addr.toNat + 16 ≤ env.stackLimit.toNat)
    {needA needC needK needD needB need : Nat} (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hcpy : MemcpyGH env p L.memcpy.idx needC) (hkec : KeccakH env p L.keccakHash.idx needK)
    (hdea : Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx needD)
    (hblk : BlockStmt env p i needB)
    (hneed : 0x130 + max needB (max (max needA (max needC (max needK needD))) needC) ≤ need) :
    NewContract env p i need :=
  newContract_of_exact (newContractT_of_block hp hL hae hD htag0 htag1 htagR hra hcpy hkec hdea hblk hneed)

end Rv64mc.ProofF.BytecodeNew.Front

/-- info: 'Rv64mc.ProofF.BytecodeNew.Front.newContractT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Front.newContractT

/-- info: 'Rv64mc.ProofF.BytecodeNew.Front.newContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Front.newContract

/--
info: 'Rv64mc.ProofF.BytecodeNew.Front.newContractT_of_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Front.newContractT_of_block

/--
info: 'Rv64mc.ProofF.BytecodeNew.Front.newContract_of_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Front.newContract_of_block
