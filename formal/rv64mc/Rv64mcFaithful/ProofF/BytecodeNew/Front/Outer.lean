/-
  Rv64mcFaithful.ProofF.BytecodeNew.Front.Outer

  **The outer loop of `Bytecode::new`** (`blocks = chunks(16384).map(block_members).collect()` into the exact
  capacity): its head (labels 317 to 326, `head_ok`: `L = min(left, 16384)`, the chunk's end, the slots `0x40`,
  `0x30`, `0x50`, from `OutHd i` to the block's entry `BlkIn`), and `blocks.push` (labels 759 to 772, `push_ok`: the
  block's header `(d, q, d)` stored at `bp + 24 i`, then the next chunk: `OutHd (i + 1)`, or after the last block
  `OutEnd`). The heap is the trace's: `blocksTE` over one more block (`blocksTE_snoc`), its kept buffers added to the
  blocks in use, every earlier header and buffer kept (the push writes inside the outer vector `o` only).

  ## Main results

  * `InputAt.mono`, `head_ok`, `push_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Front.Tail
import Rv64mcFaithful.ProofF.BytecodeNew.Front.Model

namespace Rv64mc.ProofF.BytecodeNew.Front

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.ProofF.BytecodeNew
open Rv64mc.Model
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The words outside a smaller write set. -/
theorem InputAt.mono {env : EnvH} {sp : Word} {E E' : List Hole} {M : MachineState} {base : Word}
    {ws : List Word} (h : InputAt env sp E M base ws) (hE : ∀ b ∈ E, b ∈ E') : InputAt env sp E' M base ws :=
  ⟨h.al, h.fit, h.win, h.val, fun a h1 h2 hw => h.prot a h1 h2 (WrN.mono hE hw)⟩

theorem slot24' {n : Nat} (h : 24 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (24 * n) := by
  rw [shl (by omega), shl (by omega), Rv64mc.Proof.Bytecode.StartsB.add_ofNat]; congr 1; omega

theorem le_alignSize (x : Nat) : x ≤ alignSize x := by
  unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))

theorem shl3 {x : Nat} (h : 8 * x < 2 ^ 64) : BitVec.ofNat 64 x <<< 3 = BitVec.ofNat 64 (8 * x) := by
  rw [shl (by omega)]; congr 1; omega

/-- `baseAt` as a number. -/
theorem baseAt_toNat {base : Word} {i : Nat} (h : base.toNat + 131072 * i < 2 ^ 64) :
    (baseAt base i).toNat = base.toNat + 131072 * i := by
  unfold baseAt; rw [toNat_off (by omega)]

set_option rv_sym.heap true in
/-- **The outer loop's head** (labels 317 to 326): block `i`'s length `L = min (len - 16384 i) 16384`, its end, the
slots, to the block's entry with the blocks done and the outer vector in use besides `E`. -/
theorem head_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {sp res base bp : Word} {ws : List Word}
    {E : List Hole} {h₀ : LHeap} {M0 : MachineState} {bi : Nat} {R : Reg → Word} {M : MachineState}
    (hO : OutHd env sp res base bp ws E h₀ M0 bi R M) (hsl : env.stackLimit.toNat ≤ sp.toNat)
    (hsp : sp.toNat + 0x130 ≤ 0xc0000000) (hal : sp.toNat % 16 = 0) (hw : WindowsH env sp M)
    (hk : ∀ l₁ o pk₀ l kb pk bbs u R' M', newHeadT ws h₀.list = some (l₁, o, pk₀) → o.addr = bp.toNat →
      blocksTE ((chunksW 16384 ws).take bi) l₁ = some (l, kb, pk) →
      BlocksAt M' bp (((chunksW 16384 ws).take bi).map blockMembersRust) bbs → bbs.flatten.Perm kb →
      FrameW (WrN env sp E) M0 M' → M'.code = M0.code →
      BlkIn env sp res base bp ws bi (o :: kb ++ E) ⟨l, u⟩ R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 654, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 634, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hv, hi, h2, h9, h8, h19, h23, h21, h24, hFr, hIn, l₁, o, pk₀, l, kb, pk, bbs, u, hh, ho, hb, hA, hB, hP,
    hF, hSt, hcode⟩ := hO
  have hlen := blk_length ws hi
  have hnb := nb_eq ws
  have hfit := hIn.fit
  have hR : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
      R .x19 = 2056#64 ∧ R .x23 = BitVec.ofNat 64 bi ∧ R .x21 = baseAt base bi ∧
      R .x24 = BitVec.ofNat 64 (ws.length - 16384 * bi) := ⟨h2, h9, h8, h19, h23, h21, h24⟩
  have e : ∀ c : Nat, c < 0x130 → (sp + BitVec.ofNat 64 c).toNat = sp.toNat + c := fun c hc =>
    toNat_off (by omega)
  have e48 := e 48 (by norm_num)
  have e64 := e 64 (by norm_num)
  have e80 := e 80 (by norm_num)
  have hlt : 16384 * bi < ws.length := by rw [hnb] at hi; omega
  have hbA : (baseAt base bi).toNat = base.toNat + 131072 * bi := baseAt_toNat (by omega)
  have hL8 : 8 * (blk ws bi).length < 2 ^ 64 := by omega
  rv_introT hR
  rv_symTH hp stop [654] with []
  all_goals
    have hLx : ∀ x : Word, x = BitVec.ofNat 64 (blk ws bi).length →
        ∀ X : MachineState, X = ((M.setMem (sp + 64#64) (BitVec.ofNat 64 bi)).setMem (sp + 48#64)
          (baseAt base bi + x <<< 3)).setMem (sp + 80#64) (x <<< 3) →
        ∀ R', R' .x2 = sp → R' .x9 = BitVec.ofNat 64 env.alloc.heap →
          R' .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 → R' .x19 = 2056#64 → R' .x21 = baseAt base bi →
          R' .x22 = 8#64 → R' .x23 = BitVec.ofNat 64 bi → R' .x24 = BitVec.ofNat 64 (ws.length - 16384 * bi) →
          R' .x11 = x → R' .x27 = x <<< 3 → R' .x25 = baseAt base bi + x <<< 3 →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 654, ret, top⟩ :: rest, R', X⟩ := by
      intro x hx X hX R' r2 r9 r8 r19 r21 r22 r23 r24 r11 r27 r25
      subst hx hX
      rw [shl3 hL8] at r27 r25 ⊢
      have hF1 : FrameW (fun a => a = sp + 64#64 ∨ a = sp + 48#64 ∨ a = sp + 80#64) M
          (((M.setMem (sp + 64#64) (BitVec.ofNat 64 bi)).setMem (sp + 48#64)
          (baseAt base bi + BitVec.ofNat 64 (8 * (blk ws bi).length))).setMem (sp + 80#64)
          (BitVec.ofNat 64 (8 * (blk ws bi).length))) :=
        (((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr (.inl rfl))).setMem (.inr (.inr rfl))
      have hW1 : ∀ E' a, (a = sp + 64#64 ∨ a = sp + 48#64 ∨ a = sp + 80#64) → WrN env sp E' a := by
        rintro E' a (rfl | rfl | rfl) <;> exact .inl ⟨by omega, by omega⟩
      have hW2 : ∀ a, (a = sp + 64#64 ∨ a = sp + 48#64 ∨ a = sp + 80#64) →
          ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
          ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := by
        have := hw.winFacts; unfold WinFacts at this
        rintro a (rfl | rfl | rfl) <;> exact ⟨by omega, by omega⟩
      have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ => Tactic.ne_of_toNat
      refine hk l₁ o pk₀ l kb pk bbs u _ _ hh ho hb ?_ hP (hF.trans hF1 fun a ha => hW1 E a ha)
        (by simp only [MachineState.code_setMem, hcode]) ⟨hi, r2, r9, r8, r19, r21, r22, r23, r24, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_⟩
      · have hcan := hA.1.2.2.1
        have hlt' := hA.1.2.1
        have hbl : ∀ b ∈ bbs.flatten, b.addr % 8 = 0 ∧ b.stop ≤ env.alloc.top := fun b hb' => by
          have hk := hcan.block b (List.mem_cons_of_mem _ (List.mem_append_left _ (hP.mem_iff.1 hb')))
          exact ⟨Nat.mod_eq_zero_of_dvd hk.2.1, by rw [← hlt']; exact hk.2.2.2.2⟩
        have hob := hcan.block o (List.mem_cons_self ..)
        have hbp : bp.toNat + 1 ≤ env.alloc.top := by
          have := hob.2.2.2.2; have := hob.1; simp only [Hole.stop, minSize] at *; rw [hlt'] at *; omega
        have hwf := hw.winFacts
        unfold WinFacts at hwf
        have hst : ∀ a, (a = sp + 64#64 ∨ a = sp + 48#64 ∨ a = sp + 80#64) →
            env.stackLimit.toNat ≤ a.toNat := by
          rintro a (rfl | rfl | rfl) <;> omega
        have hnbl : (chunksW 16384 ws).length ≤ 2 ^ 20 := by
          obtain ⟨hlk, hk30⟩ := valid_length hv
          have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk30
          rw [hnb]; omega
        have hb64 : ∀ b ∈ bbs.flatten, b.addr % 8 = 0 ∧ b.addr < 2 ^ 64 := fun b hb' => by
          have := (hbl b hb').2
          simp only [Hole.stop] at this
          exact ⟨(hbl b hb').1, by omega⟩
        refine BlocksAt.keep hB hb64 (fun j hj c hc' => hF1 _ fun ha => ?_) fun y hy => hF1 _ fun ha => ?_
        · have hj' : j < bi := by simp at hj; exact hj.1
          have hc8 : c ≤ 16 := by simp at hc'; omega
          have := hst _ ha
          rw [toNat_off (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)] at this
          simp only [Hole.stop] at hob; omega
        · obtain ⟨b, hb', hm⟩ := hy
          have := hst _ ha
          have := (hbl b hb').2
          simp only [Hole.Mem, Hole.stop] at hm this; omega
      · rw [r11, hlen]
      · rw [r27]
      · rw [r25, toNat_off (by omega), hbA]
      · refine ⟨?_, ?_, ?_⟩
        · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
            MachineState.getMem_setMem_eq]
        · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
        · rw [MachineState.getMem_setMem_eq]
      · refine Fr.keep hFr (by omega) (by omega) fun c hcm => hF1 _ fun ha => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
        rcases ha with ha | ha | ha <;> rcases hcm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact absurd (congrArg BitVec.toNat ha) (by rw [e _ (by norm_num), e _ (by norm_num)]; omega)
      · refine (InputAt.mono hIn fun b hb' => by simp [hb']).keep (fun b hb' => hb') ?_
        exact hF1.mono fun a ha => hW1 _ a ha
      · exact allocAt_keep hA hF1 fun a ha => ⟨(hW2 a ha).1, fun ⟨h1, h2⟩ => (hW2 a ha).2 ⟨h1, h2⟩⟩
      · rv_staticTH
  · rw [BitVec.lt_def, toNat_ofNat_lt (x := ws.length - 16384 * bi) (by omega)] at hc
    change _ < 16384 at hc
    refine hLx _ ?_ _ rfl _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [hlen, Nat.min_eq_right (by omega)]
  · rw [BitVec.le_def, toNat_ofNat_lt (x := ws.length - 16384 * bi) (by omega)] at hc
    change 16384 ≤ _ at hc
    rw [show (131072#64 : Word) = (16384#64 : Word) <<< 3 by decide]
    refine hLx _ ?_ _ rfl _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [hlen, Nat.min_eq_left (by omega)]

set_option rv_sym.heap true in
/-- **`blocks.push`** (labels 759 to 772): block `bi`'s header `(d, q, d)` at `bp + 24 bi`, then the next chunk's
head with `bi + 1`, or after the last block the result (label 804). -/
theorem push_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {sp res base bp : Word} {ws : List Word}
    {E : List Hole} {h₀ : LHeap} {M0 Mi M0b : MachineState} {bi : Nat} {R : Reg → Word} {M : MachineState}
    {l₁ l : HoleList} {o : Hole} {pk₀ pk u : Nat} {kb : List Hole} {bbs : List (List Hole)}
    (hv : validEncodingRust ws = true) (hi : bi < (chunksW 16384 ws).length)
    (hh : newHeadT ws h₀.list = some (l₁, o, pk₀)) (ho : o.addr = bp.toNat)
    (hos : o.size = alignSize (24 * (chunksW 16384 ws).length))
    (hb : blocksTE ((chunksW 16384 ws).take bi) l₁ = some (l, kb, pk))
    (hB : BlocksAt M0b bp (((chunksW 16384 ws).take bi).map blockMembersRust) bbs) (hP : bbs.flatten.Perm kb)
    (hF : FrameW (WrN env sp E) M0 M0b) (hcode : M0b.code = M0.code) (hInE : InputAt env sp E Mi base ws)
    (hX : BlkOut env sp res base bp ws bi (o :: kb ++ E) ⟨l, u⟩ M0b R M)
    (hsl : env.stackLimit.toNat ≤ sp.toNat) (hsp : sp.toNat + 0x130 ≤ 0xc0000000) (hal : sp.toNat % 16 = 0)
    (hw : WindowsH env sp M)
    (hnext : ∀ R' M', OutHd env sp res base bp ws E h₀ M0 (bi + 1) R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 634, ret, top⟩ :: rest, R', M'⟩)
    (hend : ∀ R' M', OutEnd env sp res bp ws E h₀ M0 R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1608, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1518, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨x2, x9, x8, x19, x12, x24, x25, x26, s40, s30, s38, hFr, hIn, l', env', pk', rb, u', hbm, hres, hrb, hA,
    hF2, hSt, hc2⟩ := hX
  have hR : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
      R .x19 = 2056#64 ∧ R .x12 = BitVec.ofNat 64 ws.length ∧
      R .x24 = BitVec.ofNat 64 (groupByWordRust (blk ws bi)).length ∧
      R .x25 = BitVec.ofNat 64 (groupByWordRust (blk ws bi)).length ∧
      R .x26 = baseAt base bi + BitVec.ofNat 64 (8 * (blk ws bi).length) := ⟨x2, x9, x8, x19, x12, x24, x25, x26⟩
  have hfit := hIn.fit
  have e : ∀ c : Nat, c < 0x130 → (sp + BitVec.ofNat 64 c).toNat = sp.toNat + c := fun c hc =>
    toNat_off (by omega)
  have e24 := e 24 (by norm_num)
  have e56 := e 56 (by norm_num)
  have e64 := e 64 (by norm_num)
  -- the heap
  have hcan := hA.1.2.2.1
  have hbot := hA.1.1
  have htp := hA.1.2.1
  have hwf := hw.winFacts
  unfold WinFacts at hwf
  have hpw := (List.pairwise_append.1 hcan.disj).2.1
  have hdr : ∀ b ∈ rb, Disj b o := fun b hb' => (List.pairwise_append.1 hpw).2.2 b hb' o (List.mem_cons_self ..)
  have hdk : ∀ b ∈ kb ++ E, Disj o b := (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1
  have hob := hcan.block o (List.mem_append_right _ (List.mem_cons_self ..))
  have hnbl : (chunksW 16384 ws).length ≤ 2 ^ 20 := by
    obtain ⟨hlk, hk30⟩ := valid_length hv
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk30
    rw [nb_eq]; omega
  have hosz : 24 * (chunksW 16384 ws).length ≤ o.size := hos ▸ le_alignSize _
  have hbp : bp.toNat + o.size ≤ env.alloc.top := by
    have := hob.2.2.2.2; simp only [Hole.stop] at this; rw [htp] at this; omega
  have hbp0 : env.alloc.bottom ≤ bp.toNat := by have := hob.2.2.2.1; rw [hbot] at this; omega
  have hbp8 : bp.toNat % 8 = 0 := by have := hob.2.1; rw [ho] at this; omega
  have hd24 : 24 * bi < 2 ^ 64 := by omega
  have ehd : ∀ c : Nat, c ≤ 16 → (bp + BitVec.ofNat 64 (24 * bi) + BitVec.ofNat 64 c).toNat =
      bp.toNat + 24 * bi + c := fun c hc => by rw [toNat_off (by rw [toNat_off (by omega)]; omega),
        toNat_off (by omega)]
  have ehd0 : (bp + BitVec.ofNat 64 (24 * bi)).toNat = bp.toNat + 24 * bi := toNat_off (by omega)
  -- the push's memory
  have hL := blk_length ws hi
  have hd' := (blockMembersRust_length (blk ws bi)).symm
  set hd := bp + BitVec.ofNat 64 (24 * bi) with hhd
  set dd := BitVec.ofNat 64 (groupByWordRust (blk ws bi)).length with hdd
  set M' := ((M.setMem hd dd).setMem (hd + 8#64) (R .x27)).setMem (hd + 16#64) dd with hM'
  have hF3 : FrameW (fun a => a = hd ∨ a = hd + 8#64 ∨ a = hd + 16#64) M M' :=
    (((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr (.inl rfl))).setMem (.inr (.inr rfl))
  have hin : ∀ a, (a = hd ∨ a = hd + 8#64 ∨ a = hd + 16#64) →
      o.Mem a.toNat ∧ env.alloc.bottom ≤ a.toNat ∧ a.toNat + 8 ≤ env.alloc.top := by
    have hbi : bi + 1 ≤ (chunksW 16384 ws).length := hi
    rintro a (rfl | rfl | rfl)
    · rw [ehd0]; simp only [Hole.Mem, Hole.stop]; omega
    · rw [ehd 8 (by norm_num)]; simp only [Hole.Mem, Hole.stop]; omega
    · rw [ehd 16 (by norm_num)]; simp only [Hole.Mem, Hole.stop]; omega
  have hWE : ∀ (E' : List Hole), (∀ b ∈ E', Disj o b) → ∀ a, (a = hd ∨ a = hd + 8#64 ∨ a = hd + 16#64) →
      WrN env sp E' a := fun E' hE' a ha =>
    .inr (.inr ⟨(hin a ha).2.1, by have := (hin a ha).2.2; omega, fun b hb' => (hE' b hb').not_mem (hin a ha).1⟩)
  have hEo : ∀ b ∈ E, Disj o b := fun b hb' => hdk b (List.mem_append_right _ hb')
  have hne : ∀ a c, (a = hd ∨ a = hd + 8#64 ∨ a = hd + 16#64) → c < 0x130 → a ≠ sp + BitVec.ofNat 64 c :=
    fun a c ha hc he => by have := (hin a ha).2.2; rw [he, e c hc] at this; omega
  have hFrM : Fr sp res ws bp M' := Fr.keep hFr (by omega) (by omega)
    fun (c : Nat) (hc : c ∈ [0x08, 0x10, 0x18, 0x28, 0x48, 0x60, 0x68, 0x70, 0x78]) => hF3 _ fun ha => hne _ c ha
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega) rfl
  have hInM : InputAt env sp E M' base ws := by
    refine ⟨hInE.al, hInE.fit, hInE.win, fun k hk => ?_, hInE.prot⟩
    rw [hF3 _ fun ha => hInE.prot _ (by rw [toNat_off (by omega)]; omega) (by rw [toNat_off (by omega)]; omega)
      (hWE E hEo _ ha)]
    exact hIn.val k hk
  have hperm : (rb ++ (o :: kb ++ E)).Perm (o :: (kb ++ keptOf env' (groupByWordRust (blk ws bi)).length) ++ E) := by
    refine List.perm_middle.trans (List.Perm.cons o ?_)
    have h1 : (rb ++ kb ++ E).Perm (kb ++ keptOf env' (groupByWordRust (blk ws bi)).length ++ E) :=
      (List.perm_append_comm.append_right E).trans ((hrb.append_left kb).append_right E)
    simpa only [List.append_assoc, List.append_eq] using h1
  have hAM : AllocAt env.alloc M' ⟨l', u'⟩ (o :: (kb ++ keptOf env' (groupByWordRust (blk ws bi)).length) ++ E) :=
    allocAt_keep' (AllocAt.perm hA hperm) hF3 fun a ha => ⟨fun h => by have := (hin a ha).2.2; omega,
      fun g hg hgm => (hcan.hole_live hg (List.mem_append_right _ (List.mem_cons_self ..))).not_mem hgm (hin a ha).1⟩
  have hFM : FrameW (WrN env sp E) M0 M' :=
    hF.trans ((hF2.mono fun a h => WrN.mono (fun b hb' => by simp [hb']) h).trans hF3 fun a ha => hWE E hEo a ha)
      fun _ h => h
  have hStM : env.Static M' := by
    have := env.layout
    have h1 := (hin hd (.inl rfl)).2.2
    have h2 := (hin (hd + 8#64) (.inr (.inl rfl))).2.2
    have h3 := (hin (hd + 16#64) (.inr (.inr rfl))).2.2
    exact EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem hSt (.inl (by omega))) (.inl (by omega)))
      (.inl (by omega))
  have hcM : M'.code = M0.code := by simp only [hM', MachineState.code_setMem, hc2, hcode]
  have s38' : M'.getMem (sp + 56#64) = BitVec.ofNat 64 (ws.length - 16384 * bi - (blk ws bi).length) := by
    rw [hF3 _ fun ha => hne _ 56 ha (by norm_num) rfl]; exact s38
  have hbB : ∀ b ∈ bbs.flatten, b ∈ (o :: kb ++ E) := fun b hb' =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (hP.mem_iff.1 hb'))
  have hBM : BlocksAt M' bp (((chunksW 16384 ws).take (bi + 1)).map blockMembersRust) (bbs ++ [rb]) := by
    have htl : ((chunksW 16384 ws).take bi).length = bi := by simp; omega
    rw [take_succ_blk ws hi, List.map_append, List.map_singleton]
    refine BlocksAt.snoc (BlocksAt.keep hB (fun b hb' => ?_) (fun j hj c hc' => ?_) fun y hy => ?_) ?_
    · have := hcan.block b (List.mem_append_right _ (hbB b hb'))
      have := this.2.2.2.2; simp only [Hole.stop] at this
      exact ⟨Nat.mod_eq_zero_of_dvd (hcan.block b (List.mem_append_right _ (hbB b hb'))).2.1, by omega⟩
    · simp only [List.length_map, htl] at hj
      have hc8 : c ≤ 16 := by simp at hc'; omega
      have eh : (bp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c).toNat = bp.toNat + 24 * j + c := by
        rw [toNat_off (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]
      rw [hF3 _ fun ha => ?_, hF2 _ fun hw' => ?_]
      · rcases hw' with h | h | ⟨-, -, h⟩
        · rw [eh] at h; omega
        · rw [eh] at h; omega
        · exact h o (List.mem_cons_self ..) (by rw [eh]; simp only [Hole.Mem, Hole.stop]; omega)
      · rcases ha with ha | ha | ha <;> have := congrArg BitVec.toNat ha <;>
          (first | rw [eh, ehd0] at this | rw [eh, ehd 8 (by norm_num)] at this |
            rw [eh, ehd 16 (by norm_num)] at this) <;> omega
    · obtain ⟨b, hb', hm⟩ := hy
      rw [hF3 _ fun ha => (hdk b (List.mem_append_left _ (hP.mem_iff.1 hb'))).not_mem (hin _ ha).1 hm,
        hF2 _ fun hw' => ?_]
      rcases hw' with h | h | ⟨-, -, h⟩
      · have := (hcan.block b (List.mem_append_right _ (hbB b hb'))).2.2.2.2
        simp only [Hole.Mem, Hole.stop] at hm this; omega
      · have := (hcan.block b (List.mem_append_right _ (hbB b hb'))).2.2.2.2
        simp only [Hole.Mem, Hole.stop] at hm this; omega
      · exact h b (hbB b hb') hm
    · rw [List.length_map, htl, ← hhd]
      refine ⟨?_, ?_, ?_⟩
      · rw [hM', MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ehd0, ehd 16 (by norm_num)]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ehd0, ehd 8 (by norm_num)]; omega)),
          MachineState.getMem_setMem_eq, hdd, hd']
      · rw [hM', MachineState.getMem_setMem_eq, hdd, hd']
      · have hn816 : hd + 8#64 ≠ hd + 16#64 :=
          Tactic.ne_of_toNat (by rw [ehd 8 (by norm_num), ehd 16 (by norm_num)]; omega)
        rw [hM', MachineState.getMem_setMem_ne hn816, MachineState.getMem_setMem_eq]
        have hky : ∀ y : Word, (∃ b ∈ rb, b.Mem y.toNat) → M'.getMem y = M.getMem y := by
          rintro y ⟨b, hb', hm⟩
          exact hF3 _ fun ha => (hdr b hb').not_mem hm (hin _ ha).1
        refine ResAt.keep hres (fun b hb' => ?_) hky
        have := hcan.block b (List.mem_append_left _ hb')
        have h2 := this.2.2.2.2; simp only [Hole.stop] at h2
        exact ⟨Nat.mod_eq_zero_of_dvd this.2.1, by omega⟩
  have hPM : (bbs ++ [rb]).flatten.Perm (kb ++ keptOf env' (groupByWordRust (blk ws bi)).length) := by
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact hP.append hrb
  obtain ⟨pk'', hsn⟩ := blocksTE_snoc hb hbm
  rw [← take_succ_blk ws hi] at hsn
  rv_introT hR
  rv_symTH hp stop [634, 1608] with []
  all_goals simp only [s40, hFr.bp, slot24' hd24] at *
  all_goals try first
    | (rw [ehd 8 (by norm_num)]; omega)
    | (rw [ehd 16 (by norm_num)]; omega)
    | (rw [ehd0]; omega)
    | exact hw.heap (by rw [ehd 8 (by norm_num)]; omega) (by rw [ehd 8 (by norm_num)]; omega)
    | exact hw.heap (by rw [ehd 16 (by norm_num)]; omega) (by rw [ehd 16 (by norm_num)]; omega)
    | exact hw.heap (by rw [ehd0]; omega) (by rw [ehd0]; omega)
    | exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt
        (hw.heap (by rw [ehd 8 (by norm_num)]; omega) (by rw [ehd 8 (by norm_num)]; omega)) (by omega)
    | exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt
        (hw.heap (by rw [ehd 16 (by norm_num)]; omega) (by rw [ehd 16 (by norm_num)]; omega)) (by omega)
    | exact hw.noCodeAt (hw.heap (by rw [ehd0]; omega) (by rw [ehd0]; omega)) (by omega)
  all_goals rw [s38'] at hc
  · -- another block
    have hl0 : ws.length - 16384 * bi - (blk ws bi).length ≠ 0 := fun h0 => hc (by rw [h0])
    have hL16 : (blk ws bi).length = 16384 := by omega
    have hi1 : bi + 1 < (chunksW 16384 ws).length := by rw [nb_eq] at hi ⊢; omega
    refine hnext _ _ ⟨hv, hi1, rfl, rfl, rfl, rfl, Rv64mc.Proof.Bytecode.StartsB.add_ofNat bi 1, ?_, ?_, hFrM, hInM,
      l₁, o, pk₀, l', _, pk'', bbs ++ [rb], u', hh, ho, hsn, hAM, hBM, hPM, hFM, hStM, hcM⟩
    · simp only [Tactic.rf, baseAt, hL16, BitVec.add_assoc, Rv64mc.Proof.Bytecode.StartsB.add_ofNat]
      congr 2
    · have g56 : ∀ v1 v2 v3 : Word, (((M.setMem (bp + BitVec.ofNat 64 (24 * bi)) v1).setMem
          (bp + BitVec.ofNat 64 (24 * bi) + 8#64) v2).setMem (bp + BitVec.ofNat 64 (24 * bi) + 16#64) v3).getMem
          (sp + 56#64) = M.getMem (sp + 56#64) := fun v1 v2 v3 => by
        rw [MachineState.getMem_setMem_ne (hne _ 56 (.inr (.inr rfl)) (by norm_num)).symm,
          MachineState.getMem_setMem_ne (hne _ 56 (.inr (.inl rfl)) (by norm_num)).symm,
          MachineState.getMem_setMem_ne (hne _ 56 (.inl rfl) (by norm_num)).symm]
      simp only [Tactic.rf, g56, s38]
      rw [hL16, show ws.length - 16384 * bi - 16384 = ws.length - 16384 * (bi + 1) by omega]
  · -- the last block
    have hl0 : ws.length - 16384 * bi - (blk ws bi).length = 0 := by
      by_contra h0
      exact absurd hc (by rw [← BitVec.toNat_inj, toNat_ofNat_lt (by omega)]; exact h0)
    have hi1 : bi + 1 = (chunksW 16384 ws).length := by rw [nb_eq] at hi ⊢; omega
    have htk : (chunksW 16384 ws).take (bi + 1) = chunksW 16384 ws := by rw [hi1, List.take_length]
    rw [htk] at hsn hBM
    refine hend _ _ ⟨hv, rfl, ?_, rfl, hFrM, l', o, _, _, bbs ++ [rb], u', newFullT_of hv hh hsn, ho, hos, hAM,
      hBM, hPM, hFM, hStM, hcM⟩
    simp only [Tactic.rf]; rw [Rv64mc.Proof.Bytecode.StartsB.add_ofNat, hi1]


end Rv64mc.ProofF.BytecodeNew.Front
