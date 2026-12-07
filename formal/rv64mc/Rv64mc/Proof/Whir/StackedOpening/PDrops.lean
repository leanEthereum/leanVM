/-
  Rv64mc.Proof.Whir.StackedOpening.PDrops

  **Parts A21 and A22 of `verify_stacked_opening`**: the drops before the epilogue.

  A21 (labels 1556 to 1593): from each drop cut `D0` (1556), `D1` (1561), `D2` (1569), `D3` (1571) to `M` (1326), by
  `StackedOpening/Chain.lean`'s drop parts (`dropH_ok`, `dropI_ok`, `dropJ_ok`), with two more entries: `d1_ok` (the
  first free with its capacity and pointer in registers) and `d2_ok` (two moves). `Chain.lean`'s frame covers the whole
  heap, so the caller's blocks are listed after the blocks to free (`heapSt_aug`), and the parts' `ContK` continuations
  keep their words; `m_of` turns the state at 1326 into `MAt`.

  A22 (labels 1326 to 1448): from `M` (1326), `XC` (1427) or `XS` (1446) to `X` (1449). `Chain.lean`'s `drop_ok`
  continues with `Mid` alone, which loses the caller's words, so its parts are re-run here with `ContK`
  continuations (`dropBK_ok` to `dropGK_ok`, and `dropF'K_ok` from 1427) and its claims' loop with the words of the
  blocks after it kept (`HeadK`, `loopK_ok`, `regionK_ok`), giving `drop_okK`; `xs_ok` lowers `used` at 1446, and
  `x_of` turns the state at 1449 into `XAt`.

  ## Main results

  * `fxD`: `Chain.lean`'s region facts (its `Fx`) from `Fx`.
  * `d1_ok`, `d2_ok`: the entries at 1561 and 1569.
  * `a21_proof`: `A21Goal`.
  * `drop_okK`: `Chain.lean`'s `drop_ok` keeping the blocks after `Chain.blocks`.
  * `a22_proof`: `A22Goal`.
-/

import Rv64mc.Proof.Whir.StackedOpening.LemmasF

namespace Rv64mc.Proof.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.Proof.Shared Rv64mc.Proof.Heap Rv64mc.Proof.Whir
open Rv64mc.Gen.Verifier.VerifyStackedOpening (Link tmpl)
open _root_.Rv64mc.Proof.StackedOpening (HeapSt St Wr Mid Keep ContK blocks blkS blkJ blkA blkB blkG vecBlocks
  dropA_ok dropH_ok dropI_ok dropJ_ok heap_step frame_step static_used used_win used_al used_code list_toNat get_step
  block_in slot_win slot_eq DeallocW Cur Head Next Free Exit Back Cont elems elemBlocks add_toNat ne_80 ofNat_80
  vecBlocks_ne vecBlocks_zero shl_80 elems_congr heap_toNat stat_ge)

/-- **`StackedOpening.Fx`'s region facts** at the frame's base `X.sp`, for a memory `M0` with the entry's code. -/
theorem fxD {X : Ctx} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Nat} {top : Word} {M0 : MachineState}
    (F : Fx X.env p i L n top X.m) (hx2 : X.regs .x2 = top) (hc : M0.code = X.m.code) :
    _root_.Rv64mc.Proof.StackedOpening.Fx X.env p i L n X.sp M0 := by
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal := F.al
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  exact ⟨F.hp, F.hL, F.hD, F.hae, by omega, by omega, (imgFacts F.hae).2.2.2.2.2.2.2.2.2.1,
    (F.win.callee (by omega)).after hc, by omega⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} {sp : Word} {M0 : MachineState}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {fin : List Hole} {v8 v9 v22 : Word}

set_option rv_sym.heap true in
/-- **Label 1561 to 1569**: the vector given by its capacity (nonzero) in `x13` and pointer in `x11`, freed. -/
theorem d1_ok (F : _root_.Rv64mc.Proof.StackedOpening.Fx env p i L n sp M0) {rm : List Hole} {v25 : Word}
    {r : Reg → Word} {M : MachineState}
    (hk : ContK p i Q ret top rest 3138 (Mid env sp M0 fin v8 v9 v22 rm)
      (fun r' => r' .x21 = r .x21 ∧ r' .x18 = r .x18 ∧ r' .x25 = v25) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (vecBlocks (r .x13) (r .x11) (r .x13 <<< 4) ++ rm) r M) (h25 : r .x25 = v25)
    (h13 : r .x13 ≠ 0#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3122, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9, h22, hH⟩ := hI
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hfr := F.frame
  have hD := F.hD lv ⟨(r .x11).toNat, alignSize (r .x13 <<< 4).toNat⟩
  have hb : vecBlocks (r .x13) (r .x11) (r .x13 <<< 4) ++ rm =
      ⟨(r .x11).toNat, alignSize (r .x13 <<< 4).toNat⟩ :: rm := by simp [vecBlocks, h13]
  rw [hb] at hnd hin hdf
  have hR := And.intro h2 (And.intro h23 (And.intro h8 (And.intro h9 (And.intro h22 h25))))
  rv_introT hR
  rv_symT hp stop [3142] with [hL, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room, F.frame]
    using [hD]
  all_goals try first
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact list_toNat
    | exact hin _ (List.mem_cons_self ..)
  refine hk _ _ ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
    by rw [MachineState.code_setMem, hret1_18, hcode]⟩, rfl, rfl, rfl,
    heap_step F.used hnd hin hdf hret1_17 hret1_16⟩ ⟨rfl, rfl, rfl⟩ fun B hB a h1 h2 => ?_
  have hBl := hin B (List.mem_cons_of_mem _ hB)
  obtain ⟨hBb, hBt, -⟩ := block_in hat hBl
  exact get_step hret1_14 hBl (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hB)) h1 h2 hBt hBb

set_option rv_sym.heap true in
/-- **Label 1569 to 1571**: `s0` takes `s9`, `s6` takes `s1`. -/
theorem d2_ok (F : _root_.Rv64mc.Proof.StackedOpening.Fx env p i L n sp M0) {rm : List Hole} {v25 : Word}
    {r : Reg → Word} {M : MachineState}
    (hk : ContK p i Q ret top rest 3142 (Mid env sp M0 fin v25 v9 v9 rm)
      (fun r' => r' .x21 = r .x21 ∧ r' .x18 = r .x18) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 rm r M) (h25 : r .x25 = v25) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3138, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9, h22, hH⟩ := hI
  have hp := F.hp
  have hL := F.hL
  have hR := And.intro h2 (And.intro h23 (And.intro h8 (And.intro h9 (And.intro h22 h25))))
  rv_introT hR
  rv_symT hp stop [3142] with [hL]
  exact hk _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, hH⟩ ⟨rfl, rfl⟩ fun _ _ _ _ _ => rfl

theorem a21_proof : A21Goal env p i L n need := by
  intro X Q ret top rest ⟨hXe, F, hE, hS⟩ kM
  subst hXe
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; exact hwf.2.2.2.2.2.2.2.1
  -- from 1571: `dropI_ok`, `dropJ_ok`, then `m_of`
  have tail : ∀ (M0 : MachineState) (r0 : Reg → Word), Fr X r0 M0 → ∀ w, Res X w M0 → GlOk X M0 →
      ∀ v8 v9 vA v18 (r : Reg → Word) (M : MachineState),
      Mid X.env X.sp M0 [] v8 v9 w (blkS M0 X.sp 0x220 0x228 3 ++ (blkJ M0 X.sp v18 ++
        (blocks M0 X.sp vA (M0.getMem (X.at_ 0x280)) ++ X.live))) r M →
      Keep (blkS M0 X.sp 0x220 0x228 3 ++ (blkJ M0 X.sp v18 ++
        (blocks M0 X.sp vA (M0.getMem (X.at_ 0x280)) ++ X.live))) M M0 → r .x21 = vA → r .x18 = v18 →
      AtV p i Q ret top rest 3142 r M := by
    intro M0 r0 hFr w hRes hGl v8 v9 vA v18 r M hI hK0 h21 h18
    have F0 := fxD (M0 := M0) F hx2 hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine dropI_ok F0 (fun r1 M1 hM1 hE1 hK1 => dropJ_ok F0 (fun r2 M2 hM2 hE2 hK2 => kM r2 M2
      (m_of hE hlo hhi F.hae hFr hRes hGl rfl hM2 (hK2.trans ((hK1.mono fun _ hB => List.mem_append_right _ hB).trans
        (hK0.mono fun _ hB => List.mem_append_right _ (List.mem_append_right _ hB)))) hE2)) hM1 hE1.1 hE1.2)
      hI h21 h18
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r M ⟨v8, v22, ⟨hFr, ⟨hSt, h8, h9, h22, hH⟩, hRes⟩, hGl⟩
    have F0 := fxD (M0 := M) F hx2 hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact dropH_ok F0 (fun r1 M1 hM1 hE1 hK1 => tail M r hFr _ hRes hGl _ _ _ _ r1 M1 hM1 hK1 hE1.1 hE1.2)
      ⟨hSt, h8, h9, h22, by simpa only [List.append_assoc] using heapSt_aug hH⟩ rfl rfl rfl
  · intro r M ⟨v8, v22, ⟨hFr, ⟨hSt, h8, h9, h22, hH⟩, hRes⟩, hGl, h13⟩
    have F0 := fxD (M0 := M) F hx2 hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact d1_ok F0 (fun r1 M1 hM1 hE1 hK1 => d2_ok F0 (fun r2 M2 hM2 hE2 hK2 =>
        tail M r hFr _ hRes hGl _ _ _ _ r2 M2 hM2 (hK2.trans hK1) (hE2.1.trans hE1.1) (hE2.2.trans hE1.2.1))
        hM1 hE1.2.2)
      ⟨hSt, h8, h9, h22, by simpa only [List.append_assoc] using heapSt_aug hH⟩ rfl h13
  · intro r M ⟨v8, v22, ⟨hFr, ⟨hSt, h8, h9, h22, hH⟩, hRes⟩, hGl⟩
    have F0 := fxD (M0 := M) F hx2 hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact d2_ok F0 (fun r1 M1 hM1 hE1 hK1 => tail M r hFr _ hRes hGl _ _ _ _ r1 M1 hM1 hK1 hE1.1 hE1.2)
      ⟨hSt, h8, h9, h22, by simpa only [List.append_assoc] using heapSt_aug hH⟩ rfl
  · intro r M ⟨v8, v9, ⟨hFr, ⟨hSt, h8, h9, h22, hH⟩, hRes⟩, hGl⟩
    exact tail M r hFr _ hRes hGl _ _ _ _ r M
      ⟨hSt, h8, h9, h22, by simpa only [List.append_assoc] using heapSt_aug hH⟩
      (fun _ _ _ _ _ => rfl) rfl rfl

/-! ## A22: from `M`, `XC`, `XS` to `X` -/

section
variable {M1 : MachineState} {bB : Hole} {later : List Hole}

local notation "PFx" => _root_.Rv64mc.Proof.StackedOpening.Fx

/-- **A free keeps the blocks after it** among the blocks to free. -/
theorem keep_free {M m1 : MachineState} {h : LHeap} {lv rem kp : List Hole} {b : Hole} {regs : Reg → Word}
    {v : Word} (hat : AllocAt env.alloc M h lv) (hf : ∀ a, ¬ DeallocW env lv b regs M a → m1.getMem a = M.getMem a)
    (hnd : (b :: rem).Nodup) (hin : ∀ c ∈ b :: rem, c ∈ lv) (hs : ∀ B ∈ kp, B ∈ rem) :
    Keep kp (m1.setMem (BitVec.ofNat 64 env.alloc.heap) v) M := fun B hB a h1 h2 => by
  have hBl := hin B (List.mem_cons_of_mem _ (hs B hB))
  obtain ⟨hBb, hBt, -⟩ := block_in hat hBl
  exact get_step hf hBl (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hs B hB)) h1 h2 hBt hBb

theorem keep_tail {l kp : List Hole} {M' M : MachineState} (h : Keep (l ++ kp) M' M) : Keep kp M' M :=
  h.mono fun _ hB => List.mem_append_right _ hB

set_option hygiene false in
/-- One vector's drop with `ContK`'s continuation (no register facts): the executor to `pc` with `deallocate`'s
contract at `b`, then the two continuations (capacity zero: nothing freed; else `b` freed). -/
local macro "drop_partX " pc:num b:term:max blk:term:max : tactic => `(tactic| (
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9, h22, hH⟩ := hI
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hfr := F.frame
  have hD := F.hD lv $b
  have es : ∀ x : Word, x.toNat + 8 ≤ 0x380 → M.getMem (sp + x) = M0.getMem (sp + x) := fun x hx => by
    have := slot_eq hf F.frame (by omega) (o := x.toNat) hx; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hR := And.intro h2 (And.intro h23 (And.intro h8 (And.intro h9 h22)))
  rv_introT hR
  rv_symT hp stop [$pc] through [2858] with [hL, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room,
    F.frame] using [hD]
  all_goals first
    | exact slot_win F (by omega)
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact list_toNat
    | skip
  all_goals (try simp (disch := decide) only [es] at hc)
  all_goals (try simp (disch := decide) only [es])
  all_goals first
    | exact hin _ (by simp [blkS, blkB, blkG, vecBlocks, hc])
    | (refine hk _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by
         simpa [blkS, blkB, blkG, vecBlocks, hc] using hH⟩ trivial fun _ _ _ _ _ => rfl)
    | (have hb : $blk ++ rm = $b :: rm := by simp [blkS, blkB, blkG, vecBlocks, hc]
       rw [hb] at hnd hin hdf
       exact hk _ _ ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
         by rw [MachineState.code_setMem, hret1_18, hcode]⟩, rfl, rfl, rfl,
         heap_step F.used hnd hin hdf hret1_17 hret1_16⟩ trivial
         (keep_free hat hret1_14 hnd hin fun _ hB => hB))))

set_option rv_sym.heap true in
/-- `Chain.dropB_ok` keeping the blocks still to free. -/
theorem dropBK_ok (F : PFx env p i L n sp M0) {rm : List Hole} {r : Reg → Word} {M : MachineState}
    (hk : ContK p i Q ret top rest 2786 (Mid env sp M0 fin v8 v9 v22 rm) (fun _ => True) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (blkB M0 sp v9 ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2760, ret, top⟩ :: rest, r, M⟩ := by
  drop_partX 2786
    ⟨v9.toNat, alignSize ((M0.getMem (sp + 0x278#64) <<< 6) + (M0.getMem (sp + 0x278#64) <<< 4)).toNat⟩
    (blkB M0 sp v9)

set_option rv_sym.heap true in
/-- `Chain.dropC_ok` keeping the blocks still to free. -/
theorem dropCK_ok (F : PFx env p i L n sp M0) {rm : List Hole} {r : Reg → Word} {M : MachineState}
    (hk : ContK p i Q ret top rest 2808 (Mid env sp M0 fin v8 v9 v22 rm) (fun _ => True) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (blkS M0 sp 0x260 0x268 4 ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2786, ret, top⟩ :: rest, r, M⟩ := by
  drop_partX 2808 ⟨(M0.getMem (sp + 0x268#64)).toNat, alignSize (M0.getMem (sp + 0x260#64) <<< 4).toNat⟩
    (blkS M0 sp 0x260 0x268 4)

set_option rv_sym.heap true in
/-- `Chain.dropD_ok` keeping the blocks still to free. -/
theorem dropDK_ok (F : PFx env p i L n sp M0) {rm : List Hole} {r : Reg → Word} {M : MachineState}
    (hk : ContK p i Q ret top rest 2830 (Mid env sp M0 fin v8 v9 v22 rm) (fun _ => True) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (blkS M0 sp 0xa0 0xd8 3 ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2808, ret, top⟩ :: rest, r, M⟩ := by
  drop_partX 2830 ⟨(M0.getMem (sp + 0xd8#64)).toNat, alignSize (M0.getMem (sp + 0xa0#64) <<< 3).toNat⟩
    (blkS M0 sp 0xa0 0xd8 3)

set_option rv_sym.heap true in
/-- `Chain.dropE_ok` keeping the blocks still to free. -/
theorem dropEK_ok (F : PFx env p i L n sp M0) {rm : List Hole} {r : Reg → Word} {M : MachineState}
    (hk : ContK p i Q ret top rest 2852 (Mid env sp M0 fin v8 v9 v22 rm) (fun _ => True) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (blkS M0 sp 0xd0 0xb8 3 ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2830, ret, top⟩ :: rest, r, M⟩ := by
  drop_partX 2852 ⟨(M0.getMem (sp + 0xb8#64)).toNat, alignSize (M0.getMem (sp + 0xd0#64) <<< 3).toNat⟩
    (blkS M0 sp 0xd0 0xb8 3)

set_option rv_sym.heap true in
/-- `Chain.dropF_ok` keeping the blocks still to free: from label 1426, `s1` takes `s6`. -/
theorem dropFK_ok (F : PFx env p i L n sp M0) {rm : List Hole} {r : Reg → Word} {M : MachineState}
    (hk : ContK p i Q ret top rest 2876 (Mid env sp M0 fin v8 v22 v22 rm) (fun _ => True) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (blkS M0 sp 0x1f0 0x1f8 4 ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2852, ret, top⟩ :: rest, r, M⟩ := by
  drop_partX 2876 ⟨(M0.getMem (sp + 0x1f8#64)).toNat, alignSize (M0.getMem (sp + 0x1f0#64) <<< 4).toNat⟩
    (blkS M0 sp 0x1f0 0x1f8 4)

set_option rv_sym.heap true in
/-- The same vector from label 1427 (`XC`), `s1` as given. -/
theorem dropF'K_ok (F : PFx env p i L n sp M0) {rm : List Hole} {r : Reg → Word} {M : MachineState}
    (hk : ContK p i Q ret top rest 2876 (Mid env sp M0 fin v8 v9 v22 rm) (fun _ => True) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (blkS M0 sp 0x1f0 0x1f8 4 ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2854, ret, top⟩ :: rest, r, M⟩ := by
  drop_partX 2876 ⟨(M0.getMem (sp + 0x1f8#64)).toNat, alignSize (M0.getMem (sp + 0x1f0#64) <<< 4).toNat⟩
    (blkS M0 sp 0x1f0 0x1f8 4)

set_option rv_sym.heap true in
/-- `Chain.dropG_ok` keeping the blocks still to free. -/
theorem dropGK_ok (F : PFx env p i L n sp M0) {rm : List Hole} {r : Reg → Word} {M : MachineState}
    (hk : ContK p i Q ret top rest 2898 (Mid env sp M0 fin v8 v9 v22 rm) (fun _ => True) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (blkG M0 sp ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2876, ret, top⟩ :: rest, r, M⟩ := by
  drop_partX 2898 ⟨(M0.getMem (sp + 0x108#64)).toNat, alignSize (M0.getMem (sp + 0xf0#64)).toNat⟩
    (blkG M0 sp)

/-- `Loop.Head` with the words of `later` kept since `M1`. -/
def HeadK (env : EnvH) (sp : Word) (M0 M1 : MachineState) (bB : Hole) (later fin : List Hole) (v8 v9 v22 : Word)
    (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Head env sp M0 bB later fin v8 v9 v22 k r M ∧ Keep later M M1

/-- `Loop.Next` with the words of `later` kept since `M1`. -/
def NextK (env : EnvH) (sp : Word) (M0 M1 : MachineState) (bB : Hole) (later fin : List Hole) (v8 v9 v22 : Word)
    (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Next env sp M0 bB later fin v8 v9 v22 k r M ∧ Keep later M M1

/-- `Loop.Free` with the words of `later` kept since `M1`. -/
def FreeK (env : EnvH) (sp : Word) (M0 M1 : MachineState) (bB : Hole) (later fin : List Hole) (v8 v9 v22 : Word)
    (k : Nat) (o : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  Free env sp M0 bB later fin v8 v9 v22 k o r M ∧ Keep later M M1

/-- `Loop.Exit` with the words of `later` kept since `M1`. -/
def ExitK (env : EnvH) (sp : Word) (M0 M1 : MachineState) (later fin : List Hole) (v8 v9 v22 : Word)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Exit env sp M0 later fin v8 v9 v22 r M ∧ Keep later M M1

set_option rv_sym.heap true in
/-- `Loop.next_ok` keeping `later`. -/
theorem nextK_ok (F : PFx env p i L n sp M0) {k : Nat}
    (hb : Back p i Q ret top rest (HeadK env sp M0 M1 bB later fin v8 v9 v22) k)
    (hx : Cont p i Q ret top rest (ExitK env sp M0 M1 later fin v8 v9 v22)) {r : Reg → Word} {M : MachineState}
    (hN : NextK env sp M0 M1 bB later fin v8 v9 v22 k r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2716, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨⟨h2, h23, hf, hS, hcode⟩, ⟨h18, h19, h20, h8, h9, h22, hB, hBb, hBt, hcl, hch, hc8, hk⟩, hH⟩, hK⟩ :=
    hN
  have hp := F.hp
  have hR := And.intro h2 (And.intro h23 (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h8
    (And.intro h9 h22))))))
  have h80 : (r .x21 + 80#64).toNat = (r .x21).toNat + 80 := add_toNat (env := env) (o := 80) (by omega) (by omega)
  have hlt : 80 * k < 2 ^ 64 := by have := env.heap_le_static; have := env.staticLo.isLt; omega
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rv_introT hR
  rv_symT hp stop [2720, 2760]
  · cases k with
    | zero => exact hx _ _ ⟨⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by simpa [elems] using hH⟩, hK⟩
    | succ k => exact absurd hc (ne_80 hlt)
  · cases k with
    | zero => exact absurd (by simp) hc
    | succ k =>
      clear hc
      have g1 : bB.addr ≤ (r .x21 + 80#64).toNat := by rw [h80]; omega
      have g2 : (r .x21 + 80#64).toNat + 80 * (k + 1 + 1 - 1) ≤ bB.stop := by rw [h80]; omega
      have g3 : (r .x21 + 80#64).toNat % 8 = 0 := by rw [h80]; omega
      have g4 : r .x21 + BitVec.ofNat 64 (80 * (k + 1 + 1)) =
          r .x21 + 80#64 + BitVec.ofNat 64 (80 * (k + 1 + 1 - 1)) := by
        rw [show k + 1 + 1 - 1 = k + 1 from rfl, ofNat_80 (k + 1), BitVec.add_assoc]
      exact hb _ _ ⟨⟨⟨rfl, rfl, hf, hS, hcode⟩,
        ⟨rfl, rfl, g4, rfl, rfl, rfl, hB, hBb, hBt, g1, g2, g3, by omega⟩,
        hH⟩, hK⟩

set_option rv_sym.heap true in
/-- `Loop.free_ok` keeping `later`. -/
theorem freeK_ok (F : PFx env p i L n sp M0) {k : Nat} {o : Word}
    (hb : Back p i Q ret top rest (HeadK env sp M0 M1 bB later fin v8 v9 v22) k)
    (hx : Cont p i Q ret top rest (ExitK env sp M0 M1 later fin v8 v9 v22)) {r : Reg → Word} {M : MachineState}
    (hF : FreeK env sp M0 M1 bB later fin v8 v9 v22 k o r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2696, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨⟨h2, h23, hf, hS, hcode⟩, ⟨h18, h19, h20, h8, h9, h22, hB, hBb, hBt, hcl, hch, hc8, hk⟩, h10, ho,
    h13,    hH⟩, hK⟩ := hF
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hD := F.hD lv ⟨(M.getMem (r .x21 + o)).toNat, alignSize (r .x13 <<< 4).toNat⟩
  have hot : o.toNat ≤ 32 := by rcases ho with rfl | rfl <;> decide
  have hco : (r .x21 + o).toNat = (r .x21).toNat + o.toNat := by
    rw [BitVec.toNat_add]; have := env.heap_le_static; have := env.staticLo.isLt; omega
  have ho8 : o.toNat % 8 = 0 := by rcases ho with rfl | rfl <;> decide
  have hR := And.intro h2 (And.intro h23 (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h8
    (And.intro h9 (And.intro h22 h10)))))))
  rv_introT hR
  rv_symT hp stop [2716] with [hL, hW.heap_ge, hW.heapEnd_le, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout,
    F.room, F.al] using [hD]
  all_goals try first
    | exact hW.heap (by rw [hco]; omega) (by rw [hco]; omega)
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact hin _ (List.mem_cons_self ..)
    | exact list_toNat
  have hbB := hin bB (List.mem_cons_of_mem _ (List.mem_append_right _ hB))
  have hne : bB ≠ ⟨(M.getMem (r .x21 + o)).toNat, alignSize (r .x13 <<< 4).toNat⟩ := fun e =>
    (List.nodup_cons.1 hnd).1 (e ▸ List.mem_append_right _ hB)
  have hK' := (keep_free (v := MachineState.getMem m1 (BitVec.ofNat 64 env.alloc.heap) - r1 .x11) hat hret1_14 hnd hin
    fun _ hB => List.mem_append_right _ hB).trans hK
  have hH := heap_step F.used hnd hin hdf hret1_17 hret1_16
  have h80 : (r .x21 + 80#64).toNat = (r .x21).toNat + 80 := add_toNat (env := env) (o := 80) (by omega) (by omega)
  rw [← elems_congr (lo := bB.addr) (hi := bB.stop) hBt
    (fun a h1 h2 => get_step hret1_14 hbB hne h1 h2 hBt hBb) (k - 1) _ (by omega) (by omega)] at hH
  refine nextK_ok F hb hx ?_
  exact ⟨⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
    by rw [MachineState.code_setMem, hret1_18, hcode]⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8,
    hk⟩, hH⟩, hK'⟩

set_option rv_sym.heap true in
/-- `Loop.head_ok` keeping `later`. -/
theorem headK_ok (F : PFx env p i L n sp M0) {k : Nat}
    (hb : Back p i Q ret top rest (HeadK env sp M0 M1 bB later fin v8 v9 v22) k)
    (hx : Cont p i Q ret top rest (ExitK env sp M0 M1 later fin v8 v9 v22)) {r : Reg → Word} {M : MachineState}
    (hI : HeadK env sp M0 M1 bB later fin v8 v9 v22 k r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2720, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨⟨h2, h23, hf, hS, hcode⟩, ⟨h18, h19, h20, h8, h9, h22, hB, hBb, hBt, hcl, hch, hc8, hk⟩, hH⟩, hK⟩ :=
    hI
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hD := F.hD lv ⟨(M.getMem (r .x21 + 8#64)).toNat, alignSize (M.getMem (r .x21) <<< 3).toNat⟩
  have hw : ∀ o : Nat, o ≤ 80 → (r .x21 + BitVec.ofNat 64 o).toNat = (r .x21).toNat + o := fun o ho =>
    add_toNat (env := env) (by omega) (by omega)
  have e8 := hw 8 (by omega); have e24 := hw 24 (by omega)
  have hR := And.intro h2 (And.intro h23 (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h8
    (And.intro h9 h22))))))
  rv_introT hR
  rv_symT hp stop [2696, 2716] with [hL, hW.heap_ge, hW.heapEnd_le, hW.top_le, hW.alloc_ge, env.stat_le_stack,
    env.layout, F.room, F.al] using [hD]
  all_goals try first
    | exact hW.heap (by omega) (by omega)
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact list_toNat
  · refine nextK_ok F hb hx ⟨?_, hK⟩
    exact ⟨⟨rfl, rfl, hf, hS, hcode⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8, hk⟩,
      by simpa [Tactic.rf_get_x21, elems, elemBlocks, vecBlocks, hc_1, hc] using hH⟩
  · refine freeK_ok F hb hx (o := 16#64) ⟨?_, hK⟩
    exact ⟨⟨rfl, rfl, hf, hS, hcode⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8, hk⟩, rfl,
      Or.inl rfl, hc, by
        simpa [Tactic.rf_get_x21, Tactic.rf_get_x13, elems, elemBlocks, vecBlocks, hc_1, hc] using hH⟩
  · refine nextK_ok F hb hx ⟨?_, hK⟩
    exact ⟨⟨rfl, rfl, hf, hS, hcode⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8, hk⟩,
      by simpa [Tactic.rf_get_x21, elems, elemBlocks, vecBlocks, hc_1, hc_2, hc] using hH⟩
  · refine freeK_ok F hb hx (o := 32#64) ⟨?_, hK⟩
    exact ⟨⟨rfl, rfl, hf, hS, hcode⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8, hk⟩, rfl,
      Or.inr rfl, hc, by
        simpa [Tactic.rf_get_x21, Tactic.rf_get_x13, elems, elemBlocks, vecBlocks, hc_1, hc_2, hc] using hH⟩
  · exact hin _ (by simp [elems, elemBlocks, vecBlocks, hc_1, hc])
  all_goals
    have hrem : elems M (r .x21) (k + 1) ++ later =
        ⟨(M.getMem (r .x21 + 8#64)).toNat, alignSize (M.getMem (r .x21) <<< 3).toNat⟩ ::
          (vecBlocks (M.getMem (r .x21 + 24#64)) (M.getMem (r .x21 + 32#64)) (M.getMem (r .x21 + 24#64) <<< 4) ++
            (elems M (r .x21 + 80#64) k ++ later)) := by
      simp only [elems, elemBlocks, hc_1, ↓reduceIte, vecBlocks_ne hc_2, List.cons_append, List.nil_append,
        List.append_assoc]
    rw [hrem] at hnd hin hdf
    have hbB := hin bB (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hB)))
    have hne : bB ≠ ⟨(M.getMem (r .x21 + 8#64)).toNat, alignSize (M.getMem (r .x21) <<< 3).toNat⟩ := fun e =>
      (List.nodup_cons.1 hnd).1 (e ▸ List.mem_append_right _ (List.mem_append_right _ hB))
    have hK' := (keep_free (v := MachineState.getMem m1 (BitVec.ofNat 64 env.alloc.heap) - r1 .x11) hat hret1_14 hnd hin
      fun _ hB => List.mem_append_right _ (List.mem_append_right _ hB)).trans hK
    have hH' := heap_step F.used hnd hin hdf hret1_17 hret1_16
    have g : ∀ a : Word, bB.addr ≤ a.toNat → a.toNat < bB.stop → _ := fun a h1 h2 =>
      get_step (v := MachineState.getMem m1 (BitVec.ofNat 64 env.alloc.heap) - r1 .x11) hret1_14 hbB hne h1 h2 hBt hBb
    have h80 : (r .x21 + 80#64).toNat = (r .x21).toNat + 80 := hw 80 (by omega)
    have e32 := hw 32 (by omega)
    have g24 := g (r .x21 + 24#64) (by rw [e24]; omega) (by rw [e24]; omega)
    have g32 := g (r .x21 + 32#64) (by rw [e32]; omega) (by rw [e32]; omega)
    rw [← elems_congr (lo := bB.addr) (hi := bB.stop) hBt g k _ (by rw [h80]; omega) (by rw [h80]; omega)] at hH'
    rw [g24] at hc
  · rw [hc, vecBlocks_zero, List.nil_append] at hH'
    refine nextK_ok F hb hx ⟨?_, hK'⟩
    exact ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
      by rw [MachineState.code_setMem, hret1_18, hcode]⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8, hk⟩, hH'⟩
  · rw [vecBlocks_ne hc, ← g24, ← g32, List.singleton_append] at hH'
    refine freeK_ok F hb hx (o := 32#64) ⟨?_, hK'⟩
    exact ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
      by rw [MachineState.code_setMem, hret1_18, hcode]⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8, hk⟩, rfl, Or.inr rfl, by rw [g24]; exact hc,
      hH'⟩

/-- `Loop.loop_ok` keeping `later`. -/
theorem loopK_ok (F : PFx env p i L n sp M0)
    (hx : Cont p i Q ret top rest (ExitK env sp M0 M1 later fin v8 v9 v22)) :
    ∀ k r M, HeadK env sp M0 M1 bB later fin v8 v9 v22 k r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2720, ret, top⟩ :: rest, r, M⟩ :=
  Total.loop (I := rvIsa) (HeadK env sp M0 M1 bB later fin v8 v9 v22) fun k _ _ hH ih =>
    headK_ok F (fun r' M' h => ih (k - 1) r' M' (by have := hH.1.2.1.2.2.2.2.2.2.2.2.2.2.2.2; omega) h) hx hH

set_option rv_sym.heap true in
/-- `Loop.region_ok` keeping `later`. -/
theorem regionK_ok (F : PFx env p i L n sp M0)
    (hx : Cont p i Q ret top rest (ExitK env sp M0 M1 later fin v8 v9 v22)) {r : Reg → Word} {M : MachineState}
    (hS : St env sp M0 r M) (h8 : r .x8 = v8) (h22 : r .x22 = v22) (h9 : M.getMem (sp + 0x280#64) = v9)
    (hBx : (M.getMem (sp + 0x288#64)).toNat ≠ 0 → bB ∈ later ∧ env.alloc.bottom ≤ bB.addr ∧
      bB.stop ≤ env.alloc.top ∧ bB.addr = v9.toNat ∧
      v9.toNat + 80 * (M.getMem (sp + 0x288#64)).toNat ≤ bB.stop ∧
      v9.toNat % 8 = 0)
    (hH : HeapSt env M (elems M v9 (M.getMem (sp + 0x288#64)).toNat ++ later) fin) (hK : Keep later M M1) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2674, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h23, hf, hS, hcode⟩ := hS
  have hp := F.hp
  have hW := F.win.after hcode
  have hroom := F.room
  have hfr := F.frame
  have hal16 := F.al
  have hR := And.intro h2 (And.intro h23 (And.intro h8 h22))
  rv_introT hR
  rv_symT hp stop [2720, 2760] with [hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room, F.frame]
  · exact slot_win F (o := 648) (by omega)
  · exact slot_win F (o := 640) (by omega)
  · refine hx _ _ ⟨⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, h9, rfl, ?_⟩, hK⟩
    rw [hc] at hH
    simpa [elems] using hH
  · have hk : 0 < (M.getMem (sp + 0x288#64)).toNat := by
      rcases Nat.eq_zero_or_pos (M.getMem (sp + 0x288#64)).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hc
      · exact h
    clear hc
    obtain ⟨hB, hBb, hBt, hpa, hlen, hal⟩ := hBx (by omega)
    refine loopK_ok F hx _ _ _ ⟨⟨⟨rfl, rfl, hf, hS, hcode⟩,
      ⟨rfl, rfl, ?_, rfl, h9, rfl, hB, hBb, hBt, ?_, ?_, ?_,
      hk⟩, ?_⟩, hK⟩
    · show M.getMem (sp + 0x280#64) + ((M.getMem (sp + 0x288#64) <<< 6) + (M.getMem (sp + 0x288#64) <<< 4)) = _
      rw [shl_80]; rfl
    · show bB.addr ≤ (M.getMem (sp + 0x280#64)).toNat; rw [h9]; omega
    · show (M.getMem (sp + 0x280#64)).toNat + _ ≤ _; rw [h9]; omega
    · show (M.getMem (sp + 0x280#64)).toNat % 8 = 0; rw [h9]; omega
    · show HeapSt env (M) (elems M (M.getMem (sp + 0x280#64)) _ ++ later) fin; rw [h9]; exact hH

/-- `Chain.drop_ok` keeping the blocks `kp` listed after `Chain.blocks`: from label 1326 to 1449. -/
theorem drop_okK (F : PFx env p i L n sp M0) {vA w9 : Word} {kp : List Hole} {r : Reg → Word}
    {M : MachineState} (hk : ContK p i Q ret top rest 2898 (Mid env sp M0 fin v8 v22 v22 kp) (fun _ => True) kp M)
    (hI : Mid env sp M0 fin v8 w9 v22 (blocks M0 sp vA v9 ++ kp) r M)
    (hK : Keep (blocks M0 sp vA v9) M M0) (h21 : r .x21 = vA) (h9 : M0.getMem (sp + 0x280#64) = v9)
    (hlen : (M0.getMem (sp + 0x288#64)).toNat ≤ (M0.getMem (sp + 0x278#64)).toNat)
    (hcap : 80 * (M0.getMem (sp + 0x278#64)).toNat < 2 ^ 64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2652, ret, top⟩ :: rest, r, M⟩ := by
  set c := M0.getMem (sp + 0x278#64)
  set bB : Hole := ⟨v9.toNat, alignSize ((c <<< 6) + (c <<< 4)).toNat⟩
  have hx : Cont p i Q ret top rest (ExitK env sp M0 M (blkB M0 sp v9 ++
      (blkS M0 sp 0x260 0x268 4 ++ (blkS M0 sp 0xa0 0xd8 3 ++ (blkS M0 sp 0xd0 0xb8 3 ++
        (blkS M0 sp 0x1f0 0x1f8 4 ++ (blkG M0 sp ++ kp)))))) fin v8 v9 v22) := fun r2 M2 h2 =>
    dropBK_ok F (fun _ _ h3 _ hK3 => dropCK_ok F (fun _ _ h4 _ hK4 => dropDK_ok F (fun _ _ h5 _ hK5 =>
      dropEK_ok F (fun _ _ h6 _ hK6 => dropFK_ok F (fun _ _ h7 _ hK7 => dropGK_ok F (fun r8 M8 h8 _ hK8 =>
        hk r8 M8 h8 trivial (hK8.trans ((keep_tail hK7).trans ((keep_tail (keep_tail hK6)).trans
          ((keep_tail (keep_tail (keep_tail hK5))).trans ((keep_tail (keep_tail (keep_tail (keep_tail hK4)))).trans
            ((keep_tail (keep_tail (keep_tail (keep_tail (keep_tail hK3))))).trans
              (keep_tail (keep_tail (keep_tail (keep_tail (keep_tail (keep_tail h2.2)))))))))))))
        h7) h6) h5) h4) h3) h2.1
  have hI' : Mid env sp M0 fin v8 w9 v22 (blkA M0 sp vA ++ (elems M0 v9 (M0.getMem (sp + 0x288#64)).toNat ++
      (blkB M0 sp v9 ++ (blkS M0 sp 0x260 0x268 4 ++ (blkS M0 sp 0xa0 0xd8 3 ++ (blkS M0 sp 0xd0 0xb8 3 ++
        (blkS M0 sp 0x1f0 0x1f8 4 ++ (blkG M0 sp ++ kp)))))))) r M := by
    simpa only [blocks, List.append_assoc, List.nil_append] using hI
  refine dropA_ok F (fun r1 M1 hM hkeep => ?_) hI' h21
  have hkeep' : Keep _ M1 M := hkeep
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9', h22, hH⟩ := hM
  have hfr := F.frame
  have hroom := F.room
  have hl : M1.getMem (sp + 0x288#64) = M0.getMem (sp + 0x288#64) := slot_eq hf F.frame (by omega) (o := 0x288)
    (by omega)
  have h9M : M1.getMem (sp + 0x280#64) = v9 := by
    rw [← h9]; exact slot_eq hf F.frame (by omega) (o := 0x280) (by omega)
  have hKl := hkeep'.mono fun _ hB => List.mem_append_right _ hB
  by_cases hz : (M0.getMem (sp + 0x288#64)).toNat = 0
  · refine regionK_ok (bB := bB) F hx ⟨h2, h23, hf, hS, hcode⟩ h8 h22 h9M
      (fun h => (h (by rw [hl]; exact hz)).elim) ?_ hKl
    rw [hl, hz]; simpa [hz, elems] using hH
  have hc0 : c ≠ 0#64 := fun e => hz (by have := congrArg BitVec.toNat e; simp at this; omega)
  have hBl : bB ∈ blkB M0 sp v9 := by simp [blkB, vecBlocks, hc0, bB, c]
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hBlv := hin bB (List.mem_append_right _ (List.mem_append_left _ hBl))
  obtain ⟨hBb, hBt, hBa⟩ := block_in hat hBlv
  have hsz : ((c <<< 6) + (c <<< 4)).toNat = 80 * c.toNat := by
    rw [shl_80, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcap
  have hsize : 80 * c.toNat ≤ bB.size := by
    show 80 * c.toNat ≤ alignSize ((c <<< 6) + (c <<< 4)).toNat
    rw [hsz]; exact le_alignSize _
  have hstop : bB.stop = v9.toNat + bB.size := rfl
  have hkeepB : ∀ a : Word, bB.addr ≤ a.toNat → a.toNat < bB.stop → M1.getMem a = M0.getMem a :=
    fun a h1 h2 => (hkeep bB (List.mem_append_right _ (List.mem_append_left _ hBl)) a h1 h2).trans
      (hK bB (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hBl))) a h1 h2)
  have he := elems_congr hBt hkeepB (M0.getMem (sp + 0x288#64)).toNat v9 (le_refl _) (by omega)
  refine regionK_ok (bB := bB) F hx ⟨h2, h23, hf, hS, hcode⟩ h8 h22 h9M
    (fun _ => ⟨List.mem_append_left _ hBl, hBb, hBt, rfl, by rw [hl]; omega, by
      have : 8 ∣ v9.toNat := hBa; omega⟩) ?_ hKl
  rw [hl, he]
  exact hH

end

/-- **`X` from the drops' end**: the caller's blocks, the only blocks left to free, kept since the cut's memory `M0`,
give `XAt`: the frame and the transcript kept (`keepX_of`, `tr_keep`). -/
theorem x_of {X : Ctx} {need : Nat} {ret top : Word} {M0 M : MachineState} {r0 r : Reg → Word}
    {v8 w v22 : Word} (hE : Entry X need ret top) (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (hae : X.env.alloc = AllocEnv.image)
    (hFr : Fr X r0 M0) (hRes : Res X w M0) (hM : Mid X.env X.sp M0 [] v8 w v22 X.live r M)
    (hK : Keep X.live M M0) : XAt X r M := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9, h22, hH⟩ := hM
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨g0, hA0, -⟩ := hE.1.2.2.2.1.2
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hfr : X.sp.toNat + 0x380 ≤ 0xc0000000 := by omega
  have hst : X.env.stackLimit.toNat ≤ X.sp.toNat := by omega
  have sl : ∀ o, o + 8 ≤ 0x380 → M.getMem (X.at_ o) = M0.getMem (X.at_ o) := fun o ho => slot_eq hf hfr hst ho
  have hkX := keepX_of hf hK (by omega)
  have hFW : FrameW X.Wr X.m M := by
    refine hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hkX fun a ha => ?_
    unfold StepW MayWriteH at ha
    unfold Ctx.Wr HeapW MayWriteH
    rcases ha with h | h | h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h1, h2, h3⟩))
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, -, -, hC⟩ := hFr
  unfold XAt Dr
  rw [h9]
  refine ⟨v8, v22, ⟨h2, (sl _ (by decide)).trans f1, (sl _ (by decide)).trans f2, (sl _ (by decide)).trans f3,
    (sl _ (by decide)).trans f4, (sl _ (by decide)).trans f5, (sl _ (by decide)).trans f6,
    (sl _ (by decide)).trans f7, (sl _ (by decide)).trans f8, (sl _ (by decide)).trans f9,
    (sl _ (by decide)).trans f10, (sl _ (by decide)).trans f11, (sl _ (by decide)).trans f12,
    (sl _ (by decide)).trans f13, hFW, hS, hcode.trans hC⟩,
    ⟨⟨h2, h23, FrameW.refl _ _, hS, rfl⟩, h8, h9, h22, heapSt_deaug (rem := []) hH⟩, ?_, hRes.2.1, hRes.2.2⟩
  intro hw
  obtain ⟨t', h1, h2⟩ := hRes.1 hw
  exact ⟨t', h1, tr_keep (by omega) hae hP hA0 hkX h2⟩

set_option rv_sym.heap true in
/-- **`XS` to `X`** (labels 1446 to 1448): `used` lowered by `values`' size. -/
theorem xs_ok {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top)
    (kX : ∀ r M, XAt X r M → AtV p i Q ret top rest 2898 r M) {r : Reg → Word} {M : MachineState}
    (hI : XSAt X r M) : AtV p i Q ret top rest 2892 r M := by
  obtain ⟨hFr, -, -, hRes, -, h11, h23, h, hpd⟩ := hI
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; exact hwf.2.2.2.2.2.2.2.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have F0 := fxD (M0 := M) F hx2 hcode
  have hp := F.hp
  have hL := F.hL
  have hW := F0.win.after rfl
  have hsl := F0.room
  have h2 : r .x2 = X.sp := hFr.1
  have hR := And.intro h2 h23
  unfold AtV
  rv_introT hR
  rv_symT hp stop [2898] with [hL]
  all_goals try first
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) rfl
  have hS := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨g, hat⟩ : ∃ g, AllocAt X.env.alloc (M.setMem (BitVec.ofNat 64 X.env.alloc.heap)
      (M.getMem (BitVec.ofNat 64 X.env.alloc.heap) - r .x11)) g X.live :=
    ⟨h, hpd.sub (by unfold StackedOpening.usedAddr; rw [F0.used, Nat.add_zero]) (by rw [h11])⟩
  have hs8 := stat_ge (env := X.env)
  refine kX _ _ (x_of (M0 := M) hE hlo hhi F.hae hFr hRes ⟨⟨rfl, rfl, FrameW.setMem (FrameW.refl _ _)
    (Or.inr (Or.inl (by rw [heap_toNat]; omega))), static_used hS, by rw [MachineState.code_setMem]⟩, rfl, rfl, rfl,
    ⟨X.live, ⟨g, hat⟩, canon_nodup hat.1.2.2.1, fun b hb => hb, diff_self_nil _⟩⟩ fun B hB a h1 h2 => ?_)
  obtain ⟨hBb, hBt, -⟩ := block_in hat hB
  have hne : a ≠ BitVec.ofNat 64 X.env.alloc.heap := by
    intro e
    have ho := X.env.alloc_ok
    have h1' := congrArg BitVec.toNat e
    rw [heap_toNat] at h1'
    unfold AllocEnv.Ok at ho; omega
  exact MachineState.getMem_setMem_ne hne

theorem a22_proof : A22Goal env p i L n need := by
  intro X Q ret top rest ⟨hXe, F, hE, hS⟩ kX
  subst hXe
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; exact hwf.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, fun r M hI => xs_ok F hE kX hI⟩
  · intro r M ⟨v8, w9, ⟨hFr, ⟨hSt, h8, h9, h22, hH⟩, hRes⟩, hGl⟩
    have F0 := fxD (M0 := M) F hx2 hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact drop_okK F0 (kp := X.live) (fun r' M' hM' _ hK' => kX r' M' (x_of hE hlo hhi F.hae hFr hRes hM' hK'))
      ⟨hSt, h8, h9, h22, heapSt_aug hH⟩ (fun _ _ _ _ _ => rfl) rfl rfl hGl.1 hGl.2
  · intro r M hI
    obtain ⟨v8, v22, ⟨hFr, ⟨hSt, h8, h9, h22, hH⟩, hRes⟩, -⟩ := hI
    have F0 := fxD (M0 := M) F hx2 hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact dropF'K_ok F0 (fun _ _ h1 _ hK1 => dropGK_ok F0 (fun r2 M2 h2 _ hK2 =>
        kX r2 M2 (x_of hE hlo hhi F.hae hFr hRes h2 (hK2.trans (keep_tail hK1)))) h1)
      ⟨hSt, h8, h9, h22, by simpa only [List.append_assoc] using heapSt_aug hH⟩

end Rv64mc.Proof.Whir.StackedOpening

/-- info: 'Rv64mc.Proof.Whir.StackedOpening.a21_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.StackedOpening.a21_proof

/-- info: 'Rv64mc.Proof.Whir.StackedOpening.a22_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.StackedOpening.a22_proof
