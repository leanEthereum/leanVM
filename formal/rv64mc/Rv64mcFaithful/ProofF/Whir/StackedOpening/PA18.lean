import Rv64mcFaithful.ProofF.Whir.StackedOpening.LemmasF
import Rv64mcFaithful.ProofF.Whir.StackedOpening.FailNone
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA3
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PDrops

/-!
# A18: the glued claims' terminal weight (labels 1899 to 1928)

`a18_proof` proves `A18Goal`: from C15 the loop over `glued` adds `scalar * evaluate` claim by claim (`I18`, one
claim per turn, `a18_body`) and reaches C16; on `evaluate`'s `Err` the run goes through label 1999 to `D1`, `D2`
(`tail1999_ok`). The terminal state is `TermG`, `Term` with its allocator named, kept across both calls
(`eval_keep`, `mul_keep`); `evaluate`'s budget is `gluedP_le` under `GluedFits` and its stop `a18_room`.
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open LeanVM.Protocol.Verifier (FoldRound)
open _root_.Rv64mc.ProofF.StackedOpening (HeapSt St Wr Mid Keep ContK blocks blkS blkJ blkA blkB blkG vecBlocks
  vecBlocks_zero heap_step frame_step static_used used_win used_al used_code list_toNat get_step block_in slot_win
  slot_eq DeallocW)

local notation "PFx" => _root_.Rv64mc.ProofF.StackedOpening.Fx

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Nat} {sp : Word} {M0 : MachineState}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {fin : List Hole} {v8 v9 v22 : Word}

set_option hygiene false in
/-- One vector's drop with its capacity read into a register: the executor to `pc` with `deallocate`'s contract at
`b`, then the two continuations (capacity zero: nothing freed; else `b` freed), `ContK`'s registers by `e`. -/
local macro "drop_partR " "[" pc:num,* "]" b:term:max blk:term:max hx:term:max e:term:max : tactic => `(tactic| (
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
  have hR := And.intro h2 (And.intro h23 (And.intro h8 (And.intro h9 (And.intro h22 $hx))))
  rv_introT hR
  rv_symT hp stop [$pc,*] with [hL, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room, F.frame]
    using [hD]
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
    | exact hin _ (by simp [vecBlocks, hc])
    | -- capacity zero: nothing freed
      (refine hk _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by
         simpa [vecBlocks, hc] using hH⟩ $e fun _ _ _ _ _ => rfl)
    | -- the block freed
      (have hb : $blk ++ rm = $b :: rm := by simp [vecBlocks, hc]
       rw [hb] at hnd hin hdf
       refine hk _ _ ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
         by rw [MachineState.code_setMem, hret1_18, hcode]⟩, rfl, rfl, rfl,
         heap_step F.used hnd hin hdf hret1_17 hret1_16⟩ $e fun B hB a h1 h2 => ?_
       have hBl := hin B (List.mem_cons_of_mem _ hB)
       obtain ⟨hBb, hBt, -⟩ := block_in hat hBl
       exact get_step hret1_14 hBl (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hB)) h1 h2 hBt hBb)))

set_option rv_sym.heap true in
/-- **Labels 1999 to 2015**: the point (capacity in `0x2a8`, pointer in `x9`) freed; `x8` takes the result `x12`,
the slots `0x1d0`, `0x40`, `0x1b8` loaded into `x26`, `x18`, `x19`. -/
theorem frPoint_ok (F : PFx env p i L n sp M0) {rm : List Hole} {w v21 v24 v27 : Word} {r : Reg → Word}
    {M : MachineState}
    (hk : ContK p i Q ret top rest 4030 (Mid env sp M0 fin w v9 v22 rm)
      (fun r' => r' .x26 = M0.getMem (sp + 0x1d0#64) ∧ r' .x18 = M0.getMem (sp + 0x40#64) ∧
        r' .x19 = M0.getMem (sp + 0x1b8#64) ∧ r' .x21 = v21 ∧ r' .x24 = v24 ∧ r' .x27 = v27) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22
      (vecBlocks (M0.getMem (sp + 0x2a8#64)) v9 (M0.getMem (sp + 0x2a8#64) <<< 4) ++ rm) r M)
    (h12 : r .x12 = w) (h21 : r .x21 = v21) (h24 : r .x24 = v24) (h27 : r .x27 = v27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3998, ret, top⟩ :: rest, r, M⟩ := by
  drop_partR [4030] ⟨v9.toNat, alignSize (M0.getMem (sp + 0x2a8#64) <<< 4).toNat⟩
    (vecBlocks (M0.getMem (sp + 0x2a8#64)) v9 (M0.getMem (sp + 0x2a8#64) <<< 4))
    (And.intro h12 (And.intro h21 (And.intro h24 h27))) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option rv_sym.heap true in
/-- **Labels 2015 to 2039**: `tail` (capacity `x22`, pointer `x21`) freed, `x9` takes `x8`; checked (`x19 ≠ 0`), the
words' drop skipped. -/
theorem frTail_ok (F : PFx env p i L n sp M0) {rm : List Hole} {v18 v21 v24 v26 v27 : Word} {r : Reg → Word}
    {M : MachineState}
    (hk : ContK p i Q ret top rest 4078 (Mid env sp M0 fin v8 v8 v22 rm)
      (fun r' => r' .x18 = v18 ∧ r' .x24 = v24 ∧ r' .x26 = v26 ∧ r' .x27 = v27) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (vecBlocks v22 v21 (v22 <<< 4) ++ rm) r M) (h18 : r .x18 = v18)
    (h21 : r .x21 = v21) (h24 : r .x24 = v24) (h26 : r .x26 = v26) (h27 : r .x27 = v27) (h19 : r .x19 ≠ 0#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 4030, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9, h22, hH⟩ := hI
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hfr := F.frame
  have hD := F.hD lv ⟨v21.toNat, alignSize (v22 <<< 4).toNat⟩
  have hR := And.intro h2 (And.intro h23 (And.intro h8 (And.intro h9 (And.intro h22 (And.intro h21
    (And.intro h24 (And.intro h26 (And.intro h27 h18))))))))
  rv_introT hR
  rv_symT hp stop [4078, 4054] with [hL, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room, F.frame]
    using [hD]
  all_goals try first
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact list_toNat
    | exact absurd ‹r .x19 = 0#64› h19
    | exact hin _ (by simp [vecBlocks, ‹¬v22 = 0#64›])
  · refine hk _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by
      simpa [vecBlocks, ‹v22 = 0#64›] using hH⟩ ⟨rfl, rfl, rfl, rfl⟩ fun _ _ _ _ _ => rfl
  · have hb : vecBlocks v22 v21 (v22 <<< 4) ++ rm = ⟨v21.toNat, alignSize (v22 <<< 4).toNat⟩ :: rm := by
      simp [vecBlocks, ‹¬v22 = 0#64›]
    rw [hb] at hnd hin hdf
    refine hk _ _ ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
      by rw [MachineState.code_setMem, hret1_18, hcode]⟩, rfl, rfl, rfl,
      heap_step F.used hnd hin hdf hret1_17 hret1_16⟩ ⟨rfl, rfl, rfl, rfl⟩ fun B hB a h1 h2 => ?_
    have hBl := hin B (List.mem_cons_of_mem _ hB)
    obtain ⟨hBb, hBt, -⟩ := block_in hat hBl
    exact get_step hret1_14 hBl (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hB)) h1 h2 hBt hBb

set_option rv_sym.heap true in
/-- **Labels 2039 to 2053**: the queries (count `x27`, pointer `x26`) freed, `rounds`' pointer and `folded`'s
capacity loaded; to `D1` (1561) with `folded`'s pointer in `x11` where its capacity is not zero, else `D2` (1569). -/
theorem frQ_ok (F : PFx env p i L n sp M0) {rm : List Hole} {v18 v24 v26 v27 : Word} {r : Reg → Word}
    {M : MachineState}
    (hk1 : ContK p i Q ret top rest 3122 (Mid env sp M0 fin v8 v9 v22 rm)
      (fun r' => r' .x21 = M0.getMem (sp + 0x178#64) ∧ r' .x13 = M0.getMem (sp + 0x128#64) ∧ r' .x11 = v24 ∧
        r' .x18 = v18 ∧ M0.getMem (sp + 0x128#64) ≠ 0#64) rm M)
    (hk2 : ContK p i Q ret top rest 3138 (Mid env sp M0 fin v8 v9 v22 rm)
      (fun r' => r' .x21 = M0.getMem (sp + 0x178#64) ∧ r' .x18 = v18 ∧ M0.getMem (sp + 0x128#64) = 0#64) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (vecBlocks v27 v26 (v27 <<< 3) ++ rm) r M)
    (h18 : r .x18 = v18) (h24 : r .x24 = v24) (h26 : r .x26 = v26) (h27 : r .x27 = v27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 4078, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9, h22, hH⟩ := hI
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hfr := F.frame
  have hD := F.hD lv ⟨v26.toNat, alignSize (v27 <<< 3).toNat⟩
  have es : ∀ x : Word, x.toNat + 8 ≤ 0x380 → M.getMem (sp + x) = M0.getMem (sp + x) := fun x hx => by
    have := slot_eq hf F.frame (by omega) (o := x.toNat) hx; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hR := And.intro h2 (And.intro h23 (And.intro h8 (And.intro h9 (And.intro h22 (And.intro h18
    (And.intro h24 (And.intro h26 h27)))))))
  rv_introT hR
  rv_symT hp stop [3122, 3138] with [hL, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room, F.frame]
    using [hD]
  all_goals try first
    | exact slot_win F (by omega)
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact list_toNat
    | exact hin _ (by simp [vecBlocks, ‹¬v27 = 0#64›])
  all_goals (try simp (disch := decide) only [es] at hc)
  all_goals (try simp (disch := decide) only [es])
  · exact hk2 _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by simpa [vecBlocks, hc_1] using hH⟩ ⟨rfl, rfl, hc⟩
      fun _ _ _ _ _ => rfl
  · exact hk1 _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by simpa [vecBlocks, hc_1] using hH⟩
      ⟨rfl, rfl, rfl, rfl, hc⟩ fun _ _ _ _ _ => rfl
  all_goals
    have hb : vecBlocks v27 v26 (v27 <<< 3) ++ rm = ⟨v26.toNat, alignSize (v27 <<< 3).toNat⟩ :: rm := by
      simp [vecBlocks, hc_1]
    rw [hb] at hnd hin hdf
    have hf' := frame_step (v := m1.getMem (BitVec.ofNat 64 env.alloc.heap) - r1 .x11) hf rfl hret1_14
    have es' : ∀ x : Word, x.toNat + 8 ≤ 0x380 → (m1.setMem (BitVec.ofNat 64 env.alloc.heap)
        (m1.getMem (BitVec.ofNat 64 env.alloc.heap) - r1 .x11)).getMem (sp + x) = M0.getMem (sp + x) :=
      fun x hx => by
        have := slot_eq hf' F.frame (by omega) (o := x.toNat) hx
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    simp (disch := decide) only [es'] at hc ⊢
    have hK : Keep rm (m1.setMem (BitVec.ofNat 64 env.alloc.heap)
        (m1.getMem (BitVec.ofNat 64 env.alloc.heap) - r1 .x11)) M := fun B hB a h1 h2 => by
      have hBl := hin B (List.mem_cons_of_mem _ hB)
      obtain ⟨hBb, hBt, -⟩ := block_in hat hBl
      exact get_step hret1_14 hBl (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hB)) h1 h2 hBt hBb
    have hM := heap_step F.used hnd hin hdf hret1_17 hret1_16
    have hcd : (m1.setMem (BitVec.ofNat 64 env.alloc.heap)
        (m1.getMem (BitVec.ofNat 64 env.alloc.heap) - r1 .x11)).code = M0.code := by
      rw [MachineState.code_setMem, hret1_18, hcode]
  · exact hk2 _ _ ⟨⟨rfl, rfl, hf', static_used hret1_15, hcd⟩, rfl, rfl, rfl, hM⟩ ⟨rfl, rfl, hc⟩ hK
  · exact hk1 _ _ ⟨⟨rfl, rfl, hf', static_used hret1_15, hcd⟩, rfl, rfl, rfl, hM⟩ ⟨rfl, rfl, rfl, rfl, hc⟩ hK

open _root_.Rv64mc.ProofF.StackedOpening (elems slot_eq block_in elems_congr shl_80) in
/-- **A drop cut's `Dr` from the pilot's chain** (`m_of` with blocks `pre` before `Chain.blocks`): from a state of
memory `M0` with the frame, the result and the glued drop's hypotheses, the chain to a later state with the caller's
blocks listed last among the blocks to free; `pre` read alike in both memories (`hpre`). -/
theorem dr_of {X : Ctx} {need : Nat} {ret top : Word} {M0 M : MachineState} {r0 r : Reg → Word}
    {v8 w v22 vA v9 : Word} {pre pre0 : List Hole} (hE : Entry X need ret top)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (hae : X.env.alloc = AllocEnv.image)
    (hFr : Fr X r0 M0) (hRes : Res X w M0) (hGl : GlOk X M0) (h9 : M0.getMem (X.at_ 0x280) = v9)
    (hM : Mid X.env X.sp M0 [] v8 w v22 (pre0 ++ blocks M0 X.sp vA v9 ++ X.live) r M)
    (hK : Keep (pre0 ++ blocks M0 X.sp vA v9 ++ X.live) M M0) (hpre : pre = pre0) :
    Dr X (pre ++ blocks M X.sp vA (M.getMem (X.at_ 0x280))) v8 w v22 w r M ∧ GlOk X M := by
  subst hpre
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9', h22, hH⟩ := hM
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨g0, hA0, -⟩ := hE.1.2.2.2.1.2
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hfr : X.sp.toNat + 0x380 ≤ 0xc0000000 := by omega
  have hst : X.env.stackLimit.toNat ≤ X.sp.toNat := by omega
  have es : ∀ o, o + 8 ≤ 0x380 → M.getMem (X.sp + BitVec.ofNat 64 o) = M0.getMem (X.sp + BitVec.ofNat 64 o) :=
    fun o ho => slot_eq hf hfr hst ho
  have sl : ∀ o, o + 8 ≤ 0x380 → M.getMem (X.at_ o) = M0.getMem (X.at_ o) := es
  have hkX := keepX_of hf (hK.mono fun b hb => List.mem_append_right _ hb) (by omega)
  have hel : elems M v9 (M0.getMem (X.sp + 0x288#64)).toNat = elems M0 v9 (M0.getMem (X.sp + 0x288#64)).toNat := by
    obtain ⟨hlen, hcap⟩ := hGl
    by_cases hz : (M0.getMem (X.sp + 0x288#64)).toNat = 0
    · rw [hz]; rfl
    set c := M0.getMem (X.sp + 0x278#64)
    have hlen' : (M0.getMem (X.sp + 0x288#64)).toNat ≤ c.toNat := hlen
    have hc0 : c ≠ 0#64 := fun e => hz (by have := congrArg BitVec.toNat e; simp at this; omega)
    set bB : Hole := ⟨v9.toNat, alignSize ((c <<< 6) + (c <<< 4)).toNat⟩
    have hBl : bB ∈ pre ++ blocks M0 X.sp vA v9 := by
      simp only [blocks, List.mem_append]; right; right; right; left; simp [blkB, vecBlocks, hc0, bB, c]
    obtain ⟨lv, ⟨hh, hat⟩, -, hin, -⟩ := hH
    obtain ⟨-, hBt, -⟩ := block_in hat (hin bB (List.mem_append_left _ hBl))
    have hsz : ((c <<< 6) + (c <<< 4)).toNat = 80 * c.toNat := by
      rw [shl_80, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcap
    have hsize : 80 * c.toNat ≤ bB.size := by
      show 80 * c.toNat ≤ alignSize ((c <<< 6) + (c <<< 4)).toNat
      rw [hsz]; exact le_alignSize _
    have hstop : bB.stop = v9.toNat + bB.size := rfl
    exact elems_congr hBt (fun a h1 h2 => hK bB (List.mem_append_left _ hBl) a h1 h2) _ v9 (le_refl _)
      (by omega)
  have hbl : blocks M X.sp vA (M.getMem (X.at_ 0x280)) = blocks M0 X.sp vA v9 := by
    rw [sl 0x280 (by decide), h9]
    simp only [blocks, blkA, blkB, blkS, blkG]
    simp (disch := decide) only [es]
    rw [hel]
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
  rw [hbl]
  refine ⟨⟨⟨h2, (sl _ (by decide)).trans f1, (sl _ (by decide)).trans f2, (sl _ (by decide)).trans f3,
    (sl _ (by decide)).trans f4, (sl _ (by decide)).trans f5, (sl _ (by decide)).trans f6,
    (sl _ (by decide)).trans f7, (sl _ (by decide)).trans f8, (sl _ (by decide)).trans f9,
    (sl _ (by decide)).trans f10, (sl _ (by decide)).trans f11, (sl _ (by decide)).trans f12,
    (sl _ (by decide)).trans f13, hFW, hS, hcode.trans hC⟩,
    ⟨⟨h2, h23, FrameW.refl _ _, hS, rfl⟩, h8, h9', h22, heapSt_deaug hH⟩, ?_, hRes.2.1, hRes.2.2⟩, ?_⟩
  · intro hw
    obtain ⟨t', h1, h2⟩ := hRes.1 hw
    exact ⟨t', h1, tr_keep (by omega) hae hP hA0 hkX h2⟩
  · unfold GlOk; rw [sl _ (by decide), sl _ (by decide)]; exact hGl

/-- **`Chain.blocks` are the function's base blocks and `rounds`'** (`mAt_of`'s order), and the glued drop's
hypotheses hold. -/
theorem blocks_perm {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {bV bS bR bF bA bG bRd : List Hole}
    {r : Reg → Word} {M : MachineState} {f : Nat} {rs : List FoldRound}
    (h15 : X.regs .x15 = BitVec.ofNat 64 X.n) (hV : VFr X cfg sc r M bV bS bR bF)
    (hLc : LcAt X M ℓ al gl root bA bG) (hRd : RdAt X M f rs bRd) :
    (blocks M X.sp (M.getMem (X.at_ 0x298)) (M.getMem (X.at_ 0x280))).Perm
      (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ bRd) ∧ GlOk X M := by
  obtain ⟨hF, ⟨⟨-, -, a110, af0⟩, -⟩, ⟨hvb, hvlt, -⟩, ⟨hsv, -⟩, ⟨hcR, hcF, -⟩⟩ := hV
  obtain ⟨-, hlA, -, hlG, -⟩ := hLc
  obtain ⟨hG, hGl⟩ := glued_blocks hlG
  have eA : blkA M X.sp (M.getMem (X.at_ 0x298)) = bRd := by
    have := pvec_blocks (sh := 5) hRd.1
    rwa [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Ctx.at_add] at this
  have eAl : blkS M X.sp 0x260 0x268 4 = bA := pvecSl_blocks (sh := 4) hlA
  have eS : blkS M X.sp 0x1f0 0x1f8 4 = bS := pvecSl_blocks (sh := 4) hsv
  have eR : blkS M X.sp 0xa0 0xd8 3 = bR := slots_blocks (sh := 3) hcR
  have eF : blkS M X.sp 0xd0 0xb8 3 = bF := slots_blocks (sh := 3) hcF
  have eV : blkG M X.sp = bV := by
    unfold blkG
    rw [show X.sp + 0x110#64 = X.at_ 0x110 from rfl, show X.sp + 0x108#64 = X.at_ 0x108 from rfl,
      show X.sp + 0xf0#64 = X.at_ 0xf0 from rfl, a110, h15, af0]
    simp only [GenF.Layouts.E.byteSize] at hvb hvlt af0 ⊢
    refine vecBlocks_of (by omega) ?_ (by omega) hvb
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, hGl⟩
  unfold blocks
  rw [show X.sp + 0x288#64 = X.at_ 0x288 from rfl, eA, eAl, eR, eF, eS, eV]
  have h1 := (hG.append_right (bA ++ (bR ++ (bF ++ (bS ++ (bV ++ [])))))).append_left bRd
  rw [List.append_assoc] at h1
  refine h1.trans (List.perm_iff_count.2 fun a => ?_)
  simp only [List.count_append, List.append_nil]
  omega

theorem mul8_shl (c : Word) : 8#64 * c = c <<< 3 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **The subspace's blocks are the drops' `blkS` at `0x220` and `blkJ`** with the inverses' size in `0x40`. -/
theorem sub_blocks {X : Ctx} {M : MachineState} {sub : Model.SubspaceRust} {bSub : List Hole}
    (h : SubspaceAtH M (X.at_ 0x220) sub bSub) (hJ : JAt X M) :
    blkS M X.sp 0x220 0x228 3 ++ blkJ M X.sp (M.getMem (X.at_ 0x40)) = bSub := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  obtain ⟨j130, j138, j40⟩ := hJ
  simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Subspace.inverses, BitVec.add_zero, Ctx.at_add] at h1 h2
  have e1 : blkS M X.sp 0x220 0x228 3 = b1 := pvecSl_blocks (sh := 3) h1
  have e2 := pvec_blocks (sh := 3) h2
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Ctx.at_add] at e2
  rw [e1, ← e2]
  unfold blkJ
  rw [show X.sp + 0x138#64 = X.at_ 0x138 from rfl, show X.sp + 0x130#64 = X.at_ 0x130 from rfl, j130, j138, j40,
    mul8_shl, j138]

/-- **At label 1999** (`evaluate`'s `Err` from 1996, or the verdict from 1995): the final level's terminal state
(`Term`) at some budget, the result word in `x12` (`Res`), `ALLOC` in `x23`, `tail`'s pointer in `x21`. -/
def T1999 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ cfg sc ℓ s al rs sub F tail c' δ t', Term X cfg sc ℓ s al rs sub F tail c' δ t' r M ∧ Res X (r .x12) M ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x21 = M.getMem (X.at_ 0xc8)

variable {need : Nat}

/-- **From label 1999 to `D1` or `D2`**: the point, `tail` and the queries freed (`frPoint_ok`, `frTail_ok`,
`frQ_ok`), the words' drop skipped (checked), the drop cut built from the terminal state's blocks (`dr_of`). -/
theorem tail1999_ok {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (k2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M)
    {r : Reg → Word} {M : MachineState} (hT : T1999 X r M) :
    AtV p i Q ret top rest 3998 r M := by
  obtain ⟨cfg, sc, ℓ, s, al, rs, sub, F, tail, c', δ, t', ⟨-, -, -, ⟨bRd, bSub, bFo, bQ, bPt, bTl, qc, tc, hLv, hRd,
    hSb, ⟨hFo, -⟩, r27, hQ, hPt, r22, hTl⟩, r9, -, -, -, -, -, w1b8, -, -, hRp, hJ, -, -⟩, hRes, h23, h21⟩ := hT
  obtain ⟨hXe, Fx, hE, hS⟩ := hH
  subst hXe
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, -, -⟩, -⟩ := hLv
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := Fx.win.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; exact hwf.2.2.2.2.2.2.2.1
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hfr : X.sp.toNat + 0x380 ≤ 0xc0000000 := by omega
  have hst : X.env.stackLimit.toNat ≤ X.sp.toNat := by omega
  have hFr := hV.1
  have F0 : PFx X.env p i L n X.sp M := fxD Fx hx2 hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  -- the blocks, as the drops name them
  have ePt : vecBlocks (M.getMem (X.sp + 0x2a8#64)) (r .x9) (M.getMem (X.sp + 0x2a8#64) <<< 4) = bPt := by
    have := pvec_blocks (sh := 4) hPt
    rwa [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Ctx.at_add, ← r9] at this
  have eTl : vecBlocks (r .x22) (r .x21) (r .x22 <<< 4) = bTl := by
    obtain ⟨-, -, hend, hbuf, -⟩ := hTl
    rw [r22, h21]
    exact vecBlocks_buf (sh := 4) (by simp only [GenF.Layouts.E.byteSize] at hend; omega) hbuf
  have eQ : vecBlocks (r .x27) (M.getMem (X.sp + 0x1d0#64)) (r .x27 <<< 3) = bQ := by
    obtain ⟨-, -, hend, hbuf, -⟩ := hQ
    rw [r27]
    exact vecBlocks_buf (sh := 3) (by omega) hbuf
  have eFo : vecBlocks (M.getMem (X.sp + 0x128#64)) (r .x24) (M.getMem (X.sp + 0x128#64) <<< 4) = bFo := by
    obtain ⟨-, -, hend, hbuf, -⟩ := hFo
    have := vecBlocks_buf (sh := 4) (by simp only [GenF.Layouts.E.byteSize] at hend; omega) hbuf
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have eSub := sub_blocks hSb hJ
  obtain ⟨hbp, hGl⟩ := blocks_perm hP.2.2.2.2.2.2.2.2.2.2.2.2.1 hV hLc hRd
  rw [← show M.getMem (X.at_ 0x178) = M.getMem (X.at_ 0x298) from hRp] at hbp
  set B := blocks M X.sp (M.getMem (X.at_ 0x178)) (M.getMem (X.at_ 0x280)) with hB
  set pre0 := vecBlocks (M.getMem (X.sp + 0x128#64)) (r .x24) (M.getMem (X.sp + 0x128#64) <<< 4) ++
    (blkS M X.sp 0x220 0x228 3 ++ blkJ M X.sp (M.getMem (X.sp + 0x40#64))) with hpre0
  set rem0 := vecBlocks (M.getMem (X.sp + 0x2a8#64)) (r .x9) (M.getMem (X.sp + 0x2a8#64) <<< 4) ++
    (vecBlocks (r .x22) (r .x21) (r .x22 <<< 4) ++ (vecBlocks (r .x27) (M.getMem (X.sp + 0x1d0#64)) (r .x27 <<< 3) ++
      (pre0 ++ B ++ X.live))) with hrem0
  have hp : rem0.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ ++ bPt ++ bTl) ++ X.live) := by
    have e : rem0 = bPt ++ (bTl ++ (bQ ++ (bFo ++ bSub ++ B ++ X.live))) := by
      rw [hrem0, hpre0, ePt, eTl, eQ, eFo, show blkS M X.sp 0x220 0x228 3 ++ blkJ M X.sp (M.getMem (X.sp + 0x40#64))
        = bSub from eSub, List.append_assoc bFo]
    rw [e]
    refine List.perm_iff_count.2 fun a => ?_
    have := hbp.count_eq a
    simp only [List.count_append] at this ⊢
    omega
  have hlv := hperm.trans hp.symm
  have hnd : rem0.Nodup := hlv.nodup_iff.1 (canon_nodup hAt.1.2.2.1)
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hM0 : Mid X.env X.sp M [] (r .x8) (r .x9) (r .x22) rem0 r M :=
    ⟨⟨hFr.1, h23, FrameW.refl _ _, hSt, rfl⟩, rfl, rfl, rfl,
      ⟨rem0, ⟨g, allocAt_perm hAt hlv⟩, hnd, fun b hb => hb, diff_self_nil _⟩⟩
  -- the three frees, then the drop cut
  refine frPoint_ok F0 (fun r1 M1 hM1 hE1 hK1 => ?_) hM0 rfl rfl rfl rfl
  obtain ⟨e26, e18, e19, e21, e24, e27⟩ := hE1
  have h19 : r1 .x19 ≠ 0#64 := by
    rw [e19, show X.sp + 0x1b8#64 = X.at_ 0x1b8 from rfl, w1b8]; decide
  refine frTail_ok F0 (fun r2 M2 hM2 hE2 hK2 => ?_) hM1 e18 e21 e24 e26 e27 h19
  obtain ⟨f18, f24, f26, f27⟩ := hE2
  have hK12 : ∀ M3, Keep (pre0 ++ B ++ X.live) M3 M2 → Keep (pre0 ++ B ++ X.live) M3 M := fun M3 hK3 =>
    hK3.trans ((hK2.mono fun _ hb => List.mem_append_right _ hb).trans
      (hK1.mono fun _ hb => List.mem_append_right _ (List.mem_append_right _ hb)))
  have esl : ∀ {r3 : Reg → Word} {M3 : MachineState} {v8 v9 v22 : Word},
      Mid X.env X.sp M [] v8 v9 v22 (pre0 ++ B ++ X.live) r3 M3 →
      ∀ x : Word, x.toNat + 8 ≤ 0x380 → M3.getMem (X.sp + x) = M.getMem (X.sp + x) := fun hM3 x hx => by
    have := slot_eq hM3.1.2.2.1 hfr hst (o := x.toNat) hx
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  refine frQ_ok F0 (fun r3 M3 hM3 hE3 hK3 => k1 r3 M3 ?_) (fun r3 M3 hM3 hE3 hK3 => k2 r3 M3 ?_) hM2 f18 f24 f26 f27
  · obtain ⟨g21, g13, g11, g18, g0⟩ := hE3
    have es3 := esl hM3
    obtain ⟨hDr, hGl3⟩ := dr_of (pre := vecBlocks (r3 .x13) (r3 .x11) (r3 .x13 <<< 4) ++
      (blkS M3 X.sp 0x220 0x228 3 ++ blkJ M3 X.sp (r3 .x18))) hE hlo hhi Fx.hae hFr hRes hGl rfl hM3
      (hK12 M3 hK3) (by
        rw [hpre0, g13, g11, g18]
        simp (disch := decide) only [blkS, blkJ, es3])
    refine ⟨r .x12, r .x22, ?_, hGl3, g13 ▸ g0⟩
    rw [hM3.2.2.1, g21]
    simp only [List.append_assoc] at hDr
    exact hDr
  · obtain ⟨g21, g18, g0⟩ := hE3
    have es3 := esl hM3
    obtain ⟨hDr, hGl3⟩ := dr_of (pre := blkS M3 X.sp 0x220 0x228 3 ++ blkJ M3 X.sp (r3 .x18)) hE hlo hhi Fx.hae
      hFr hRes hGl rfl hM3 (hK12 M3 hK3) (by
        rw [hpre0, g0, g18]
        simp (disch := decide) only [blkS, blkJ, es3, vecBlocks_zero, List.nil_append])
    refine ⟨r .x12, r .x22, ?_, hGl3⟩
    rw [hM3.2.2.1, g21]
    simp only [List.append_assoc] at hDr
    exact hDr

/-! ## The terminal state with its allocator named -/

/-- **`Term` with its ghost allocator `g` and blocks in use `lv` named**, so that a call's contract and its frame
are about the same `lv`. -/
def TermG (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' : E) (δ : Nat)
    (t' : Model.TState) (g : LHeap) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  t'.checked = true ∧ Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ = cfg.folds.length - 1 ∧
    (∃ bRd bSub bFo bQ bPt bTl qc tc bV bS bR bF bA bG, LvOk X cfg ℓ ∧ (∀ g ∈ s.glued, GluedFits X cfg ℓ al g) ∧
      VFr X cfg sc r M bV bS bR bF ∧ LcAt X M ℓ al s.glued s.currentRoot bA bG ∧ AllocAt X.env.alloc M g lv ∧
      lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ ++ bPt ++ bTl) ++ X.live) ∧
      (∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ ++ bPt ++ bTl), b ∉ X.live) ∧
      g.list.hi ≤ X.τ + (δ + grownP al.length s.glued.length) ∧ Tr X M t' ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ FoAt X r M F.folded bFo ∧
      r .x27 = BitVec.ofNat 64 qc ∧ BodyAtH 8 WEl M qc (M.getMem (X.at_ 0x1d0)) F.queries bQ ∧
      EVecAtH M (X.at_ 0x2a8) ((al ++ tail).map Model.limbs) bPt ∧
      r .x22 = BitVec.ofNat 64 tc ∧ BodyAtH GenF.Layouts.E.byteSize EEl M tc (M.getMem (X.at_ 0xc8)) tail bTl) ∧
    r .x9 = M.getMem (X.at_ 0x2b0) ∧
    r .x18 = BitVec.ofNat 64 (al ++ tail).length ∧ M.getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length ∧
    F.folded.length = 2 ^ ((X.logN - al.length) % 64) + foldOf cfg ℓ ∧ tail.length = X.logN - al.length ∧
    ESl X M 0x1c8 0x1d8 c' ∧ M.getMem (X.at_ 0x1b8) = 1#64 ∧
    M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)) ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 (8 * (X.logN - al.length + 1)) ∧
    RpAt X M ∧ JAt X M ∧ al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ

theorem termG_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {tail : List E} {c' : E} {δ : Nat}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState} (h : Term X cfg sc ℓ s al rs sub F tail c' δ t' r M) :
    ∃ g lv, TermG X cfg sc ℓ s al rs sub F tail c' δ t' g lv r M := by
  obtain ⟨h1, h2, h3, ⟨bRd, bSub, bFo, bQ, bPt, bTl, qc, tc, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc,
    ⟨g, lv, hAt, hperm, hfr, hhi⟩, hTr⟩, hRd, hSb, hFo, hrest1⟩, hrest⟩ := h
  exact ⟨g, lv, h1, h2, h3, ⟨bRd, bSub, bFo, bQ, bPt, bTl, qc, tc, bV, bS, bR, bF, bA, bG, hOk, hG, hV, hLc, hAt,
    hperm, hfr, hhi, hTr, hRd, hSb, hFo, hrest1⟩, hrest⟩

theorem term_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {tail : List E} {c' : E}
    {δ δ' : Nat} {t' : Model.TState} {g : LHeap} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (h : TermG X cfg sc ℓ s al rs sub F tail c' δ t' g lv r M) (hδ : δ ≤ δ') :
    Term X cfg sc ℓ s al rs sub F tail c' δ' t' r M := by
  obtain ⟨h1, h2, h3, ⟨bRd, bSub, bFo, bQ, bPt, bTl, qc, tc, bV, bS, bR, bF, bA, bG, hOk, hG, hV, hLc, hAt, hperm,
    hfr, hhi, hTr, hRd, hSb, hFo, hrest1⟩, hrest⟩ := h
  exact ⟨h1, h2, h3, ⟨bRd, bSub, bFo, bQ, bPt, bTl, qc, tc, ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc,
    ⟨g, lv, hAt, hperm, hfr, by simp only [Nat.add_zero]; omega⟩, hTr⟩, hRd, hSb, hFo, hrest1⟩, hrest⟩

/-- **A `Vec<K>` kept.** -/
theorem KVecAtH.agree {M M' : MachineState} {a : Word} {ks : List Word} {bs : List Hole} (h : KVecAtH M a ks bs)
    (hc : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (hp : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (hl : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : KVecAtH M' a ks bs :=
  PVecAtH.agree h (by decide) hc hp hl hb fun p _ h1 h2 he => by
    simp only [GenF.Layouts.K.byteSize] at h1 h2
    have := agree_word h2 (k := 0) (by omega) (by omega) (by omega)
    simp only [BitVec.add_zero] at this
    exact this.trans he

/-- **The terminal state kept by a step** that writes the stack below the frame's slots `0x2c0` on, the static
data and the heap outside the blocks in use, the allocator still at `lv` within the bound, the saved registers
kept. -/
theorem termG_keep {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {tail : List E} {c' : E} {δ : Nat}
    {t' : Model.TState} {g g' : LHeap} {lv : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hT : TermG X cfg sc ℓ s al rs sub F tail c' δ t' g lv r M)
    (hk : FrameW (StepW X.env lv (X.regs .x2)) M M') (hA : AllocAt X.env.alloc M' g' lv)
    (hhi' : g'.list.hi ≤ X.τ + (δ + grownP al.length s.glued.length))
    (hsl : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x2c0 ∨ 0x2d8 ≤ o) → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (h2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = r .x18) (e22 : r' .x22 = r .x22)
    (e24 : r' .x24 = r .x24) (e27 : r' .x27 = r .x27) (hc : M'.code = M.code) :
    TermG X cfg sc ℓ s al rs sub F tail c' δ t' g' lv r' M' := by
  obtain ⟨h1, h2', h3, ⟨bRd, bSub, bFo, bQ, bPt, bTl, qc, tc, bV, bS, bR, bF, bA, bG, hOk, hG, hV, hLc, hAt, hperm,
    hfr, -, hTr, hRd, hSb, ⟨hFo, hx8⟩, r27, hQ, hPt, r22, hTl⟩, r9, r18, w68, hfl, htl, ⟨w1c8, w1d8⟩, w1b8, w1e0,
    w40, hRp, ⟨j1, j2, j3⟩, hal, hgl⟩ := hT
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ ++ bPt ++ bTl) ++ X.live,
      b ∈ lv := fun b hb => hperm.symm.subset hb
  have ag : ∀ b ∈ bRd ++ bSub ++ bFo ++ bQ ++ bPt ++ bTl, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) :=
    fun b hb => blk_agree hAt hlo' hk (hsub b (by simp only [List.mem_append] at hb ⊢; tauto))
  have sl := hsl
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ (o + 8 ≤ 0x2c0 ∨ 0x2d8 ≤ o) := by decide
  obtain ⟨hV', hLc', hTr'⟩ := lvParts_keep hlo hae hP hAt (fun b hb => hsub b (by
      simp only [List.mem_append] at hb ⊢; tauto)) hV hLc hTr hk (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2) h2
    hc
  have agS : ∀ b ∈ bSub, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := fun b hb => ag b (by simp [hb])
  obtain ⟨bs1, bs2, hk1, hk2, rfl⟩ := hSb
  refine ⟨h1, h2', h3, ⟨bRd, bs1 ++ bs2, bFo, bQ, bPt, bTl, qc, tc, bV, bS, bR, bF, bA, bG, hOk, hG, hV', hLc', hA,
    hperm, hfr, hhi', hTr', RdAt.agree hRd (sl _ (by decide) (by decide)) (sl _ (by decide) (by decide))
      (sl _ (by decide) (by decide)) (fun b hb => ag b (by simp [hb])), ⟨bs1, bs2, ?_, ?_, rfl⟩,
      ⟨?_, e8.trans hx8⟩, e27.trans r27, ?_, ?_, e22.trans r22, ?_⟩,
    by rw [e9, r9, sl _ (by decide) (by decide)], e18.trans r18,
    (sl _ (by decide) (by decide)).trans w68, hfl, htl,
    ⟨(sl _ (by decide) (by decide)).trans w1c8, (sl _ (by decide) (by decide)).trans w1d8⟩,
    (sl _ (by decide) (by decide)).trans w1b8, (sl _ (by decide) (by decide)).trans w1e0,
    (sl _ (by decide) (by decide)).trans w40, ?_, ?_, hal, hgl⟩
  · refine KVecAtH.agree hk1 ?_ ?_ ?_ fun b hb => agS b (by simp [hb]) <;>
      simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
        X.at_add] <;> exact sl _ (by decide) (by decide)
  · refine KVecAtH.agree hk2 ?_ ?_ ?_ fun b hb => agS b (by simp [hb]) <;>
      simp only [GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
        X.at_add] <;> exact sl _ (by decide) (by decide)
  · rw [sl _ (by decide) (by decide), e24]
    refine BodyAtH.agree hFo (by decide) (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ?_
    simp only [EEl, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he h1 h2 ⊢
    exact ⟨(agree_word h2 (k := 0) (by omega) (by omega) (by omega)).trans he.1,
      (agree_word h2 (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩
  · rw [sl _ (by decide) (by decide)]
    refine BodyAtH.agree hQ (by decide) (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ?_
    simp only [WEl] at he ⊢
    have := agree_word h2 (k := 0) (by omega) (by omega) (by omega)
    simp only [BitVec.add_zero] at this
    exact this.trans he
  · refine EVecAtH.agree hPt ?_ ?_ ?_ fun b hb => ag b (by simp [hb]) <;>
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, X.at_add] <;>
      exact sl _ (by decide) (by decide)
  · rw [sl _ (by decide) (by decide)]
    refine BodyAtH.agree hTl (by decide) (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ?_
    simp only [EEl, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he h1 h2 ⊢
    exact ⟨(agree_word h2 (k := 0) (by omega) (by omega) (by omega)).trans he.1,
      (agree_word h2 (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩
  · unfold RpAt; rw [sl 0x178 (by decide) (by decide), sl 0x298 (by decide) (by decide)]; exact hRp
  · exact ⟨by rw [sl 0x130 (by decide) (by decide), sl 0x240 (by decide) (by decide)]; exact j1,
      by rw [sl 0x138 (by decide) (by decide), sl 0x238 (by decide) (by decide)]; exact j2,
      by rw [sl 0x40 (by decide) (by decide), sl 0x138 (by decide) (by decide)]; exact j3⟩

/-! ## The budget -/

/-- **The terminal budget is within `vsoP`**: `c15P`, every earlier level's `Subspace::new` and `at`s, and the growth
so far, at the final level. -/
theorem a18_budget {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ na ng : Nat} {al : List E} (hOk : LvOk X cfg ℓ)
    (hℓ : ℓ = cfg.folds.length - 1) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hna : na ≤ cfg.folds.sum)
    (hng : ng ≤ 2 * (cfg.folds.length - 1)) :
    c15P X cfg ℓ al + ((prevOf X.logN cfg ℓ).map fun p => subspaceP p.1 p.2).sum + grownP na ng ≤
      vsoP X.logN X.rate X.cs := by
  have hgr := grownP_le hna hng
  obtain ⟨hd, hr, -, hl⟩ := hOk
  have hp := prefix_levels (logN := X.logN) (cs := X.cs) hr ℓ hl
  have hge : c15P X cfg ℓ al + ((prevOf X.logN cfg ℓ).map fun p => subspaceP p.1 p.2).sum ≤
      prefixP X.logN cfg X.cs ℓ +
        levelsP X.logN cfg X.cs ((pairsOf cfg).drop ℓ) ℓ (aBefore cfg ℓ) (prevOf X.logN cfg ℓ) := by
    rw [drop_pairs hr hl]
    simp only [levelsP, eq_true hℓ, ↓reduceIte, c15P, freadsP, hal, finalP]
    omega
  simp only [vsoP, prefixP, baseP, hd, pairsOf] at hp hge ⊢
  linarith

/-- **A glued claim's evaluation within the earlier levels' term**: none for `Ood`; for `Queries`, its level's
`Subspace::new` and `at`s (`GluedFits`). -/
theorem gluedP_le {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al x : List E} {g : Model.GluedClaimRust}
    (hℓ : ℓ = cfg.folds.length - 1) (hG : GluedFits X cfg ℓ al g) :
    gluedP g.weight x ≤ ((prevOf X.logN cfg ℓ).map fun p => subspaceP p.1 p.2).sum := by
  rcases hw : g.weight with pt | ⟨ml, qs, qw⟩
  · simp [gluedP]
  · obtain ⟨k, -, hk, rfl, hq⟩ := hG.2 ml qs qw hw
    have hmem : subspaceP (muOf X.logN cfg k) (cfg.queries.getD k 0) ∈
        (prevOf X.logN cfg ℓ).map fun p => subspaceP p.1 p.2 :=
      List.mem_map.2 ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩, rfl⟩
    have hle := List.le_sum_of_mem hmem
    simp only [gluedP]
    split_ifs
    · refine le_trans ?_ hle
      simp only [subspaceP, ← hq]
      have := Nat.mul_le_mul_right (allocP (GenF.Layouts.K.byteSize * rootsLen (muOf X.logN cfg k)))
        (Nat.min_le_left qs.length qw.length)
      omega
    · exact Nat.zero_le _

/-- **`evaluate`'s stop without room is the call's**: the bound passed is `c15P` and the growth. -/
theorem a18_room {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al x : List E} {gl : List Model.GluedClaimRust}
    {g : Model.GluedClaimRust} (hOk : LvOk X cfg ℓ) (hℓ : ℓ = cfg.folds.length - 1)
    (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hgl : gl.length = 2 * ℓ) (hG : GluedFits X cfg ℓ al g)
    (h : ¬ Room X.env.alloc (X.τ + (c15P X cfg ℓ al + grownP al.length gl.length)) (gluedP g.weight x)) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  have hb := a18_budget (na := al.length) (ng := gl.length) hOk hℓ hal
    (by rw [hal]; have := aBefore_le_sum cfg (ℓ + 1); rw [aBefore_succ hOk.2.2.2] at this; omega) (by omega)
  have := gluedP_le (x := x) hℓ hG
  unfold Room at h ⊢
  omega

/-! ## `evaluate`'s arguments -/

/-- **A suffix of a `Vec<E>` in a block in use is a slice** for any callee at `sp`: `xs.drop k` from the buffer's
`16 k`-th byte, its bytes kept, and below the heap's top where nonempty. -/
theorem eslice_drop_of_evec {env : EnvH} {M : MachineState} {g : LHeap} {lv bs : List Hole} {sp a ptr : Word}
    {k : Nat} {xs : List E} (hb : EVecAtH M a (xs.map Model.limbs) bs)
    (hp : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr) (hat : AllocAt env.alloc M g lv)
    (hsub : ∀ b ∈ bs, b ∈ lv) (hwin : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000)
    (hk : k ≤ xs.length) :
    ESliceH env sp (ptr + BitVec.ofNat 64 (16 * k)) (BitVec.ofNat 64 (xs.length - k)) (xs.drop k) M ∧
      KeptH env lv [] sp (ptr + BitVec.ofNat 64 (16 * k)) (GenF.Layouts.E.byteSize * (xs.drop k).length) ∧
      (xs.drop k = [] ∨
        (ptr + BitVec.ofNat 64 (16 * k)).toNat + GenF.Layouts.E.byteSize * (xs.drop k).length ≤ env.alloc.top) := by
  obtain ⟨cap, ptr', buf, ebs, -, hp', -, hle, hlt, hend, hbuf, heb, hel, rfl⟩ := hb
  rw [hp] at hp'
  subst hp'
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hle hend hbuf hel ⊢
  have hlen : (xs.drop k).length = xs.length - k := by simp
  have hpk : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := toNat_add_ofNat (by omega)
  have hel' : EListAtH M (ptr + BitVec.ofNat 64 (16 * k)) ((xs.drop k).map Model.limbs) := by
    refine ⟨by simp only [List.length_map, hlen, GenF.Layouts.E.byteSize]; rw [hpk]; omega, fun j hj => ?_⟩
    simp only [List.length_map, hlen] at hj heb
    have := (hel (k + j) (by omega) (by rw [heb]; omega)).1
    simp only [GenF.Layouts.E.byteSize, List.getElem_map, List.getElem_drop] at this ⊢
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * k + 16 * j = 16 * (k + j) by omega]
  rw [hlen]
  rcases Nat.eq_zero_or_pos (xs.length - k) with h0 | hpos
  · have e : xs.drop k = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨⟨by rw [e, h0]; rfl, hel', .inl e⟩, by rw [h0]; exact KeptH.zero, .inl e⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  obtain ⟨hb1, hb2, hb3⟩ := allocAt_block hat (hsub b (by simp))
  have hsz := le_alignSize (16 * cap)
  rw [← hbs] at hsz
  refine ⟨⟨by rw [hlen], hel', .inr ⟨by rw [hpk]; omega, inWindow_iff.2 (.inl ⟨by rw [hpk]; omega, by
    simp only [GenF.Layouts.E.byteSize, hlen]; rw [hpk]; omega⟩), .inl (by
    simp only [GenF.Layouts.E.byteSize, hlen]; have := env.layout; have := env.alloc_ok; unfold AllocEnv.Ok at *
    rw [hpk]; omega)⟩⟩, KeptH.of_block (b := b) (hsub b (by simp)) List.not_mem_nil (by rw [hpk]; omega)
    (by simp only [Hole.stop]; rw [hpk]; omega) hb1 (by simp only [Hole.stop]; omega), .inr (by rw [hpk]; omega)⟩

/-- **Claim `j` of `glued`** at `ptr + 80 j`, owning `eb` among `glued`'s blocks, inside `glued`'s buffer `b`. -/
theorem claim_at {M : MachineState} {a ptr : Word} {gl : List Model.GluedClaimRust} {bG : List Hole} {j : Nat}
    (h : VecAtH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH M a gl bG)
    (hp : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr) (hj : j < gl.length) :
    ∃ eb b, GluedClaimAtH M (ptr + BitVec.ofNat 64 (80 * j)) gl[j] eb ∧ (∀ x ∈ eb, x ∈ bG) ∧ b ∈ bG ∧
      b.addr = ptr.toNat ∧ ptr.toNat + 80 * gl.length ≤ b.addr + b.size ∧
      (ptr + BitVec.ofNat 64 (80 * j)).toNat = ptr.toNat + 80 * j := by
  obtain ⟨cap, ptr', buf, ebs, -, hp', -, hle, hlt, hend, hbuf, heb, hel, rfl⟩ := h
  rw [hp] at hp'
  subst hp'
  simp only [GenF.Layouts.GluedClaim.byteSize] at hend hbuf hel
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  have hsz := le_alignSize (80 * cap)
  exact ⟨ebs[j]'(by omega), b, hel j hj (by omega), fun x hx => List.mem_append_right _
    (List.mem_flatten.2 ⟨_, List.getElem_mem _, hx⟩), by simp, hba, by omega, toNat_add_ofNat (by omega)⟩

/-! ## The glued claims' sum, a claim at a time -/

/-- One step of the glued claims' sum. -/
def gstep (pt : List E) (weight : E) (g : Model.GluedClaimRust) : Option E := do
  let value ← g.weight.evaluate (pt.drop g.foldStart)
  pure (weight + g.scalar * value)

theorem fold_step {pt : List E} {gl : List Model.GluedClaimRust} {j : Nat} {gj : Model.GluedClaimRust} {w v : E}
    (hj : j < gl.length) (hg : gl[j] = gj) (hE : gj.weight.evaluate (pt.drop gj.foldStart) = some v) :
    (gl.drop j).foldlM (gstep pt) w = (gl.drop (j + 1)).foldlM (gstep pt) (w + gj.scalar * v) := by
  rw [List.drop_eq_getElem_cons hj, hg, List.foldlM_cons]
  simp [gstep, hE]

theorem fold_none {pt : List E} {gl : List Model.GluedClaimRust} {j : Nat} {gj : Model.GluedClaimRust} {w : E}
    (hj : j < gl.length) (hg : gl[j] = gj) (hE : gj.weight.evaluate (pt.drop gj.foldStart) = none) :
    (gl.drop j).foldlM (gstep pt) w = none := by
  rw [List.drop_eq_getElem_cons hj, hg, List.foldlM_cons]
  simp [gstep, hE]

theorem fail_step {pt : List E} {gl : List Model.GluedClaimRust} {j : Nat} {gj : Model.GluedClaimRust} {v : E}
    (hj : j < gl.length) (hg : gl[j] = gj) (hE : gj.weight.evaluate (pt.drop gj.foldStart) = some v) :
    gluedSumFail pt (gl.drop j) ↔ gluedSumFail pt (gl.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj, hg]
  simp only [gluedSumFail]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd (hE.symm.trans (glued_none_of_fail h)) (by simp)
    · exact h
  · exact fun h => .inr ⟨⟨v, hE⟩, h⟩

theorem fail_none {pt : List E} {gl : List Model.GluedClaimRust} {j : Nat} {gj : Model.GluedClaimRust}
    (hj : j < gl.length) (hg : gl[j] = gj) (hE : gj.weight.evaluate (pt.drop gj.foldStart) = none)
    (hn : ¬ gluedFail gj.weight (pt.drop gj.foldStart)) : ¬ gluedSumFail pt (gl.drop j) := by
  rw [List.drop_eq_getElem_cons hj, hg]
  rintro (h | ⟨⟨v, hv⟩, -⟩)
  · exact hn h
  · exact absurd (hE.symm.trans hv) (by simp)

theorem fail_cons {pt : List E} {gl : List Model.GluedClaimRust} {j : Nat} {gj : Model.GluedClaimRust}
    (hj : j < gl.length) (hg : gl[j] = gj) (hf : gluedFail gj.weight (pt.drop gj.foldStart)) :
    gluedSumFail pt (gl.drop j) := by
  rw [List.drop_eq_getElem_cons hj, hg]
  exact .inl hf

/-- `evaluate`'s frame is a step's: the `Result` slot at `sp + 0x2c0` is in the frame. -/
theorem evalW_step {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.sp + 704#64)
    (hw : HeapW X.env lv [] (SlotOut GenF.Layouts.ResultE.byteSize) regs M a) : StepW X.env lv (X.regs .x2) a := by
  have e := Ctx.at_toNat hlo hhi (o := 704) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH SlotOut at hw
  unfold Ctx.at_ at e
  rw [h2, h10] at hw
  rcases hw with h | h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · simp only [GenF.Layouts.ResultE.byteSize] at h
    exact .inl ⟨by have := X.env.layout; omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **The terminal state after `evaluate`**: its frame is a step's, its `Result` slot the only frame slot it writes,
the allocator back at `lv` within the bound passed. -/
theorem eval_keep {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {tail : List E} {c' : E} {t' : Model.TState} {g h' : LHeap} {lv : List Hole} {r regs r' : Reg → Word}
    {M m1 : MachineState} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hT : TermG X cfg sc ℓ s al rs sub F tail c' (c15P X cfg ℓ al) t' g lv r M)
    (h2r : regs .x2 = X.sp) (h10 : regs .x10 = X.sp + 704#64)
    (hk : ∀ a, ¬ HeapW X.env lv [] (SlotOut GenF.Layouts.ResultE.byteSize) regs M a → m1.getMem a = M.getMem a)
    (hA : AllocAt X.env.alloc m1 h' lv)
    (hpr : PostRel lv [] (X.τ + (c15P X cfg ℓ al + grownP al.length s.glued.length)) 0 lv)
    (hc : m1.code = M.code) (h2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9)
    (e18 : r' .x18 = r .x18) (e22 : r' .x22 = r .x22) (e24 : r' .x24 = r .x24) (e27 : r' .x27 = r .x27) :
    TermG X cfg sc ℓ s al rs sub F tail c' (c15P X cfg ℓ al) t' h' lv r' m1 ∧
      ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x2c0 ∨ 0x2d8 ≤ o) → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hsl : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x2c0 ∨ 0x2d8 ≤ o) → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hs => hk _ fun hw => by
      have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
      have e7 : (X.sp + 704#64).toNat = X.sp.toNat + 704 := toNat_add_ofNat (by omega)
      unfold HeapW MayWriteH SlotOut at hw
      rw [h2r, h10] at hw
      simp only [GenF.Layouts.ResultE.byteSize] at hw
      rcases hw with h | h | h | ⟨h1, h3, -⟩ <;> omega
  obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hAt, -, -, hhg, -⟩, -⟩ := id hT
  have hh := hi_post hAt.1 hhg hA.1 hpr hok.2.1
  exact ⟨termG_keep hP hlo hae hT (fun a ha => hk a fun hw => ha (evalW_step hlo hhi h2r h10 hw)) hA
    (by omega) hsl h2 e8 e9 e18 e22 e24 e27 hc, hsl⟩

/-- **The terminal state after `mul`**, which writes only its own stack. -/
theorem mul_keep {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {tail : List E} {c' : E} {δ : Nat} {t' : Model.TState} {g : LHeap} {lv : List Hole} {r r' : Reg → Word}
    {M m2 : MachineState} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hT : TermG X cfg sc ℓ s al rs sub F tail c' δ t' g lv r M)
    (hk : ∀ a, ¬ StackW X.env X.sp (fun _ => False) a → m2.getMem a = M.getMem a)
    (hc : m2.code = M.code) (h2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9)
    (e18 : r' .x18 = r .x18) (e22 : r' .x22 = r .x22) (e24 : r' .x24 = r .x24) (e27 : r' .x27 = r .x27) :
    TermG X cfg sc ℓ s al rs sub F tail c' δ t' g lv r' m2 ∧
      ∀ o, o + 8 ≤ 0x380 → m2.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hsl : ∀ o, o + 8 ≤ 0x380 → m2.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hk _ fun hw => by
    have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
    rcases hw with h | h
    · omega
    · exact h
  obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hAt, -, -, hhg, -⟩, -⟩ := id hT
  have hA : AllocAt X.env.alloc m2 g lv := allocAt_keep hAt hk fun a ha => by
    rcases ha with h | h
    · exact ⟨by omega, by omega⟩
    · exact h.elim
  refine ⟨termG_keep hP hlo hae hT (fun a ha => hk a fun hw => ha ?_) hA hhg (fun o ho _ => hsl o ho) h2 e8 e9 e18
    e22 e24 e27 hc, hsl⟩
  rcases hw with h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact h.elim

/-- `w + s v` in limbs. -/
theorem limbs_gadd (w x y : E) : Model.limbs (w + x * y) =
    ((Model.limbs w).1 ^^^ (Model.eMul (Model.limbs x) (Model.limbs y)).1,
      (Model.limbs w).2 ^^^ (Model.eMul (Model.limbs x) (Model.limbs y)).2) := by
  rw [Model.eMul_eq, ← Model.eAdd_eq, Model.eAdd]

theorem shl80 (n : Nat) : BitVec.ofNat 64 n <<< 6 + BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (80 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem x23_step (m : Nat) :
    BitVec.ofNat 64 (80 * (m + 1)) + 18446744073709551536#64 = BitVec.ofNat 64 (80 * m) := by
  rw [show 80 * (m + 1) = 80 * m + 80 by omega, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc,
    show (BitVec.ofNat 64 80 + 18446744073709551536#64 : Word) = 0#64 by decide, BitVec.add_zero]

theorem k_zero {k : Nat} (h : BitVec.ofNat 64 (80 * k) = 0#64) (hk : 80 * k < 4294967296) : k = 0 := by
  have h64 : 80 * k < 2 ^ 64 := Nat.lt_of_lt_of_le hk (Nat.le_of_ble_eq_true rfl)
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.zero_mod] at h2
  omega

/-- A hypothesis hidden from the executor's closers, which read the whole context: `a18_body` runs with its facts
stashed, and takes them back in each goal the run leaves. -/
@[irreducible] def Stash (p : Prop) : Prop := p

theorem Stash.mk {p : Prop} (h : p) : Stash p := by unfold Stash; exact h

theorem Stash.out {p : Prop} (h : Stash p) : p := by unfold Stash at h; exact h

/-! ## The loop -/

/-- **The loop's head** (label 1905) with `k + 1` claims left: `TermG` at `c15P`, the sum `w` of the claims before in
`x19`, `x20`, the next claim's address in `x21`, the bytes left `80 (k + 1)` in `x23`; the rest the sum of the claims
left from `w`, then the residual. -/
def I18 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' : E)
    (t' : Model.TState) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ w g lv, TermG X cfg sc ℓ s al rs sub F tail c' (c15P X cfg ℓ al) t' g lv r M ∧ k < s.glued.length ∧
    EReg r .x19 .x20 w ∧ r .x21 = M.getMem (X.at_ 0x280) + BitVec.ofNat 64 (80 * (s.glued.length - (k + 1))) ∧
    r .x23 = BitVec.ofNat 64 (80 * (k + 1)) ∧
    Rest X (do
      let weight ← Model.TM.ofOption ((s.glued.drop (s.glued.length - (k + 1))).foldlM (gstep (al ++ tail)) w)
      residualRest (X.logN - al.length) F.folded tail c' weight) t' ∧
    PRest X (fun _ => gluedSumFail (al ++ tail) (s.glued.drop (s.glued.length - (k + 1)))) t'

set_option maxHeartbeats 350000 in -- one executor run: `evaluate`'s and `mul`'s calls, the back edge and the exit
set_option rv_sym.heap true in
theorem a18_body {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {tail : List E} {c' : E}
    {t' : Model.TState} {k : Nat} (hH : Hyp env p i L n need X Q ret top)
    (kb : ∀ k', k' < k → ∀ r M, I18 X cfg sc ℓ s al rs sub F tail c' t' k' r M → AtV p i Q ret top rest 3810 r M)
    (k16 : ∀ w r M, C16At X cfg sc ℓ s al rs sub F tail c' w t' r M → AtV p i Q ret top rest 3858 r M)
    (kT : ∀ r M, T1999 X r M → AtV p i Q ret top rest 3998 r M)
    {r : Reg → Word} {M : MachineState} (hI : I18 X cfg sc ℓ s al rs sub F tail c' t' k r M) :
    AtV p i Q ret top rest 3810 r M := by
  obtain ⟨hXe, Fx, hE, hS⟩ := hH
  subst hXe
  obtain ⟨w, g, lv, hT, hk, ⟨e19, e20⟩, e21, e23, hRest, hPRest⟩ := hI
  obtain ⟨-, -, hℓ, ⟨bRd, bSub, bFo, bQ, bPt, bTl, qc, tc, bV, bS, bR, bF, bA, bG, hOk, hG, hV, hLc, hAt, hperm,
    hfr, hhi, hTr, -, -, -, -, -, hPt, -⟩, r9, r18, -, -, htl, -, -, -, -, -, -, hal, hgl⟩ := id hT
  have hFr := hV.1
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  obtain ⟨j, hj⟩ : ∃ j, j = s.glued.length - (k + 1) := ⟨_, rfl⟩
  rw [← hj] at e21 hRest hPRest
  have hjl : j < s.glued.length := by omega
  obtain ⟨gj, hgj⟩ : ∃ gj, s.glued[j] = gj := ⟨_, rfl⟩
  have hGl := Fx.hGl gj.weight ((al ++ tail).drop gj.foldStart) lv []
    (X.τ + (c15P X cfg ℓ al + grownP al.length s.glued.length))
  have hMul := Fx.hMul
  -- the claim at `c`, its scalar and `fold_start`, in `glued`'s buffer `b`
  obtain ⟨-, -, -, hlG, -, -⟩ := hLc
  obtain ⟨eb, b, hGc, hebG, hbG, hba, hbend, hct⟩ :=
    claim_at (ptr := M.getMem (X.at_ 640)) hlG (by rw [X.at_add]; rfl) hjl
  obtain ⟨c, hc⟩ : ∃ c, M.getMem (X.at_ 640) + BitVec.ofNat 64 (80 * j) = c := ⟨_, rfl⟩
  rw [hc] at hGc hct e21
  rw [hgj] at hGc
  obtain ⟨hGw, ⟨hs0, hs1⟩, hfs64, hfs⟩ := hGc
  simp only [GenF.Layouts.GluedClaim.weight, GenF.Layouts.GluedClaim.scalar, GenF.Layouts.GluedClaim.fold_start,
    GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at hGw hs0 hs1 hfs
  rw [BitVec.add_assoc, show (BitVec.ofNat 64 56 + BitVec.ofNat 64 8 : Word) = 64#64 from rfl] at hs1
  have hbl : b ∈ lv := hperm.symm.subset (by simp [hbG])
  obtain ⟨hb1, hb2, hb3⟩ := allocAt_block hAt hbl
  have hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000 := ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
  have hWM : WindowsH X.env top M := hW.after hcode
  have ec : ∀ o, o ≤ 80 → (c + BitVec.ofNat 64 o).toNat = c.toNat + o := fun o ho => toNat_add_ofNat (by omega)
  have e56 := ec 56 (by omega)
  have e64 := ec 64 (by omega)
  have e72 := ec 72 (by omega)
  have e704 : (X.sp + 704#64).toNat = X.sp.toNat + 704 := toNat_add_ofNat (by omega)
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  -- the point's suffix from `fold_start`
  have hfsl : gj.foldStart ≤ al.length := (hG gj (hgj ▸ List.getElem_mem hjl)).1
  have hsum := foldsSum_le hOk
  have hab : al.length ≤ X.logN := by
    have := aBefore_le_sum cfg (ℓ + 1); rw [aBefore_succ hOk.2.2.2] at this; omega
  have hptl : (al ++ tail).length = X.logN := by simp only [List.length_append]; omega
  have hsh : M.getMem (c + 72#64) <<< 4 = BitVec.ofNat 64 (16 * gj.foldStart) := by
    rw [hfs]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfs64, Nat.shiftLeft_eq]
    omega
  have hsub13 : BitVec.ofNat 64 (al ++ tail).length - M.getMem (c + 72#64) =
      BitVec.ofNat 64 (List.drop gj.foldStart (al ++ tail)).length := by
    rw [hfs, List.length_drop]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hptl]
    simp only [Nat.reducePow]
    omega
  obtain ⟨hES, hKS, hTS⟩ := eslice_drop_of_evec (env := X.env) (sp := X.sp) (ptr := M.getMem (X.at_ 688)) hPt
    (by rw [X.at_add]; rfl) hAt (fun b hb => hperm.symm.subset (by simp [hb])) hwin (k := gj.foldStart) (by omega)
  have hR := And.intro h2 (And.intro r9 (And.intro r18 (And.intro e19 (And.intro e20 (And.intro e21 e23)))))
  have stash := Stash.mk (And.intro kb <| And.intro k16 <| And.intro kT <| And.intro hE <| And.intro hS <|
    And.intro hT <| And.intro hk <| And.intro e19 <| And.intro e20 <| And.intro e23 <| And.intro hOk <|
    And.intro hG <| And.intro hV <| And.intro hAt <| And.intro hperm <| And.intro hfr <| And.intro hhi <|
    And.intro hTr <| And.intro hPt <| And.intro r9 <| And.intro r18 <| And.intro htl <| And.intro hal <|
    And.intro hgl <| And.intro hFr <| And.intro hP <| And.intro hlo <| And.intro hhi2 <| And.intro hPRest <|
    And.intro hRest <| And.intro hj <| And.intro hgj <| And.intro hlG <| And.intro hebG <| And.intro hbG <|
    And.intro hba <| And.intro hbend <| And.intro e21 <| And.intro hct <| And.intro hc <| And.intro hs1 <|
    And.intro hfs64 <| And.intro hfs <| And.intro hGw <| And.intro hs0 <| And.intro hbl <| And.intro hb1 <|
    And.intro hb2 <| And.intro hb3 <| And.intro hwin <| And.intro ec <| And.intro e56 <| And.intro e64 <|
    And.intro e72 <| And.intro e704 <| And.intro hl <| And.intro hok <| And.intro hfsl <| And.intro hsum <|
    And.intro hab <| And.intro hptl <| And.intro hsh <| And.intro hsub13 <| And.intro hES <| And.intro hKS <| hTS)
  clear kb k16 kT hE hS hT hk e19 e20 e23 hOk hG hV hAt hperm hfr hhi hTr hPt r9 r18 htl hal hgl hFr hP hlo hhi2
    hPRest hRest hj hgj hlG hebG hbG hba hbend e21 hct hc hs1 hfs64 hfs hGw hs0 hbl hb1 hb2 hb3 hwin ec e56 e64 e72
    e704 hl hok hfsl hsum hab hptl hsh hsub13 hES hKS hTS
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3810, 3858, 3998, 4172] with [hL] using [hGl, hMul]
  all_goals obtain ⟨kb, k16, kT, hE, hS, hT, hk, e19, e20, e23, hOk, hG, hV, hAt, hperm, hfr, hhi, hTr, hPt, r9, r18,
    htl, hal, hgl, hFr, hP, hlo, hhi2, hPRest, hRest, hj, hgj, hlG, hebG, hbG, hba, hbend, e21, hct, hcd, hs1, hfs64,
    hfs, hGw, hs0, hbl, hb1, hb2, hb3, hwin, ec, e56, e64, e72, e704, hl, hok, hfsl, hsum, hab, hptl, hsh, hsub13,
    hES, hKS, hTS⟩ := stash.out
  · exact hWM.heap (by rw [e72]; omega) (by rw [e72]; omega)
  · rw [e72]; omega
  · rw [hfs] at hc; simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hc; omega
  · exact hWM.heap (by rw [e56]; omega) (by rw [e56]; omega)
  · rw [e56]; omega
  · exact hWM.heap (by rw [e64]; omega) (by rw [e64]; omega)
  · rw [e64]; omega
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · left; rw [e704]; simp only [GenF.Layouts.ResultE.byteSize]; omega
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; omega
  · simp only [GenF.Layouts.GluedWeight.byteSize]
    refine .inr ⟨inWindow_iff.2 (.inl ⟨?_, ?_⟩), .inl ?_⟩ <;> (try simp only [BitVec.toNat_ofNat, Nat.reducePow]) <;>
      omega
  · exact KeptH.of_block (b := b) hbl List.not_mem_nil (by omega)
      (by simp only [Hole.stop, GenF.Layouts.GluedWeight.byteSize]; omega) hb1 (by simp only [Hole.stop]; omega)
  · exact ⟨eb, hGw, fun x hx => ⟨hperm.symm.subset (by simp [hebG x hx]),
      allocAt_block hAt (hperm.symm.subset (by simp [hebG x hx]))⟩⟩
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact hsub13
  · rw [hsh]; exact hES.2.1.1
  · rw [hsh]; exact hES.2.1.2
  · rw [hsh]; exact hES.2.2
  · rw [hsh]; exact hKS
  · right; rw [e704]; simp only [GenF.Layouts.GluedWeight.byteSize]; omega
  · rw [hsh]
    rcases hTS with h | h
    · exact .inl h
    · right; unfold Rv64mc.Spec.Transcript.Apart; right; rw [e704]; omega
  · exact ⟨g, hAt, by simp, hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    rcases hs with hr | hf
    · exact hS fr st r' m' ⟨h10, .inl (a18_room hOk hℓ hal hgl (hG gj (hgj ▸ List.getElem_mem hjl)) hr)⟩ ha
    · exact hS fr st r' m' ⟨h10, .inr (hPRest.2 (fail_cons hjl hgj hf))⟩ ha
  · -- `evaluate`'s `Err`: to label 1999
    obtain ⟨h', live', hA1, hpr, rfl, hev⟩ := hret1_16
    rcases hEv : gj.weight.evaluate ((al ++ tail).drop gj.foldStart) with _ | v <;> rw [hEv] at hev
    · have hw : ErrWordOk m1 (X.sp + 712#64) := by
        have := hev.2.1
        simp only [BitVec.add_assoc, GenF.Layouts.ResultE.Err.f0] at this
        exact this
      refine kT _ _ ⟨cfg, sc, ℓ, s, al, rs, sub, F, tail, c', _, t', term_of (eval_keep hP hlo hhi2 Fx.hae hT
        (by rfl) (by rfl) hret1_14 hA1 hpr hret1_17 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
        ((Tactic.rf_get_x9 ..).trans r9.symm) ((Tactic.rf_get_x18 ..).trans r18.symm) (Tactic.rf_get_x22 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x27 ..)).1 le_rfl, ⟨fun h => absurd h (ErrWordOk.ne_ok hw),
        fun _ => by rw [hRest, fold_none hjl hgj hEv]; rfl,
        fun _ hf => fail_none hjl hgj hEv hev.2.2 (hPRest.1 hf)⟩, ?_, Tactic.rf_get_x21 ..⟩
      have sl := (eval_keep hP hlo hhi2 Fx.hae hT (by rfl) (by rfl) hret1_14 hA1 hpr hret1_17 (r' := r)
        h2 rfl rfl rfl rfl rfl rfl).2
      exact (Tactic.rf_get_x23 ..).trans ((sl 0x120 (by omega) (by omega)).trans hV.2.1.2.2)
    · exact absurd hev.1 (by simpa using hc)
  · -- the back edge
    obtain ⟨h', live', hA1, hpr, rfl, hev⟩ := hret1_16
    rcases hEv : gj.weight.evaluate ((al ++ tail).drop gj.foldStart) with _ | v <;> rw [hEv] at hev
    · have := hc_2.symm.trans hev.1
      simp [GenF.Layouts.ResultE.Err.tag] at this
    have hv1 : m1.getMem (X.sp + 712#64) = (Model.limbs v).1 := by
      have := hev.2.1
      simp only [BitVec.add_assoc, GenF.Layouts.ResultE.Ok.f0] at this
      exact this
    have hv2 : m1.getMem (X.sp + 720#64) = (Model.limbs v).2 := by
      have := hev.2.2
      simp only [BitVec.add_assoc, GenF.Layouts.ResultE.Ok.f0] at this
      exact this
    obtain ⟨hT1, sl1⟩ := eval_keep hP hlo hhi2 Fx.hae hT (by rfl) (by rfl) hret1_14 hA1 hpr hret1_17 hret1_1 hret1_2
      (hret1_3.trans r9.symm) (hret1_4.trans r18.symm) hret1_8 hret1_10 hret1_13
    have sl2 := (mul_keep (r' := r1) hP hlo hhi2 Fx.hae hT1 hret2_14 hret2_18 hret1_1 rfl rfl rfl rfl rfl rfl).2
    have hE1 : (Model.eMul (M.getMem (c + 56#64), M.getMem (c + 64#64))
        (m1.getMem (X.sp + 712#64), m1.getMem (X.sp + 720#64))).1 ^^^ (Model.limbs w).1 =
        (Model.limbs (w + gj.scalar * v)).1 := by
      rw [hs0, hs1, hv1, hv2, limbs_gadd, BitVec.xor_comm]
    have hE2 : (Model.eMul (M.getMem (c + 56#64), M.getMem (c + 64#64))
        (m1.getMem (X.sp + 712#64), m1.getMem (X.sp + 720#64))).2 ^^^ (Model.limbs w).2 =
        (Model.limbs (w + gj.scalar * v)).2 := by
      rw [hs0, hs1, hv1, hv2, limbs_gadd, BitVec.xor_comm]
    have h80 : 80 * s.glued.length < 2 ^ 32 := by have := hwin.2; omega
    have hRest' := hRest
    rw [fold_step hjl hgj hEv] at hRest'
    have hPRest' := hPRest.trans (fail_step hjl hgj hEv)
    rw [x23_step k] at hc
    rcases k with _ | k'
    · exact absurd rfl hc
    have hj1 : j + 1 = s.glued.length - (k' + 1) := by omega
    rw [hj1] at hRest' hPRest'
    refine kb k' (by omega) _ _ ⟨w + gj.scalar * v, h', live',
        (mul_keep hP hlo hhi2 Fx.hae hT1 hret2_14 hret2_18 (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x8 ..).trans hret1_2.symm) ((Tactic.rf_get_x9 ..).trans hret1_3.symm)
      ((Tactic.rf_get_x18 ..).trans hret1_4.symm) ((Tactic.rf_get_x22 ..).trans hret1_8.symm)
      ((Tactic.rf_get_x24 ..).trans hret1_10.symm) ((Tactic.rf_get_x27 ..).trans hret1_13.symm)).1, by omega,
      ⟨(Tactic.rf_get_x19 ..).trans hE1, (Tactic.rf_get_x20 ..).trans hE2⟩, ?_, ?_, hRest', hPRest'⟩
    · refine (Tactic.rf_get_x21 ..).trans ?_
      rw [sl2 0x280 (by omega), sl1 0x280 (by omega) (by omega), ← hcd, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
        show 80 * j + 80 = 80 * (s.glued.length - (k' + 1)) by omega]
    · exact (Tactic.rf_get_x23 ..).trans (x23_step _)
  · -- the exit
    obtain ⟨h', live', hA1, hpr, rfl, hev⟩ := hret1_16
    rcases hEv : gj.weight.evaluate ((al ++ tail).drop gj.foldStart) with _ | v <;> rw [hEv] at hev
    · have := hc_2.symm.trans hev.1
      simp [GenF.Layouts.ResultE.Err.tag] at this
    have hv1 : m1.getMem (X.sp + 712#64) = (Model.limbs v).1 := by
      have := hev.2.1
      simp only [BitVec.add_assoc, GenF.Layouts.ResultE.Ok.f0] at this
      exact this
    have hv2 : m1.getMem (X.sp + 720#64) = (Model.limbs v).2 := by
      have := hev.2.2
      simp only [BitVec.add_assoc, GenF.Layouts.ResultE.Ok.f0] at this
      exact this
    obtain ⟨hT1, sl1⟩ := eval_keep hP hlo hhi2 Fx.hae hT (by rfl) (by rfl) hret1_14 hA1 hpr hret1_17 hret1_1 hret1_2
      (hret1_3.trans r9.symm) (hret1_4.trans r18.symm) hret1_8 hret1_10 hret1_13
    have sl2 := (mul_keep (r' := r1) hP hlo hhi2 Fx.hae hT1 hret2_14 hret2_18 hret1_1 rfl rfl rfl rfl rfl rfl).2
    have hE1 : (Model.eMul (M.getMem (c + 56#64), M.getMem (c + 64#64))
        (m1.getMem (X.sp + 712#64), m1.getMem (X.sp + 720#64))).1 ^^^ (Model.limbs w).1 =
        (Model.limbs (w + gj.scalar * v)).1 := by
      rw [hs0, hs1, hv1, hv2, limbs_gadd, BitVec.xor_comm]
    have hE2 : (Model.eMul (M.getMem (c + 56#64), M.getMem (c + 64#64))
        (m1.getMem (X.sp + 712#64), m1.getMem (X.sp + 720#64))).2 ^^^ (Model.limbs w).2 =
        (Model.limbs (w + gj.scalar * v)).2 := by
      rw [hs0, hs1, hv1, hv2, limbs_gadd, BitVec.xor_comm]
    have h80 : 80 * s.glued.length < 2 ^ 32 := by have := hwin.2; omega
    have hRest' := hRest
    rw [fold_step hjl hgj hEv] at hRest'
    have hPRest' := hPRest.trans (fail_step hjl hgj hEv)
    rw [x23_step k] at hc
    have hk0 := k_zero hc (by omega)
    have hj1 : j + 1 = s.glued.length := by omega
    rw [hj1, List.drop_length] at hRest' hPRest'
    exact k16 (w + gj.scalar * v) _ _ ⟨term_of (mul_keep hP hlo hhi2 Fx.hae hT1 hret2_14 hret2_18 (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x8 ..).trans hret1_2.symm) ((Tactic.rf_get_x9 ..).trans hret1_3.symm)
      ((Tactic.rf_get_x18 ..).trans hret1_4.symm) ((Tactic.rf_get_x22 ..).trans hret1_8.symm)
      ((Tactic.rf_get_x24 ..).trans hret1_10.symm) ((Tactic.rf_get_x27 ..).trans hret1_13.symm)).1
      (Nat.le_add_right _ _), ⟨(Tactic.rf_get_x19 ..).trans hE1, (Tactic.rf_get_x20 ..).trans hE2⟩, hRest', hPRest'⟩

set_option rv_sym.heap true in
theorem a18_proof : A18Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s al rs sub F tail c' w0 hH k16 k1 k2 t' r M hC
  have kT : ∀ r M, T1999 X r M → AtV p i Q ret top rest 3998 r M := fun r M h => tail1999_ok hH k1 k2 h
  have hloop : ∀ k r M, I18 X cfg sc ℓ s al rs sub F tail c' t' k r M → AtV p i Q ret top rest 3810 r M := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      exact fun r M hI => a18_body hH (fun k' hk' r M h => ih k' hk' r M h) (fun w r M h => k16 w t' r M h) kT hI
  obtain ⟨hT0, ⟨e19, e20⟩, hRest, hPRest⟩ := hC
  obtain ⟨g, lv, hT⟩ := termG_of hT0
  obtain ⟨hXe, Fx, hE, -⟩ := id hH
  subst hXe
  obtain ⟨-, -, -, ⟨bRd, bSub, bFo, bQ, bPt, bTl, qc, tc, bV, bS, bR, bF, bA, bG, -, -, hV, hLc, hAt, -, -, hhi,
    -⟩, -⟩ := id hT
  have h2 : r .x2 = X.sp := hV.1.1
  have hp := Fx.hp
  have hL := Fx.hL
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := Fx.win.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  obtain ⟨-, -, -, hlG, -, -⟩ := hLc
  obtain ⟨cap, ptr, buf, ebs, -, -, hlen, hlc, hcap, -⟩ := hlG
  have hlen' : M.getMem (X.at_ 0x288) = BitVec.ofNat 64 s.glued.length := by rw [← hlen, X.at_add]; rfl
  have hcode : M.code = X.m.code := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have F0 : PFx X.env p i L n X.sp M := fxD Fx hx2 hcode
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hal := Fx.al
  have hR := And.intro h2 (And.intro e19 e20)
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3810, 3858]
  · -- no claims
    have h0 : s.glued.length = 0 := by
      have := congrArg BitVec.toNat (hlen'.symm.trans hc)
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hnil := List.eq_nil_of_length_eq_zero h0
    rw [hnil] at hRest hPRest
    exact k16 w0 t' _ _ ⟨term_of (termG_keep hP hlo Fx.hae hT (fun _ _ => rfl) hAt hhi (fun _ _ _ => rfl)
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x27 ..) rfl) (Nat.le_add_right _ _),
      ⟨(Tactic.rf_get_x19 ..), (Tactic.rf_get_x20 ..)⟩, hRest, hPRest⟩
  · -- the loop's head with all the claims left
    have hne : s.glued.length ≠ 0 := by
      intro h0; apply hc; exact hlen'.trans (by rw [h0])
    have key : ∀ x : Word, x = BitVec.ofNat 64 s.glued.length →
        x <<< 6 + x <<< 4 = BitVec.ofNat 64 (80 * (s.glued.length - 1 + 1)) := by
      rintro _ rfl; rw [Nat.sub_add_cancel (by omega)]; exact shl80 _
    have h0 : s.glued.length - (s.glued.length - 1 + 1) = 0 := by omega
    refine hloop (s.glued.length - 1) _ _ ⟨w0, g, lv, termG_keep hP hlo Fx.hae hT (fun _ _ => rfl) hAt hhi
      (fun _ _ _ => rfl) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x27 ..) rfl, by omega,
      ⟨(Tactic.rf_get_x19 ..), (Tactic.rf_get_x20 ..)⟩, ?_, (Tactic.rf_get_x23 ..).trans (key _ hlen'), ?_, ?_⟩
    · rw [h0]; exact (Tactic.rf_get_x21 ..).trans (BitVec.add_zero _).symm
    · rw [h0, List.drop_zero]; exact hRest
    · rw [h0, List.drop_zero]; exact hPRest

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a18_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a18_proof

end Rv64mc.ProofF.Whir.StackedOpening
