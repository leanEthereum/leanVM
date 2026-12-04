import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17s
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA18

/-!
# A17's exits: `sumcheck`'s `Err` (1944) and unchecked (1961) to `D1`, `D2`

`e1944_ok` runs from label 1944 (`E1944`): the equalities freed, the `Err` word loaded at 1957, the words freed where
unchecked (2027 to 2038), then the queries (PA18's `frQ_ok`) to `D1` or `D2`. `u1961_ok` runs from label 1961
(`U1961`): `tail` freed with the result `Ok` (`-1`), the words and the queries freed, to `D1` or `D2`.
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)
open _root_.Rv64mc.ProofF.StackedOpening (St Mid Keep ContK blocks blkS blkJ vecBlocks vecBlocks_zero heap_step
  frame_step static_used used_win used_al used_code list_toNat get_step block_in slot_win slot_eq)

local notation "PFx" => _root_.Rv64mc.ProofF.StackedOpening.Fx

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Nat} {sp : Word} {M0 : MachineState}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {fin : List Hole} {v8 v9 v22 : Word}

set_option rv_sym.heap true in
/-- **Labels 1944 to 1960**: the equalities (capacity in `0x2a8`, pointer in `x9`) freed, the `Err` word loaded from
`0xc8` into `x9`; to 2027 where unchecked (`x19 = 0`), else to 2039. -/
theorem frO_ok (F : PFx env p i L n sp M0) {rm : List Hole} {v18 v19 v20 v24 v26 v27 : Word} {r : Reg → Word}
    {M : MachineState}
    (hk0 : ContK p i Q ret top rest 4054 (Mid env sp M0 fin v8 (M0.getMem (sp + 0xc8#64)) v22 rm)
      (fun r' => r' .x18 = v18 ∧ r' .x20 = v20 ∧ r' .x24 = v24 ∧ r' .x26 = v26 ∧ r' .x27 = v27 ∧
        v19 = 0#64) rm M)
    (hk1 : ContK p i Q ret top rest 4078 (Mid env sp M0 fin v8 (M0.getMem (sp + 0xc8#64)) v22 rm)
      (fun r' => r' .x18 = v18 ∧ r' .x24 = v24 ∧ r' .x26 = v26 ∧ r' .x27 = v27 ∧ v19 ≠ 0#64) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (vecBlocks (M0.getMem (sp + 0x2a8#64)) v9
      (M0.getMem (sp + 0x2a8#64) <<< 4 + M0.getMem (sp + 0x2a8#64) <<< 3) ++ rm) r M)
    (h18 : r .x18 = v18) (h19 : r .x19 = v19) (h20 : r .x20 = v20) (h24 : r .x24 = v24) (h26 : r .x26 = v26)
    (h27 : r .x27 = v27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3888, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9, h22, hH⟩ := hI
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hfr := F.frame
  have hD := F.hD lv ⟨v9.toNat, alignSize (M0.getMem (sp + 0x2a8#64) <<< 4 + M0.getMem (sp + 0x2a8#64) <<< 3).toNat⟩
  have es : ∀ x : Word, x.toNat + 8 ≤ 0x380 → M.getMem (sp + x) = M0.getMem (sp + x) := fun x hx => by
    have := slot_eq hf F.frame (by omega) (o := x.toNat) hx; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hR := And.intro h2 (And.intro h23 (And.intro h8 (And.intro h9 (And.intro h22 (And.intro h18
    (And.intro h19 (And.intro h20 (And.intro h24 (And.intro h26 h27)))))))))
  rv_introT hR
  rv_symT hp stop [4054, 4078] with [hL, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room, F.frame]
    using [hD]
  all_goals try first
    | exact slot_win F (by omega)
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact list_toNat
  all_goals (try simp (disch := decide) only [es] at hc)
  all_goals (try simp (disch := decide) only [es] at hc_1)
  all_goals (try simp (disch := decide) only [es])
  · exact hk0 _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by
      simpa [vecBlocks, ‹M0.getMem (sp + 0x2a8#64) = 0#64›] using hH⟩ ⟨rfl, rfl, rfl, rfl, rfl, ‹_›⟩
      fun _ _ _ _ _ => rfl
  · exact hk1 _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by
      simpa [vecBlocks, ‹M0.getMem (sp + 0x2a8#64) = 0#64›] using hH⟩ ⟨rfl, rfl, rfl, rfl, ‹_›⟩
      fun _ _ _ _ _ => rfl
  · exact hin _ (by simp [vecBlocks, ‹¬M0.getMem (sp + 0x2a8#64) = 0#64›])
  all_goals
    have hb : vecBlocks (M0.getMem (sp + 0x2a8#64)) v9
        (M0.getMem (sp + 0x2a8#64) <<< 4 + M0.getMem (sp + 0x2a8#64) <<< 3) ++ rm =
        ⟨v9.toNat, alignSize (M0.getMem (sp + 0x2a8#64) <<< 4 + M0.getMem (sp + 0x2a8#64) <<< 3).toNat⟩ :: rm := by
      simp [vecBlocks, ‹¬M0.getMem (sp + 0x2a8#64) = 0#64›]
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
  · exact hk0 _ _ ⟨⟨rfl, rfl, hf', static_used hret1_15, hcd⟩, rfl, rfl, rfl, hM⟩
      ⟨rfl, rfl, rfl, rfl, rfl, ‹_›⟩ hK
  · exact hk1 _ _ ⟨⟨rfl, rfl, hf', static_used hret1_15, hcd⟩, rfl, rfl, rfl, hM⟩
      ⟨rfl, rfl, rfl, rfl, ‹_›⟩ hK

set_option rv_sym.heap true in
/-- **Labels 2027 to 2038**: the words (capacity in `0x1e8`, pointer in `x20`) freed; to 2039. -/
theorem frW_ok (F : PFx env p i L n sp M0) {rm : List Hole} {v18 v20 v24 v26 v27 : Word} {r : Reg → Word}
    {M : MachineState}
    (hk : ContK p i Q ret top rest 4078 (Mid env sp M0 fin v8 v9 v22 rm)
      (fun r' => r' .x18 = v18 ∧ r' .x24 = v24 ∧ r' .x26 = v26 ∧ r' .x27 = v27) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22
      (vecBlocks (M0.getMem (sp + 0x1e8#64)) v20 (M0.getMem (sp + 0x1e8#64) <<< 4) ++ rm) r M)
    (h18 : r .x18 = v18) (h20 : r .x20 = v20) (h24 : r .x24 = v24) (h26 : r .x26 = v26) (h27 : r .x27 = v27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 4054, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9, h22, hH⟩ := hI
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hfr := F.frame
  have hD := F.hD lv ⟨v20.toNat, alignSize (M0.getMem (sp + 0x1e8#64) <<< 4).toNat⟩
  have es : ∀ x : Word, x.toNat + 8 ≤ 0x380 → M.getMem (sp + x) = M0.getMem (sp + x) := fun x hx => by
    have := slot_eq hf F.frame (by omega) (o := x.toNat) hx; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hR := And.intro h2 (And.intro h23 (And.intro h8 (And.intro h9 (And.intro h22 (And.intro h18
    (And.intro h20 (And.intro h24 (And.intro h26 h27))))))))
  rv_introT hR
  rv_symT hp stop [4078] with [hL, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room, F.frame]
    using [hD]
  all_goals try first
    | exact slot_win F (by omega)
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact list_toNat
  all_goals simp (disch := decide) only [es] at hc
  all_goals (try simp (disch := decide) only [es])
  · exact hk _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by
      simpa [vecBlocks, ‹M0.getMem (sp + 0x1e8#64) = 0#64›] using hH⟩ ⟨rfl, rfl, rfl, rfl⟩
      fun _ _ _ _ _ => rfl
  · exact hin _ (by simp [vecBlocks, ‹¬M0.getMem (sp + 0x1e8#64) = 0#64›])
  · have hb : vecBlocks (M0.getMem (sp + 0x1e8#64)) v20 (M0.getMem (sp + 0x1e8#64) <<< 4) ++ rm =
        ⟨v20.toNat, alignSize (M0.getMem (sp + 0x1e8#64) <<< 4).toNat⟩ :: rm := by
      simp [vecBlocks, ‹¬M0.getMem (sp + 0x1e8#64) = 0#64›]
    rw [hb] at hnd hin hdf
    refine hk _ _ ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
      by rw [MachineState.code_setMem, hret1_18, hcode]⟩, rfl, rfl, rfl,
      heap_step F.used hnd hin hdf hret1_17 hret1_16⟩ ⟨rfl, rfl, rfl, rfl⟩ fun B hB a h1 h2 => ?_
    have hBl := hin B (List.mem_cons_of_mem _ hB)
    obtain ⟨hBb, hBt, -⟩ := block_in hat hBl
    exact get_step hret1_14 hBl (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hB)) h1 h2 hBt hBb

set_option rv_sym.heap true in
/-- **Labels 2015 to 2026**: `tail` (capacity `x22`, pointer `x21`) freed, `x9` takes `x8`; unchecked (`x19 = 0`), to
2027 (`frTail_ok` with `x19 = 0`). -/
theorem frTail0_ok (F : PFx env p i L n sp M0) {rm : List Hole} {v18 v20 v21 v24 v26 v27 : Word} {r : Reg → Word}
    {M : MachineState}
    (hk : ContK p i Q ret top rest 4054 (Mid env sp M0 fin v8 v8 v22 rm)
      (fun r' => r' .x18 = v18 ∧ r' .x20 = v20 ∧ r' .x24 = v24 ∧ r' .x26 = v26 ∧ r' .x27 = v27) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (vecBlocks v22 v21 (v22 <<< 4) ++ rm) r M) (h18 : r .x18 = v18)
    (h20 : r .x20 = v20) (h21 : r .x21 = v21) (h24 : r .x24 = v24) (h26 : r .x26 = v26) (h27 : r .x27 = v27)
    (h19 : r .x19 = 0#64) :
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
    (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h18 h20)))))))))
  rv_introT hR
  rv_symT hp stop [4054, 4078] with [hL, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room, F.frame]
    using [hD]
  all_goals try first
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact list_toNat
    | exact absurd h19 ‹¬r .x19 = 0#64›
    | exact hin _ (by simp [vecBlocks, ‹¬v22 = 0#64›])
  · refine hk _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by
      simpa [vecBlocks, ‹v22 = 0#64›] using hH⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ _ _ _ _ => rfl
  · have hb : vecBlocks v22 v21 (v22 <<< 4) ++ rm = ⟨v21.toNat, alignSize (v22 <<< 4).toNat⟩ :: rm := by
      simp [vecBlocks, ‹¬v22 = 0#64›]
    rw [hb] at hnd hin hdf
    refine hk _ _ ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
      by rw [MachineState.code_setMem, hret1_18, hcode]⟩, rfl, rfl, rfl,
      heap_step F.used hnd hin hdf hret1_17 hret1_16⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ fun B hB a h1 h2 => ?_
    have hBl := hin B (List.mem_cons_of_mem _ hB)
    obtain ⟨hBb, hBt, -⟩ := block_in hat hBl
    exact get_step hret1_14 hBl (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hB)) h1 h2 hBt hBb

/-- **Labels 1961 to 1963**: `x8` the result `Ok` (`-1`), `tail`'s pointer loaded from `0xc8` into `x21`; to 2015. -/
theorem u3922_ok (F : PFx env p i L n sp M0) {rm : List Hole} {r : Reg → Word} {M : MachineState}
    (hk : ContK p i Q ret top rest 4030 (Mid env sp M0 fin 0xffffffffffffffff#64 v9 v22 rm)
      (fun r' => r' .x21 = M0.getMem (sp + 0xc8#64) ∧ r' .x18 = r .x18 ∧ r' .x19 = r .x19 ∧ r' .x20 = r .x20 ∧
        r' .x24 = r .x24 ∧ r' .x26 = r .x26 ∧ r' .x27 = r .x27) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 rm r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3922, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9, h22, hH⟩ := hI
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hfr := F.frame
  have hroom := F.room
  have es : ∀ x : Word, x.toNat + 8 ≤ 0x380 → M.getMem (sp + x) = M0.getMem (sp + x) := fun x hx => by
    have := slot_eq hf F.frame (by omega) (o := x.toNat) hx; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hR := And.intro h2 (And.intro h23 (And.intro h9 h22))
  rv_introT hR
  rv_symT hp stop [4030] with [hL, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room, F.frame]
  all_goals try exact slot_win F (by omega)
  exact hk _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, hH⟩
    ⟨es _ (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
    fun _ _ _ _ _ => rfl

/-- The blocks freed after the queries on the way to `D1`, `D2`: `folded` (pointer `v24`), the subspace. -/
def pre17 (X : Ctx) (M : MachineState) (v24 : Word) : List Hole :=
  vecBlocks (M.getMem (X.sp + 0x128#64)) v24 (M.getMem (X.sp + 0x128#64) <<< 4) ++
    (blkS M X.sp 0x220 0x228 3 ++ blkJ M X.sp (M.getMem (X.sp + 0x40#64)))

variable {need : Nat}

/-- **From label 2039 to `D1` or `D2`**: the queries freed (`frQ_ok`), the drop cut built from the exit's entry
memory `M` (`dr_of`), as in `tail1999_ok`. -/
theorem q4078_ok {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (k2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M)
    {M M2 : MachineState} {r0 r2 : Reg → Word} {w v8 v22 v24 v26 v27 : Word}
    (hFr : Fr X r0 M) (hRes : Res X w M) (hGl : GlOk X M)
    (hM2 : Mid X.env X.sp M [] v8 w v22 (vecBlocks v27 v26 (v27 <<< 3) ++ (pre17 X M v24 ++
      blocks M X.sp (M.getMem (X.at_ 0x178)) (M.getMem (X.at_ 0x280)) ++ X.live)) r2 M2)
    (hK2 : Keep (pre17 X M v24 ++ blocks M X.sp (M.getMem (X.at_ 0x178)) (M.getMem (X.at_ 0x280)) ++ X.live) M2 M)
    (f18 : r2 .x18 = M.getMem (X.sp + 0x40#64)) (f24 : r2 .x24 = v24) (f26 : r2 .x26 = v26)
    (f27 : r2 .x27 = v27) :
    AtV p i Q ret top rest 4078 r2 M2 := by
  obtain ⟨hXe, Fx, hE, -⟩ := hH
  subst hXe
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := Fx.win.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; exact hwf.2.2.2.2.2.2.2.1
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hfr : X.sp.toNat + 0x380 ≤ 0xc0000000 := by omega
  have hst : X.env.stackLimit.toNat ≤ X.sp.toNat := by omega
  have F0 : PFx X.env p i L n X.sp M := fxD Fx hx2 hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have esl : ∀ {r3 : Reg → Word} {M3 : MachineState} {v8 v9 v22 : Word} {rm : List Hole},
      Mid X.env X.sp M [] v8 v9 v22 rm r3 M3 →
      ∀ x : Word, x.toNat + 8 ≤ 0x380 → M3.getMem (X.sp + x) = M.getMem (X.sp + x) := fun hM3 x hx => by
    have := slot_eq hM3.1.2.2.1 hfr hst (o := x.toNat) hx
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  refine frQ_ok F0 (fun r3 M3 hM3 hE3 hK3 => k1 r3 M3 ?_) (fun r3 M3 hM3 hE3 hK3 => k2 r3 M3 ?_) hM2 f18 f24 f26 f27
  · obtain ⟨g21, g13, g11, g18, g0⟩ := hE3
    have es3 := esl hM3
    obtain ⟨hDr, hGl3⟩ := dr_of (pre := vecBlocks (r3 .x13) (r3 .x11) (r3 .x13 <<< 4) ++
      (blkS M3 X.sp 0x220 0x228 3 ++ blkJ M3 X.sp (r3 .x18))) hE hlo hhi Fx.hae hFr hRes hGl rfl hM3
      (hK3.trans hK2) (by
        unfold pre17
        rw [g13, g11, g18]
        simp (disch := decide) only [blkS, blkJ, es3])
    refine ⟨v8, v22, ?_, hGl3, g13 ▸ g0⟩
    rw [hM3.2.2.1, g21]
    simp only [List.append_assoc] at hDr
    exact hDr
  · obtain ⟨g21, g18, g0⟩ := hE3
    have es3 := esl hM3
    obtain ⟨hDr, hGl3⟩ := dr_of (pre := blkS M3 X.sp 0x220 0x228 3 ++ blkJ M3 X.sp (r3 .x18)) hE hlo hhi Fx.hae
      hFr hRes hGl rfl hM3 (hK3.trans hK2) (by
        unfold pre17
        rw [g0, g18]
        simp (disch := decide) only [blkS, blkJ, es3, vecBlocks_zero, List.nil_append])
    refine ⟨v8, v22, ?_, hGl3⟩
    rw [hM3.2.2.1, g21]
    simp only [List.append_assoc] at hDr
    exact hDr

/-- **`K17` as the drops' state**: the blocks `ex` first, then the words where owned, the queries, `folded`, the
subspace, `Chain.blocks` and the caller's; the frame (`Fr`) and the glued drop's hypotheses. -/
theorem k17_mid {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {wo : Bool} {ex : List Hole}
    {δ : Nat} {g : LHeap} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hK : K17 X cfg sc ℓ s al rs sub F wo ex δ g lv r M) (h15 : X.regs .x15 = BitVec.ofNat 64 X.n)
    (h23 : r .x23 = BitVec.ofNat 64 X.env.alloc.heap) :
    ∃ bWd, (wo = true →
        vecBlocks (M.getMem (X.sp + 0x1e8#64)) (r .x20) (M.getMem (X.sp + 0x1e8#64) <<< 4) = bWd) ∧
      Mid X.env X.sp M [] (r .x8) (r .x9) (r .x22) (ex ++ ((if wo then bWd else []) ++
        (vecBlocks (r .x27) (r .x26) (r .x27 <<< 3) ++ (pre17 X M (r .x24) ++
          blocks M X.sp (M.getMem (X.at_ 0x178)) (M.getMem (X.at_ 0x280)) ++ X.live)))) r M ∧
      Fr X r M ∧ GlOk X M := by
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV, hLc, hAt, hpm, -, -, hRd, hSb, ⟨hFo, -⟩, r27,
    hQ, hWd, -, hRp, hJ, -⟩ := hK
  have hFr := hV.1
  have eQ : vecBlocks (r .x27) (r .x26) (r .x27 <<< 3) = bQ := by
    obtain ⟨-, -, hend, hbuf, -⟩ := hQ
    rw [r27]
    exact vecBlocks_buf (sh := 3) (by omega) hbuf
  have eFo : vecBlocks (M.getMem (X.sp + 0x128#64)) (r .x24) (M.getMem (X.sp + 0x128#64) <<< 4) = bFo := by
    obtain ⟨-, -, hend, hbuf, -⟩ := hFo
    have := vecBlocks_buf (sh := 4) (by simp only [GenF.Layouts.E.byteSize] at hend; omega) hbuf
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have eSub := sub_blocks hSb hJ
  obtain ⟨hbp, hGl⟩ := blocks_perm h15 hV hLc hRd
  rw [← show M.getMem (X.at_ 0x178) = M.getMem (X.at_ 0x298) from hRp] at hbp
  refine ⟨bWd, fun hwo => ?_, ?_, hFr, hGl⟩
  · subst hwo
    obtain ⟨cap, hc1, hc2, hc3⟩ := hWd.resolve_left (by decide)
    rw [show X.sp + 0x1e8#64 = X.at_ 0x1e8 from rfl, hc1]
    exact vecBlocks_buf hc2 hc3
  set B := blocks M X.sp (M.getMem (X.at_ 0x178)) (M.getMem (X.at_ 0x280)) with hB
  set rem0 := ex ++ ((if wo then bWd else []) ++ (vecBlocks (r .x27) (r .x26) (r .x27 <<< 3) ++
    (pre17 X M (r .x24) ++ B ++ X.live))) with hrem0
  have hp : rem0.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ ++ (if wo then bWd else [])) ++
      ex ++ X.live) := by
    have e : rem0 = ex ++ ((if wo then bWd else []) ++ (bQ ++ (bFo ++ bSub ++ B ++ X.live))) := by
      rw [hrem0, pre17, eQ, eFo, show blkS M X.sp 0x220 0x228 3 ++ blkJ M X.sp (M.getMem (X.sp + 0x40#64))
        = bSub from eSub, List.append_assoc bFo]
    rw [e]
    refine List.perm_iff_count.2 fun a => ?_
    have := hbp.count_eq a
    simp only [List.count_append] at this ⊢
    omega
  have hlv := hpm.trans hp.symm
  have hnd : rem0.Nodup := hlv.nodup_iff.1 (canon_nodup hAt.1.2.2.1)
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨⟨hFr.1, h23, FrameW.refl _ _, hSt, rfl⟩, rfl, rfl, rfl,
    ⟨rem0, ⟨g, allocAt_perm hAt hlv⟩, hnd, fun b hb => hb, diff_self_nil _⟩⟩

/-- **From label 1944 (`sumcheck`'s `Err`) to `D1` or `D2`**: the equalities freed (`frO_ok`), the words where
unchecked (`frW_ok`), then as `q4078_ok`, with the `Err` word from `0xc8` the result. -/
theorem e1944_ok {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (k2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M)
    {r : Reg → Word} {M : MachineState} (hE : E1944 X r M) :
    AtV p i Q ret top rest 3888 r M := by
  obtain ⟨t', cfg, sc, ℓ, s, al, rs, sub, F, δ, g, lv, bO, hK, hO, r9, r18, r19, r23, hRun, hNF, hW⟩ := hE
  have hH' := hH
  obtain ⟨hXe, Fx, hEn, -⟩ := hH
  subst hXe
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨bWd, hWd, hM0, hFr, hGl⟩ := k17_mid hK hP.2.2.2.2.2.2.2.2.2.2.2.2.1 r23
  have F0 : PFx X.env p i L n X.sp M := fxD Fx hx2 hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have eO : vecBlocks (M.getMem (X.sp + 0x2a8#64)) (r .x9)
      (M.getMem (X.sp + 0x2a8#64) <<< 4 + M.getMem (X.sp + 0x2a8#64) <<< 3) = bO := by
    obtain ⟨cap, ptr, buf, ebs, hcap, hptr, -, -, hlt, hend, hbuf, heb, hel, rfl⟩ := hO
    have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
      exact (hel k (by omega) hk).2
    have hcap' : M.getMem (X.sp + 680#64) = BitVec.ofNat 64 cap := by rw [← hcap, X.at_add]; rfl
    have hptr' : M.getMem (X.at_ 688) = ptr := by rw [← hptr, X.at_add]; rfl
    simp only [GenF.Layouts.OptionE.byteSize] at hend hbuf
    rw [hfl, List.append_nil, hcap', r9, hptr']
    refine vecBlocks_of hlt ?_ ⟨fun h => by omega, fun h => by omega⟩ hbuf
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  rw [← eO] at hM0
  have hRes : Res X (M.getMem (X.sp + 0xc8#64)) M := ⟨fun h => absurd h hW, fun _ => hRun, fun _ => hNF⟩
  cases hc : t'.checked
  · simp only [hc, Bool.not_false, ↓reduceIte] at hM0 hWd
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at r19
    rw [← hWd trivial] at hM0
    refine frO_ok F0 (fun r1 M1 hM1 hE1 hK1 => ?_) (fun r1 M1 hM1 hE1 hK1 => absurd rfl hE1.2.2.2.2) hM0 rfl r19
      rfl rfl rfl rfl
    obtain ⟨e18, e20, e24, e26, e27, -⟩ := hE1
    refine frW_ok F0 (fun r2 M2 hM2 hE2 hK2 => ?_) hM1 e18 e20 e24 e26 e27
    obtain ⟨f18, f24, f26, f27⟩ := hE2
    exact q4078_ok hH' k1 k2 hFr hRes hGl hM2 ((hK2.mono fun _ hb => List.mem_append_right _ hb).trans
      (hK1.mono fun _ hb => List.mem_append_right _ (List.mem_append_right _ hb))) (f18.trans r18) f24 f26 f27
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hM0
    simp only [hc, ↓reduceIte] at r19
    refine frO_ok F0 (fun r1 M1 hM1 hE1 hK1 => absurd hE1.2.2.2.2.2 (by decide)) (fun r1 M1 hM1 hE1 hK1 => ?_) hM0
      rfl r19 rfl rfl rfl rfl
    obtain ⟨e18, e24, e26, e27, -⟩ := hE1
    exact q4078_ok hH' k1 k2 hFr hRes hGl hM1 (hK1.mono fun _ hb => List.mem_append_right _ hb) (e18.trans r18)
      e24 e26 e27

/-- **From label 1961 (unchecked) to `D1` or `D2`**: `tail` freed with the result `Ok` (`u3922_ok`,
`frTail0_ok`), the words (`frW_ok`), then as `q4078_ok`. -/
theorem u1961_ok {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (k2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M)
    {r : Reg → Word} {M : MachineState} (hU : U1961 X r M) :
    AtV p i Q ret top rest 3922 r M := by
  obtain ⟨t2, cfg, sc, ℓ, s, al, rs, sub, F, tail, δ, g, lv, bTl, hK, r22, hTl, r19, r18, r23, hRun, hTr⟩ := hU
  have hH' := hH
  obtain ⟨hXe, Fx, hEn, -⟩ := hH
  subst hXe
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨bWd, hWd, hM0, hFr, hGl⟩ := k17_mid hK hP.2.2.2.2.2.2.2.2.2.2.2.2.1 r23
  have F0 : PFx X.env p i L n X.sp M := fxD Fx hx2 hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have eT : vecBlocks (r .x22) (M.getMem (X.sp + 0xc8#64)) (r .x22 <<< 4) = bTl := by
    obtain ⟨-, -, hend, hbuf, -⟩ := hTl
    rw [r22]
    exact vecBlocks_buf (sh := 4) (by simp only [GenF.Layouts.E.byteSize] at hend; omega) hbuf
  simp only [↓reduceIte] at hM0
  rw [← eT, ← hWd rfl] at hM0
  have hRes : Res X 0xffffffffffffffff#64 M :=
    ⟨fun _ => ⟨t2, hRun, hTr⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩
  refine u3922_ok F0 (fun r1 M1 hM1 hE1 hK1 => ?_) hM0
  obtain ⟨e21, e18, e19, e20, e24, e26, e27⟩ := hE1
  refine frTail0_ok F0 (fun r2 M2 hM2 hE2 hK2 => ?_) hM1 e18 e20 e21 e24 e26 e27 (e19.trans r19)
  obtain ⟨f18, f20, f24, f26, f27⟩ := hE2
  refine frW_ok F0 (fun r3 M3 hM3 hE3 hK3 => ?_) hM2 f18 f20 f24 f26 f27
  obtain ⟨g18, g24, g26, g27⟩ := hE3
  exact q4078_ok hH' k1 k2 hFr hRes hGl hM3 ((hK3.mono fun _ hb => List.mem_append_right _ hb).trans
    ((hK2.mono fun _ hb => List.mem_append_right _ (List.mem_append_right _ hb)).trans
      (hK1.mono fun _ hb => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hb)))))
    (g18.trans r18) g24 g26 g27

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.e1944_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e1944_ok

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.u1961_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms u1961_ok

end Rv64mc.ProofF.Whir.StackedOpening
