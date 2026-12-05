/-
  Rv64mcFaithful.ProofF.Walk.P2B

  **P2's last segment** (labels 208 to 215): `build_layout` called on `table_rows`' rows, its result read into `C2`
  by cases on the Model (`segB`). `vOf` gives `C2` its values.

  ## Main definitions

  * `vOf`

  ## Main results

  * `segB`
-/

import Rv64mcFaithful.ProofF.Walk.P2A

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The values `C2` names**: the announced scalars and the transcript after them; the later steps' values, which
`C2` does not read, filler. -/
def vOf (ann : List E) (t1 : Model.TState) : Cut.V := by
  refine ⟨ann, ?_, [], ?_, ?_, ?_, ?_, [], ?_, ?_, ?_, 0, 0, [], ?_, ?_, t1, t1, t1, t1, t1, t1, t1, t1, t1, t1⟩
  all_goals first | exact default | (constructor <;> first | exact default | (constructor <;> exact default))

set_option rv_sym.heap true in
/-- **Labels 208 to 215**: `build_layout` on `table_rows`' rows (`halt` on the allocator, a stop only without room),
its result in the slot at `sp + 0x418`, to `C2` by cases on the Model. -/
theorem segB (hO : Ok V L need) (hK : ∀ v, K2 V v) {lv : List Hole} {ann : List E} {t1 : Model.TState}
    {bA bR : List Hole} (r : Reg → Word) (M : MachineState) (hS : S208 V lv ann t1 bA bR r M) :
    At V 416 r M := by
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nB, hbl, hnB⟩ := hO.callees.buildLayout
  have hWs : WindowsH V.env V.top M := hCx.win.after hS.fr.code
  obtain ⟨τ, hHP, hτb⟩ := hS.heap.budget
  have hal : V.top.toNat % 16 = 0 := hCx.al
  have hpre := hO.fx.pre
  have h11 := hpre.2.2.2.1
  have hr0 := hO.fx.r0sp
  unfold OnCallerStack at h11
  rw [hr0] at h11
  simp only [GenF.Layouts.Bytecode.byteSize] at h11
  have hly := V.env.layout
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  obtain ⟨hrl, hbuf, hrw⟩ := hS.rows
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bq, rfl, hqa, hqs⟩
  · exact absurd h0 (by decide)
  have hqlv : bq ∈ lv :=
    hS.heap.perm.mem_iff.2 (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hqI := (hS.heap.fresh bq (List.mem_append_right _ (List.mem_singleton_self _))).2
  unfold InHeapB at hqI
  rw [hqa, hqs, show alignSize 48 = 48 from rfl] at hqI
  have h2 : r .x2 = V.sp := hS.fr.sp.trans hO.sp_eq
  have hR := And.intro h2 (And.intro hS.x18 (And.intro hS.slot (And.intro hS.rate (And.intro hS.x22
    (And.intro hS.alloc.1 hS.alloc.2)))))
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [430] with [hL] using [hbl (Cut.rowsOf ann) lv [] τ]
  · exact hS.fr.static
  · rw [hrl]; rfl
  · exact words_of (by rw [hrl]; omega) fun k hk => by rw [hrw k hk, List.getD_eq_getElem]
  · simp only [GenF.Layouts.Layout.byteSize]; exact .inl ⟨by omega, by omega⟩
  · exact .inl ⟨by omega, h11.2.1⟩
  · exact .inr ⟨bq, hqlv, List.not_mem_nil, by omega,
      by simp only [Hole.stop, hrl, hqa, hqs, show alignSize 48 = 48 from rfl]; omega⟩
  · simp only [GenF.Layouts.Layout.byteSize, hrl]; exact .inr (by omega)
  · exact hHP
  · intro fr st r' m' hs hacc
    refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hR => hs.2 ?_⟩ hacc
    -- Budget note: `build_layout`'s `HeapStop` (no `Room` for `buildLayoutP` above `τ`) goes to `¬ Room` for
    -- `walkP` above the entry's `τ`, by `Cut.budget_call` at `j = 2` (own `alignSize 48`, `table_rows`').
    have hb := Cut.budget_call hτb Cut.alignSize48_le_walkOwnP (Cut.walkCosts_lt_length Cut.walkCosts_get2)
    rw [Cut.walkCosts_getElem Cut.walkCosts_get2] at hb
    unfold Room at hR ⊢
    omega
  · obtain ⟨h', lv'', hA', hPR, hpost⟩ := hret1_16
    have hao := V.env.alloc_ok
    unfold AllocEnv.Ok at hao
    have hsl := V.env.stat_le_stack
    have hlvT : ∀ c ∈ V.live, c ∈ lv := fun c hc => hS.heap.perm.mem_iff.2 (List.mem_append_right _ hc)
    have hfw : FrameW (W2 V lv) M m1 := fun a ha => hret1_14 a fun hw => ha (W2.of (le_refl _) (fun a h => by
      change (V.sp + 1048#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 1048#64).toNat + GenF.Layouts.Layout.byteSize at h
      simp only [GenF.Layouts.Layout.byteSize, e1048] at h; omega) (fun c hc => ⟨hc, List.not_mem_nil⟩) a hw)
    have hkeep : ∀ a : Word, ¬ W2 V lv a → m1.getMem a = M.getMem a := hfw
    have hpw : Cut.PubWords V.pi V.R0 m1 := by
      obtain ⟨w1, w2, w3, w4⟩ := hS.words
      have hk : ∀ o, 200 ≤ o → o < 232 → m1.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) :=
          fun o h1 h2 => by
        rw [hO.sl_eq]
        have := hO.sl_toNat (o := o) (by omega)
        refine hret1_14 _ fun hw => ?_
        change MayWriteH V.env.stackLimit V.env.alloc lv [] V.sp
          (fun a => (V.sp + 1048#64).toNat ≤ a.toNat ∧
            a.toNat < (V.sp + 1048#64).toNat + GenF.Layouts.Layout.byteSize)
          (V.sp + BitVec.ofNat 64 o) at hw
        simp only [GenF.Layouts.Layout.byteSize, e1048] at hw
        rcases hw with hw | hw | hw | hw <;> omega
      exact ⟨(hk _ (by decide) (by decide)).trans w1, (hk _ (by decide) (by decide)).trans w2,
        (hk _ (by decide) (by decide)).trans w3, (hk _ (by decide) (by decide)).trans w4⟩
    have hrows : Cut.RowsBuf m1 (r .x24) (Cut.rowsOf ann) [bq] := by
      refine ⟨hrl, .inr ⟨by decide, bq, rfl, hqa, hqs⟩, fun k hk => ?_⟩
      rw [hrl] at hk
      have ek : (r .x24 + BitVec.ofNat 64 (8 * k)).toNat = (r .x24).toNat + 8 * k := toNat_add_ofNat (by omega)
      rw [hkeep _ fun hw => ?_]
      · exact hrw k (by rw [hrl]; exact hk)
      · rcases hw with hw | (hw | hw) | hw | ⟨-, -, hw⟩
        · omega
        · omega
        · omega
        · omega
        · have h48 : alignSize 48 = 48 := rfl
          exact hw ⟨bq, hqlv, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop, hqa, hqs, h48]; omega⟩
    have hblen : bytecodeLenAt M (V.R0 .x11) = V.bc.len := by
      unfold bytecodeLenAt
      rw [show BitVec.ofNat 64 GenF.Layouts.Bytecode.len = 24#64 from rfl, hS.fr.bytecode.len, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hpre.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨h, hA, -, hτh⟩ := hHP
    have hhi := post_hi hA.1 hτh hA'.1 hPR hao.2.1
    have hs3 : Cut.spentTo V.bc V.pi V.pf 3 = Cut.spentTo V.bc V.pi V.pf 2 + buildLayoutP :=
      Cut.spentTo_succ Cut.walkCosts_get2
    have hnd := (Rv64mc.ProofF.Heap.canon_nodup hA'.1.2.2.1)
    have hHA : ∀ own : List Hole, lv''.Perm (own ++ V.live) → (∀ b ∈ own, b ∈ bA ++ [bq] ∨ b ∉ lv) →
        Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv'' m1 own 3 (alignSize 48) := fun own hp hf => by
      refine ⟨hp, fun b hb => ?_, (hp.nodup_iff.1 hnd).sublist (List.sublist_append_left _ _),
        ⟨τ + buildLayoutP, ⟨h', hA', fun _ hb => absurd hb List.not_mem_nil, hhi⟩, by rw [hs3]; omega⟩,
        Cut.alignSize48_le_walkOwnP⟩
      rcases hf b hb with hb' | hb'
      · exact hS.heap.fresh b hb'
      · have hbl := hp.mem_iff.2 (List.mem_append_left _ hb)
        have hc := hA'.1.2.2.1.block b hbl
        have h1 := hA'.1.1
        have h2 := hA'.1.2.1
        exact ⟨fun h => hb' (hlvT b h), by unfold InHeapB Hole.stop at *; omega⟩
    rcases hpost with ⟨l, bs, hm, hne, hlay, hperm, hfresh⟩ | ⟨hm, htag, -, hperm⟩
    · change Model.buildLayoutRust (bytecodeLenAt M (V.R0 .x11)) (Cut.lmOf ann) (Cut.rowsOf ann) = some l at hm
      rw [hblen] at hm
      refine hK (vOf ann t1) ⟨bA, [bq], bs, [], [], [], [], [], [], [], [], []⟩ lv'' _ m1
        ⟨?_, hS.model, hS.noFail, rfl, rfl, ⟨rfl, rfl⟩, hS.abuf, hrows, hpw,
          hO.tr_w2 hS.transcript hfw hlvT, ?_⟩
      · exact hO.fr_w2 hS.fr hfw hlvT rfl hret1_15 hret1_17
      · rw [show (vOf ann t1).ann = ann from rfl, hm, hO.sl_eq]
        refine ⟨fun e => hne (e.trans Cut.buildLayoutErrTag_eq.symm), hlay, hHA _ ?_ fun b hb =>
          (List.mem_append.1 hb).imp id (hfresh b)⟩
        refine (hperm.trans (hS.heap.perm.append_left bs)).trans (List.perm_iff_count.2 fun a => ?_)
        simp only [List.count_append]
        omega
    · change Model.buildLayoutRust (bytecodeLenAt M (V.R0 .x11)) (Cut.lmOf ann) (Cut.rowsOf ann) = none at hm
      rw [hblen] at hm
      refine hK (vOf ann t1) ⟨bA, [bq], [], [], [], [], [], [], [], [], [], []⟩ lv'' _ m1
        ⟨?_, hS.model, hS.noFail, rfl, rfl, ⟨rfl, rfl⟩, hS.abuf, hrows, hpw,
          hO.tr_w2 hS.transcript hfw hlvT, ?_⟩
      · exact hO.fr_w2 hS.fr hfw hlvT rfl hret1_15 hret1_17
      · rw [show (vOf ann t1).ann = ann from rfl, hm, hO.sl_eq]
        exact ⟨htag.trans Cut.buildLayoutErrTag_eq, hHA _ (hperm.trans hS.heap.perm) fun b hb => .inl hb⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.segB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms segB

end Rv64mc.ProofF.Walk
