/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.FCH

  **CH of `build_layout`** (`GCH`, labels 181 to 229): `tables()` into `sp + 0x100` (`tables_call`, through
  `ContractTH.call` as `Frame.fresh_call` makes a `Form` call), the three bus block vectors' empty headers, the
  counts `6` and the allocator's statics in their slots, to the tables' loop head `OT` at table `0`.

  ## Main results

  * in `FCH`: `tables_call`, `bufU_keep`, `hts_words`, `tl_keep`, `hts_keepW`, `blk_zero`, `bufW_nil`, `ot0`, `seg0`,
    `seg1`
  * `gCH`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.FH
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Basic

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne)
open Rv64mc.ProofF.Multilinear.ExtendClaims (table_move)
open Rv64mc.ProofF.Layout.Frame (KpO)

namespace FCH

/-- **A `tables` call** (`TablesC`) into the scratch slot `sp + o`, at `D + tablesP`. -/
theorem tables_call {Λ : Frame.Lay} {V : Frame.Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg}
    (hC : Frame.Ctx Λ V need fd) {f nC : Nat} (hCC : TablesC V.env V.p f nC) (hn : Λ.fs + nC ≤ need) {D : Nat}
    (hS : Frame.Stops V (D + tablesP)) {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hB : Frame.BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word}
    {tgt : Target Reg} (hi : fd.body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some f) {o : Nat}
    (ho1 : Λ.lo ≤ o) (ho2 : o + 24 ≤ Λ.hi) (ho8 : o % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (hk : ∀ r' M' g' lv' bT, Frame.BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + tablesP) (B ++ bT) r' M' g' lv' →
      VecAtH GenF.Layouts.Table.byteSize TableAtH M' (sl V.sp o) tablesRust bT → AbiRegs V.sp r r' →
      KpO Λ V lv o 24 M M' → Frame.At V (pc + 1) r' M') :
    Frame.At V pc r M := by
  have hfr := hC.fr
  have hal := hC.al
  have h16 := hC.fs16
  have hh := hC.hifs
  have h2 := hB.hsp
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have e10 := Frame.sl_toNat hC (o := o) (by omega)
  have hOut : ∀ a, (fun (regs : Reg → Word) (_ : MachineState) (a : Word) => (regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (regs .x10).toNat + GenF.Layouts.Vec.byteSize) (updReg r .x1 rv) M a →
      V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 24 := fun a ha => by
    simp only at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Vec.byteSize] at ha; omega
  unfold Frame.At
  refine ContractTH.call hCC (live := lv) (own := []) (τ := V.τ + D) hC.hp hi hc (by rw [h2]; omega) hB.static
    (by rw [h2]; omega) (by rw [h2]; exact hC.winSp hB.code) hB.heap.1 (by simp)
    hB.heap.2.2.2 ⟨rfl, ?_⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩⟩
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' live' hA' hrel ⟨bufs, hF, hfresh, hperm⟩ habi hfr' hst' hcode'
    rw [u10] at hF
    rw [h2] at habi
    have habi' := Concat.abiRegs_upd habi
    obtain ⟨hB', hK⟩ := Frame.base_call hC hB u2 hOut ho1 ho2 hA' hrel hperm hfresh hfr' hst' hcode' habi.1
      (hC.kr r r' habi' hB.kr)
    exact hk r' m' g' live' bufs hB' hF habi' hK

/-- **A `usize` buffer kept** where its elements' words are. -/
theorem bufU_keep {M M' : MachineState} {ptr : Word} {c : Nat} {xs : List Nat} {bs : List Hole}
    (h : BufW 8 UEl M ptr c xs bs)
    (hk : ∀ i, i < xs.length → M'.getMem (ptr + BitVec.ofNat 64 (8 * i)) = M.getMem (ptr + BitVec.ofNat 64 (8 * i))) :
    BufW 8 UEl M' ptr c xs bs := by
  obtain ⟨buf, ebs, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨buf, ebs, h1, h2, h3, h4, h5, fun i hi hi' => by
    obtain ⟨u1, u2, u3⟩ := h6 i hi hi'
    exact ⟨u1, (hk i hi).trans u2, u3⟩, h7⟩

/-- **The heights' buffer's words** lie in its block, a block of the base. -/
theorem hts_words {sp : Word} {M : MachineState} {rows : List Word} {k : Nat} {bh : List Hole}
    (h : Hts sp M rows k bh) :
    ∃ b ∈ bh, ∀ i, i < 6 → b.Mem (M.getMem (sl sp 0x68) + BitVec.ofNat 64 (8 * i)).toNat := by
  obtain ⟨buf, ebs, -, -, hpn, hbuf, -, -, hbs⟩ := h
  obtain ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbz⟩ := hbuf
  · omega
  refine ⟨b, by rw [hbs]; simp, fun i hi => ?_⟩
  have := le_alignSize (8 * 6)
  simp only [Hole.Mem, Hole.stop]
  rw [toNat_add_ofNat (by omega)]
  omega

/-- **The tables kept** by a frame missing their header and their blocks. -/
theorem tl_keep {W : Word → Prop} {M M' : MachineState} {a : Word} {bT : List Hole}
    (hV : VecAtH GenF.Layouts.Table.byteSize TableAtH M a tablesRust bT) (hf : FrameW W M M')
    (hhdr : ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) ∧ ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) ∧
      ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Vec.len))
    (hbs : ∀ b ∈ bT, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) :
    VecAtH GenF.Layouts.Table.byteSize TableAtH M' a tablesRust bT :=
  VecAtH.keep hV hf hhdr hbs fun _ _ _ _ hw hb hE =>
    table_move hE (fun o ho _ => hf _ (hw o ho)) fun y ⟨c, hc, hm⟩ => hf y (hb c hc y hm.1 hm.2)

/-- **The heights kept** by a frame missing their pointer's slot and their block. -/
theorem hts_keepW {W : Word → Prop} {sp : Word} {M M' : MachineState} {rows : List Word} {k : Nat}
    {bh : List Hole} (hT : Hts sp M rows k bh) (hf : FrameW W M M')
    (h68 : M'.getMem (sl sp 0x68) = M.getMem (sl sp 0x68))
    (hbs : ∀ b ∈ bh, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) : Hts sp M' rows k bh := by
  have hT' := hT
  obtain ⟨buf, ebs, hlc, -, hpn, hbuf, -, -, hbs'⟩ := hT'
  unfold Hts at hT ⊢
  rw [h68]
  refine bufU_keep hT fun i hi => hf _ ?_
  obtain ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbz⟩ := hbuf
  · omega
  have := le_alignSize (8 * 6)
  refine hbs b (by rw [hbs']; simp) _ ?_ ?_ <;> rw [toNat_add_ofNat (by omega)] <;> omega

variable {V : Ent} {L : Link} {need : Nat}

/-- **After `tables`** (label 189): `Hd` with the tables' blocks `bT` added at `D + tablesP`, the tables at
`sp + 0x100`, `s1 = 6`, `s0 = 8`, the allocator's static in `s4`. -/
def S378 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bh bT, Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ (D + tablesP) (bh ++ bT) r M g lv ∧
    Fix V.sp V.R0 V.m0 V.rows M ∧ Hts V.sp M V.rows 6 bh ∧
    VecAtH GenF.Layouts.Table.byteSize TableAtH M (sl V.sp 0x100) tablesRust bT ∧
    r .x9 = 6#64 ∧ r .x8 = 8#64 ∧ r .x20 = 0xa0002008#64

set_option rv_sym.heap true in
/-- **Labels 181 to 188**: `tables()` into `sp + 0x100`. -/
theorem seg0 (hO : Ok V L need) {D : Nat} (hS : Stops V (D + tablesP))
    (k : ∀ r M g lv, S378 V D r M g lv → At V 378 r M) : From V (V.on CH D) 362 := by
  intro r M g lv ⟨bh, ⟨hB, hF, hT⟩, h8, h20⟩
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h8 h20)
  rv_introT hR
  rv_symTH hp stop [377] with [hL]
  · exact Frame.sl_win hO.fx.ctx (o := 0x20) (by decide)
  obtain ⟨n, hTC, hn⟩ := hO.callees.tables
  obtain ⟨b, hbB, hbm⟩ := hts_words hT
  have hbl : b ∈ lv := hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hbB))
  refine FCH.tables_call hO.fx.ctx hTC (by show 0x240 + n ≤ need; omega) hS { hB with hsp := Tactic.rf_get_x2 .. }
    (pc := 377) (by body_at)
    (callee_site hL.tables hL.s1 (Tactic.rf_get_x1 ..)) (o := 0x100) (by decide) (by decide) (by decide)
    (Tactic.rf_get_x10 ..) fun r' M' g' lv' bT hB' hV habi hK => k r' M' g' lv' ⟨bh, bT, by simpa using hB', ?_, ?_,
      hV, habi.2.2.1.trans (by rw [Tactic.rf_get_x9 ..]; exact hF.2.2.1), habi.2.1.trans (Tactic.rf_get_x8 ..),
      habi.2.2.2.2.2.1.trans (Tactic.rf_get_x20 ..)⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
    exact ⟨g1, g2, (hK.1 0x20 (by decide) (.inl (by decide))).trans g3,
      (hK.1 0x30 (by decide) (.inl (by decide))).trans g4, (hK.1 0x38 (by decide) (.inl (by decide))).trans g5,
      (hK.1 0x48 (by decide) (.inl (by decide))).trans g6, (hK.1 0x70 (by decide) (.inl (by decide))).trans g7⟩
  · unfold Hts at hT ⊢
    rw [hK.1 0x68 (by decide) (.inl (by decide))]
    exact bufU_keep hT fun i hi => hK.2 b hbl _ (hbm i (by simp [hts, hF.2.1, tableLogFloorsRust] at hi; omega))

/-- No table's blocks before the first table. -/
theorem blk_zero (rows : List Word) : blk rows 0 = ([], [], []) := by
  simp [blk, busBlocksRust]

/-- An empty buffer of capacity `0`. -/
theorem bufW_nil {α : Type} (sz : Nat) (El : MachineState → Word → α → List Hole → Prop) (M : MachineState)
    (ptr : Word) : BufW sz El M ptr 0 [] [] :=
  ⟨[], [], le_refl _, by decide, by have := ptr.isLt; omega, .inl ⟨by simp, rfl⟩, rfl,
    fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

/-- **`OT` at table `0`** from its facts with nothing pushed. -/
theorem ot0 {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} {bh bT : List Hole}
    (hd : Hd V.env V.sp V.R0 V.m0 V.live V.τ V.rows D bT bh r M g lv) (hTl : Tl V.sp M bT)
    (hVs : Vecs V.sp M 0 0 0 [] [] [] [] [] []) (hf0 : M.getMem (sl V.sp 0xf0) = 0xa0002010#64)
    (h10 : r .x10 = 0#64) (h14 : r .x14 = 0#64) (h140 : M.getMem (sl V.sp 0x140) = 0#64)
    (h128 : M.getMem (sl V.sp 0x128) = 0#64) (hb8 : M.getMem (sl V.sp 0xb8) = 0#64)
    (h158 : M.getMem (sl V.sp 0x158) = 0#64) (h20 : r .x20 = 0xa0002008#64) (h21 : r .x21 = 0xa0002010#64) :
    V.on OT D 0 r M g lv := by
  refine ⟨by decide, bh, bT, [], [], [], by simpa using hd, hTl, ?_, hf0, h10, ?_, ?_, ?_, ?_, ?_, h20, h21⟩ <;>
    simp only [blk_zero, List.length_nil] <;> first | exact hVs | assumption

set_option rv_sym.heap true in
/-- **Labels 189 to 229**: the vectors' empty headers, the counts `6`, the statics, to `OT` at table `0`. -/
theorem seg1 (hO : Ok V L need) {D : Nat} (k : From V (V.on OT (D + tablesP) 0) 470) :
    ∀ r M g lv, S378 V D r M g lv → At V 378 r M := by
  intro r M g lv ⟨bh, bT, hB, hF, hT, hV, h9, h8, h20⟩
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have h110 : M.getMem (V.sp + 272#64) = 6#64 := by
    obtain ⟨-, -, -, -, -, -, hl, -⟩ := hV
    rw [show tablesRust.length = 6 by decide +kernel] at hl
    have e : V.sp + 272#64 = sl V.sp 0x100 + BitVec.ofNat 64 GenF.Layouts.Vec.len := by
      simp only [sl, BitVec.add_assoc]; rfl
    rw [e]; exact hl
  have h48 : M.getMem (V.sp + 72#64) = 6#64 := hF.2.2.2.2.2.1
  have hin : ∀ c ∈ bh ++ bT, c ∈ lv := fun c hc => hB.heap.2.1.symm.subset (List.mem_append_left _ hc)
  have hW : ∀ a : Word, (a.toNat < V.sp.toNat + 0x28 ∨ (V.sp.toNat + 0x100 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x118) ∨ V.sp.toNat + 0x160 ≤ a.toNat) →
      ¬ (Frame.FW V.toEnt 0x28 0x100 a ∨ Frame.FW V.toEnt 0x118 0x160 a) := fun a ha hw => by
    unfold Frame.FW at hw; change V.sp.toNat + _ ≤ _ ∧ _ < V.sp.toNat + _ ∨ _ at hw; omega
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h9 (And.intro h8 h20))
  rv_introT hR
  rv_symTH hp stop [470, 1500] with [hL]
  all_goals try (exfalso; revert hc; simp only [h110, h48]; (try decide); done)
  all_goals try (exfalso; revert hc_1; simp only [h110]; (try decide); done)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
  simp only [sl] at g3 g4 g5 g6 g7
  refine k _ _ g lv (ot0 ⟨Frame.base_keepW hO.fx.ctx hB
      (?hfw : FrameW (fun a => Frame.FW V.toEnt 0x28 0x100 a ∨ Frame.FW V.toEnt 0x118 0x160 a) M _) ?hWr
      (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..) trivial, ⟨g1, g2, ?_, ?_, ?_, ?_, ?_⟩,
      hts_keepW hT ?hfw ?_ fun c hc x h1 h3 => hW x (.inl (by
        have := Frame.blk_bd hO.fx.ctx hB.heap.1 (hin c (List.mem_append_left _ hc)); omega))⟩
    ⟨tl_keep hV ?hfw ?hhdr fun c hc x h1 h3 => hW x (.inl (by
      have := Frame.blk_bd hO.fx.ctx hB.heap.1 (hin c (List.mem_append_right _ hc)); omega)), ?_, ?_, ?_, ?_, ?_⟩
    ⟨?_, ?_, ?_, bufW_nil _ _ _ _, ?_, bufW_nil _ _ _ _, ?_, bufW_nil _ _ _ _⟩ ?_ (Tactic.rf_get_x10 ..)
    (Tactic.rf_get_x14 ..) ?_ ?_ ?_ ?_ (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..))
  case hWr =>
    intro x hx; unfold Frame.FW at hx; change _ ∧ _ ∨ _ ∧ _ at hx
    exact ⟨by show V.sp.toNat + 0x20 ≤ _; omega, by show _ < V.sp.toNat + 0x1d8; omega⟩
  case hhdr =>
    have e := Frame.sl_toNat hO.fx.ctx (o := 0x100) (by decide)
    have hx : ∀ j, j < 24 → (sl V.sp 0x100 + BitVec.ofNat 64 j).toNat = V.sp.toNat + 0x100 + j := fun j hj => by
      rw [toNat_add_ofNat (by omega), e]
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]
    exact ⟨hW _ (.inr (.inl (by rw [hx 0 (by decide)]; omega))), hW _ (.inr (.inl (by rw [hx 8 (by decide)]; omega))),
      hW _ (.inr (.inl (by rw [hx 16 (by decide)]; omega)))⟩
  case hfw =>
    repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact .inl (Frame.fw_sl hO.fx.ctx (by decide) (by decide) (by decide))
      | exact .inr (Frame.fw_sl hO.fx.ctx (by decide) (by decide) (by decide))
  all_goals simp (config := { decide := true }) (disch := decide) only [sl, getMem_sl_ne,
    MachineState.getMem_setMem_eq, h110, h48, g3, g4, g5, g7]

end FCH

/-- **CH** (labels 181 to 229). -/
theorem gCH : GCH := fun _ _ _ hO _ hS k => FCH.seg0 hO hS (FCH.seg1 hO k)

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gCH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gCH
