/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelR3

  **Part B32 of `verify_bus_balance`, its third run** (wave B2), labels 2841 to 2851: from `P2`, record `k`'s
  fingerprints' iterator stored (`Q2` at 2848), then the fingerprints shifted by `beta` (`ShiftedC`) into
  `sp + 0x508`; to `P3` at 2852. The shifted fingerprints' buffer is `sideP`'s third term (`side_budget`).

  ## Main results

  * `evec_readAt`, `fp_len`, `side_budget`, `sel_peak3`
  * `Vx.b32_r3a`: from `P2` to `Q2`
  * `Vx.b32_r3b`: from `Q2` to `P3`
  * `Vx.b32_r3`: both
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelR2

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Bus.Shifted
open Rv64mc.ProofF.Shared.Contracts (eqAboveP)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **A `Vec<E>` in blocks in use is readable** from its pointer, when nonempty. -/
theorem evec_readAt {env : EnvH} {lv : List Hole} {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap}
    (hA : AllocAt env.alloc M g lv) {a : Word} {es : List (Word × Word)} {bs : List Hole} (h : EVecAtH M a es bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) (sp : Word) :
    es = [] ∨ ReadAtH lv sp (M.getMem (a + 8#64)) (16 * es.length) := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, hle, -, -, hb, -, -, rfl⟩ := h
  simp only [GenF.Layouts.Vec.ptr] at hp
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hp]
  rcases Nat.eq_zero_or_pos es.length with h0 | hpos
  · exact .inl (List.length_eq_zero_iff.1 h0)
  rcases hb with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs'⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  have hbl : b ∈ lv := hbs b (by simp)
  obtain ⟨-, -, c3⟩ := allocAt_block hA hbl
  have := le_alignSize (GenF.Layouts.E.byteSize * cap)
  simp only [GenF.Layouts.E.byteSize] at hbs' this
  exact .inr ⟨by omega, .inr ⟨b, hbl, by omega, by omega⟩⟩

/-- `closure 2`'s result: three fingerprints. -/
theorem b32_fw_len {ws mem : List E} {mi bi bs' pc mc bcnt : E} {v : List E}
    (h : Model.frameworkRust ws mem mi bi bs' pc mc bcnt = some v) : v.length = 3 := by
  unfold Model.frameworkRust at h
  obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h; rfl

/-- **Side `k`'s fingerprints**: three on the push and pull sides, none on the count side. -/
theorem fp_len {l : Model.LayoutRust} {B : Bcv} {fp0 fp1 : List E} (h0 : B.fp0 l = some fp0) (h1 : B.fp1 l = some fp1)
    (k : Nat) : (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.1.length = if k < 2 then 3 else 0 := by
  rcases k with _ | _ | k
  · exact b32_fw_len h0
  · exact b32_fw_len h1
  · rfl

/-- **Side `k`'s head within its budget**: both selector vectors, the shifted fingerprints, the blocks and the
totals' growth within `spentTo`'s prefix through side `k`. -/
theorem side_budget (l : Model.LayoutRust) (bc : Model.BytecodeRust) {k : Nat} (hk : k < 3) :
    spentTo l bc (17 + k) + allocP (16 * (if k < 2 then 3 else 0)) + allocP (16 * (sideBlocks l k).length) +
      allocP (16 * (if k < 2 then 3 else 0)) + blocksP k (fcAt l k) (sideBlocks l k) +
      alignSize (4 * GenF.Layouts.E.byteSize) ≤ spentTo l bc (18 + k) := by
  rw [spentTo_side l bc hk]
  unfold sideP
  simp only [GenF.Layouts.E.byteSize]
  have h1 : ∀ n d, allocP (16 * n) ≤ if n = 0 then 0 else allocP (16 * n) + eqAboveP d := by
    intro n d; split_ifs with h
    · simp [h, allocP]
    · omega
  have h2 : ∀ (bl : List BusBlock) d, allocP (16 * bl.length) ≤
      if bl = [] then 0 else allocP (16 * bl.length) + eqAboveP d := by
    intro bl d; split_ifs with h
    · simp [h, allocP]
    · omega
  have := h1 (if k < 2 then 3 else 0) (busDepth l)
  have := h2 (sideBlocks l k) (busDepth l)
  omega

/-- **Side `k`'s head's peak** within `vbbP`. -/
theorem sel_peak3 (l : Model.LayoutRust) (bc : Model.BytecodeRust) {k : Nat} (hk : k < 3) :
    spentTo l bc (17 + k) + (allocP (16 * (if k < 2 then 3 else 0)) + allocP (16 * (sideBlocks l k).length)) +
      allocP (16 * (if k < 2 then 3 else 0)) ≤ vbbP l bc := by
  have := side_budget l bc hk
  have := spentTo_le l bc (k := 18 + k) (by omega)
  omega

/-- The frame words labels 2841 to 2847 write. -/
def Wq2 (c : Nat) : Prop := c = 0xd8 ∨ c = 0x520 ∨ c = 0x528 ∨ c = 0x530

instance : DecidablePred Wq2 := fun _ => by unfold Wq2; infer_instance

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) in
/-- **`Q2`, label 2848**: `P2`, record `k`'s fingerprints' iterator at `sp + 0x520` (with `beta`'s copy at
`sp + 0x4c8`), their pointer at `sp + 0xd8`. -/
structure Q2 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (fb : List Hole) (fsel : List E) (tb' : List Hole)
    (tsel : List E) : Prop where
  g : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1 k fs ts liveC regsC mC
    (fb ++ tb') (allocP (16 * (fwOf l V fp0 fp1 k).length) + allocP (16 * (tabOf l V fp0 fp1 k).length))
  fsel : (fwOf l V fp0 fp1 k).mapM (·.eqAbove V.mid.pt) = some fsel ∧
    EVecAtH m (spOf R0 + 0x4d8#64) (fsel.map Model.limbs) fb ∧
    m.getMem (spOf R0 + 0x4d8#64) = BitVec.ofNat 64 (fwOf l V fp0 fp1 k).length
  tsel : (tabOf l V fp0 fp1 k).mapM (·.eqAbove V.mid.pt) = some tsel ∧
    EVecAtH m (spOf R0 + 0x4f0#64) (tsel.map Model.limbs) tb' ∧
    m.getMem (spOf R0 + 0x4f0#64) = BitVec.ofNat 64 (tabOf l V fp0 fp1 k).length
  words : m.getMem (spOf R0 + 0x170#64) = BitVec.ofNat 64 (16 * k) ∧
    m.getMem (spOf R0 + 0x120#64) = mC.getMem (recA R0 k + 56#64) ∧
    m.getMem (spOf R0 + 0x4c8#64) = mC.getMem (recA R0 k + 64#64) ∧
    m.getMem (spOf R0 + 0x4d0#64) = mC.getMem (recA R0 k + 72#64) ∧
    m.getMem (spOf R0 + 0xe0#64) = mC.getMem (recA R0 k) ∧
    m.getMem (spOf R0 + 0x168#64) = mC.getMem (recA R0 k + 24#64)
  iter : m.getMem (spOf R0 + 0x520#64) = mC.getMem (recA R0 k + 8#64) ∧
    m.getMem (spOf R0 + 0x528#64) = mC.getMem (recA R0 k + 8#64) + mC.getMem (recA R0 k + 16#64) <<< 4 ∧
    m.getMem (spOf R0 + 0x530#64) = spOf R0 + 0x4c8#64
  d8 : m.getMem (spOf R0 + 0xd8#64) = mC.getMem (recA R0 k + 8#64)
  rg : regs .x8 = mC.getMem (recA R0 k + 48#64) ∧ regs .x9 = mC.getMem (recA R0 k + 32#64)

/-- **`Q2` from `P2`** across the stores of the fingerprints' iterator. -/
theorem Vx.q2_mk (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E} {tb' : List Hole} {tsel : List E}
    (h : P2 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel)
    {M' : MachineState} (hf : FrameW (FSb R0 Wq2) m M') {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) (r8 : regs' .x8 = regs .x8) (r9 : regs' .x9 = regs .x9)
    (i0 : M'.getMem (spOf R0 + 0x520#64) = mC.getMem (recA R0 k + 8#64))
    (i1 : M'.getMem (spOf R0 + 0x528#64) = mC.getMem (recA R0 k + 8#64) + mC.getMem (recA R0 k + 16#64) <<< 4)
    (i2 : M'.getMem (spOf R0 + 0x530#64) = spOf R0 + 0x4c8#64)
    (i3 : M'.getMem (spOf R0 + 0xd8#64) = mC.getMem (recA R0 k + 8#64)) :
    Q2 env l t bs live0 R0 m0 τ0 live regs' M' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel := by
  have G := h.g
  have sb := G.sub
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := G.heap.budget
  have ag := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _) (hf.mono fun x hx => .inr hx)
  have hfb : ∀ b ∈ fb, b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_left _ hb)
  have htb : ∀ b ∈ tb', b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_right _ hb)
  refine ⟨Vx.gs_store V G (hf.mono fun x ⟨c, hc, h1, h2⟩ => ⟨c, by
    unfold Wq2 at hc; unfold Wr32 wr32L; rcases hc with rfl | rfl | rfl | rfl <;> decide, h1, h2⟩) r2 r24 r26 r27,
    ?_, ?_, ?_, ⟨i0, i1, i2⟩, i3, ?_⟩
  · obtain ⟨f1, f2, f3⟩ := h.fsel
    refine ⟨f1, evec_keep f2 (ag.hk (by decide) (by decide)) (ag.blk hfb), ?_⟩
    rw [← f3]; exact ag.word (c := 0x4d8) (by decide) (by decide)
  · obtain ⟨f1, f2, f3⟩ := h.tsel
    refine ⟨f1, evec_keep f2 (ag.hk (by decide) (by decide)) (ag.blk htb), ?_⟩
    rw [← f3]; exact ag.word (c := 0x4f0) (by decide) (by decide)
  · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := h.words
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← w1]; exact ag.word (c := 0x170) (by decide) (by decide)
    · rw [← w2]; exact ag.word (c := 0x120) (by decide) (by decide)
    · rw [← w3]; exact ag.word (c := 0x4c8) (by decide) (by decide)
    · rw [← w4]; exact ag.word (c := 0x4d0) (by decide) (by decide)
    · rw [← w5]; exact ag.word (c := 0xe0) (by decide) (by decide)
    · rw [← w6]; exact ag.word (c := 0x168) (by decide) (by decide)
  · obtain ⟨g8, g9, -, -⟩ := h.rg
    exact ⟨r8.trans g8, r9.trans g9⟩

set_option rv_sym.heap true in
/-- **Labels 2841 to 2847**: record `k`'s fingerprints' iterator stored; to `Q2` at 2848. -/
theorem Vx.b32_r3a (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E} {tb' : List Hole} {tsel : List E}
    (h : P2 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel)
    (hk : ∀ regs' m', Q2 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts
      liveC regsC mC fb fsel tb' tsel → Run p i Q ret top rest m0 5696 regs' m') :
    Run p i Q ret top rest m0 5682 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hR : regs .x2 = top + 18446744073709550128#64 := h.g.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5696] with [hL] using []
  subst hP
  simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  refine hk _ _ (Vx.q2_mk V h ?_ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ?_ ?_ ?_ ?_)
    (by simpa only [MachineState.code_setMem] using hcd)
  · iterate 4 refine FrameW.setMem ?_ (Vx.blk_fsw V (by decide) (by decide))
    exact FrameW.refl _ _
  all_goals simp (disch := decide) only [blk_gs_ne, MachineState.getMem_setMem_eq, h.rg.2.2.1, h.rg.2.2.2]

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) in
/-- **`P3`, label 2852**: `Q2`, and record `k`'s fingerprints shifted by `beta` at `sp + 0x508` (owning `sb'`). -/
structure P3 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (fb : List Hole) (fsel : List E) (tb' : List Hole)
    (tsel : List E) (sb' : List Hole) : Prop where
  g : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1 k fs ts liveC regsC mC
    (fb ++ tb' ++ sb') (allocP (16 * (fwOf l V fp0 fp1 k).length) + allocP (16 * (tabOf l V fp0 fp1 k).length) +
      allocP (16 * (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.1.length))
  fsel : (fwOf l V fp0 fp1 k).mapM (·.eqAbove V.mid.pt) = some fsel ∧
    EVecAtH m (spOf R0 + 0x4d8#64) (fsel.map Model.limbs) fb ∧
    m.getMem (spOf R0 + 0x4d8#64) = BitVec.ofNat 64 (fwOf l V fp0 fp1 k).length
  tsel : (tabOf l V fp0 fp1 k).mapM (·.eqAbove V.mid.pt) = some tsel ∧
    EVecAtH m (spOf R0 + 0x4f0#64) (tsel.map Model.limbs) tb' ∧
    m.getMem (spOf R0 + 0x4f0#64) = BitVec.ofNat 64 (tabOf l V fp0 fp1 k).length
  shifted : EVecAtH m (spOf R0 + 0x508#64) (((sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.1.map
    ((sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2 + ·)).map Model.limbs) sb'
  words : m.getMem (spOf R0 + 0x170#64) = BitVec.ofNat 64 (16 * k) ∧
    m.getMem (spOf R0 + 0x120#64) = mC.getMem (recA R0 k + 56#64) ∧
    m.getMem (spOf R0 + 0x4c8#64) = mC.getMem (recA R0 k + 64#64) ∧
    m.getMem (spOf R0 + 0x4d0#64) = mC.getMem (recA R0 k + 72#64) ∧
    m.getMem (spOf R0 + 0xe0#64) = mC.getMem (recA R0 k) ∧
    m.getMem (spOf R0 + 0x168#64) = mC.getMem (recA R0 k + 24#64)
  d8 : m.getMem (spOf R0 + 0xd8#64) = mC.getMem (recA R0 k + 8#64)
  rg : regs .x8 = mC.getMem (recA R0 k + 48#64) ∧ regs .x9 = mC.getMem (recA R0 k + 32#64)

/-- The frame words the shifted fingerprints' call writes. -/
def Wp3 (c : Nat) : Prop := 0x508 ≤ c ∧ c < 0x520

set_option rv_sym.heap true in
/-- **Labels 2848 to 2851**: record `k`'s fingerprints shifted by `beta` into `sp + 0x508`; to `P3` at 2852. -/
theorem Vx.b32_r3b (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nH : Nat}
    (hSh : ShiftedC env p L.asSpecFromIterNestedEMapHe708b3b5_FromIter.idx nH) (hnH : 0x5d0 + nH ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E} {tb' : List Hole} {tsel : List E}
    (h : Q2 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel)
    (hk : ∀ live' regs' m' sb', P3 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb
      fp0 fp1 k fs ts liveC regsC mC fb fsel tb' tsel sb' → Run p i Q ret top rest m0 5704 regs' m') :
    Run p i Q ret top rest m0 5696 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have G := h.g
  have sb := G.sub
  have hk3 := G.h.model.2
  have hmod := G.h.model.1
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := G.heap.budget
  have nw : ∀ c, c < 0x4c8 → c ∉ wr32L → ¬ Wr32 c := fun c h1 h2 hw => by
    rcases hw with hw | hw
    · exact h2 hw
    · omega
  have nwr : ∀ o, o < 80 → ¬ Wr32 (0x3d0 + 80 * k + o) := fun o ho =>
    nw _ (by omega) (by simp only [wr32L, List.mem_cons, List.not_mem_nil, or_false]; omega)
  have wR : ∀ o, o + 8 ≤ 80 →
      m.getMem (recA R0 k + BitVec.ofNat 64 o) = mC.getMem (recA R0 k + BitVec.ofNat 64 o) :=
    fun o ho => by rw [ofNat_add2]; exact G.word (by omega) (nwr o (by omega))
  -- record `k`'s fingerprints, in `m`
  have hbl := G.h.records.2.1
  obtain ⟨hrec, -, -, -, -, -, -, hrb, -⟩ := G.h.records.2.2 0 (by rw [hbl]; omega)
  simp only [Nat.add_zero] at hrec hrb
  have hbfs : ∀ b ∈ bfs[0]'(by rw [hbl]; omega), b ∈ liveC := fun b hb =>
    sb.2.1 b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatten.2 ⟨_, List.getElem_mem _, hb⟩))))
  replace hrec : EVecAtH m (recA R0 k) (((sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.1).map Model.limbs)
      (bfs[0]'(by rw [hbl]; omega)) :=
    evec_keep hrec (G.agr.hk (by omega) ⟨nwr 0 (by omega), nwr 8 (by omega), nwr 16 (by omega)⟩) (G.agr.blk hbfs)
  have hbfs' : ∀ b ∈ bfs[0]'(by rw [hbl]; omega), b ∈ live := fun b hb => sb.1 b (hbfs b hb)
  obtain ⟨hlen, hovf, -, hel⟩ := pvec_blk hA V.hae hrec hbfs' (by decide) (sp := spOf R0)
  have hrd := evec_readAt hA hrec hbfs' (spOf R0)
  simp only [List.length_map] at hlen hovf hel hrd
  have w8 := wR 8 (by omega)
  have w16 := wR 16 (by omega)
  have hI0 : m.getMem (spOf R0 + 1312#64) = m.getMem (recA R0 k + 8#64) := h.iter.1.trans w8.symm
  have hI1 : m.getMem (spOf R0 + 1320#64) = m.getMem (recA R0 k + 8#64) +
      BitVec.ofNat 64 (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.1.length <<< 4 := by
    rw [h.iter.2.1]; erw [← w8, ← w16, hlen]
  have hI2 : m.getMem (spOf R0 + 1328#64) = spOf R0 + 0x4c8#64 := h.iter.2.2
  have e1328 : spOf R0 + 1312#64 + 16#64 = spOf R0 + 1328#64 := by rw [BitVec.add_assoc]; rfl
  have e1320 : spOf R0 + 1312#64 + 8#64 = spOf R0 + 1320#64 := by rw [BitVec.add_assoc]; rfl
  have hIB : (m.getMem (recA R0 k + 8#64) + BitVec.ofNat 64 (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.1.length <<<
      4).toNat = (m.getMem (recA R0 k + 8#64)).toNat + 16 * (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.1.length :=
    shl4 (by simpa [GenF.Layouts.E.byteSize] using hovf)
  have hR : regs .x2 = top + 18446744073709550128#64 := G.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5704] with [hL, hnH] using [hSh (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.1
    (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 live [] τ]
  all_goals subst hP
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero,
    Tactic.rf_get_x11, updReg_apply, reduceCtorEq, ite_false] at *
  all_goals try simp only [e1328, hI0, hI1, hI2]
  · have := V.stk; omega
  · exact V.static G.fr.frame
  · rw [hIB]
  · exact hrd.imp_left List.map_eq_nil_iff.1
  · exact fun j hj => by simpa using hel j hj
  · rw [V.frame_toNat (by decide)]; omega
  · exact .inl ⟨by rw [V.frame_toNat (by decide)]; omega, by rw [V.frame_toNat (by decide)]; omega⟩
  · rw [h.words.2.2.1]; exact congrArg Prod.fst hrb
  · rw [show spOf R0 + 1224#64 + BitVec.ofNat 64 GenF.Layouts.E.c1 = spOf R0 + 0x4d0#64 by
      rw [BitVec.add_assoc]; rfl, h.words.2.2.2.1]; exact congrArg Prod.snd hrb
  · exact ⟨g, hA, by simp, hτg⟩
  · intro fr st r' m' hS hacc
    refine V.hstop fr st r' m' ⟨hS.1, .inl (stop_room hS.2 hτ ?_)⟩ hacc
    simp only [shiftedP, sliceBytes, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x11, e1320, hI0, hI1]
    rw [hIB, Nat.add_sub_cancel_left, fwOf_len, tabOf_len, fp_len hmod.2.1 hmod.2.2.1]
    have := sel_peak3 l bc hk3
    simp only [allocP] at this ⊢
    split_ifs at this ⊢ <;> omega
  · have hspL : env.stackLimit.toNat ≤ (spOf R0).toNat := by omega
    obtain ⟨g1, lv1, hA1, hPR1, b0, rfl, -, hev⟩ := hret1_16
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at hev
    have hD : shiftedP (updReg (Tactic.rf (regs .x0) L.s104.hi (spOf R0) (regs .x3) (regs .x4) (regs .x5)
        (regs .x6) (regs .x7) (regs .x8) (regs .x9) (spOf R0 + 1288#64) (spOf R0 + 1312#64) (regs .x12) (regs .x13)
        (regs .x14) (regs .x15) (regs .x16) (regs .x17) (regs .x18) (regs .x19) (regs .x20) (regs .x21) (regs .x22)
        (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31))
        .x1 (L.base + 11408#64)) m = allocP (16 * (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.1.length) := by
      simp only [shiftedP, sliceBytes, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x11, e1320, hI0, hI1,
        hIB, Nat.add_sub_cancel_left]
      rfl
    have H := HeapAt.call G.heap ⟨g, hA, by simp, hτg⟩ hτ hA1 hPR1 rfl
    rw [hD, List.append_assoc, Nat.add_assoc] at H
    have hf : FrameW (fun x => StepW env live (spOf R0) x ∨ FSb R0 Wp3 x) m m1 := fun a ha => hret1_14 a fun hw => by
      refine ha ?_
      rcases heapW_split hw with h' | ⟨h1, h2⟩
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2] at h'
        exact .inl h'
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10,
          V.frame_toNat (c := 1288) (by decide)] at h1 h2
        exact .inr ⟨a.toNat - (spOf R0).toNat, ⟨by omega, by omega⟩, by omega, by omega⟩
    have ag := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _) hf
    have hfb : ∀ b ∈ fb, b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_left _ hb)
    have htb : ∀ b ∈ tb', b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_right _ hb)
    refine hk _ _ m1 b0 ⟨Vx.gs_run V G hA sb.1 sb.2.2.2 (fun c hc => .inr (by unfold Wp3 at hc; omega)) hf H
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..), ?_, ?_, hev, ?_,
      ?_, ?_⟩ (by rw [hret1_17]; exact hcd)
    · obtain ⟨f1, f2, f3⟩ := h.fsel
      refine ⟨f1, evec_keep f2 (ag.hk (by decide) (by unfold Wp3; decide)) (ag.blk hfb), ?_⟩
      rw [← f3]; exact ag.word (c := 0x4d8) (by decide) (by unfold Wp3; decide)
    · obtain ⟨f1, f2, f3⟩ := h.tsel
      refine ⟨f1, evec_keep f2 (ag.hk (by decide) (by unfold Wp3; decide)) (ag.blk htb), ?_⟩
      rw [← f3]; exact ag.word (c := 0x4f0) (by decide) (by unfold Wp3; decide)
    · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := h.words
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← w1]; exact ag.word (c := 0x170) (by decide) (by unfold Wp3; decide)
      · rw [← w2]; exact ag.word (c := 0x120) (by decide) (by unfold Wp3; decide)
      · rw [← w3]; exact ag.word (c := 0x4c8) (by decide) (by unfold Wp3; decide)
      · rw [← w4]; exact ag.word (c := 0x4d0) (by decide) (by unfold Wp3; decide)
      · rw [← w5]; exact ag.word (c := 0xe0) (by decide) (by unfold Wp3; decide)
      · rw [← w6]; exact ag.word (c := 0x168) (by decide) (by unfold Wp3; decide)
    · rw [← h.d8]; exact ag.word (c := 0xd8) (by decide) (by unfold Wp3; decide)
    · simp only [Tactic.rf_get_x8, Tactic.rf_get_x9]
      exact h.rg

/-- **Labels 2841 to 2851**: from `P2` to `P3` at 2852. -/
theorem Vx.b32_r3 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nH : Nat}
    (hSh : ShiftedC env p L.asSpecFromIterNestedEMapHe708b3b5_FromIter.idx nH) (hnH : 0x5d0 + nH ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E} {tb' : List Hole} {tsel : List E}
    (h : P2 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel)
    (hk : ∀ live' regs' m' sb', P3 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb
      fp0 fp1 k fs ts liveC regsC mC fb fsel tb' tsel sb' → Run p i Q ret top rest m0 5704 regs' m') :
    Run p i Q ret top rest m0 5682 regs m :=
  Vx.b32_r3a V h fun _ _ hq => Vx.b32_r3b V hSh hnH hq hk

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.b32_r3' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.b32_r3

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.side_budget' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms side_budget

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
