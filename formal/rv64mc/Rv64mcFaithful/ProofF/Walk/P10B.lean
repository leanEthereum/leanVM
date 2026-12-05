/-
  Rv64mcFaithful.ProofF.Walk.P10B

  **P10's box stores** (labels 935 to 964): from `S935`, the ring claim's ten words stored into the box (the ring
  weight's six from its copy at `sp + 0x3c0`, `QKECCAK`'s placement, the ring switch's value), the stack claims'
  header at `sp + 0x358` (capacity 1, the box, length 1) and `extend_desugared`'s iterator at `sp + 0x418` (the
  claims' start and end, the layout), to `S965`.

  ## Main definitions

  * `mb4`, `mb10`, `ms10`, `Ob10`, `S965`

  ## Main results

  * `ne_of_toNat10`, `mb10_keep`, `mb10_get`, `ms10_keep`, `ms10_get`, `keep10b`, `e48_10`, `s965_of10`, `seg10B1`
-/

import Rv64mcFaithful.ProofF.Walk.P10A
import Rv64mcFaithful.ProofF.Walk.P9Ring

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK evec_move ring_move)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The box's first four stores** (labels 941 to 944): the ring weight's point header and the coefficients'
capacity, from the copy at `sp + 0x3c0`. -/
def mb4 (M : MachineState) (a sp : Word) : MachineState :=
  (((M.setMem a (M.getMem (sp + 960#64))).setMem (a + 8#64) (M.getMem (sp + 968#64))).setMem (a + 16#64)
    (M.getMem (sp + 976#64))).setMem (a + 24#64) (M.getMem (sp + 984#64))

/-- **The box's ten stores** (labels 941 to 952): `mb4`, the coefficients' pointer and length, then `w48` to `w72`
(the placement's two words, the value's limbs). -/
def mb10 (M : MachineState) (a sp w48 w56 w64 w72 : Word) : MachineState :=
  ((((((mb4 M a sp).setMem (a + 32#64) (M.getMem (sp + 992#64))).setMem (a + 40#64)
    (M.getMem (sp + 1000#64))).setMem (a + 48#64) w48).setMem (a + 56#64) w56).setMem (a + 64#64) w64).setMem
    (a + 72#64) w72

/-- **The frame's six stores** (labels 957 to 964): the stack claims' header (`1`, the box `a`, `1`) and the
iterator (`p`, `p + 48 n`, the layout at `sp + 0x4f0`). -/
def ms10 (M : MachineState) (sp a p n : Word) : MachineState :=
  (((((M.setMem (sp + 856#64) 1#64).setMem (sp + 864#64) a).setMem (sp + 872#64) 1#64).setMem (sp + 1048#64)
    p).setMem (sp + 1056#64) (p + (n <<< 5 + n <<< 4))).setMem (sp + 1064#64) (sp + 1264#64)

/-- The frame words labels 957 to 964 write: the stack claims' header and the iterator. -/
abbrev Ob10 (sp a : Word) : Prop :=
  (sp.toNat + 0x358 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x370) ∨ (sp.toNat + 0x418 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x430)

theorem ne_of_toNat10 {x y : Word} (h : x.toNat ≠ y.toNat) : x ≠ y := fun e => h (congrArg _ e)

/-- The box's stores write its 80 bytes only. -/
theorem mb10_keep {M : MachineState} {a sp w48 w56 w64 w72 y : Word} (ha : a.toNat + 80 ≤ 2 ^ 64)
    (hy : y.toNat < a.toNat ∨ a.toNat + 80 ≤ y.toNat) :
    (mb10 M a sp w48 w56 w64 w72).getMem y = M.getMem y ∧ (mb4 M a sp).getMem y = M.getMem y := by
  have ne : ∀ k : Nat, k < 80 → y ≠ a + BitVec.ofNat 64 k := fun k hk h => by
    have := congrArg BitVec.toNat h; rw [toNat_add_lt (by omega)] at this; omega
  have ne0 : y ≠ a := by simpa using ne 0 (by omega)
  unfold mb10 mb4
  refine ⟨?_, ?_⟩ <;>
    simp only [MachineState.getMem_setMem_ne (ne 72 (by omega)), MachineState.getMem_setMem_ne (ne 64 (by omega)),
      MachineState.getMem_setMem_ne (ne 56 (by omega)), MachineState.getMem_setMem_ne (ne 48 (by omega)),
      MachineState.getMem_setMem_ne (ne 40 (by omega)), MachineState.getMem_setMem_ne (ne 32 (by omega)),
      MachineState.getMem_setMem_ne (ne 24 (by omega)), MachineState.getMem_setMem_ne (ne 16 (by omega)),
      MachineState.getMem_setMem_ne (ne 8 (by omega)), MachineState.getMem_setMem_ne ne0]

/-- The box's ten words. -/
theorem mb10_get {M : MachineState} {a sp w48 w56 w64 w72 : Word} (ha : a.toNat + 80 ≤ 2 ^ 64) (j : Nat)
    (hj : j < 10) :
    (mb10 M a sp w48 w56 w64 w72).getMem (a + BitVec.ofNat 64 (8 * j)) =
      [M.getMem (sp + 960#64), M.getMem (sp + 968#64), M.getMem (sp + 976#64), M.getMem (sp + 984#64),
        M.getMem (sp + 992#64), M.getMem (sp + 1000#64), w48, w56, w64, w72][j]! := by
  have e : ∀ k : Nat, k < 80 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ j k : Nat, j < 80 → k < 80 → j ≠ k → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k :=
    fun j k hj hk hjk h => by have := congrArg BitVec.toNat h; rw [e j hj, e k hk] at this; omega
  unfold mb10 mb4
  interval_cases j <;> simp [MachineState.getMem_setMem_ne, ne]

/-- The frame's six stores write their six words only. -/
theorem ms10_keep {M : MachineState} {sp a p n y : Word}
    (hy : ∀ o ∈ [856, 864, 872, 1048, 1056, 1064], y ≠ sp + BitVec.ofNat 64 o) :
    (ms10 M sp a p n).getMem y = M.getMem y := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hy
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
  unfold ms10
  simp only [MachineState.getMem_setMem_ne h1, MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h3,
    MachineState.getMem_setMem_ne h4, MachineState.getMem_setMem_ne h5, MachineState.getMem_setMem_ne h6]

/-- The frame's six words. -/
theorem ms10_get (hO : Ok V L need) {M : MachineState} {a p n : Word} :
    (ms10 M V.sp a p n).getMem (V.sp + 856#64) = 1#64 ∧ (ms10 M V.sp a p n).getMem (V.sp + 864#64) = a ∧
    (ms10 M V.sp a p n).getMem (V.sp + 872#64) = 1#64 ∧ (ms10 M V.sp a p n).getMem (V.sp + 1048#64) = p ∧
    (ms10 M V.sp a p n).getMem (V.sp + 1056#64) = p + (n <<< 5 + n <<< 4) ∧
    (ms10 M V.sp a p n).getMem (V.sp + 1064#64) = V.sp + 1264#64 := by
  unfold ms10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := exact hO.sl_ne (by decide) (by decide) (of_decide_eq_true rfl)) only [MachineState.getMem_setMem_ne,
      MachineState.getMem_setMem_eq]

/-- **Label 965**: the box filled and its header at `sp + 0x358` (`StackClaimsAtH` of the ring claim, owning the
box and the ring weight's blocks), the iterator at `sp + 0x418`; `S935`'s frame, model, point, claims, slices,
transcript and heap. -/
structure S965 (V : Ent) (v : Cut.V) (k : Cut.Bk) (bW : List Hole) (b : Hole) (lv : List Hole) (r : Reg → Word)
    (M : MachineState) : Prop where
  fix : Fix8 V v k r M
  model : Cut.RunR V.bc V.pi V.pf v
  point : Cut.PubPt V.R0 M v k.bP
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) v.claims k.bC
  slices : ∃ c, r .x19 = BitVec.ofNat 64 c ∧ v.ko.inputs.2.length ≤ c ∧ c < 2 ^ 60 ∧ BufH (r .x22) (16 * c) k.bK
  regs : r .x2 = V.sp ∧ r .x23 = BitVec.ofNat 64 v.kS ∧ r .x24 = BitVec.ofNat 64 v.kE
  stk : StackClaimsAtH M (V.sp + 856#64) [(.placedRing v.q v.rs.2, v.rs.1)] ([b] ++ bW) ∧
    M.getMem (V.sp + 856#64) = 1#64
  iter : M.getMem (V.sp + 1048#64) = M.getMem (V.sp + 816#64) ∧
    M.getMem (V.sp + 1056#64) = M.getMem (V.sp + 816#64) + BitVec.ofNat 64 (48 * v.claims.length) ∧
    M.getMem (V.sp + 1064#64) = V.sp + 1264#64
  tr : Cut.Tr V.env V.pbs V.R0 M v.t8
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW ++ [b]) 10
    (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims v.ko).length) +
      alignSize GenF.Layouts.StackClaim.byteSize)

/-- **`C9`'s frame, point, claims and transcript kept** by a run within `WS` over blocks in use that include the
cut's and the entry's, its frame words in `O10` from `0x358`: `Fix8`, the frame words outside, the blocks held. -/
theorem keep10b (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv lvp own : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {j oc : Nat} {t : Model.TState} {out : Word → Prop} (hF : Fix8 V v k r M)
    (hpt : Cut.PubPt V.R0 M v k.bP) (hcl : ColumnClaimsAtH M (Cut.sl V.R0 0x328) v.claims k.bC)
    (htr : Cut.Tr V.env V.pbs V.R0 M t)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc)
    (hown : ∀ b ∈ k.toM ++ k.bC ++ k.bP ++ k.bK, b ∈ own)
    (hlvp : ∀ b ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ V.live, b ∈ lvp)
    (hf : FrameW (WS V lvp out) M M') (hout : ∀ a, out a → O10 V.sp a ∧ V.sp.toNat + 0x358 ≤ a.toNat)
    (h2 : r' .x2 = V.sp) (hst : V.env.Static M') (hcd : M'.code = M.code) :
    Fix8 V v k r' M' ∧ Cut.PubPt V.R0 M' v k.bP ∧ ColumnClaimsAtH M' (Cut.sl V.R0 0x328) v.claims k.bC ∧
      Cut.Tr V.env V.pbs V.R0 M' t ∧
      (∀ o, o < 0x620 → (o + 8 ≤ 0x358 ∨ 0x478 ≤ o) → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o)) ∧
      BK M M' (k.toM ++ k.bC ++ k.bP ++ k.bK) := by
  have hfrn := hO.frn
  have hal16 : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hO10 : ∀ a, out a → V.sp.toNat + 0x358 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x478 := fun a ha => by
    have := hout a ha; unfold O10 at this; omega
  have ks : ∀ o, o < 0x620 → (o + 8 ≤ 0x358 ∨ 0x478 ≤ o) →
      M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o h1 h3 => by
    rw [hO.sl_eq]
    refine hf _ (hO.mw_frame (by rw [hO.sl_toNat h1]; omega) fun ho => ?_)
    have := hO10 _ ho
    rw [hO.sl_toNat h1] at this
    omega
  have hlvO : ∀ b ∈ k.toM ++ k.bC ++ k.bP ++ k.bK, b ∈ lvp ∧ InHeapB V.env b := fun b hb =>
    ⟨hlvp b (List.mem_append_left _ hb), (hH.fresh b (hown b hb)).2⟩
  have bk : BK M M' (k.toM ++ k.bC ++ k.bP ++ k.bK) := fun y hy =>
    hf y (hO.mw_blk9r hlvO (fun a ha => (hO10 a ha).1.trans' (by omega)) hy)
  have bks : ∀ bs : List Hole, (∀ b ∈ bs, b ∈ k.toM ++ k.bC ++ k.bP ++ k.bK) → BK M M' bs :=
    fun bs hs y ⟨b, hb, hm⟩ => bk y ⟨b, hs b hb, hm⟩
  have wk : ∀ o n, o + n ≤ 0x358 → n % 8 = 0 → WK M M' (Cut.sl V.R0 o) (Cut.sl V.R0 o) n :=
    fun o n h1 h8 o' h4 h5 => by
      rw [Rv64mc.ProofF.Layout.addN]; exact ks _ (by omega) (by omega)
  have hmM : ∀ b ∈ k.toM, b ∈ own := fun b hb =>
    hown b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))
  have hfix := (hO.fix10_keep hF hH hmM hf
    (fun a ha => by have := (hout a ha).1; unfold O10 at this; unfold O10w; omega)
    (fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact hlvp b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ hb))))
      · exact hlvp b (List.mem_append_right _ hb)) h2 hst hcd).2.2 (fun a ha => (hout a ha).1)
  obtain ⟨hpe, hp340, hpc0⟩ := hpt
  refine ⟨hfix, ⟨evec_move hpe (wk _ _ (by decide) (by decide)) (bks _ fun b hb =>
      List.mem_append_left _ (List.mem_append_right _ hb)),
      by rw [ks 0x340 (by decide) (by decide)]; exact hp340,
      by rw [ks 0xc0 (by decide) (by decide), ks 0x348 (by decide) (by decide)]; exact hpc0⟩,
    claims_keep8 hcl (ks 0x328 (by decide) (by decide)) ?_ ?_ (bks _ fun b hb =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))),
    hO.tr_ws (fun a ha => by have := hO10 a ha; omega)
      (fun a ha => by have := hO10 a ha; simp only [GenF.Layouts.Transcript.byteSize]; omega) htr hf
      (fun b hb => hlvp b (List.mem_append_right _ hb)), ks, bk⟩
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x330 (by decide) (by decide)
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x338 (by decide) (by decide)

/-- The claims' end, `48 n` as the code computes it (`(n << 5) + (n << 4)`, labels 953 to 956). -/
theorem e48_10 (x : Nat) : BitVec.ofNat 64 x <<< 5 + BitVec.ofNat 64 x <<< 4 = BitVec.ofNat 64 (48 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **`S965` from `S935`** past the box's ten stores and the frame's six. -/
theorem s965_of10 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bW : List Hole} {b : Hole} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : S935 V v k bW b lv r M) {r' : Reg → Word} (h2 : r' .x2 = V.sp)
    (h19 : r' .x19 = r .x19) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) :
    S965 V v k bW b lv r' (ms10 (mb10 M (r .x10) V.sp (r .x8) (r .x9) (r .x21) (r .x18)) V.sp (r .x10)
      ((mb4 M (r .x10) V.sp).getMem (V.sp + 816#64)) ((mb4 M (r .x10) V.sp).getMem (V.sp + 824#64))) := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hst0 := V.env.stat_le_stack
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  obtain ⟨hba, hbs, hbi⟩ := hS.box
  have hbi' := hbi
  unfold InHeapB at hbi'
  have hbs' : b.size = 80 := by rw [hbs]; rfl
  obtain ⟨-, -, -, hlimbs, h8, h9, hqv⟩ := hS.regs
  have ha80 : (r .x10).toNat + 80 ≤ V.env.alloc.top := by omega
  have hnd := hS.heap.nodup
  have hbX : b ∉ k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW := fun h =>
    (List.nodup_append.1 hnd).2.2 b h b (List.mem_singleton_self _) rfl
  have hbL : b ∉ V.live := (hS.heap.fresh b (List.mem_append_right _ (List.mem_singleton_self _))).1
  have hblv : b ∈ lv := heapAt_mem8 hS.heap (List.mem_append_right _ (List.mem_singleton_self _))
  have hbm : ∀ y : Word, (r .x10).toNat ≤ y.toNat → y.toNat < (r .x10).toNat + 80 → b.Mem y.toNat := fun y h1 h3 => by
    simp only [Hole.Mem, Hole.stop]; omega
  -- the six frame words lie above the heap
  have hsne : ∀ y : Word, y.toNat < V.env.alloc.top → ∀ o ∈ [856, 864, 872, 1048, 1056, 1064],
      y ≠ V.sp + BitVec.ofNat 64 o := fun y hy o ho => ne_of_toNat10 (by
    have : o < 0x620 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    rw [esl o this]; omega)
  set M2 := ms10 (mb10 M (r .x10) V.sp (r .x8) (r .x9) (r .x21) (r .x18)) V.sp (r .x10)
    ((mb4 M (r .x10) V.sp).getMem (V.sp + 816#64)) ((mb4 M (r .x10) V.sp).getMem (V.sp + 824#64)) with hM2
  have hkeep : ∀ y : Word, (y.toNat < (r .x10).toNat ∨ (r .x10).toNat + 80 ≤ y.toNat) →
      (∀ o ∈ [856, 864, 872, 1048, 1056, 1064], y ≠ V.sp + BitVec.ofNat 64 o) → M2.getMem y = M.getMem y :=
    fun y h1 h3 => by rw [hM2, ms10_keep h3, (mb10_keep (by omega) h1).1]
  have g : ∀ j, j < 10 → M2.getMem (r .x10 + BitVec.ofNat 64 (8 * j)) =
      [M.getMem (V.sp + 960#64), M.getMem (V.sp + 968#64), M.getMem (V.sp + 976#64), M.getMem (V.sp + 984#64),
        M.getMem (V.sp + 992#64), M.getMem (V.sp + 1000#64), r .x8, r .x9, r .x21, r .x18][j]! := fun j hj => by
    rw [hM2, ms10_keep (hsne _ (by rw [toNat_add_lt (by omega)]; omega)), mb10_get (by omega) j hj]
  have g0 : M2.getMem (r .x10) = M.getMem (V.sp + 960#64) := by simpa using g 0 (by decide)
  have g48 : M2.getMem (r .x10 + 48#64) = r .x8 := by simpa using g 6 (by decide)
  have g56 : M2.getMem (r .x10 + 56#64) = r .x9 := by simpa using g 7 (by decide)
  have g64 : M2.getMem (r .x10 + 64#64) = r .x21 := by simpa using g 8 (by decide)
  have g72 : M2.getMem (r .x10 + 72#64) = r .x18 := by simpa using g 9 (by decide)
  have hp816 : (mb4 M (r .x10) V.sp).getMem (V.sp + 816#64) = M.getMem (V.sp + 816#64) :=
    (mb10_keep (w48 := r .x8) (w56 := r .x9) (w64 := r .x21) (w72 := r .x18) (by omega)
      (.inr (by rw [esl 816 (by decide)]; omega))).2
  have hp824 : (mb4 M (r .x10) V.sp).getMem (V.sp + 824#64) = M.getMem (V.sp + 824#64) :=
    (mb10_keep (w48 := r .x8) (w56 := r .x9) (w64 := r .x21) (w72 := r .x18) (by omega)
      (.inr (by rw [esl 824 (by decide)]; omega))).2
  -- the frames
  have hf1 : FrameW (fun y => (r .x10).toNat ≤ y.toNat ∧ y.toNat < (r .x10).toNat + 80) M
      (mb10 M (r .x10) V.sp (r .x8) (r .x9) (r .x21) (r .x18)) := fun y hy => (mb10_keep (by omega) (by omega)).1
  have hf2 : FrameW (fun y => ∃ o ∈ [856, 864, 872, 1048, 1056, 1064], y = V.sp + BitVec.ofNat 64 o)
      (mb10 M (r .x10) V.sp (r .x8) (r .x9) (r .x21) (r .x18)) M2 := fun y hy =>
    ms10_keep fun o ho h => hy ⟨o, ho, h⟩
  have hstk : ∀ y : Word, (∃ o ∈ [856, 864, 872, 1048, 1056, 1064], y = V.sp + BitVec.ofNat 64 o) →
      Ob10 V.sp y := fun y ⟨o, ho, he⟩ => by
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Ob10 <;> rw [esl _ (by decide)] <;> omega
  have hH1 := heapAt_blk8 hS.heap hf1 fun y hy =>
    ⟨b, List.mem_append_right _ (List.mem_singleton_self _), hbm y hy.1 hy.2⟩
  have hH2 := heapAt_stk hH1 hf2 fun y hy => by have := hstk y hy; unfold Ob10 at this; omega
  have hlvX : ∀ x ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ V.live, x ∈ lv ∧ x ≠ b := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨heapAt_mem8 hS.heap (List.mem_append_left _ (List.mem_append_left _ hx)),
        fun he => hbX (he ▸ List.mem_append_left _ hx)⟩
    · exact ⟨heapAt_sub hS.heap x hx, fun he => hbL (he ▸ hx)⟩
  have hfw : FrameW (WS V (k.toM ++ k.bC ++ k.bP ++ k.bK ++ V.live) (Ob10 V.sp)) M M2 := fun y hy => by
    refine hkeep y ?_ fun o ho he => hy (.inr (.inl (hstk y ⟨o, ho, he⟩)))
    by_contra hc
    refine hy (.inr (.inr (.inr ⟨by omega, by omega, ?_⟩)))
    rintro ⟨x, hx, -, hm⟩
    exact (hlvX x hx).2 (heapAt_disj8 hS.heap x (hlvX x hx).1 b hblv _ hm (hbm y (by omega) (by omega)))
  have hst : V.env.Static M2 := by
    refine V.env.static_frameW hS.fix.md.fr.static (W := fun y => ((r .x10).toNat ≤ y.toNat ∧
      y.toNat < (r .x10).toNat + 80) ∨ ∃ o ∈ [856, 864, 872, 1048, 1056, 1064], y = V.sp + BitVec.ofNat 64 o)
      (fun y hy => (hf2 y fun h => hy (.inr h)).trans (hf1 y fun h => hy (.inl h))) fun y hy => ?_
    rcases hy with hy | hy
    · omega
    · have := hstk y hy; unfold Ob10 at this; omega
  have hcd : M2.code = M.code := by simp only [hM2, ms10, mb10, mb4, MachineState.code_setMem]
  obtain ⟨hfix, hpt, hcl, htr, ks, -⟩ := keep10b hO hS.fix hS.point hS.claims hS.tr hS.heap
    (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)) (fun x hx => hx) hfw
    (fun y hy => by unfold Ob10 at hy; unfold O10; omega) h2 hst hcd
  have e816 : M2.getMem (V.sp + 816#64) = M.getMem (V.sp + 816#64) := by
    have := ks 0x330 (by decide) (by decide); rwa [hO.sl_eq] at this
  obtain ⟨c0, -, -, hl0, -⟩ := Cut.ClaimBuf.of_vec8 hS.claims
  have e824 : M.getMem (V.sp + 824#64) = BitVec.ofNat 64 v.claims.length := by
    rw [← hl0, hO.sl_eq, BitVec.add_assoc]; rfl
  -- the ring weight's words at the box
  obtain ⟨bp, bc, hbW, hpe, hce⟩ := hS.rw
  obtain ⟨cap, ptr, -, -, hc, -, -, -, -, hpl, -⟩ := hpe
  simp only [GenF.Layouts.RingWeight.point, GenF.Layouts.Vec.cap, BitVec.add_zero] at hc
  rw [hO.sl_eq] at hc
  simp only [GenF.Layouts.E.byteSize] at hpl
  have hwk : WK M M2 (Cut.sl V.R0 0x3c0) (r .x10) 48 := fun o ho h8 => by
    rw [hO.sl_eq, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    obtain rfl | rfl | rfl | rfl | rfl | rfl : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by omega
    · simpa using g 0 (by decide)
    · simpa using g 1 (by decide)
    · simpa using g 2 (by decide)
    · simpa using g 3 (by decide)
    · simpa using g 4 (by decide)
    · simpa using g 5 (by decide)
  have hbk : BK M M2 bW := fun y ⟨x, hx, hm⟩ => by
    have hxo : x ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW ++ [b] := List.mem_append_left _ (List.mem_append_right _ hx)
    have hxb : x ≠ b := fun he => hbX (he ▸ List.mem_append_right _ hx)
    have hi := (hS.heap.fresh x hxo).2
    unfold InHeapB at hi
    simp only [Hole.Mem, Hole.stop] at hm
    refine hkeep y ?_ (hsne y (by omega))
    by_contra hc
    exact hxb (heapAt_disj8 hS.heap x (heapAt_mem8 hS.heap hxo) b hblv _ (by simp only [Hole.Mem, Hole.stop]; omega)
      (hbm y (by omega) (by omega)))
  have hSC : StackClaimsAtH M2 (V.sp + 856#64) [(.placedRing v.q v.rs.2, v.rs.1)] ([b] ++ bW) := by
    refine ⟨1, r .x10, [b], [bW], ?_, ?_, ?_, by simp, by decide, ?_, ?_, by simp, ?_, by simp⟩
    · simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]; exact (ms10_get hO).1
    · simp only [GenF.Layouts.Vec.ptr, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
      exact (ms10_get hO).2.1
    · simp only [GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
      rw [(ms10_get hO).2.2.1]; rfl
    · simp only [GenF.Layouts.StackClaim.byteSize]; omega
    · exact .inr ⟨by decide, b, rfl, hba, by rw [hbs]; rfl⟩
    · intro j hj hj'
      simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      simp only [List.getElem_cons_zero, GenF.Layouts.StackClaim.byteSize, GenF.Layouts.StackClaim.f0,
        GenF.Layouts.StackClaim.f1, Nat.mul_zero, BitVec.add_zero, StackWeightAtH,
        GenF.Layouts.StackWeight.tagOffset, GenF.Layouts.StackWeight.PlacedRing.f0,
        GenF.Layouts.StackWeight.PlacedRing.f1]
      refine ⟨⟨?_, ⟨hqv, ?_, ?_⟩, ring_move hS.rw hwk hbk⟩, ?_, ?_⟩
      · simp only [GenF.Layouts.StackWeight.nicheVariants, GenF.Layouts.StackWeight.nicheStart]
        rw [g0, hc, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
      · simp only [GenF.Layouts.Placement.variables, BitVec.add_zero]; rw [g48, h8]
      · simp only [GenF.Layouts.Placement.index, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
        rw [g56, h9]
      · simp only [GenF.Layouts.E.c0, BitVec.add_zero]; rw [g64]; exact congrArg Prod.fst hlimbs
      · simp only [GenF.Layouts.E.c1, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
        rw [g72]; exact congrArg Prod.snd hlimbs
  obtain ⟨c, e19, hlen, hc60, hKb⟩ := hS.slices
  refine ⟨hfix, hS.model, hpt, hcl, ⟨c, h19.trans e19, hlen, hc60, h22 ▸ hKb⟩,
    ⟨h2, h23.trans hS.regs.2.1, h24.trans hS.regs.2.2.1⟩, ⟨hSC, (ms10_get hO).1⟩,
    ⟨?_, ?_, (ms10_get hO).2.2.2.2.2⟩, htr, hH2⟩
  · rw [(ms10_get hO).2.2.2.1, hp816, e816]
  · rw [(ms10_get hO).2.2.2.2.1, hp816, hp824, e824, e48_10, e816]

set_option rv_sym.heap true in
/-- **Labels 935 to 964**: from `S935`, the box's ten stores and the frame's six, to `S965` at label 965. -/
theorem seg10B1 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {bW : List Hole} {b : Hole} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : S935 V v k bW b lv r M)
    (hK : ∀ r M, S965 V v k bW b lv r M → At V 1930 r M) : At V 1870 r M := by
  have hfr := hS.fix.md.fr
  have hp := hO.fx.ctx.hp
  have hfrn := hO.frn
  have hly := V.env.layout
  have h2 : r .x2 = V.sp := hS.regs.1
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  obtain ⟨hba, hbs, hbi⟩ := hS.box
  unfold InHeapB at hbi
  have hbs' : b.size = 80 := by rw [hbs]; rfl
  have hkey : ∀ x : Word, (x = r .x10 ∨ ∃ o, o + 8 ≤ 80 ∧ o % 8 = 0 ∧ x = r .x10 + BitVec.ofNat 64 o) →
      inWindow x 8 = true ∧ x.toNat % 8 = 0 ∧ ∀ m' : MachineState, m'.code = M.code → noCodeAt m' x 8 = true := by
    intro x hx
    have e : x.toNat + 8 ≤ (r .x10).toNat + 80 ∧ (r .x10).toNat ≤ x.toNat ∧ x.toNat % 8 = 0 := by
      rcases hx with rfl | ⟨o, h1, h3, rfl⟩
      · omega
      · rw [toNat_add_ofNat (by omega)]; omega
    have hw : inWindow x 8 = true := hWs.heap (by omega) (by omega)
    exact ⟨hw, e.2.2, fun m' hc => (hWs.after hc).noCodeAt hw (by decide)⟩
  unfold At Layout.Frame.At
  have hR := h2
  rv_introT hR
  rv_symTH hp stop [1930]
  · exact (hkey _ (.inl rfl)).1
  · exact (hkey _ (.inl rfl)).2.1
  · exact (hkey _ (.inl rfl)).2.2 _ rfl
  · exact (hkey _ (.inr ⟨8, by decide, by decide, rfl⟩)).1
  · exact (hkey _ (.inr ⟨8, by decide, by decide, rfl⟩)).2.1
  · exact (hkey _ (.inr ⟨8, by decide, by decide, rfl⟩)).2.2 _ (by simp only [MachineState.code_setMem])
  · exact (hkey _ (.inr ⟨16, by decide, by decide, rfl⟩)).1
  · exact (hkey _ (.inr ⟨16, by decide, by decide, rfl⟩)).2.1
  · exact (hkey _ (.inr ⟨16, by decide, by decide, rfl⟩)).2.2 _ (by simp only [MachineState.code_setMem])
  · exact (hkey _ (.inr ⟨24, by decide, by decide, rfl⟩)).1
  · exact (hkey _ (.inr ⟨24, by decide, by decide, rfl⟩)).2.1
  · exact (hkey _ (.inr ⟨24, by decide, by decide, rfl⟩)).2.2 _ (by simp only [MachineState.code_setMem])
  · exact (hkey _ (.inr ⟨32, by decide, by decide, rfl⟩)).1
  · exact (hkey _ (.inr ⟨32, by decide, by decide, rfl⟩)).2.1
  · exact (hkey _ (.inr ⟨32, by decide, by decide, rfl⟩)).2.2 _ (by simp only [MachineState.code_setMem])
  · exact (hkey _ (.inr ⟨40, by decide, by decide, rfl⟩)).1
  · exact (hkey _ (.inr ⟨40, by decide, by decide, rfl⟩)).2.1
  · exact (hkey _ (.inr ⟨40, by decide, by decide, rfl⟩)).2.2 _ (by simp only [MachineState.code_setMem])
  · exact (hkey _ (.inr ⟨48, by decide, by decide, rfl⟩)).1
  · exact (hkey _ (.inr ⟨48, by decide, by decide, rfl⟩)).2.1
  · exact (hkey _ (.inr ⟨48, by decide, by decide, rfl⟩)).2.2 _ (by simp only [MachineState.code_setMem])
  · exact (hkey _ (.inr ⟨56, by decide, by decide, rfl⟩)).1
  · exact (hkey _ (.inr ⟨56, by decide, by decide, rfl⟩)).2.1
  · exact (hkey _ (.inr ⟨56, by decide, by decide, rfl⟩)).2.2 _ (by simp only [MachineState.code_setMem])
  · exact (hkey _ (.inr ⟨64, by decide, by decide, rfl⟩)).1
  · exact (hkey _ (.inr ⟨64, by decide, by decide, rfl⟩)).2.1
  · exact (hkey _ (.inr ⟨64, by decide, by decide, rfl⟩)).2.2 _ (by simp only [MachineState.code_setMem])
  · exact (hkey _ (.inr ⟨72, by decide, by decide, rfl⟩)).1
  · exact (hkey _ (.inr ⟨72, by decide, by decide, rfl⟩)).2.1
  · exact (hkey _ (.inr ⟨72, by decide, by decide, rfl⟩)).2.2 _ (by simp only [MachineState.code_setMem])
  · exact hK _ _ (s965_of10 hO hS (Tactic.rf_get_x2 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..))

/-- info: 'Rv64mc.ProofF.Walk.ne_of_toNat10' does not depend on any axioms -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ne_of_toNat10

/-- info: 'Rv64mc.ProofF.Walk.mb10_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.mb10_keep

/-- info: 'Rv64mc.ProofF.Walk.mb10_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.mb10_get

/-- info: 'Rv64mc.ProofF.Walk.ms10_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ms10_keep

/-- info: 'Rv64mc.ProofF.Walk.ms10_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ms10_get

/-- info: 'Rv64mc.ProofF.Walk.keep10b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.keep10b

/-- info: 'Rv64mc.ProofF.Walk.e48_10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.e48_10

/-- info: 'Rv64mc.ProofF.Walk.s965_of10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.s965_of10

/-- info: 'Rv64mc.ProofF.Walk.seg10B1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg10B1

end Rv64mc.ProofF.Walk
