/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Back

  **`table_sumcheck`'s exits after the terminal loop composed** (labels 1408 to 1520): from the comparison (label
  1408), `Ok` through the weights' and the point's frees, `Err(TableSumcheckTerminal)` through the drop loop and the
  three frees, each to the epilogue (label 1521) with the output slot's words.

  ## Main results

  * `ok_tail`, `drop_tail`, `err_tail`, `cmp_tail`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TailAll
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Zip

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- The frame below the saves agrees between `M` and `M'`, but for the terminal's scratch (the frame's `0x160` to
`0x170` and `0x180` to `0x1b0`). -/
def FrEq (top : Word) (M M' : MachineState) : Prop :=
  ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 104 →
    ¬ (top.toNat - 224 ≤ y.toNat ∧ y.toNat < top.toNat - 200) →
    ¬ (top.toNat - 192 ≤ y.toNat ∧ y.toNat < top.toNat - 144) → M'.getMem y = M.getMem y

section Keep

variable {top : Word} {M M' : MachineState}

theorem FrEq.at (h576 : 576 ≤ top.toNat) (h : FrEq top M M') {c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64)
    (hk1 : 104 < k := by omega) (hk2 : k ≤ 576 := by omega)
    (hk3 : k ≤ 144 ∨ 192 < k ∧ k ≤ 200 ∨ 224 < k := by omega) :
    M'.getMem (top + c) = M.getMem (top + c) := by
  have e := toNat_neg (t := top) hc (by omega)
  exact h _ (by omega) (by omega) (by omega) (by omega)

theorem rwBlk_keep (h576 : 576 ≤ top.toNat) (h : FrEq top M M') (a : Word) : rwBlk top M' a = rwBlk top M a := by
  unfold rwBlk; rw [h.at h576 (k := 128) rfl]

theorem wtBlk_keep (h576 : 576 ≤ top.toNat) (h : FrEq top M M') (a : Word) : wtBlk top M' a = wtBlk top M a := by
  unfold wtBlk; rw [h.at h576 (k := 520) rfl]

theorem ptBlk_keep (h576 : 576 ≤ top.toNat) (h : FrEq top M M') : ptBlk top M' = ptBlk top M := by
  unfold ptBlk; rw [h.at h576 (k := 544) rfl, h.at h576 (k := 552) rfl]

theorem tailLv_keep (h576 : 576 ≤ top.toNat) (h : FrEq top M M') (a9 a21 : Word) (lv : List Hole) :
    tailLv top M' a9 a21 lv = tailLv top M a9 a21 lv := by
  unfold tailLv
  rw [rwBlk_keep h576 h, wtBlk_keep h576 h, ptBlk_keep h576 h, h.at h576 (k := 552) rfl,
    h.at h576 (k := 512) rfl, h.at h576 (k := 128) rfl]

/-- The row words a memory change keeps leave the rows' buffers alone. -/
theorem dAll_keep {a0 : Word} : ∀ {n : Nat}, (∀ k < n, ∀ y, dWord (dA a0 k) y → M'.getMem y = M.getMem y) →
    dAll M' a0 n = dAll M a0 n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := dAll_keep (n := n) fun k hk => h k (by omega)
    have hw := h n (by omega)
    have hr : dRow M' (dA a0 n) = dRow M (dA a0 n) := by
      unfold dRow dB0 dB1
      rw [hw _ (.inl rfl), hw _ (.inr (.inl rfl)), hw _ (.inr (.inr (.inl rfl))), hw _ (.inr (.inr (.inr rfl)))]
    simp only [dAll, ih, hr]

end Keep

/-- **The tail's three blocks** at `M` (the rows' pointer `R`, the weights' size `a21`) where their counts are not
zero: in `lv`, not the caller's, not among `D` (the blocks still to be freed before them), and distinct. -/
structure TailB (top : Word) (M : MachineState) (R a21 : Word) (live lv D : List Hole) : Prop where
  rb : M.getMem (top + 18446744073709551488#64) ≠ 0#64 →
    rwBlk top M R ∈ lv ∧ rwBlk top M R ∉ live ∧ rwBlk top M R ∉ D
  wb : M.getMem (top + 18446744073709551104#64) ≠ 0#64 →
    wtBlk top M a21 ∈ lv ∧ wtBlk top M a21 ∉ live ∧ wtBlk top M a21 ∉ D ∧ wtBlk top M a21 ≠ rwBlk top M R
  pb : M.getMem (top + 18446744073709551064#64) ≠ 0#64 → ptBlk top M ∈ lv ∧ ptBlk top M ∉ live ∧
    ptBlk top M ∉ D ∧ ptBlk top M ≠ rwBlk top M R ∧ ptBlk top M ≠ wtBlk top M a21

theorem TailB.keep {top R a21 : Word} {M M' : MachineState} {live lv D : List Hole} (h576 : 576 ≤ top.toNat)
    (hF : FrEq top M M') (hb : TailB top M R a21 live lv D) : TailB top M' R a21 live lv D := by
  obtain ⟨h1, h2, h3⟩ := hb
  have c1 := hF.at h576 (c := 18446744073709551488#64) (k := 128) rfl
  have c2 := hF.at h576 (c := 18446744073709551104#64) (k := 512) rfl
  have c3 := hF.at h576 (c := 18446744073709551064#64) (k := 552) rfl
  have e1 := rwBlk_keep h576 hF R
  have e2 := wtBlk_keep h576 hF a21
  have e3 := ptBlk_keep h576 hF
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [c1] at h; rw [e1]; exact h1 h
  · rw [c2] at h; rw [e1, e2]; exact h2 h
  · rw [c3] at h; rw [e1, e2, e3]; exact h3 h

theorem TailB.erase {top R a21 : Word} {M : MachineState} {live lv D1 D2 : List Hole}
    (hb : TailB top M R a21 live lv (D1 ++ D2)) : TailB top M R a21 live (D1.foldl List.erase lv) D2 := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b, c⟩ := h1 h
    exact ⟨mem_foldl_erase a fun e => c (List.mem_append_left _ e), b, fun e => c (List.mem_append_right _ e)⟩
  · obtain ⟨a, b, c, d⟩ := h2 h
    exact ⟨mem_foldl_erase a fun e => c (List.mem_append_left _ e), b, fun e => c (List.mem_append_right _ e), d⟩
  · obtain ⟨a, b, c, d, e⟩ := h3 h
    exact ⟨mem_foldl_erase a fun e => c (List.mem_append_left _ e), b, fun e => c (List.mem_append_right _ e), d, e⟩

/-- **A word of the frame or of an entry block is kept** by a run writing `StepW` and the allocator's word `A`. -/
theorem Mx.keepAt {Out : Word → Prop} {live lv lv' : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (h : Mx env Out live lv τ' top ret regs m M) (hl : ∀ b ∈ live, b ∈ lv) (hl' : ∀ b ∈ live, b ∈ lv') {A : Word}
    (hA : A.toNat = env.alloc.heap) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) {y : Word}
    (hy : top.toNat - 576 ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat) :
    y ≠ A ∧ ¬ StepW env lv' (top + 18446744073709551040#64) y := by
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  rcases hy with hy | hy
  · obtain ⟨f1, f2, f3, f4⟩ := allocFacts env h.2.2.2.2.1
    have hlay := env.layout
    have hs0 : 0 < env.alloc.statSize := by
      have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
    refine ⟨fun e => by rw [e, hA] at hy; omega, ?_⟩
    rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩) <;> first | exact h | omega
  · exact h.safe hl hl' (by omega) (by omega) hA (.inr hy)

/-- `tail_free` with its blocks as `TailB`. -/
theorem tail_free' (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA12 : L.d_ALLOCATOR_12.addr = 0xa0002008#64) (hDA13 : L.d_ALLOCATOR_13.addr = 0xa0002008#64)
    (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64) (hDA8 : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) {R a21 : Word} (h9 : r .x9 = R)
    (h21 : r .x21 = a21) (hB : TailB top M R a21 live lv [])
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 →
      Mx env Out live (tailLv top M R a21 lv) τ' top ret regs m M' →
      (∀ y : Word, top.toNat - 576 ≤ y.toNat ∨ (∃ b ∈ live, b.Mem y.toNat) → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 3042 r' M') :
    At p i Q ret top rest 2960 r M := by
  obtain ⟨rb, wb, pb⟩ := hB
  refine tail_free hp hL hae hDA12 hDA13 hDA14 hDA8 hDe hroom h16 hM hx2 hl hOs h2 ?_ ?_ ?_ ?_
  · rw [h9]; exact fun h => ⟨(rb h).1, (rb h).2.1⟩
  · rw [h9, h21]; exact fun h => ⟨(wb h).1, (wb h).2.1, (wb h).2.2.2⟩
  · rw [h9, h21]; exact fun h => ⟨(pb h).1, (pb h).2.1, (pb h).2.2.2.1, (pb h).2.2.2.2⟩
  · rw [h9, h21]; exact hk

/-- **Labels 1446 to 1520**, `n > 0` rows at `R`: the drop loop, then the three frees, to the epilogue with the rows'
buffers and the tail's blocks out of the blocks in use. -/
theorem drop_tail (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA11 : L.d_ALLOCATOR_11.addr = 0xa0002008#64)
    (hDA12 : L.d_ALLOCATOR_12.addr = 0xa0002008#64) (hDA13 : L.d_ALLOCATOR_13.addr = 0xa0002008#64)
    (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64) (hDA8 : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv0 : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hx2 : regs .x2 = top) (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {R : Word} {n : Nat} (hn : 0 < n) (hov : (R + 32#64).toNat + 48 * n < 2 ^ 64) (ha8 : (R + 32#64).toNat % 8 = 0)
    (ha32 : 32 ≤ (R + 32#64).toNat)
    (hw : ∀ k < n, inWindow (dA (R + 32#64) k + 18446744073709551584#64) 8 = true ∧
      inWindow (dA (R + 32#64) k + 18446744073709551592#64) 8 = true ∧
      inWindow (dA (R + 32#64) k + 18446744073709551608#64) 8 = true ∧ inWindow (dA (R + 32#64) k) 8 = true)
    (hD : (dAll M (R + 32#64) n).Nodup) (hDl : ∀ b ∈ dAll M (R + 32#64) n, b ∈ lv0 ∧ b ∉ live)
    (hl0 : ∀ b ∈ live, b ∈ lv0)
    (hrw : ∀ k < n, ∀ y, dWord (dA (R + 32#64) k) y → ∃ rb ∈ lv0, rb ∉ dAll M (R + 32#64) n ∧ rb.Mem y.toNat)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h9 : r .x9 = R) (h13 : r .x13 = BitVec.ofNat 64 n)
    (hM : Mx env Out live lv0 τ' top ret regs m M) (hB : TailB top M R (r .x21) live lv0 (dAll M (R + 32#64) n))
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 →
      Mx env Out live (tailLv top M R (r .x21) ((dAll M (R + 32#64) n).foldl List.erase lv0)) τ' top ret regs m M' →
      (∀ y : Word, top.toNat - 576 ≤ y.toNat ∨ (∃ b ∈ live, b.Mem y.toNat) → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 3042 r' M') :
    At p i Q ret top rest 2892 r M := by
  obtain ⟨i1, -⟩ := imgFacts hae
  have e19 : (L.d_ALLOCATOR_11.hi + L.d_ALLOCATOR_11.lo).toNat = env.alloc.heap := by
    rw [hL.d_ALLOCATOR_11.trans hDA11, i1]; rfl
  have h576 : 576 ≤ top.toNat := by omega
  have hl' : ∀ b ∈ live, b ∈ (dAll M (R + 32#64) n).foldl List.erase lv0 :=
    fun b hb => mem_foldl_erase (hl0 b hb) fun hd => (hDl b hd).2 hb
  refine drop_all hp hL hae hDA11 hDe hroom h16 hx2 hOs hn hov ha8 ha32 hw hD hDl hl0 hrw h2 h9 h13 hM
    fun r1 M1 e2 e9 e21 hM1 hk1 => ?_
  have keep1 : ∀ y : Word, top.toNat - 576 ≤ y.toNat ∨ (∃ b ∈ live, b.Mem y.toNat) → M1.getMem y = M.getMem y :=
    fun y hy => have s := hM.keepAt hl0 hl' e19 (by omega) hy; hk1 y s.1 s.2
  have hF : FrEq top M M1 := fun y h1 _ _ _ => keep1 y (.inl h1)
  have hB1 := (TailB.erase (D2 := []) (by rw [List.append_nil]; exact hB)).keep h576 hF
  refine tail_free' hp hL hae hDA12 hDA13 hDA14 hDA8 hDe hroom h16 hM1 hx2 hl' hOs e2 e9 e21 hB1
    fun r2 M2 f2 hM2 hk2 => hk r2 M2 f2 ?_ fun y hy => (hk2 y hy).trans (keep1 y hy)
  rwa [tailLv_keep h576 hF] at hM2

/-- **The output slot** `sl`'s three words: on the caller's stack or inside an entry block, in `Out`, aligned, in
the windows. -/
structure TSlot (top : Word) (Out : Word → Prop) (live : List Hole) (sl : Word) : Prop where
  st : top.toNat ≤ sl.toNat ∨ ∃ b ∈ live, b.addr ≤ sl.toNat ∧ sl.toNat + 24 ≤ b.addr + b.size
  sw : sl.toNat + 24 ≤ 2 ^ 64
  sa : sl.toNat % 8 = 0
  w0 : inWindow sl 8 = true
  w8 : inWindow (sl + 8#64) 8 = true
  w16 : inWindow (sl + 16#64) 8 = true
  o0 : Out sl
  o8 : Out (sl + 8#64)
  o16 : Out (sl + 16#64)

section TSlot

variable {top sl : Word} {Out : Word → Prop} {live : List Hole}

theorem TSlot.word (h : TSlot top Out live sl) {o : Nat} (ho : o < 24) :
    top.toNat ≤ sl.toNat + o ∨ ∃ b ∈ live, b.Mem (sl.toNat + o) := by
  rcases h.st with h | ⟨b, hb, h1, h2⟩
  · exact .inl (by omega)
  · exact .inr ⟨b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩

theorem TSlot.q0 (h : TSlot top Out live sl) : top.toNat ≤ sl.toNat ∨ ∃ b ∈ live, b.Mem sl.toNat :=
  h.word (o := 0) (by omega)

theorem TSlot.q8 (h : TSlot top Out live sl) :
    top.toNat ≤ (sl + 8#64).toNat ∨ ∃ b ∈ live, b.Mem (sl + 8#64).toNat := by
  have : (sl + 8#64).toNat = sl.toNat + 8 := by have := h.sw; bv_omega
  rw [this]; exact h.word (by omega)

theorem TSlot.q16 (h : TSlot top Out live sl) :
    top.toNat ≤ (sl + 16#64).toNat ∨ ∃ b ∈ live, b.Mem (sl + 16#64).toNat := by
  have : (sl + 16#64).toNat = sl.toNat + 16 := by have := h.sw; bv_omega
  rw [this]; exact h.word (by omega)

end TSlot

theorem frame_or {top y : Word} {live : List Hole} (h : top.toNat ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat) :
    top.toNat - 576 ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat :=
  h.imp_left fun h => by omega

/-- **`Ok`** (labels 1413 to 1438, 1513 to 1520): the rows' `Vec` stored to the slot, the weights and the point freed,
to the epilogue. -/
theorem ok_tail (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA10 : L.d_ALLOCATOR_10.addr = 0xa0002008#64) (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64)
    (hDA8 : L.d_c48_17b0761f_at8_1.addr = 0xa0002010#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    {sl : Word} (hsl : M.getMem (top + 18446744073709551080#64) = sl) (hS : TSlot top Out live sl)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (hwb : M.getMem (top + 18446744073709551104#64) ≠ 0#64 → wtBlk top M (r .x21) ∈ lv ∧ wtBlk top M (r .x21) ∉ live)
    (hpb : M.getMem (top + 18446744073709551064#64) ≠ 0#64 →
      ptBlk top M ∈ lv ∧ ptBlk top M ∉ live ∧ ptBlk top M ≠ wtBlk top M (r .x21))
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 →
      Mx env Out live (ers (M.getMem (top + 18446744073709551064#64)) (ptBlk top M)
        (ers (M.getMem (top + 18446744073709551104#64)) (wtBlk top M (r .x21)) lv)) τ' top ret regs m M' →
      M'.getMem sl = M.getMem (top + 18446744073709551488#64) →
      M'.getMem (sl + 8#64) = M.getMem (top + 18446744073709551496#64) →
      M'.getMem (sl + 16#64) = M.getMem (top + 18446744073709551504#64) →
      (∀ y : Word, top.toNat ≤ y.toNat ∨ (∃ b ∈ ers (M.getMem (top + 18446744073709551064#64)) (ptBlk top M)
        (ers (M.getMem (top + 18446744073709551104#64)) (wtBlk top M (r .x21)) lv), b.Mem y.toNat) →
        y ≠ sl → y ≠ sl + 8#64 → y ≠ sl + 16#64 → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 3042 r' M') :
    At p i Q ret top rest 2826 r M := by
  have h576 : 576 ≤ top.toNat := by omega
  refine ok_out hp hL hae hDA10 hDe hroom h16 hM hx2 hl hOs hsl hS.st hS.sw hS.sa hS.w0 hS.w8 hS.w16 hS.o0 hS.o8
    hS.o16 h2 hwb fun r1 M1 lv1 e2 g0 g1 hM1 s0 s8 s16 hF1 hK1 => ?_
  have hlv1 := ers_of_eq g0 g1
  subst hlv1
  have hF : FrEq top M M1 := fun y h1 h2 _ _ => hF1 y h1 h2
  have hl1 : ∀ b ∈ live, b ∈ ers (M.getMem (top + 18446744073709551104#64)) (wtBlk top M (r .x21)) lv :=
    fun b hb => mem_ers' (hl b hb) fun h0 e => (hwb h0).2 (e ▸ hb)
  have c3 := hF.at h576 (c := 18446744073709551064#64) (k := 552) rfl
  refine pt_free hp hL hae hDA14 hDA8 hDe hroom h16 hM1 hx2 hl1 (fun y hy => (hOs y hy).1) (fun h0 => ?_) e2
    fun r2 M2 lv2 f2 q0 q1 hM2 hk2 => ?_
  · rw [c3] at h0
    obtain ⟨a, b, c⟩ := hpb h0
    rw [ptBlk_keep h576 hF]
    exact ⟨mem_ers' a fun _ => c, b⟩
  · rw [c3] at q0 q1
    rw [ptBlk_keep h576 hF] at q1
    have hlv2 := ers_of_eq q0 q1
    subst hlv2
    have hl2 : ∀ b ∈ live, b ∈ ers (M.getMem (top + 18446744073709551064#64)) (ptBlk top M)
        (ers (M.getMem (top + 18446744073709551104#64)) (wtBlk top M (r .x21)) lv) := fun b hb =>
      mem_ers' (hl1 b hb) fun h0 e => (hpb h0).2.1 (e ▸ hb)
    have hq : ∀ y : Word, (top.toNat ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat) →
        top.toNat ≤ y.toNat ∨ ∃ b ∈ ers (M.getMem (top + 18446744073709551064#64)) (ptBlk top M)
          (ers (M.getMem (top + 18446744073709551104#64)) (wtBlk top M (r .x21)) lv), b.Mem y.toNat := by
      rintro y (h | ⟨b, hb, hm⟩)
      · exact .inl h
      · exact .inr ⟨b, hl2 b hb, hm⟩
    refine hk r2 M2 f2 hM2 ?_ ?_ ?_ fun y hy n0 n8 n16 => ?_
    · rw [hk2 _ (hq _ hS.q0), s0]
    · rw [hk2 _ (hq _ hS.q8), s8]
    · rw [hk2 _ (hq _ hS.q16), s16]
    · refine (hk2 y hy).trans (hK1 y ?_ n0 n8 n16)
      rcases hy with h | ⟨b, hb, hm⟩
      · exact .inl h
      · exact .inr ⟨b, ers_sub hb, hm⟩

/-- **`Err(TableSumcheckTerminal)`** (labels 1439 to 1520): `(-1, 14)` stored to the slot, the `n` rows dropped
(none when `n = 0`), the three frees, to the epilogue. -/
theorem err_tail (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA11 : L.d_ALLOCATOR_11.addr = 0xa0002008#64)
    (hDA12 : L.d_ALLOCATOR_12.addr = 0xa0002008#64) (hDA13 : L.d_ALLOCATOR_13.addr = 0xa0002008#64)
    (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64) (hDA8 : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    {sl : Word} (hsl : M.getMem (top + 18446744073709551080#64) = sl) (hS : TSlot top Out live sl)
    {R a178 : Word} {n : Nat} (hn : a178 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64)
    (m1c8 : M.getMem (top + 18446744073709551496#64) = R)
    (hov : (R + 32#64).toNat + 48 * n < 2 ^ 64) (ha8 : (R + 32#64).toNat % 8 = 0) (ha32 : 32 ≤ (R + 32#64).toNat)
    (hw : ∀ k < n, inWindow (dA (R + 32#64) k + 18446744073709551584#64) 8 = true ∧
      inWindow (dA (R + 32#64) k + 18446744073709551592#64) 8 = true ∧
      inWindow (dA (R + 32#64) k + 18446744073709551608#64) 8 = true ∧ inWindow (dA (R + 32#64) k) 8 = true)
    (hD : (dAll M (R + 32#64) n).Nodup) (hDl : ∀ b ∈ dAll M (R + 32#64) n, b ∈ lv ∧ b ∉ live)
    (hrw : ∀ k < n, ∀ y, dWord (dA (R + 32#64) k) y → ∃ rb ∈ lv, rb ∉ dAll M (R + 32#64) n ∧ rb.Mem y.toNat)
    (hsr : ∀ k < n, ∀ y, dWord (dA (R + 32#64) k) y → y ≠ sl ∧ y ≠ sl + 8#64)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h13 : r .x13 = a178)
    (hB : TailB top M R (r .x21) live lv (dAll M (R + 32#64) n))
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 →
      Mx env Out live (tailLv top M R (r .x21) ((dAll M (R + 32#64) n).foldl List.erase lv)) τ' top ret regs m M' →
      M'.getMem sl = 18446744073709551615#64 → M'.getMem (sl + 8#64) = 14#64 →
      At p i Q ret top rest 3042 r' M') :
    At p i Q ret top rest 2878 r M := by
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have h576 : 576 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, hWn, -⟩ := id hM
  have s8 : (sl + 8#64).toNat = sl.toNat + 8 := by have := hS.sw; bv_omega
  have hup : ∀ o, o < 24 → top.toNat ≤ sl.toNat + o ∨ sl.toNat + o < env.stackLimit.toNat := by
    intro o ho
    obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
    rcases hS.word ho with h | ⟨b, hb, hm⟩
    · exact .inl h
    · have := hM.blk (hl b hb); simp only [Hole.Mem, Hole.stop] at hm; exact .inr (by omega)
  have u0 := hup 0 (by omega)
  have u8 := hup 8 (by omega)
  have hnf : ∀ a : Word, a = sl ∨ a = sl + 8#64 → ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := by
    rintro a (h | h) ⟨h1, h2⟩ <;> rw [h] at h1 h2
    · omega
    · rw [s8] at h1 h2; omega
  have n08 : sl ≠ sl + 8#64 := Tactic.ne_of_toNat (by omega)
  have hM1 : Mx env Out live lv τ' top ret regs m ((M.setMem sl 18446744073709551615#64).setMem (sl + 8#64) 14#64) :=
    (hM.out hx2 hlim hl hOs hS.o0 hS.q0).out hx2 hlim hl hOs hS.o8 hS.q8
  have hk1 : ∀ y, y ≠ sl → y ≠ sl + 8#64 →
      ((M.setMem sl 18446744073709551615#64).setMem (sl + 8#64) 14#64).getMem y = M.getMem y := fun y a b => by
    rw [MachineState.getMem_setMem_ne b, MachineState.getMem_setMem_ne a]
  have hF : FrEq top M ((M.setMem sl 18446744073709551615#64).setMem (sl + 8#64) 14#64) := fun y h1 h2' _ _ =>
    hk1 y (Tactic.ne_of_toNat (by omega)) (Tactic.ne_of_toNat (by rw [s8]; omega))
  have r0 : ((M.setMem sl 18446744073709551615#64).setMem (sl + 8#64) 14#64).getMem sl = 18446744073709551615#64 := by
    rw [MachineState.getMem_setMem_ne n08, MachineState.getMem_setMem_eq]
  have r8 : ((M.setMem sl 18446744073709551615#64).setMem (sl + 8#64) 14#64).getMem (sl + 8#64) = 14#64 :=
    MachineState.getMem_setMem_eq ..
  refine ex_err hp hWn (by omega) h16 h2 h13 hsl hS.w0 hS.w8 hS.sa hnf m1c8
    fun r1 e2 e9 e13 e21 => ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have hn0 : n = 0 := by subst hn; bv_omega
    subst hn0
    exact tail_free' hp hL hae hDA12 hDA13 hDA14 hDA8 hDe hroom h16 hM1 hx2 hl (fun y hy => (hOs y hy).1) e2 e9
      e21 (hB.keep h576 hF) fun r2 M2 f2 hM2 hk2 => hk r2 M2 f2 (by rwa [tailLv_keep h576 hF] at hM2)
        (by rw [hk2 _ (frame_or hS.q0), r0]) (by rw [hk2 _ (frame_or hS.q8), r8])
  · have hn0 : 0 < n := Nat.pos_of_ne_zero fun e => h0 (by rw [hn, e])
    have eD : dAll ((M.setMem sl 18446744073709551615#64).setMem (sl + 8#64) 14#64) (R + 32#64) n =
        dAll M (R + 32#64) n := dAll_keep fun k hk y hy => hk1 y (hsr k hk y hy).1 (hsr k hk y hy).2
    refine drop_tail hp hL hae hDA11 hDA12 hDA13 hDA14 hDA8 hDe hroom h16 hx2 (fun y hy => (hOs y hy).1) hn0 hov
      ha8 ha32 hw (by rw [eD]; exact hD) (by rw [eD]; exact hDl) hl (fun k hk y hy => by rw [eD]; exact hrw k hk y hy)
      e2 e9 (e13.trans hn) hM1 (by rw [eD, e21]; exact hB.keep h576 hF) fun r2 M2 f2 hM2 hk2 => ?_
    rw [tailLv_keep h576 hF, eD, e21] at hM2
    exact hk r2 M2 f2 hM2 (by rw [hk2 _ (frame_or hS.q0), r0]) (by rw [hk2 _ (frame_or hS.q8), r8])

/-- **From the comparison** (labels 1408 to 1520): the terminal `t` (in `a6`, `a5`) against the claim `c`; `Ok`
when equal, else `Err(TableSumcheckTerminal)` with the `n` rows dropped; to the epilogue with the slot's words. -/
theorem cmp_tail (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA10 : L.d_ALLOCATOR_10.addr = 0xa0002008#64) (hDA11 : L.d_ALLOCATOR_11.addr = 0xa0002008#64)
    (hDA12 : L.d_ALLOCATOR_12.addr = 0xa0002008#64) (hDA13 : L.d_ALLOCATOR_13.addr = 0xa0002008#64)
    (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64) (hDA8a : L.d_c48_17b0761f_at8_1.addr = 0xa0002010#64)
    (hDA8 : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    {sl : Word} (hsl : M.getMem (top + 18446744073709551080#64) = sl) (hS : TSlot top Out live sl)
    {R : Word} {n : Nat} (hn64 : n < 2 ^ 64)
    (m178 : M.getMem (top + 18446744073709551416#64) = BitVec.ofNat 64 n)
    (m1c8 : M.getMem (top + 18446744073709551496#64) = R)
    (hov : (R + 32#64).toNat + 48 * n < 2 ^ 64) (ha8 : (R + 32#64).toNat % 8 = 0) (ha32 : 32 ≤ (R + 32#64).toNat)
    (hw : ∀ k < n, inWindow (dA (R + 32#64) k + 18446744073709551584#64) 8 = true ∧
      inWindow (dA (R + 32#64) k + 18446744073709551592#64) 8 = true ∧
      inWindow (dA (R + 32#64) k + 18446744073709551608#64) 8 = true ∧ inWindow (dA (R + 32#64) k) 8 = true)
    (hD : (dAll M (R + 32#64) n).Nodup) (hDl : ∀ b ∈ dAll M (R + 32#64) n, b ∈ lv ∧ b ∉ live)
    (hrw : ∀ k < n, ∀ y, dWord (dA (R + 32#64) k) y → ∃ rb ∈ lv, rb ∉ dAll M (R + 32#64) n ∧ rb.Mem y.toNat)
    (hsr : ∀ k < n, ∀ y, dWord (dA (R + 32#64) k) y → y ≠ sl ∧ y ≠ sl + 8#64)
    {t c : Word × Word} {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h16' : r .x16 = t.1)
    (h15 : r .x15 = t.2) (m10 : M.getMem (top + 18446744073709551056#64) = c.1)
    (m8 : M.getMem (top + 18446744073709551048#64) = c.2)
    (hB : TailB top M R (r .x21) live lv (dAll M (R + 32#64) n))
    (hok : t = c → ∀ r' M', r' .x2 = top + 18446744073709551040#64 →
      Mx env Out live (ers (M.getMem (top + 18446744073709551064#64)) (ptBlk top M)
        (ers (M.getMem (top + 18446744073709551104#64)) (wtBlk top M (r .x21)) lv)) τ' top ret regs m M' →
      M'.getMem sl = M.getMem (top + 18446744073709551488#64) →
      M'.getMem (sl + 8#64) = M.getMem (top + 18446744073709551496#64) →
      M'.getMem (sl + 16#64) = M.getMem (top + 18446744073709551504#64) →
      (∀ y : Word, top.toNat ≤ y.toNat ∨ (∃ b ∈ ers (M.getMem (top + 18446744073709551064#64)) (ptBlk top M)
        (ers (M.getMem (top + 18446744073709551104#64)) (wtBlk top M (r .x21)) lv), b.Mem y.toNat) →
        y ≠ sl → y ≠ sl + 8#64 → y ≠ sl + 16#64 → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 3042 r' M')
    (herr : t ≠ c → ∀ r' M', r' .x2 = top + 18446744073709551040#64 →
      Mx env Out live (tailLv top M R (r .x21) ((dAll M (R + 32#64) n).foldl List.erase lv)) τ' top ret regs m M' →
      M'.getMem sl = 18446744073709551615#64 → M'.getMem (sl + 8#64) = 14#64 →
      At p i Q ret top rest 3042 r' M') :
    At p i Q ret top rest 2816 r M := by
  obtain ⟨-, -, -, -, hWn, -⟩ := id hM
  refine ex_cmp hp hWn (by omega) h16 h2 h16' h15 m10 m8 m178 fun r1 e2 e13 e21 => ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨-, wb, pb⟩ := hB
    refine ok_tail hp hL hae hDA10 hDA14 hDA8a hDe hroom h16 hM hx2 hl hOs hsl hS e2 ?_ ?_ ?_ <;> rw [e21]
    · exact fun h => ⟨(wb h).1, (wb h).2.1⟩
    · exact fun h => ⟨(pb h).1, (pb h).2.1, (pb h).2.2.2.2⟩
    · exact hok he
  · refine err_tail hp hL hae hDA11 hDA12 hDA13 hDA14 hDA8 hDe hroom h16 hM hx2 hl hOs hsl hS rfl hn64 m1c8 hov ha8
      ha32 hw hD hDl hrw hsr e2 e13 ?_ ?_ <;> rw [e21]
    · exact hB
    · exact herr he

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.cmp_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cmp_tail

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.drop_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop_tail

end Rv64mc.ProofF.Bus.TableSumcheck
