/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.OkTail

  **Part B39 of `verify_bus_balance`** (wave B2), labels 3448 to 3491: from `OkOut`, `memory`, the tree values and
  the weights freed (one inlined `deallocate` each, skipped at capacity `0`), the three `BusLayout`s
  dropped (`drop_glue::<BusLayout>`, count, pull, push), then the epilogue at 254 (`Ret`, part B4's) with
  `VerifyBusBalancePost`'s `Ok` arm.

  ## Main definitions

  * `okOffs`, `okBuf`: the three vectors' headers and buffers, in the order the part frees them
  * `OkF k` (labels 3448, 3459, 3471, 3482): the first `k` of them freed
  * `OkD j` (labels 3482, 3485, 3488, 3491): the first `j` layouts dropped

  ## Main results

  * `OkOut.toF`, `OkF.free`, `OkF.toD`, `OkD.drop`, `OkD.toRet`: the cuts' facts across the steps
  * `okFree0`, `okFree1`, `okFree2`, `okDrop0`, `okDrop1`, `okDrop2`: the six steps
  * `okOut`: part B39, from `OkOut` to the return
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrOut
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideKeep
import Rv64mcFaithful.ProofF.Drop.DropGlueBusDefs

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

/-- **The three vectors `OkOut` still owns**, as (capacity word, pointer word) frame offsets, in the order 3448 to
3481 free them: `memory`, the tree values, the weights. -/
def okOffs : List (Nat × Nat) := [(0x2f0, 0x2f8), (0xc0, 0x140), (0x2c0, 0x2c8)]

/-- The buffer of the `Vec<E>` whose header words are at `sp + o.1`, `sp + o.2`. -/
def okBuf (M : MachineState) (sp : Word) (o : Nat × Nat) : List Hole :=
  eBuf (M.getMem (sp + BitVec.ofNat 64 o.2)) (M.getMem (sp + BitVec.ofNat 64 o.1)).toNat

variable (env : EnvH) (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState) (bs live0 : List Hole)
  (τ0 : Nat) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **`OkF k`, labels 3448, 3459, 3471, 3482**: the result in the slot, the first `k` of `okOffs`' buffers freed,
each other header's `16 cap` bytes a word. -/
structure OkF (bL brs : List Hole) (r : Model.BusResultRust) (tr : Model.TState) (k : Nat) : Prop where
  fr : Fr env live0 R0 m0 regs m
  alloc : regs .x26 = allocW env ∧ regs .x27 = allocW env + 8#64 ∧ m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  result : BusResultAtH m (R0 .x10) r brs ∧ brs.Nodup
  claims_cap :
    m.getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.BusResult.claims + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 4#64
  layouts : LayoutsAt l (spOf R0) m bL
  caps : ∀ o ∈ okOffs.drop k, 16 * (m.getMem (spOf R0 + BitVec.ofNat 64 o.1)).toNat < 2 ^ 64
  heap : HeapAt env live0 τ0 live m ((okOffs.drop k).flatMap (okBuf m (spOf R0)) ++ bL ++ brs) (spentTo l bc 20)
  transcript : TranscriptAtH env m (R0 .x12) tr bs
  model : (Model.verifyBusBalanceRust l bc).run t = some (r, tr)
  no_fail : ¬ VerifyBusBalanceFail l bc t

/-- **`OkD j`, labels 3482, 3485, 3488, 3491**: the frees done, the first `j` layouts dropped (`freeOffs`' first
`2 j` placement buffers), each other header's `16 cap` bytes a word. -/
structure OkD (brs : List Hole) (r : Model.BusResultRust) (tr : Model.TState) (j : Nat) : Prop where
  fr : Fr env live0 R0 m0 regs m
  result : BusResultAtH m (R0 .x10) r brs ∧ brs.Nodup
  claims_cap :
    m.getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.BusResult.claims + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 4#64
  caps : ∀ o ∈ freeOffs.drop (2 * j), 16 * (m.getMem (spOf R0 + o)).toNat < 2 ^ 64
  heap : HeapAt env live0 τ0 live m ((freeOffs.drop (2 * j)).flatMap (plBuf m (spOf R0)) ++ brs) (spentTo l bc 20)
  transcript : TranscriptAtH env m (R0 .x12) tr bs
  model : (Model.verifyBusBalanceRust l bc).run t = some (r, tr)
  no_fail : ¬ VerifyBusBalanceFail l bc t

variable {env l bc t bs live0 τ0 R0 m0 live regs m}
variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **A `BusResult` kept** by a memory that keeps its 120 bytes and its blocks. -/
theorem busResult_keep {M M' : MachineState} {a : Word} {r : Model.BusResultRust} {brs : List Hole}
    (h : BusResultAtH M a r brs) (ha : a.toNat + 120 < 2 ^ 64)
    (hk : ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + 120 → M'.getMem y = M.getMem y)
    (hb : BKs M M' brs) : BusResultAtH M' a r brs := by
  obtain ⟨b1, b2, b3, b4, b5, h1, h2, h3, h4, h5, rfl⟩ := h
  have hh : ∀ c, c ≤ 96 → HK M M' (a + BitVec.ofNat 64 c) := fun c hc o ho => by
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rw [ofNat_add2]
    have e : (a + BitVec.ofNat 64 (c + o)).toNat = a.toNat + (c + o) := toNat_add_ofNat (by omega)
    exact hk _ (by omega) (by omega)
  have hs : ∀ bs', (∀ b ∈ bs', b ∈ b1 ++ b2 ++ b3 ++ b4 ++ b5) → BKs M M' bs' := fun bs' hs b hb' => hb b (hs b hb')
  refine ⟨b1, b2, b3, b4, b5, claims_keep h1 (hh _ (by decide)) (hs _ fun b h => by simp [h]),
    evec_keep h2 (hh _ (by decide)) (hs _ fun b h => by simp [h]),
    evec_keep h3 (hh _ (by decide)) (hs _ fun b h => by simp [h]),
    formVecs_keep h4 (hh _ (by decide)) (hs _ fun b h => by simp [h]),
    evec_keep h5 (hh _ (by decide)) (hs _ fun b h => by simp [h]), rfl⟩

/-- **A `Vec<E>`'s blocks** are its buffer, from its capacity and pointer words, `16 cap` bytes a word. -/
theorem okEvec_eq {M : MachineState} {a : Word} {xs : List (Word × Word)} {bs : List Hole} (h : EVecAtH M a xs bs) :
    bs = eBuf (M.getMem (a + 8#64)) (M.getMem a).toNat ∧ 16 * (M.getMem a).toNat < 2 ^ 64 := by
  obtain ⟨cap, ptr, buf, ebs, h0, h1, -, hl, hc, hp, hB, he, hE, rfl⟩ := h
  have hnil : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hl
    exact (hE k (by omega) hk).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, BitVec.add_zero] at h0 h1
  simp only [GenF.Layouts.E.byteSize] at hp hB
  rw [hnil, List.append_nil, h1, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  refine ⟨?_, by omega⟩
  simp only [eBuf, vBuf]
  rcases hB with ⟨h0', hb⟩ | ⟨hpos, b, rfl, hba, hbs⟩
  · rw [hb]; split <;> first | rfl | omega
  · split
    · omega
    rcases b with ⟨ba, bsz⟩
    simp only at hba hbs
    rw [hba, hbs]

/-- **`OkOut` is `OkF 0`**: `memory`'s and the weights' blocks their buffers. -/
theorem OkOut.toF {bL wb bm brs : List Hole} {Vb : Bcv} {tb : Model.TState} {r : Model.BusResultRust}
    {tr : Model.TState} (h : OkOut env l t bs live0 R0 m0 τ0 live regs m bc bL wb bm brs Vb tb r tr) :
    OkF env l bc t bs live0 τ0 R0 m0 live regs m bL brs r tr 0 := by
  obtain ⟨hmem, hval, hw⟩ := h.rest
  obtain ⟨em, cm⟩ := okEvec_eq hmem
  obtain ⟨ew, cw⟩ := okEvec_eq hw.1
  rw [ofNat_add2] at em ew
  have cv : 16 * (m.getMem (spOf R0 + 0xc0#64)).toNat < 2 ^ 64 := by
    obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
    rcases hval with ⟨h0, -⟩ | ⟨hin, -, -⟩
    · simp only [vcapOf] at h0; omega
    by_cases hz : vcapOf R0 m = 0
    · simp only [vcapOf] at hz; omega
    have hb := hin ⟨(m.getMem (spOf R0 + 0x140#64)).toNat, alignSize (16 * vcapOf R0 m)⟩ (by simp [eBuf, vBuf, hz])
    obtain ⟨-, c2, -⟩ := allocAt_block hA hb
    have := le_alignSize (16 * vcapOf R0 m)
    have hlay := env.layout
    have hao := env.alloc_ok.2.2.1
    have hst := env.stat_le_stack
    simp only [vcapOf] at c2 this ⊢
    omega
  refine ⟨h.fr, h.alloc, ⟨h.result.1, h.result.2.2⟩, h.claims_cap, h.layouts, ?_, ?_, h.transcript, h.model.2,
    h.no_fail⟩
  · simp only [okOffs, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false]
    rintro o (rfl | rfl | rfl)
    exacts [cm, cv, cw]
  · refine h.heap.perm_own ?_
    simp only [okOffs, List.drop_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, okBuf, ← em, ← ew]
    simp only [vcapOf, List.append_assoc]
    rw [List.perm_iff_count]; intro a; simp only [List.count_append]; omega

section

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The transcript across a step's writes**, its blocks the entry's still in use (`hA`, of any memory, names the
step's live set). -/
theorem Vx.okTr {lv : List Hole} {sp' : Word} {M M' M2 : MachineState} {g : Rv64mc.Heap.Llff.LHeap}
    {t' : Model.TState} (htr : TranscriptAtH env M (R0 .x12) t' bs)
    (hpa : proofAddr M (R0 .x12) = proofAddr m0 (R0 .x12)) (hA : AllocAt env.alloc M2 g lv)
    (hf : FrameW (StepW env lv sp') M M') (hl : ∀ b ∈ live0, b ∈ lv) (hsp : sp'.toNat ≤ (spOf R0).toNat) :
    TranscriptAtH env M' (R0 .x12) t' bs := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  refine htr.keep hf (fun x h1 h2 hw => V.notStep_ta hl (by omega) h1 h2 hw) (fun x h1 h2 hw => ?_)
    (fun b hb x h1 h2 hw => ?_)
  · have hal := htr.proof.aligned
    rw [hpa] at h1 h2 hal
    have ho := V.pre.2.1.2.2.2.1
    have hr := V.pre.2.1.2.1.2.2.1
    simp only [GenF.Layouts.Proof.byteSize] at h2 ho hr
    have hs2 : x.toNat < env.stackLimit.toNat ∨ top.toNat ≤ x.toNat := by
      rw [V.x2] at hr; unfold ReadOk at hr; omega
    exact notStep_off hA (sp := top) hs2 ho hl (by omega) (by omega) (by omega) hw
  · have hbl := hl b (V.pre.2.1.1 b hb)
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA hbl
    rcases hw with (⟨h5, h6⟩ | h | h | ⟨-, -, hp⟩)
    · omega
    · exact h
    · omega
    · exact hp ⟨b, hbl, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A nonempty header's buffer freed**: `deallocate`'s frame over the rest, then `used` lowered. -/
theorem OkF.free {bL brs : List Hole} {r : Model.BusResultRust} {tr : Model.TState} {k : Nat} {o : Nat × Nat}
    (h : OkF env l bc t bs live0 τ0 R0 m0 live regs m bL brs r tr k)
    (hd : okOffs.drop k = o :: okOffs.drop (k + 1)) {B : Hole}
    (hB : okBuf m (spOf R0) o = [B]) {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {τ : Nat}
    (hτg : g.list.hi ≤ τ) (hτ : τ ≤ τ0 + spentTo l bc 20)
    {l' : HoleList} (hdl : g.list.deallocate B.addr B.size = some l')
    {M : MachineState} {sp' A v : Word} {regs' : Reg → Word}
    (hf : FrameW (StepW env (live.erase B) sp') m M) (hsp : sp'.toNat ≤ (spOf R0).toNat) (hAd : A = allocW env)
    (hA' : AllocAtS env (M.setMem A v) ⟨l', g.used - B.size⟩ (live.erase B))
    (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = allocW env) (hx27 : regs' .x27 = allocW env + 8#64) :
    OkF env l bc t bs live0 τ0 R0 m0 (live.erase B) regs' (M.setMem A v) bL brs r tr (k + 1) := by
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hheap := h.heap
  rw [hd, List.flatMap_cons, hB, List.singleton_append] at hheap
  have hb : B ∈ live := hheap.perm.symm.subset (List.mem_cons_self ..)
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hfA : FrameW (StepW env (live.erase B) sp') m (M.setMem A v) :=
    hf.setMem (by rw [hAd]; exact StepW.static (by simp [allocW, i1]) (by simp [allocW, i1]; omega))
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hkeep : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → (M.setMem A v).getMem x = m.getMem x := fun x hx =>
    hfA x (notStep_frame (by omega) hsp hx)
  have kf : ∀ c, c < 0x5d0 → (M.setMem A v).getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc => hkeep _ (by rw [V.frame_toNat hc]; omega)
  have hrest : ∀ o' ∈ okOffs.drop (k + 1), okBuf (M.setMem A v) (spOf R0) o' = okBuf m (spOf R0) o' := by
    intro o' ho'
    have hm : o' ∈ okOffs := List.mem_of_mem_drop ho'
    have hc : o'.1 < 0x5d0 ∧ o'.2 < 0x5d0 := by
      simp only [okOffs, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> decide
    simp only [okBuf, kf _ hc.1, kf _ hc.2]
  have hheap' : HeapAt env live0 τ0 (live.erase B) (M.setMem A v)
      ((okOffs.drop (k + 1)).flatMap (okBuf (M.setMem A v) (spOf R0)) ++ bL ++ brs) (spentTo l bc 20) := by
    rw [List.flatMap_congr hrest]
    exact HeapAt.free hheap rfl ⟨τ, ⟨_, hA'.get, by simp, (free_hi hA.1 hb hdl).trans hτg⟩, hτ⟩
  have hin : ∀ c ∈ bL ++ brs, c ∈ live.erase B := fun c hc => hheap'.perm.symm.subset (by
    rcases List.mem_append.1 hc with hc | hc <;> simp [hc])
  have hl : ∀ c ∈ live0, c ∈ live.erase B := fun c hc => hheap'.perm.symm.subset (List.mem_append_right _ hc)
  have nb : ∀ c ∈ live.erase B, ∀ y : Word, c.addr ≤ y.toNat → y.toNat < c.stop →
      (M.setMem A v).getMem y = m.getMem y := fun c hc y h3 h4 => hfA y (notStep_block hA'.get hc h3 h4)
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have hres : ∀ x : Word, (R0 .x10).toNat ≤ x.toNat → x.toNat < (R0 .x10).toNat + 120 →
      (M.setMem A v).getMem x = m.getMem x :=
    fun x h1 h2 => hfA x (V.notStep_res hl (by omega) h1 (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega))
  refine ⟨V.fr_step h.fr hfA hl hsp hx2, ⟨hx26, hx27, (kf 0x150 (by decide)).trans h.alloc.2.2⟩,
    ⟨busResult_keep h.result.1 (by omega) hres fun c hc => nb c (hin c (by simp [hc])), h.result.2⟩, ?_,
    LayoutsAt.keep h.layouts (by omega) fun x hx => ?_, fun o' ho' => ?_, hheap',
    V.okTr h.transcript h.fr.proof hA'.get hfA hl hsp, h.model, h.no_fail⟩
  · have e : (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.BusResult.claims +
        BitVec.ofNat 64 GenF.Layouts.Vec.cap).toNat = (R0 .x10).toNat := by
      simp only [GenF.Layouts.BusResult.claims, GenF.Layouts.Vec.cap, BitVec.add_zero]
    rw [hres _ (by omega) (by omega)]; exact h.claims_cap
  · rcases hx with ⟨h1, h2⟩ | ⟨b, hb', h1, h2⟩
    · exact hkeep _ (by omega)
    · exact nb b (hin b (by simp [hb'])) x h1 h2
  · have hm : o' ∈ okOffs := List.mem_of_mem_drop ho'
    have hc : o'.1 < 0x5d0 := by
      simp only [okOffs, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> decide
    rw [kf _ hc]; exact h.caps o' (by rw [hd]; exact List.mem_cons_of_mem _ ho')

omit V in
/-- **An empty header skipped**: nothing to free. -/
theorem OkF.skip {bL brs : List Hole} {r : Model.BusResultRust} {tr : Model.TState} {k : Nat} {o : Nat × Nat}
    (h : OkF env l bc t bs live0 τ0 R0 m0 live regs m bL brs r tr k)
    (hd : okOffs.drop k = o :: okOffs.drop (k + 1)) (hz : m.getMem (spOf R0 + BitVec.ofNat 64 o.1) = 0#64)
    {regs' : Reg → Word} (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = allocW env)
    (hx27 : regs' .x27 = allocW env + 8#64) :
    OkF env l bc t bs live0 τ0 R0 m0 live regs' m bL brs r tr (k + 1) := by
  have hheap := h.heap
  rw [hd, List.flatMap_cons] at hheap
  have e : okBuf m (spOf R0) o = [] := by simp [okBuf, vBuf, hz]
  rw [e, List.nil_append] at hheap
  exact ⟨{ h.fr with sp := hx2 }, ⟨hx26, hx27, h.alloc.2.2⟩, h.result, h.claims_cap, h.layouts,
    fun o' ho' => h.caps o' (by rw [hd]; exact List.mem_cons_of_mem _ ho'), hheap, h.transcript, h.model, h.no_fail⟩

end

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)

set_option hygiene false in
/-- **One conditional free** `k` of `OkF` (the header at `sp + o.1`, `sp + o.2`, `top + c0`, `top + c8`), skipped at
capacity `0`, else `deallocate`'s site and `used` lowered; to `pc'`. -/
local macro "ok_free " o:term ", " c0:term ", " c8:term ", " k:term ", " pc:num : tactic => `(tactic| (
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hae := V.hae
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hAW8 : allocW env + 8#64 = 0xa0002010#64 := by rw [hAW]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x27 = 0xa0002010#64 :=
    ⟨h.fr.sp.trans V.sp_eq, h.alloc.1.trans hAW, h.alloc.2.1.trans hAW8⟩
  have k150 : m.getMem (top + 18446744073709550464#64) = 0xa0002010#64 := by
    rw [← hAW8, ← h.alloc.2.2, V.sp_eq, BitVec.add_assoc]; rfl
  have hst := V.static h.fr.frame
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hd0 : okOffs.drop $k = $o :: okOffs.drop ($k + 1) := rfl
  have e0 : spOf R0 + BitVec.ofNat 64 ($o).1 = top + $c0 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e8 : spOf R0 + BitVec.ofNat 64 ($o).2 = top + $c8 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  by_cases hz : m.getMem (top + $c0) = 0#64
  · rv_introT hR
    rv_symTH hp stop [$pc] with [hL]
    · exact hk _ _ _ (h.skip hd0 (by rw [e0]; exact hz) (by rw [Tactic.rf_get_x2, V.sp_eq])
        (by rw [Tactic.rf_get_x26, hAW]) (by rw [Tactic.rf_get_x27, hAW8])) hcd
    · exact absurd hz (by assumption)
  · have hcap := h.caps _ (by rw [hd0]; exact List.mem_cons_self ..)
    rw [e0] at hcap
    have hz' : (m.getMem (top + $c0)).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have hB : okBuf m (spOf R0) $o =
        [⟨(m.getMem (top + $c8)).toNat, alignSize (16 * (m.getMem (top + $c0)).toNat)⟩] := by
      simp only [okBuf, e0, e8, eBuf, vBuf, hz', ite_false]
    have hsh : (m.getMem (top + $c0) <<< 4).toNat = 16 * (m.getMem (top + $c0)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hb : (⟨(m.getMem (top + $c8)).toNat, alignSize (16 * (m.getMem (top + $c0)).toNat)⟩ : Hole) ∈ live :=
      h.heap.perm.symm.subset (by rw [hd0, List.flatMap_cons, hB]; simp)
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hA' := AllocAtS.intro hA
    rv_introT hR
    rv_symTH hp stop [$pc] with [hL, hnD, k150] using [hgD]
    · exact absurd hc hz
    · rw [hsh]
    · exact hk _ _ _ (h.free V hd0 hB hA hτg hτ hd hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18
        (by rw [Tactic.rf_get_x2, V.sp_eq]) (by rw [Tactic.rf_get_x26, hAW]) (by rw [Tactic.rf_get_x27, hAW8]))
        (MachineState.code_setMem.trans (hret1_19.trans hcd))))

set_option rv_sym.heap true in
/-- **`memory` freed** (labels 3448 to 3458). -/
theorem okFree0 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL brs : List Hole}
    {r : Model.BusResultRust} {tr : Model.TState} (h : OkF env l bc t bs live0 τ0 R0 m0 live regs m bL brs r tr 0)
    (hk : ∀ live' regs' m', OkF env l bc t bs live0 τ0 R0 m0 live' regs' m' bL brs r tr 1 →
      Run p i Q ret top rest m0 6918 regs' m') :
    Run p i Q ret top rest m0 6896 regs m := by
  ok_free (0x2f0, 0x2f8), 18446744073709550880#64, 18446744073709550888#64, 0, 6918

set_option rv_sym.heap true in
/-- **The tree values freed** (labels 3459 to 3470). -/
theorem okFree1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL brs : List Hole}
    {r : Model.BusResultRust} {tr : Model.TState} (h : OkF env l bc t bs live0 τ0 R0 m0 live regs m bL brs r tr 1)
    (hk : ∀ live' regs' m', OkF env l bc t bs live0 τ0 R0 m0 live' regs' m' bL brs r tr 2 →
      Run p i Q ret top rest m0 6942 regs' m') :
    Run p i Q ret top rest m0 6918 regs m := by
  ok_free (0xc0, 0x140), 18446744073709550320#64, 18446744073709550448#64, 1, 6942

set_option rv_sym.heap true in
/-- **The weights freed** (labels 3471 to 3481). -/
theorem okFree2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL brs : List Hole}
    {r : Model.BusResultRust} {tr : Model.TState} (h : OkF env l bc t bs live0 τ0 R0 m0 live regs m bL brs r tr 2)
    (hk : ∀ live' regs' m', OkF env l bc t bs live0 τ0 R0 m0 live' regs' m' bL brs r tr 3 →
      Run p i Q ret top rest m0 6964 regs' m') :
    Run p i Q ret top rest m0 6942 regs m := by
  ok_free (0x2c0, 0x2c8), 18446744073709550832#64, 18446744073709550840#64, 2, 6964

/-- **The frees done is `OkD 0`**: the layouts' blocks the six placement buffers. -/
theorem OkF.toD {bL brs : List Hole} {r : Model.BusResultRust} {tr : Model.TState}
    (h : OkF env l bc t bs live0 τ0 R0 m0 live regs m bL brs r tr 3) :
    OkD env l bc t bs live0 τ0 R0 m0 live regs m brs r tr 0 := by
  obtain ⟨hpb, hcaps⟩ := layouts_bufs h.layouts
  refine ⟨h.fr, h.result, h.claims_cap, fun o ho => hcaps o (by simpa using ho), ?_, h.transcript, h.model,
    h.no_fail⟩
  have hh := h.heap
  simp only [okOffs, List.drop, List.flatMap_nil, List.nil_append] at hh
  simpa using hh.perm_own (hpb.append_right brs)

/-- `(B ++ X).diff B = X`. -/
theorem okDiff_app (B X : List Hole) : (B ++ X).diff B = X := by
  induction B with
  | nil => simp
  | cons b B ih => simp [List.diff_cons, ih]

/-- **A `BusLayout`'s blocks** at `sp + o` are its two placement buffers. -/
theorem okBusLayoutB {M : MachineState} {sp o : Word} (h : (sp + o).toNat + 32 < 2 ^ 64) :
    Drop.Bus.busLayoutB M (sp + o).toNat = plBuf M sp o ++ plBuf M sp (o + 24#64) := by
  have e8 : (sp + o + 8#64).toNat = (sp + o).toNat + 8 := toNat_add_ofNat (by omega)
  have e24 : (sp + (o + 24#64)).toNat = (sp + o).toNat + 24 := by
    rw [← BitVec.add_assoc]; exact toNat_add_ofNat (by omega)
  have e32 : (sp + (o + 24#64) + 8#64).toNat = (sp + o).toNat + 24 + 8 := by
    rw [toNat_add_ofNat (by omega), e24]
  simp only [Drop.Bus.busLayoutB, plBuf, vBuf, Alloc.Hyps.oldBlocks, Drop.VecVecForm.hcap, Drop.VecVecForm.hptr,
    GenF.Layouts.BusLayout.framework, GenF.Layouts.BusLayout.tables, GenF.Layouts.Placement.byteSize, Nat.add_zero,
    memNat_word rfl, memNat_word e8, memNat_word e24, memNat_word e32]

/-- **A drop's write set within a step's**, over the live set it returns (`DropPost`'s, the value's blocks gone). -/
theorem okDropW {live' B : List Hole} {rr : Reg → Word} {m1 : MachineState}
    (hD : Drop.VecVecForm.DropPost live B live')
    (hf : ∀ a, ¬ HeapW env live B (fun _ _ _ => False) rr m a → m1.getMem a = m.getMem a) :
    FrameW (StepW env live' (rr .x2)) m m1 := fun a ha => hf a fun hw => ha (by
  rcases hw with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl h
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => hp ⟨b, ?_, fun hbB => hD.2 b hbB hb, hm⟩⟩))
    rw [hD.1] at hb
    exact List.diff_subset _ _ hb)

section

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **A layout dropped** (its header at `sp + o`, `freeOffs`' next two): the drop's frame over the rest. -/
theorem OkD.drop {brs : List Hole} {r : Model.BusResultRust} {tr : Model.TState} {j : Nat} {o : Word}
    (h : OkD env l bc t bs live0 τ0 R0 m0 live regs m brs r tr j)
    (hd : freeOffs.drop (2 * j) = o :: (o + 24#64) :: freeOffs.drop (2 * (j + 1))) (ho : o ∈ freeOffs)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ ≤ τ0 + spentTo l bc 20) {rr regs' : Reg → Word} {m1 : MachineState} {g' : Rv64mc.Heap.Llff.LHeap}
    {live' : List Hole} (hrr : rr .x2 = spOf R0)
    (hf : ∀ a, ¬ HeapW env live (Drop.Bus.busLayoutB m (spOf R0 + o).toNat) (fun _ _ _ => False) rr m a →
      m1.getMem a = m.getMem a)
    (hA1 : AllocAt env.alloc m1 g' live') (hrel : PostRel live (Drop.Bus.busLayoutB m (spOf R0 + o).toNat) τ 0 live')
    (hD : Drop.VecVecForm.DropPost live (Drop.Bus.busLayoutB m (spOf R0 + o).toNat) live')
    (hx2 : regs' .x2 = spOf R0) :
    OkD env l bc t bs live0 τ0 R0 m0 live' regs' m1 brs r tr (j + 1) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hoo := freeOffs_le ho
  have e0 : (spOf R0 + o).toNat = (spOf R0).toNat + o.toNat := by rw [BitVec.toNat_add]; omega
  have eB := okBusLayoutB (M := m) (sp := spOf R0) (o := o) (by omega)
  rw [eB] at hf hrel hD
  have hfS : FrameW (StepW env live' (spOf R0)) m m1 := hrr ▸ okDropW hD hf
  have hheap := h.heap
  rw [hd, List.flatMap_cons, List.flatMap_cons] at hheap
  have hp' : live'.Perm ((freeOffs.drop (2 * (j + 1))).flatMap (plBuf m (spOf R0)) ++ brs ++ live0) := by
    rw [hD.1]
    have hq : live.Perm ((plBuf m (spOf R0) o ++ plBuf m (spOf R0) (o + 24#64)) ++
        ((freeOffs.drop (2 * (j + 1))).flatMap (plBuf m (spOf R0)) ++ brs ++ live0)) := by
      simpa only [List.append_assoc] using hheap.perm
    have := hq.diff_right (plBuf m (spOf R0) o ++ plBuf m (spOf R0) (o + 24#64))
    rwa [okDiff_app] at this
  have hl : ∀ c ∈ live0, c ∈ live' := fun c hc => hp'.symm.subset (List.mem_append_right _ hc)
  have hin : ∀ c ∈ brs, c ∈ live' := fun c hc => hp'.symm.subset (by simp [hc])
  have hkeep : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → m1.getMem x = m.getMem x := fun x hx =>
    hfS x (notStep_frame (by omega) (Nat.le_refl _) hx)
  have kf : ∀ c, c < 0x5d0 → m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hkeep _ (by rw [V.frame_toNat hc]; omega)
  have hdrop : ∀ o' ∈ freeOffs.drop (2 * (j + 1)), m1.getMem (spOf R0 + o') = m.getMem (spOf R0 + o') ∧
      m1.getMem (spOf R0 + o' + 8#64) = m.getMem (spOf R0 + o' + 8#64) := fun o' ho' => by
    have := hdr_toNat V (List.mem_of_mem_drop ho')
    exact ⟨hkeep _ (by omega), hkeep _ (by omega)⟩
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have hres : ∀ x : Word, (R0 .x10).toNat ≤ x.toNat → x.toNat < (R0 .x10).toNat + 120 → m1.getMem x = m.getMem x :=
    fun x h1 h2 => hfS x (V.notStep_res hl (by omega) h1 (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega))
  have hg : g'.list.hi ≤ τ := by
    have hb0 := GhostOk.bottom_le_hi hA.1 env.alloc_ok.2.1
    have e1 := hA.1.1
    have e2 := hA1.1.1
    have e3 := hA1.1.2.1
    by_cases ht : τ ≤ env.alloc.top
    · refine hA1.1.2.2.1.hi_le (by omega) (by omega) fun b hb => ?_
      by_cases hbl : b ∈ live
      · have := hA.1.2.2.1.stop_le_hi hbl; omega
      · have := hrel.2 b hb hbl; omega
    · have := hA1.1.2.2.1.hi_le_top; omega
  refine ⟨V.fr_step h.fr hfS hl (Nat.le_refl _) hx2,
    ⟨busResult_keep h.result.1 (by omega) hres fun c hc y h1 h2 => hfS y (notStep_block hA1 (hin c hc) h1 h2),
      h.result.2⟩, ?_,
    fun o' ho' => ?_, ⟨?_, ⟨τ, g', hA1, by simp, hg⟩, ⟨τ, ⟨g', hA1, by simp, hg⟩, hτ⟩⟩,
    V.okTr h.transcript h.fr.proof hA1 hfS hl (Nat.le_refl _), h.model, h.no_fail⟩
  · have e : (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.BusResult.claims +
        BitVec.ofNat 64 GenF.Layouts.Vec.cap).toNat = (R0 .x10).toNat := by
      simp only [GenF.Layouts.BusResult.claims, GenF.Layouts.Vec.cap, BitVec.add_zero]
    rw [hres _ (by omega) (by omega)]; exact h.claims_cap
  · rw [(hdrop o' ho').1]; exact h.caps o' (by rw [hd]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho'))
  · rw [plBufs_keep hdrop]; exact hp'

end

set_option hygiene false in
/-- **One layout dropped** (`j`, its header at `sp + o`, `top + c`): `drop_glue::<BusLayout>`'s site; to `pc'`. -/
local macro "ok_drop " o:term ", " c:term ", " k:term ", " j:term ", " pc:num : tactic => `(tactic| (
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hstk := V.stk
  have hst := V.static h.fr.frame
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  have eo : top + $c = spOf R0 + $o := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hd0 : freeOffs.drop (2 * $j) = $o :: ($o + 24#64) :: freeOffs.drop (2 * ($j + 1)) := rfl
  have ho : $o ∈ freeOffs := by simp [freeOffs]
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hoo := freeOffs_le ho
  have eB := okBusLayoutB (M := m) (sp := spOf R0) (o := $o) (by rw [BitVec.toNat_add]; omega)
  have hheap := h.heap
  rw [hd0, List.flatMap_cons, List.flatMap_cons] at hheap
  have hnd := hheap.perm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hBl : ∀ b ∈ Drop.Bus.busLayoutB m (top + $c).toNat, b ∈ live := fun b hb =>
    hheap.perm.symm.subset (by
      rw [eo, eB, List.mem_append] at hb
      simp only [List.append_assoc, List.mem_append]
      rcases hb with hb | hb
      · exact .inl hb
      · exact .inr (.inl hb))
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [$pc] with [hL, hnB] using [hDB live (Drop.Bus.busLayoutB m (top + $c).toNat) τ]
  all_goals subst hP
  · have t1 : (top + $c).toNat = top.toNat - $k := toNat_neg rfl (by omega)
    left
    rw [toNat_neg (k := 1488) rfl (by omega), t1]
    simp only [GenF.Layouts.BusLayout.byteSize]
    omega
  · rw [eo, eB]
    refine hnd.sublist ?_
    have := List.sublist_append_left (plBuf m (spOf R0) $o ++ plBuf m (spOf R0) ($o + 24#64))
      ((freeOffs.drop (2 * ($j + 1))).flatMap (plBuf m (spOf R0)) ++ brs ++ live0)
    simpa only [List.append_assoc] using this
  · exact fun b hb => hb
  · exact ⟨g, hA, hBl, hτg⟩
  · obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
    rw [eo] at hret1_14 hrel hD
    exact hk _ _ _ (h.drop V hd0 ho hA hτg hτ (by
      rw [show ∀ (f : Reg → Word) (v : Word), updReg f Reg.x1 v Reg.x2 = f Reg.x2 from fun _ _ => rfl,
        Tactic.rf_get_x2, V.sp_eq]) hret1_14 hA1 hrel hD
      (by rw [Tactic.rf_get_x2, V.sp_eq])) (hret1_17.trans hcd)))

open Rv64mc.ProofF.Drop.Bus (DropBusLayoutC) in
set_option rv_sym.heap true in
/-- **The count layout dropped** (labels 3482 to 3484). -/
theorem okDrop0 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nB : Nat}
    (hDB : DropBusLayoutC env p L.dropGlueBusLayout.idx nB) (hnB : 0x5d0 + nB ≤ need) {brs : List Hole}
    {r : Model.BusResultRust} {tr : Model.TState} (h : OkD env l bc t bs live0 τ0 R0 m0 live regs m brs r tr 0)
    (hk : ∀ live' regs' m', OkD env l bc t bs live0 τ0 R0 m0 live' regs' m' brs r tr 1 →
      Run p i Q ret top rest m0 6970 regs' m') :
    Run p i Q ret top rest m0 6964 regs m := by
  ok_drop 0x288#64, 18446744073709550776#64, 840, 0, 6970

open Rv64mc.ProofF.Drop.Bus (DropBusLayoutC) in
set_option rv_sym.heap true in
/-- **The pull layout dropped** (labels 3485 to 3487). -/
theorem okDrop1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nB : Nat}
    (hDB : DropBusLayoutC env p L.dropGlueBusLayout.idx nB) (hnB : 0x5d0 + nB ≤ need) {brs : List Hole}
    {r : Model.BusResultRust} {tr : Model.TState} (h : OkD env l bc t bs live0 τ0 R0 m0 live regs m brs r tr 1)
    (hk : ∀ live' regs' m', OkD env l bc t bs live0 τ0 R0 m0 live' regs' m' brs r tr 2 →
      Run p i Q ret top rest m0 6976 regs' m') :
    Run p i Q ret top rest m0 6970 regs m := by
  ok_drop 0x250#64, 18446744073709550720#64, 896, 1, 6976

open Rv64mc.ProofF.Drop.Bus (DropBusLayoutC) in
set_option rv_sym.heap true in
/-- **The push layout dropped** (labels 3488 to 3490). -/
theorem okDrop2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nB : Nat}
    (hDB : DropBusLayoutC env p L.dropGlueBusLayout.idx nB) (hnB : 0x5d0 + nB ≤ need) {brs : List Hole}
    {r : Model.BusResultRust} {tr : Model.TState} (h : OkD env l bc t bs live0 τ0 R0 m0 live regs m brs r tr 2)
    (hk : ∀ live' regs' m', OkD env l bc t bs live0 τ0 R0 m0 live' regs' m' brs r tr 3 →
      Run p i Q ret top rest m0 6982 regs' m') :
    Run p i Q ret top rest m0 6976 regs m := by
  ok_drop 0x218#64, 18446744073709550664#64, 952, 2, 6982

/-- **All three dropped is `Ret`**: the live set the entry's and the result's blocks, `VerifyBusBalancePost`'s `Ok`
arm. -/
theorem OkD.toRet {brs : List Hole} {r : Model.BusResultRust} {tr : Model.TState}
    (h : OkD env l bc t bs live0 τ0 R0 m0 live regs m brs r tr 3) : Ret env l bc t bs live0 τ0 R0 m0 regs m := by
  have hp : live.Perm (brs ++ live0) := by simpa [freeOffs] using h.heap.perm
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hnd := hp.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have h20 := spentTo_twenty l bc
  refine ⟨h.fr.toFrE, g, live, hA, ⟨fun b hb _ => hp.symm.subset (List.mem_append_right _ hb), fun b hb _ => ?_⟩,
    h.no_fail, ?_⟩
  · have := hA.1.2.2.1.stop_le_hi hb; omega
  · rw [h.model]
    exact ⟨brs, hp, fun b hb hb0 => List.disjoint_of_nodup_append hnd hb hb0, h.result.1, h.claims_cap,
      h.transcript, h.fr.proof⟩

/-- **Label 3491**: to the epilogue. -/
theorem okGoto (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {brs : List Hole}
    {r : Model.BusResultRust} {tr : Model.TState} (h : OkD env l bc t bs live0 τ0 R0 m0 live regs m brs r tr 3) :
    Run p i Q ret top rest m0 6982 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_symTH hp stop [508] with [hL]
  subst hP
  exact epilogue V h.toRet hcd

open Rv64mc.ProofF.Drop.Bus (DropBusLayoutC) in
/-- **Part B39**: from `OkOut` (label 3448), `memory`, the tree values and the weights freed, the three layouts
dropped, the return with `VerifyBusBalancePost`'s `Ok` arm. -/
theorem okOut (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD nB : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (hDB : DropBusLayoutC env p L.dropGlueBusLayout.idx nB) (hnB : 0x5d0 + nB ≤ need)
    {bL wb bm brs : List Hole} {Vb : Bcv} {tb : Model.TState} {r : Model.BusResultRust} {tr : Model.TState}
    (h : OkOut env l t bs live0 R0 m0 τ0 live regs m bc bL wb bm brs Vb tb r tr) :
    Run p i Q ret top rest m0 6896 regs m :=
  okFree0 V hDe hnD h.toF fun _ _ _ h1 => okFree1 V hDe hnD h1 fun _ _ _ h2 => okFree2 V hDe hnD h2
    fun _ _ _ h3 => okDrop0 V hDB hnB h3.toD fun _ _ _ h4 => okDrop1 V hDB hnB h4 fun _ _ _ h5 =>
    okDrop2 V hDB hnB h5 fun _ _ _ h6 => okGoto V h6

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.okOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms okOut

end Rv64mc.ProofF.Bus.VerifyBusBalance
