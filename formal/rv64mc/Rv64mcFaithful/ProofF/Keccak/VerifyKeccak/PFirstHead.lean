/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PFirstHead

  **Part E of `verify_keccak`, labels 336 to 406**: the segment's kernel `eq_kernel(&segment)` into the slot `0x5c0`
  (`b336`, to `P341`), the `depth` dispatch decided at `depth = 12` (index 1 of 2), `dot(&lanes[..25], output)` and
  the three `clmul`s of `kernel[1] * dot` (`b341`, to `P395`), the kernel's buffer freed (`b395`, to `P407`).

  The bounds panics at 1229, 1231 and 1196 are unreachable under the shape facts; the stop without room is
  `eq_kernel`'s.

  ## Main definitions

  * `EK`, `KE`: what part E keeps
  * `P341`, `P395`, `P407`: the cuts

  ## Main results

  * `b336`, `b341`, `b395`: labels 336 to 406, cut to cut
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PLanes
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PWeight
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PCheck
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.POut
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PL0Call

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)
open Rv64mc.ProofF.Keccak.VerifyLayer (LimbsIn)
open Rv64mc.Spec.Field (lo128 hi128)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-! ## What part E keeps -/

/-- **The frame and heap facts part E keeps**: the slots of label 252, the segment's samples, the first point at
`0xa0`, `lanes` at `0xb8`, the weights at `0x70`. -/
def EK (X : Ctx) (V : Vals) (bS bP bL bW : List Hole) (M : MachineState) : Prop :=
  Sh X M ∧ Sres X M ∧ Sin X M ∧ SegB X M bS ∧ ES M (M.getMem (X.at_ 0x68)) V.seg ∧
    EVecAtH M (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP ∧
    EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bL ∧
    BufH (M.getMem (X.at_ 0x70)) 25600 bW ∧ ES M (M.getMem (X.at_ 0x70)) (vkWeights V.lanes)

/-- An `E`-list kept where its words are. -/
theorem es_move {M M' : MachineState} {a : Word} {xs : List E} (h : ES M a xs)
    (hk : ∀ w : Word, a.toNat ≤ w.toNat → w.toNat < a.toNat + 16 * xs.length → M'.getMem w = M.getMem w) :
    ES M' a xs :=
  elist_frame (W := fun w => M'.getMem w ≠ M.getMem w) h (fun w hw => not_not.1 hw)
    fun w h1 h2 hne => hne (hk w h1 (by simpa using h2))

/-- **`EK` kept** where the slots `0x48 .. 0xd0` but `0x80` and the blocks' words are. -/
theorem EK.keep {X : Ctx} {V : Vals} {bS bP bL bW : List Hole} {M M' : MachineState}
    (h : EK X V bS bP bL bW M) (hseg : V.seg.length = 1)
    (sk : ∀ o, 0x48 ≤ o → o + 8 ≤ 0xd0 → (o + 8 ≤ 0x80 ∨ 0x88 ≤ o) → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (nB : ∀ c ∈ bW ++ bL ++ bP ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop → M'.getMem x = M.getMem x) :
    EK X V bS bP bL bW M' := by
  obtain ⟨⟨sh0, sh1⟩, ⟨s60, s48⟩, ⟨s50, s88⟩, ⟨hBS, s58, s78⟩, hES, hEVP, hEVL, hBW, hEW⟩ := h
  have s : ∀ o, 0x48 ≤ o → o + 8 ≤ 0xd0 → (o + 8 ≤ 0x80 ∨ 0x88 ≤ o) → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    sk
  have mv : ∀ o, 0x48 ≤ o → o + 24 ≤ 0xd0 → (o + 24 ≤ 0x80 ∨ 0x88 ≤ o) →
      ∀ o' ∈ [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len],
      M'.getMem (X.at_ o + BitVec.ofNat 64 o') = M.getMem (X.at_ o + BitVec.ofNat 64 o') := fun o h1 h2 h3 o' ho' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at ho'
    rcases ho' with rfl | rfl | rfl <;> rw [Drops.at_add] <;> exact s _ (by omega) (by omega) (by omega)
  have e68 := s 0x68 (by norm_num) (by norm_num) (by norm_num)
  have e70 := s 0x70 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨(s 0x90 (by norm_num) (by norm_num) (by norm_num)).trans sh0,
      (s 0x98 (by norm_num) (by norm_num) (by norm_num)).trans sh1⟩,
    ⟨(s 0x60 (by norm_num) (by norm_num) (by norm_num)).trans s60,
      (s 0x48 (by norm_num) (by norm_num) (by norm_num)).trans s48⟩,
    ⟨(s 0x50 (by norm_num) (by norm_num) (by norm_num)).trans s50,
      (s 0x88 (by norm_num) (by norm_num) (by norm_num)).trans s88⟩,
    ⟨by rw [e68]; exact hBS, (s 0x58 (by norm_num) (by norm_num) (by norm_num)).trans s58,
      (s 0x78 (by norm_num) (by norm_num) (by norm_num)).trans s78⟩, ?_,
    EVecAtH.move hEVP (mv 0xa0 (by norm_num) (by norm_num) (by norm_num))
      fun c hc => nB c (by simp [hc]),
    EVecAtH.move hEVL (mv 0xb8 (by norm_num) (by norm_num) (by norm_num))
      fun c hc => nB c (by simp [hc]), by rw [e70]; exact hBW, ?_⟩
  · rw [e68]
    refine es_move hES fun w h1 h2 => ?_
    rcases hBS with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
    · omega
    rw [align16] at hcs
    rw [hseg] at h2
    exact nB c (by simp) w (by omega) (by simp only [Hole.stop]; omega)
  · rw [e70]
    refine es_move hEW fun w h1 h2 => ?_
    rcases hBW with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
    · omega
    rw [align25600] at hcs
    rw [vkWeights_length] at h2
    exact nB c (by simp) w (by omega) (by simp only [Hole.stop]; omega)

/-! ## Callees' write sets, slices -/

/-- A word of a block in use, in the heap, is outside a callee's `MayWriteH` at `sp` whose `out` is in the frame. -/
theorem mw_blk {X : Ctx} (G : Geo X) {lv : List Hole} {Out : Word → Prop}
    (hO : ∀ x, Out x → X.sp.toNat ≤ x.toNat) {c : Hole} (hc : c ∈ lv)
    (hb : X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top) (x : Word) (h1 : c.addr ≤ x.toNat)
    (h2 : x.toNat < c.addr + c.size) : ¬ MayWriteH X.env.stackLimit X.env.alloc lv [] X.sp Out x := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rintro (⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩)
  · omega
  · have := hO x h; omega
  · omega
  · exact h5 ⟨c, hc, List.not_mem_nil, h1, by simp only [Hole.stop]; omega⟩

/-- A frame slot outside a callee's `out` is outside its `MayWriteH` at `sp`. -/
theorem mw_slot {X : Ctx} (G : Geo X) {lv : List Hole} {Out : Word → Prop} {o : Nat} (ho : o < 0xa50)
    (hO : ¬ Out (X.at_ o)) : ¬ MayWriteH X.env.stackLimit X.env.alloc lv [] X.sp Out (X.at_ o) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have t := G.at ho
  rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩)
  · omega
  · exact hO h
  · omega
  · omega

/-- **A callee's `MayWriteH` at `sp` is part C's `LnW`**, its `out` in the frame from `0xb8`. -/
theorem mw_lnw {X : Ctx} {bs : List Hole} {Out : Word → Prop}
    (hO : ∀ x, Out x → X.sp.toNat + 0xb8 ≤ x.toNat ∧ x.toNat < X.sp.toNat + 0x9e8) {a : Word}
    (h : MayWriteH X.env.stackLimit X.env.alloc (bs ++ X.live) [] X.sp Out a) : LnW X bs a := by
  rcases h with h | h | h | h
  · exact .inl (.inl h)
  · exact .inr (.inr (hO a h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **The heap after a call returned fresh blocks `bufs`**, the cut's blocks' words outside its write set. -/
theorem heap_callG {X : Ctx} {bs bufs : List Hole} {δ D : Nat} {M m1 : MachineState} {h' : LHeap}
    {live' : List Hole} {W : Word → Prop} (hH : Heap X bs δ M) (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bs ++ X.live) [] (X.τ + δ) D live') (hfb : FreshBufs (bs ++ X.live) [] bufs live')
    (hk : FrameW W M m1)
    (hW : ∀ c ∈ bs ++ X.live, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size → ¬ W x) :
    Heap X (bufs ++ bs) (δ + D) m1 := by
  obtain ⟨⟨g, hat, hhi⟩, hnd, hown, hlv⟩ := hH
  obtain ⟨hp, hfr⟩ := hfb
  rw [List.diff_nil] at hp
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by have := X.env.alloc_ok; unfold AllocEnv.Ok at this; omega
  have hhi2 : h'.list.hi ≤ X.τ + δ + D := by
    by_cases hroom : X.τ + δ + D ≤ X.env.alloc.top
    · exact PostRel.hi_le hat.1 hhi hA'.1 hr hroom
        (le_trans (by have := GhostOk.bottom_le_hi hat.1 hbt; have := hat.1.1; omega) hhi)
    · have h1 := hA'.1.2.2.1.hi_le_top
      have h2 := hA'.1.2.1
      omega
  have hp' : live'.Perm (bufs ++ bs ++ X.live) := by simpa only [List.append_assoc] using hp
  have hnd' := hp'.nodup_iff.1 (canon_nodup hA'.1.2.2.1)
  refine ⟨⟨h', BytecodeNew.AllocAt.perm hA' hp', by omega⟩, (List.nodup_append.1 hnd').1, fun c hc => ?_,
    fun b hb a ha => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · have hc' : c ∈ live' := hp.mem_iff.2 (List.mem_append_left _ hc)
      have hnl : c ∉ bs ++ X.live := by
        rcases hfr c hc with h | h
        · exact h
        · simp at h
      exact ⟨fun h => hnl (List.mem_append_right _ h), by have := hr.2 c hc' hnl; omega,
        (block_heap hA' hc').2.2⟩
    · obtain ⟨h1, h2, h3⟩ := hown c hc
      exact ⟨h1, by omega, h3⟩
  · have hbl : b ∈ bs ++ X.live := List.mem_append_right _ hb
    unfold Hole.Mem at ha
    simp only [Hole.stop] at ha
    rw [hk a (hW b hbl a ha.1 ha.2)]
    exact hlv b hb a (by unfold Hole.Mem; simp only [Hole.stop]; exact ha)

/-- **A slice's first `k` elements** are a slice. -/
theorem eslice_take {env : EnvH} {sp ptr len : Word} {xs : List E} {m : MachineState}
    (h : ESliceH env sp ptr len xs m) {k : Nat} (hk : k ≤ xs.length) :
    ESliceH env sp ptr (BitVec.ofNat 64 k) (xs.take k) m := by
  obtain ⟨-, ⟨hb, he⟩, hw⟩ := h
  have hl : (xs.take k).length = k := by rw [List.length_take]; omega
  refine ⟨by rw [hl], ⟨?_, fun j hj => ?_⟩, ?_⟩
  · simp only [List.length_map, hl, GenF.Layouts.E.byteSize] at hb ⊢; omega
  · simp only [List.length_map, hl] at hj
    have := he j (by simp only [List.length_map]; omega)
    simpa only [List.getElem_map, List.getElem_take] using this
  · rcases hw with h0 | ⟨h1, h2, h3⟩
    · left; simp [h0]
    · right
      rw [inWindow_iff] at h2 ⊢
      simp only [GenF.Layouts.E.byteSize, hl] at h2 h3 ⊢
      exact ⟨h1, by omega, by omega⟩

/-- `eq_kernel` of `n` coordinates has `2^n` elements. -/
theorem ek_length {pt : List E} {k : Nat} (h : pt.length = k) (hk : k < 64) :
    (Model.eqKernelRust pt).length = 2 ^ k := by
  rw [Model.eqKernelRust_eq _ (by omega), Model.eqKernel_length, h]

/-! ## Labels 336 to 340: the segment's kernel -/

/-- **Label 341, the segment's kernel made**: at `0x5c0` (`bK`). -/
def P341 (X : Ctx) (V : Vals) (t3 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bP bL bW bK, Fr X r M ∧ Heap X (bK ++ bW ++ bL ++ bP ++ bS) (vkS 6 X.ls) M ∧ Run3 X V t3 ∧ Tr X t3 M ∧
    Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3 ∧
    EK X V bS bP bL bW M ∧ M.getMem (X.at_ 0x80) = X.op ∧
    EVecAtH M (X.at_ 0x5c0) ((Model.eqKernelRust V.seg).map Model.limbs) bK ∧
    r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧ r .x27 = M.getMem (X.at_ 0xc0) ∧
    r .x9 = M.getMem (X.at_ 0xc8)

theorem vkS6_eq (ls : Nat) : vkS 6 ls = vkS 5 ls + eqKernelP 1 := by
  rw [vkS_succ]; simp [charges]

theorem vkS7_eq (ls : Nat) : vkS 7 ls = vkS 6 ls + eqKernelP 4 := by
  rw [vkS_succ]; simp [charges]

/-- **No room for the segment's kernel** (the stop at label 340). -/
theorem noRoom340 {X : Ctx} (G : Geo X) (h : ReqOk X)
    (hnr : ¬ Room X.env.alloc (X.τ + vkS294 X.ls) (eqKernelP 1)) : ¬ Room X.env.alloc X.τ (vkPR X.regs X.m) := by
  intro hr
  apply hnr
  have hP := vkS_le 6 X.ls
  rw [vkS6_eq] at hP
  unfold Room at hr ⊢
  rw [vkPR_eq G h] at hr
  have e : vkS294 X.ls = vkS 5 X.ls := rfl
  omega

/-- **No room for `mu`** (the stop at label 487). -/
theorem noRoom487 {X : Ctx} (G : Geo X) (h : ReqOk X)
    (hnr : ¬ Room X.env.alloc (X.τ + vkS 6 X.ls) (eqKernelP 4)) : ¬ Room X.env.alloc X.τ (vkPR X.regs X.m) := by
  intro hr
  apply hnr
  have hP := vkS_le 7 X.ls
  rw [vkS7_eq] at hP
  unfold Room at hr ⊢
  rw [vkPR_eq G h] at hr
  omega

/-- **Label 341 from label 336**, through `eq_kernel`'s frame and post. -/
theorem post336 {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t3 : Model.TState}
    {r r' : Reg → Word} {M m1 : MachineState} {bS bP bL bW : List Hole} {h' : LHeap} {live' : List Hole}
    (hFr : Fr X r M) (hH : Heap X (bW ++ bL ++ bP ++ bS) (vkS294 X.ls) M) (hR3 : Run3 X V t3) (hTr : Tr X t3 M)
    (hK : Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3)
    (hEK : EK X V bS bP bL bW M) (s80 : M.getMem (X.at_ 0x80) = X.op)
    (hk : FrameW (MayWriteH X.env.stackLimit X.env.alloc (bW ++ bL ++ bP ++ bS ++ X.live) [] X.sp
      (fun x => (X.sp + 1472#64).toNat ≤ x.toNat ∧ x.toNat < (X.sp + 1472#64).toNat + GenF.Layouts.Vec.byteSize))
      M m1)
    (hc : m1.code = M.code) (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bW ++ bL ++ bP ++ bS ++ X.live) [] (X.τ + vkS294 X.ls) (eqKernelD 1) live')
    (hm : ∃ bufs, FreshBufs (bW ++ bL ++ bP ++ bS ++ X.live) [] bufs live' ∧
      EVecAtH m1 (X.at_ 0x5c0) ((Model.eqKernelRust V.seg).map Model.limbs) bufs)
    (h2 : r' .x2 = X.sp) (h9 : r' .x9 = M.getMem (X.at_ 0xc8)) (h22 : r' .x22 = X.tr) (h23 : r' .x23 = allocA)
    (h24 : r' .x24 = 12#64) (h27 : r' .x27 = M.getMem (X.at_ 0xc0)) : P341 X V t3 r' m1 := by
  have hsp := G.sp
  have hlo := G.lo
  have t := G.fr (o := 1472) (by norm_num)
  have hO : ∀ x : Word, (X.sp + 1472#64).toNat ≤ x.toNat ∧
      x.toNat < (X.sp + 1472#64).toNat + GenF.Layouts.Vec.byteSize →
      X.sp.toNat + 0xb8 ≤ x.toNat ∧ x.toNat < X.sp.toNat + 0x9e8 := fun x h => by
    rw [t] at h; simp only [GenF.Layouts.Vec.byteSize] at h; omega
  have hW := fun a (h : MayWriteH X.env.stackLimit X.env.alloc (bW ++ bL ++ bP ++ bS ++ X.live) [] X.sp _ a) =>
    mw_lnw (bs := bW ++ bL ++ bP ++ bS) hO h
  have hFr' := lnw_fr G hFr hk hW hc h2
  have hTr' := lnw_tr G hae hTr hk hW
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have hbh : ∀ c ∈ bW ++ bL ++ bP ++ bS ++ X.live,
      X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top := fun c hc =>
    ⟨(block_heap hat hc).1, (block_heap hat hc).2.1⟩
  have nW : ∀ c ∈ bW ++ bL ++ bP ++ bS ++ X.live, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size →
      ¬ MayWriteH X.env.stackLimit X.env.alloc (bW ++ bL ++ bP ++ bS ++ X.live) [] X.sp
        (fun x => (X.sp + 1472#64).toNat ≤ x.toNat ∧
          x.toNat < (X.sp + 1472#64).toNat + GenF.Layouts.Vec.byteSize) x :=
    fun c hc x h1 h2 => mw_blk G (fun x h => by have := hO x h; omega) hc (hbh c hc) x h1 h2
  have sk : ∀ o, o < 0x5c0 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hk _ (mw_slot G (by omega) fun h => by have := G.at (o := o) (by omega); have := hO _ h; omega)
  obtain ⟨bufs, hfb, hEVK⟩ := hm
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 ⟨G.x2, G.pre⟩) hR3.choose_spec.1
  have hEK' := EK.keep hEK hseg (fun o h1 h2 h3 => sk o (by omega))
    fun c hc x h1 h2 => hk x (nW c (List.mem_append_left _ hc) x h1 (by simpa only [Hole.stop] using h2))
  refine ⟨bS, bP, bL, bW, bufs, hFr', ?_, hR3, hTr', hK, hEK', (sk 0x80 (by norm_num)).trans s80, hEVK, h22, h23,
    h24, by rw [h27, sk 0xc0 (by norm_num)], by rw [h9, sk 0xc8 (by norm_num)]⟩
  have hH' := heap_callG hH hA' hr hfb hk nW
  rw [vkS6_eq]
  have : eqKernelD 1 ≤ eqKernelP 1 := by unfold eqKernelP; omega
  have e : vkS294 X.ls = vkS 5 X.ls := rfl
  simpa only [List.append_assoc] using hH'.mono (show vkS294 X.ls + eqKernelD 1 ≤ vkS 5 X.ls + eqKernelP 1 by omega)

/-- `C336`'s parts as `EK`. -/
theorem ek_of {X : Ctx} {V : Vals} {t3 : Model.TState} {r : Reg → Word} {M : MachineState} (h : C336 X V t3 r M) :
    ∃ bS bP bL bW, Fr X r M ∧ Heap X (bW ++ bL ++ bP ++ bS) (vkS294 X.ls) M ∧ Run3 X V t3 ∧ Tr X t3 M ∧
      Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3 ∧
      EK X V bS bP bL bW M ∧ M.getMem (X.at_ 0x80) = X.op ∧ r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧
      r .x27 = M.getMem (X.at_ 0xc0) ∧ r .x9 = M.getMem (X.at_ 0xc8) := by
  obtain ⟨bS, bP, bL, bW, hFr, hH, hR3, hTr, hK, hSh, s80, hSr, hSi, hSB, hES, -, -, hEVP, hEVL, hBW, hEW, h22, h23,
    h24, h27, h9⟩ := h
  rw [List.take_of_length_le (by rw [vkWeights_length])] at hEW
  exact ⟨bS, bP, bL, bW, hFr, hH, hR3, hTr, hK, ⟨hSh, hSr, hSi, hSB, hES, hEVP, hEVL, hBW, hEW⟩, s80, h22, h23, h24,
    h27, h9⟩

set_option maxHeartbeats 4000000 in
set_option rv_sym.heap true in
/-- **Labels 336 to 340**: `eq_kernel(&segment)` into the slot `0x5c0`; to label 341. -/
theorem b336 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t3 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : C336 X V t3 r M) (k : ∀ r' M', P341 X V t3 r' M' → AtO p i Q ret X.top rest 682 r' M') :
    AtO p i Q ret X.top rest 672 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨bS, bP, bL, bW, hFr, hH, hR3, hTr, hK, hEK, s80, h22, h23, h24, h27, h9⟩ := ek_of hC
  have hH0 := hH
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hEK' := F.hE
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hWM
  have hsp := G.sp
  have hlo := G.lo
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.eqKernel ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have hl := X.env.layout
  have hal := F.al
  have hq : ReqOk X := hR3.choose_spec.1.choose_spec.1.1
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 ⟨G.x2, G.pre⟩) hR3.choose_spec.1
  obtain ⟨-, -, -, ⟨hBS, s58, s78⟩, hES, -⟩ := id hEK
  obtain ⟨c, hc1, hca, hcs⟩ : ∃ c, bS = [c] ∧ c.addr = (M.getMem (X.at_ 0x68)).toNat ∧ c.size = 16 := by
    rcases hBS with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · exact absurd h0 (by decide)
    exact ⟨b, rfl, hba, by rw [hbs, align16]⟩
  have hcm : c ∈ bW ++ bL ++ bP ++ bS ++ X.live := by rw [hc1]; simp
  have hcb := block_heap hat hcm
  have hev : EVecW M 1#64 (M.getMem (X.at_ 0x68)) 1#64 V.seg bS := by
    refine ⟨by rw [hseg], by rw [hseg]; decide, ?_, ?_, hES⟩
    · have := hcb.2.1; rw [hcs] at this; rw [← hca]; simp only [BitVec.toNat_ofNat]; omega
    · rw [hc1]; exact .inr ⟨by decide, c, rfl, hca, by rw [hcs]; decide⟩
  have hsl : ESliceH X.env X.sp (M.getMem (X.at_ 0x68)) 1#64 V.seg M :=
    ESliceH.of_evecW hev hae fun b hb => by
      rw [hc1, List.mem_singleton] at hb; subst hb; exact ⟨hcb.1, hcb.2.1, hcb.2.2⟩
  have hR := And.intro h2 (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h27 h9))))
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X t3 M := fun _ => hTr
  replace hat : True → AllocAt X.env.alloc M g (bW ++ bL ++ bP ++ bS ++ X.live) := fun _ => hat
  replace hH0 : True → Heap X (bW ++ bL ++ bP ++ bS) (vkS294 X.ls) M := fun _ => hH0
  replace hEK : True → EK X V bS bP bL bW M := fun _ => hEK
  replace hsl : True → _ := fun _ => hsl
  replace hES : True → _ := fun _ => hES
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [682] with [hL, s78] using [hEK' V.seg (bW ++ bL ++ bP ++ bS ++ X.live) [] (X.τ + vkS294 X.ls)]
  · exact (hFr trivial).2.2.2.2.1
  · left
    rw [(G trivial).fr (o := 1472) (by norm_num)]
    simp only [GenF.Layouts.Vec.byteSize]
    have := (G trivial).hi
    omega
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [hseg]
    exact s78
  · exact (hsl trivial).2.1.1
  · exact (hsl trivial).2.1.2
  · exact (hsl trivial).2.2
  · intro x h1 h2
    rw [hseg] at h2
    simp only [GenF.Layouts.E.byteSize] at h2
    exact mw_blk (G trivial) (fun x h => h.elim) hcm ⟨hcb.1, hcb.2.1⟩ x (by rw [hca]; exact h1)
      (by rw [hca, hcs]; exact h2)
  · right; right
    have hca' : (M.getMem (X.sp + 104#64)).toNat = c.addr := hca.symm
    rw [(G trivial).fr (o := 1472) (by norm_num), hseg, hca']
    simp only [GenF.Layouts.E.byteSize]
    omega
  · exact ⟨g, hat trivial, by simp, hhi⟩
  · intro fr st r' m' hs hacc
    rw [hseg] at hs
    exact hst fr st r' m' ⟨hs.1, .inl (noRoom340 (G trivial) hq hs.2)⟩ hacc
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    simp only [EqKernelPost, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hm
    rw [hseg] at hr
    exact k _ _ (post336 (G trivial) hae (hFr trivial) (hH0 trivial) hR3 (hTr trivial) hK (hEK trivial) s80
      (fun x hx => hret1_14 x fun hw => hx (by
        simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw; exact hw))
      hret1_17 hA' hr hm.1 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x27 ..))

/-! ## Labels 341 to 394: the dispatch, `dot`, three `clmul`s -/

/-- The segment kernel's last element, `eq_kernel(&segment)[segments() - 1]` at `depth = 12`. -/
abbrev kLast (V : Vals) : E := (Model.eqKernelRust V.seg).getD 1 0

/-- **The parts of `kLast * d`** after the three `clmul`s: the first product's low word at `0x80`, its high word in
`x25`, the second's in `x18`, `x19`, the middle one's low word in `x21`. -/
def Pcs (X : Ctx) (k d : E) (r : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x80) = lo128 (Model.clmul (Model.limbs k).1 (Model.limbs d).1) ∧
    r .x25 = hi128 (Model.clmul (Model.limbs k).1 (Model.limbs d).1) ∧
    r .x18 = lo128 (Model.clmul (Model.limbs k).2 (Model.limbs d).2) ∧
    r .x19 = hi128 (Model.clmul (Model.limbs k).2 (Model.limbs d).2) ∧
    r .x21 = lo128 (Model.clmul ((Model.limbs k).1 ^^^ (Model.limbs k).2) ((Model.limbs d).2 ^^^ (Model.limbs d).1))

/-- The middle product's high word. -/
abbrev hiMid (k d : E) : Word :=
  hi128 (Model.clmul ((Model.limbs k).1 ^^^ (Model.limbs k).2) ((Model.limbs d).2 ^^^ (Model.limbs d).1))

/-- **Label 395, the products done**: `dot`'s value `d`, the parts of `kLast * d`, the middle product's high word in
`x11`, the kernel's pointer in `x26`. -/
def P395 (X : Ctx) (V : Vals) (t3 : Model.TState) (d : E) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bP bL bW bK, Fr X r M ∧ Heap X (bK ++ bW ++ bL ++ bP ++ bS) (vkS 6 X.ls) M ∧ Run3 X V t3 ∧ Tr X t3 M ∧
    Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3 ∧
    EK X V bS bP bL bW M ∧ EVecAtH M (X.at_ 0x5c0) ((Model.eqKernelRust V.seg).map Model.limbs) bK ∧
    Model.dotRust (V.lanes.take 25) X.output = some d ∧ Pcs X (kLast V) d r M ∧ r .x11 = hiMid (kLast V) d ∧
    r .x26 = M.getMem (X.at_ 0x5c8) ∧ r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧
    r .x27 = M.getMem (X.at_ 0xc0)

/-- **Label 395 from label 341's facts** through `dot`'s and the `clmul`s' frames and the store at `0x80`. -/
theorem post341 {X : Ctx} (G : Geo X) {V : Vals} {t3 : Model.TState} {d : E} {r r' : Reg → Word}
    {M M' : MachineState} {bS bP bL bW bK : List Hole}
    (hFr : Fr X r M) (hH : Heap X (bK ++ bW ++ bL ++ bP ++ bS) (vkS 6 X.ls) M) (hR3 : Run3 X V t3)
    (hTr : Tr X t3 M)
    (hK : Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3)
    (hEK : EK X V bS bP bL bW M) (hEVK : EVecAtH M (X.at_ 0x5c0) ((Model.eqKernelRust V.seg).map Model.limbs) bK)
    (hdot : Model.dotRust (V.lanes.take 25) X.output = some d)
    (hk : FrameW (fun a => StackW X.env X.sp (fun _ => False) a ∨ a = X.sp + 128#64) M M') (hc : M'.code = M.code)
    (h80 : M'.getMem (X.sp + 128#64) = lo128 (Model.clmul (Model.limbs (kLast V)).1 (Model.limbs d).1))
    (h2 : r' .x2 = X.sp)
    (h25 : r' .x25 = hi128 (Model.clmul (Model.limbs (kLast V)).1 (Model.limbs d).1))
    (h18 : r' .x18 = lo128 (Model.clmul (Model.limbs (kLast V)).2 (Model.limbs d).2))
    (h19 : r' .x19 = hi128 (Model.clmul (Model.limbs (kLast V)).2 (Model.limbs d).2))
    (h21 : r' .x21 = lo128 (Model.clmul ((Model.limbs (kLast V)).1 ^^^ (Model.limbs (kLast V)).2)
      ((Model.limbs d).2 ^^^ (Model.limbs d).1)))
    (h11 : r' .x11 = hiMid (kLast V) d) (h26 : r' .x26 = M.getMem (X.at_ 0x5c8)) (h22 : r' .x22 = X.tr)
    (h23 : r' .x23 = allocA) (h24 : r' .x24 = 12#64) (h27 : r' .x27 = M.getMem (X.at_ 0xc0)) :
    P395 X V t3 d r' M' := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have t80 := G.fr (o := 128) (by norm_num)
  have hW : ∀ a, (StackW X.env X.sp (fun _ => False) a ∨ a = X.sp + 128#64) →
      X.env.stackLimit.toNat ≤ a.toNat ∧ (a.toNat < X.sp.toNat ∨ a.toNat = X.sp.toNat + 128) := fun a ha => by
    rcases ha with (h | h) | rfl
    · omega
    · exact h.elim
    · omega
  have hFr' := Fr.keep_gen G hFr hk (fun a ha => by
    have := hW a ha
    exact ⟨.inl ⟨this.1, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
      .inr (by omega)⟩) hc h2
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have nB : ∀ c ∈ bK ++ bW ++ bL ++ bP ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop →
      M'.getMem x = M.getMem x := fun c hc x h1 h2 => by
    have := block_heap hat (List.mem_append_left _ hc)
    exact hk x fun h => by have := hW x h; simp only [Hole.stop] at h2; omega
  have sk : ∀ o, o < 0xa50 → o ≠ 0x80 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho h =>
    hk _ fun h' => by have := hW _ h'; have := G.at (o := o) ho; omega
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 ⟨G.x2, G.pre⟩) hR3.choose_spec.1
  have hEK' := EK.keep hEK hseg (fun o h1 h2 h3 => sk o (by omega) (by omega))
    fun c hc => nB c (by simp only [List.mem_append] at hc ⊢; rcases hc with ((h | h) | h) | h <;> simp [h])
  have hEVK' : EVecAtH M' (X.at_ 0x5c0) ((Model.eqKernelRust V.seg).map Model.limbs) bK := by
    refine EVecAtH.move hEVK (fun o ho => ?_) fun c hc => nB c (by simp [hc])
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at ho
    rcases ho with rfl | rfl | rfl <;> rw [Drops.at_add] <;> exact sk _ (by norm_num) (by norm_num)
  refine ⟨bS, bP, bL, bW, bK, hFr', heap_keep (fun a ha => (hW a ha).1) hH hk, hR3,
    tr_keep G hTr hk fun a ha => ⟨(hW a ha).1, by have := (hW a ha).2; omega⟩, hK, hEK', hEVK', hdot,
    ⟨h80, h25, h18, h19, h21⟩, h11, by rw [h26, sk 0x5c8 (by norm_num) (by norm_num)], h22, h23, h24,
    by rw [h27, sk 0xc0 (by norm_num) (by norm_num)]⟩

set_option maxHeartbeats 4000000 in
set_option rv_sym.heap true in
/-- **Labels 341 to 394**: the bounds and the `depth` dispatch, the kernel's element 1, `dot`, three `clmul`s; to
label 395. -/
theorem b341 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t3 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hC : P341 X V t3 r M) (k : ∀ d r' M', P395 X V t3 d r' M' → AtO p i Q ret X.top rest 790 r' M') :
    AtO p i Q ret X.top rest 682 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨bS, bP, bL, bW, bK, hFr, hH, hR3, hTr, hK, hEK, s80, hEVK, h22, h23, h24, h27, h9⟩ := hC
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hDt := F.hDt
  have hC' := keepAbove F.hCl
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hsp := G.sp
  have hlo := G.lo
  have htop : 0xa50 ≤ X.top.toNat := G.top
  have hrD := F.room n.dot (by simp [Needs.all])
  have hrC := F.room n.clmul (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have hl := X.env.layout
  have hal := F.al
  have hq : ReqOk X := hR3.choose_spec.1.choose_spec.1.1
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 ⟨G.x2, G.pre⟩) hR3.choose_spec.1
  have hlen : V.lanes.length = 32 := lanes_length (lp_length hR3)
  have hkl : (Model.eqKernelRust V.seg).length = 2 := ek_length hseg (by norm_num)
  obtain ⟨d, hdot⟩ : ∃ d, Model.dotRust (V.lanes.take 25) X.output = some d :=
    ⟨_, Model.dotRust_eq (by rw [List.length_take, hlen, hq.2.1]; rfl)⟩
  -- `lanes[..25]` and `output`
  obtain ⟨-, -, -, -, -, -, hEVL, -, -⟩ := id hEK
  have hEVLw := evecW_of hEVL
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Drops.at_add, Nat.reduceAdd]
    at hEVLw
  have hslL : ESliceH X.env X.sp (M.getMem (X.at_ 0xc0)) 25#64 (V.lanes.take 25) M :=
    eslice_take (ESliceH.of_evecW hEVLw hae fun c hc => block_heap hat (by simp [hc])) (by omega)
  have hslO : ESliceH X.env X.sp X.op 25#64 X.output M := by
    have h := outH_of G hFr.2.2.2.1
    unfold OutH at h
    rwa [hq.2.1] at h
  have h9' : r .x9 = 32#64 := by rw [h9, hEVLw.1, hlen]
  have s80' : M.getMem (X.sp + 128#64) = X.op := s80
  -- the kernel's element 1
  have hEVKw := evecW_of hEVK
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Drops.at_add, Nat.reduceAdd]
    at hEVKw
  obtain ⟨hkn, hkc, hkw, hkB, hkE⟩ := hEVKw
  have hkn' : M.getMem (X.sp + 1488#64) = 2#64 := by rw [show X.sp + 1488#64 = X.at_ 1488 from rfl, hkn, hkl]
  obtain ⟨c, hc1, hca, hcs⟩ : ∃ c, bK = [c] ∧ c.addr = (M.getMem (X.at_ 1480)).toNat ∧
      32 ≤ c.size := by
    rcases hkB with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    exact ⟨b, rfl, hba, by rw [hbs]; have := le_alignSize (16 * (M.getMem (X.at_ 1472)).toNat); omega⟩
  have hcb := block_heap hat (b := c) (by rw [hc1]; simp)
  have hca' : (M.getMem (X.sp + 1480#64)).toNat = c.addr := hca.symm
  have e16 : (M.getMem (X.sp + 1480#64) + 16#64).toNat = c.addr + 16 := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, toNat_add_ofNat (by omega), hca']
  have e24 : (M.getMem (X.sp + 1480#64) + 24#64).toNat = c.addr + 24 := by
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, toNat_add_ofNat (by omega), hca']
  obtain ⟨hk0, hk1⟩ : M.getMem (M.getMem (X.sp + 1480#64) + 16#64) = (Model.limbs (kLast V)).1 ∧
      M.getMem (M.getMem (X.sp + 1480#64) + 24#64) = (Model.limbs (kLast V)).2 := by
    have h := hkE.2 1 (by simp [hkl])
    have hg : (Model.eqKernelRust V.seg)[1]'(by omega) = kLast V := by
      rw [kLast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    unfold EAtH at h
    simp only [List.getElem_map, hg] at h
    have a0 : M.getMem (X.at_ 1480) + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * 1) +
        BitVec.ofNat 64 GenF.Layouts.E.c0 = M.getMem (X.sp + 1480#64) + 16#64 := by
      simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, Ctx.at_]; bv_omega
    have a1 : M.getMem (X.at_ 1480) + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * 1) +
        BitVec.ofNat 64 GenF.Layouts.E.c1 = M.getMem (X.sp + 1480#64) + 24#64 := by
      simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, Ctx.at_]; bv_omega
    rw [a0, a1] at h
    exact h
  have hR := And.intro h2 (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h27 h9'))))
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X t3 M := fun _ => hTr
  replace hH : True → Heap X (bK ++ bW ++ bL ++ bP ++ bS) (vkS 6 X.ls) M := fun _ => hH
  replace hEK : True → EK X V bS bP bL bW M := fun _ => hEK
  replace hEVK : True → _ := fun _ => hEVK
  replace hslL : True → _ := fun _ => hslL
  replace hslO : True → _ := fun _ => hslO
  replace hkE : True → _ := fun _ => hkE
  clear hEVL hEVLw
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [790] with [hL, hkn'] using [hDt (V.lanes.take 25) X.output, hC']
  rv_symTH hp stop [790] with [hL, hkn'] using [hDt (V.lanes.take 25) X.output, hC']
  · rw [hkn'] at hc; exact absurd hc (by decide)
  · rw [inWindow_iff, e16]; omega
  · rw [e16]; omega
  · rw [inWindow_iff, e24]; omega
  · rw [e24]; omega
  · exact (hFr trivial).2.2.2.2.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact (hslL trivial).1
  · exact (hslL trivial).2.1.1
  · exact (hslL trivial).2.1.2
  · exact (hslL trivial).2.2
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact (hslO trivial).1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [s80']; exact (hslO trivial).2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [s80']; exact (hslO trivial).2.1.2
  · rw [s80']; exact (hslO trivial).2.2
  · intro fr st r' m' hs _
    exact absurd (hdot.symm.trans hs.2) (by simp)
  · obtain ⟨v, hv, h10, h11⟩ := hret2_16
    rw [hdot, Option.some.injEq] at hv
    subst hv
    have hle : X.sp ≤ X.sp + 128#64 := by
      rw [BitVec.le_def, (G trivial).fr (o := 128) (by norm_num)]; omega
    refine k _ _ _ (post341 (G trivial) (hFr trivial) (hH trivial) hR3 (hTr trivial) hK (hEK trivial) (hEVK trivial)
      hdot (fun a ha => ?_) (by rw [hret5_19, hret4_19, MachineState.code_setMem, hret3_19, hret2_17]) ?_
      (Tactic.rf_get_x2 ..) ?_ ?_ ?_ ?_ ?_ (Tactic.rf_get_x26 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x27 ..))
    · rw [hret5_14 a (fun h => ha (.inl h)), hret4_14 a (fun h => ha (.inl h)),
        MachineState.getMem_setMem_ne (fun e => ha (.inr e)), hret3_14 a (fun h => ha (.inl h)),
        hret2_14 a (fun h => ha (.inl h))]
    · rw [hret5_18 _ hle, hret4_18 _ hle, MachineState.getMem_setMem_eq, hk0, ← h10]
    · rw [Tactic.rf_get_x25, hk0, ← h10]
    · rw [Tactic.rf_get_x18, hk1, ← h11]
    · rw [Tactic.rf_get_x19, hk1, ← h11]
    · rw [Tactic.rf_get_x21, hk0, hk1, ← h10, ← h11]
    · rw [Tactic.rf_get_x11, hk0, hk1, h10, h11]

/-! ## Labels 395 to 406: the kernel's buffer freed -/

/-- **What labels 407 to 443 keep**: the frame, the heap, `EK`, the parts of `kLast * d` (the middle product's high
word in `x8`), the registers. -/
def KE (X : Ctx) (V : Vals) (d : E) (bS bP bL bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Heap X (bW ++ bL ++ bP ++ bS) (vkS 6 X.ls) M ∧ EK X V bS bP bL bW M ∧ Pcs X (kLast V) d r M ∧
    r .x8 = hiMid (kLast V) d ∧ r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧ r .x27 = M.getMem (X.at_ 0xc0)

/-- **Label 407, the kernel freed**: `KE`, the Model at `t3` and the dot. -/
def P407 (X : Ctx) (V : Vals) (t3 : Model.TState) (d : E) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bP bL bW, KE X V d bS bP bL bW r M ∧ Run3 X V t3 ∧ Tr X t3 M ∧
    Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3 ∧
    Model.dotRust (V.lanes.take 25) X.output = some d

/-- **Label 407 from label 395's facts**, `deallocate`'s frame and post and the `used` store. -/
theorem post395 {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t3 : Model.TState} {d : E}
    {r r' : Reg → Word} {M m1 : MachineState} {bS bP bL bW : List Hole} {bl : Hole} {g : LHeap} {l' : HoleList}
    {used' : Nat} {v : Word}
    (hFr : Fr X r M) (hH : Heap X ([bl] ++ bW ++ bL ++ bP ++ bS) (vkS 6 X.ls) M)
    (hat : AllocAt X.env.alloc M g (bl :: (bW ++ bL ++ bP ++ bS ++ X.live))) (hhi : g.list.hi ≤ X.τ + vkS 6 X.ls)
    (hd : g.list.deallocate bl.addr bl.size = some l') (hR3 : Run3 X V t3) (hTr : Tr X t3 M)
    (hK : Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3)
    (hEK : EK X V bS bP bL bW M) (hdot : Model.dotRust (V.lanes.take 25) X.output = some d)
    (hP : Pcs X (kLast V) d r M)
    (hf : FrameW (StepW X.env (bW ++ bL ++ bP ++ bS ++ X.live) X.sp) M m1) (hc : m1.code = M.code)
    (hA : AllocAtS X.env (m1.setMem allocA v) ⟨l', used'⟩ (bW ++ bL ++ bP ++ bS ++ X.live))
    (h2 : r' .x2 = X.sp) (h8 : r' .x8 = hiMid (kLast V) d) (h18 : r' .x18 = r .x18) (h19 : r' .x19 = r .x19)
    (h21 : r' .x21 = r .x21) (h25 : r' .x25 = r .x25) (h22 : r' .x22 = X.tr) (h23 : r' .x23 = allocA)
    (h24 : r' .x24 = 12#64) (h27 : r' .x27 = M.getMem (X.at_ 0xc0)) :
    P407 X V t3 d r' (m1.setMem allocA v) := by
  obtain ⟨-, hnd, hown, -⟩ := hH
  have hsA : StepW X.env (bW ++ bL ++ bP ++ bS ++ X.live) X.sp allocA :=
    StepW.static (by rw [hae]; decide) (by rw [hae]; decide)
  have hf2 : FrameW (StepW X.env (bW ++ bL ++ bP ++ bS ++ X.live) X.sp) M (m1.setMem allocA v) := hf.setMem hsA
  have hW : ∀ a, StepW X.env (bW ++ bL ++ bP ++ bS ++ X.live) X.sp a → LnW X (bW ++ bL ++ bP ++ bS) a :=
    fun _ h => .inl h
  have hFr' : Fr X r' (m1.setMem allocA v) := lnw_fr G hFr hf2 hW (by rw [MachineState.code_setMem, hc]) h2
  have hbb : ∀ c ∈ bW ++ bL ++ bP ++ bS, X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top :=
    fun c hc => let h := block_heap hat (List.mem_cons_of_mem _ (List.mem_append_left _ hc)); ⟨h.1, h.2.1⟩
  have nB : ∀ c ∈ bW ++ bL ++ bP ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop →
      (m1.setMem allocA v).getMem x = M.getMem x := fun c hc x h1 h2 => hf2 x fun hx => by
    have hb := hbb c hc
    simp only [Hole.stop] at h2
    rcases hx with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
    · have := X.env.layout; omega
    · exact h
    · have := X.env.stat_le_stack; have hok := X.env.alloc_ok; unfold AllocEnv.Ok at hok; omega
    · exact h5 ⟨c, List.mem_append_left _ hc, List.not_mem_nil, h1, by simp only [Hole.stop]; omega⟩
  have sk : ∀ o, o < 0xa50 → (m1.setMem allocA v).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hf2 _ (stepw_at G ho)
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 ⟨G.x2, G.pre⟩) hR3.choose_spec.1
  have hnd' : (bW ++ bL ++ bP ++ bS).Nodup := hnd.sublist (by
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      List.sublist_cons_self bl (bW ++ bL ++ bP ++ bS))
  obtain ⟨p80, p25, p18, p19, p21⟩ := hP
  refine ⟨bS, bP, bL, bW, ⟨hFr', ⟨⟨⟨l', used'⟩, hA.get, le_trans (free_hi hat.1 (List.mem_cons_self ..) hd) hhi⟩,
    hnd', fun c hc => hown c (by simp only [List.mem_append, List.mem_singleton] at hc ⊢; tauto),
    live_keep G hFr'.2.2.2.1⟩, EK.keep hEK hseg (fun o h1 h2 h3 => sk o (by omega)) nB,
    ⟨(sk 0x80 (by norm_num)).trans p80, h25.trans p25, h18.trans p18, h19.trans p19, h21.trans p21⟩, h8, h22, h23,
    h24, by rw [h27, sk 0xc0 (by norm_num)]⟩, hR3, lnw_tr G hae hTr hf2 hW, hK, hdot⟩

set_option maxHeartbeats 4000000 in
set_option rv_sym.heap true in
/-- **Labels 395 to 406**: the kernel's buffer freed (its capacity nonzero); to label 407. -/
theorem b395 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t3 : Model.TState}
    {d : E} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hC : P395 X V t3 d r M) (k : ∀ r' M', P407 X V t3 d r' M' → AtO p i Q ret X.top rest 814 r' M') :
    AtO p i Q ret X.top rest 790 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨bS, bP, bL, bW, bK, hFr, hH, hR3, hTr, hK, hEK, hEVK, hdot, hP, h11, h26, h22, h23, h24, h27⟩ := hC
  have hR3' := hR3
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 ⟨G.x2, G.pre⟩) hR3.choose_spec.1
  have hkl : (Model.eqKernelRust V.seg).length = 2 := ek_length hseg (by norm_num)
  have hEVKw := evecW_of hEVK
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Drops.at_add, Nat.reduceAdd]
    at hEVKw
  obtain ⟨-, hkc, hkw, hkB, -⟩ := hEVKw
  simp only [hkl] at hkc
  obtain ⟨bl, rfl, hba, hbs⟩ : ∃ bl, bK = [bl] ∧ bl.addr = (M.getMem (X.at_ 1480)).toNat ∧
      bl.size = alignSize (16 * (M.getMem (X.at_ 1472)).toNat) := by
    rcases hkB with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    exact ⟨b, rfl, hba, hbs⟩
  obtain ⟨⟨g, hat0, hhi⟩, -⟩ := id hH
  have hat : AllocAt X.env.alloc M g (bl :: (bW ++ bL ++ bP ++ bS ++ X.live)) := by
    simpa only [List.singleton_append, List.cons_append, List.append_assoc, List.nil_append] using hat0
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := bl) (lv := bl :: (bW ++ bL ++ bP ++ bS ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (bl :: (bW ++ bL ++ bP ++ bS ++ X.live)) := AllocAtS.intro hat
  have hp := F.hp
  have hL := F.hL
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have h2 : r .x2 = X.sp := hFr.2.1
  rw [show X.at_ 1472 = X.sp + 1472#64 from rfl] at hbs hkc
  have hcap : ¬ M.getMem (X.sp + 1472#64) = 0#64 := fun h => by
    rw [h] at hkc; simp at hkc
  have hsz : alignSize (M.getMem (X.sp + 1472#64) <<< 4).toNat = bl.size := by
    have hcb := block_heap hat (List.mem_cons_self ..)
    have := le_alignSize (16 * (M.getMem (X.sp + 1472#64)).toNat)
    have := X.env.alloc_ok; unfold AllocEnv.Ok at this
    rw [hbs, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      show (M.getMem (X.sp + 1472#64)).toNat * 2 ^ 4 = 16 * (M.getMem (X.sp + 1472#64)).toNat by omega]
  have hR := And.intro h2 (And.intro h11 (And.intro h26 (And.intro h22 (And.intro h23 (And.intro h24 h27)))))
  obtain ⟨p80, p25, p18, p19, p21⟩ := id hP
  have hR' := And.intro p25 (And.intro p18 (And.intro p19 p21))
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hH : True → Heap X ([bl] ++ bW ++ bL ++ bP ++ bS) (vkS 6 X.ls) M := fun _ => hH
  replace hEK : True → EK X V bS bP bL bW M := fun _ => hEK
  replace hTr : True → Tr X t3 M := fun _ => hTr
  replace hP : True → Pcs X (kLast V) d r M := fun _ => hP
  replace hat : True → AllocAt X.env.alloc M g (bl :: (bW ++ bL ++ bP ++ bS ++ X.live)) := fun _ => hat
  clear hat0 hEVK hR3 hkB
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [814] with [hL, hcap] using [hgD]
  · exact absurd hc hcap
  · exact (hFr trivial).2.2.2.2.1
  · rw [hae]; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (hwin.after (hret1_19.trans hcode)).noCodeAt (by decide) (by decide)
  · exact k _ _ (post395 (G trivial) hae (hFr trivial) (hH trivial) (hat trivial) hhi hd' hR3' (hTr trivial) hK
      (hEK trivial) hdot (hP trivial) hret1_14 hret1_19 hret1_18 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x27 ..))

end Rv64mc.ProofF.Keccak.VerifyKeccak
