/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.HUT

  **UT of `build_layout`, its end** (`GUT`, labels 263 to 287, 402 to 417, 732 to 741): after the last form flush
  `j`'s block stored in push; then push's next flush, or pull's fields and its `reserve`, to pull's flush loop head
  `LF` at flush `0`; and `gUT`, the segments of `GUT` composed.

  ## Main results

  * in `HUT`: `shl5`, `x48`, `op_at`, `bufW_pushX`, `tlp_pushU` (`TLp` with one more push block), `capU`,
    `take_bb`, `heap_slot`, `uk_post`, `S804`, `uk_regs`, `uk_UF`, `uk_804`, `segK` (labels 263 to 287), `S830`,
    `segS` (415 to 417), `pl_at`, `r_room`, `segR` (402 to 414, 732 to 741), `tlp_up`, `from_up`, `tail` (the
    segments from label 361 at any lower charge)
  * `gUT`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.GUT

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne tab)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open FUF (x24 tlp_move)
open FUC (x40 tlp_regs)
open GUT (S526 addc dec1)

namespace HUT

variable {V : Ent} {L : Link} {need : Nat}


theorem shl5 (n : Nat) (h : 32 * n < 2 ^ 64) : BitVec.ofNat 64 n <<< 5 = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]; omega

/-- `(n << 5) + (n << 4)`, the code's `48 n`. -/
theorem x48 {n : Nat} (h : 48 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 5 + BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (48 * n) := by
  rw [shl5 n (by omega), shl4 n (by omega), BitVec.ofNat_add_ofNat]
  congr 1; omega

/-- **Table `t`'s opcode** in the tables' value: its word at `tP + 72`, its window and alignment, a block holding
it. -/
theorem op_at {env : EnvH} {top sp : Word} {M : MachineState} {g : LHeap} {lv bT : List Hole}
    (hW : WindowsH env top M) (hA : AllocAt env.alloc M g lv) (hbT : ∀ b ∈ bT, b ∈ lv) (hTl : Tl sp M bT)
    {t : Nat} (ht : t < 6) :
    inWindow (tP sp M t + 72#64) 8 = true ∧ (tP sp M t + 72#64).toNat % 8 = 0 ∧ (tab t).opcode < 2 ^ 64 ∧
      M.getMem (tP sp M t + 72#64) = BitVec.ofNat 64 (tab t).opcode := by
  obtain ⟨⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, hc64, hpc, hbuf, hel, hE, hbs⟩, -, -, -, -, -⟩ := hTl
  have hp108 : M.getMem (sl sp 0x108) = ptr := by
    rw [← hptr]; simp only [sl, GenF.Layouts.Vec.ptr, FOT.aofs]
  have h6 : tablesRust.length = 6 := by decide +kernel
  have hW1 : BufW 80 TableAtH M ptr cap tablesRust bT := ⟨buf, ebs, hle, hc64, hpc, hbuf, hel, hE, hbs⟩
  rw [h6] at hle
  obtain ⟨ho, hop, -⟩ := hE t (by rw [h6]; omega) (by rw [hel, h6]; omega)
  have htab : tab t = tablesRust[t] := List.getD_eq_getElem _ _ (by omega)
  have e : tP sp M t + 72#64 = ptr + BitVec.ofNat 64 (80 * t + 72) := by
    simp only [tP, hp108, FOT.aofs]
  obtain ⟨-, w, l, -, -⟩ := buf_acc hW hW1 hA hbT (t := 80 * t + 72) (by omega)
  rw [e, htab]
  refine ⟨w, l (by omega), ho, ?_⟩
  rw [← FOT.aofs]
  exact hop

/-- **A buffer with one more element** at its length, the old elements kept given their blocks are not the
buffer's. -/
theorem bufW_pushX {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {ptr : Word} {c : Nat} {xs : List α} {cb : Hole} {E : List Hole} (h : BufW sz El M ptr c xs (cb :: E))
    (hsz : 0 < sz) (hlt : xs.length < c) {x : α} {eb : List Hole} {M' : MachineState}
    (hold : ∀ k (hk : k < xs.length) eb', (∀ b ∈ eb', b ∈ E) →
      El M (ptr + BitVec.ofNat 64 (sz * k)) xs[k] eb' →
      El M' (ptr + BitVec.ofNat 64 (sz * k)) xs[k] eb')
    (hnew : El M' (ptr + BitVec.ofNat 64 (sz * xs.length)) x eb) : BufW sz El M' ptr c (xs ++ [x]) (cb :: E ++ eb) := by
  obtain ⟨buf, ebs, hle, hc, hw, hbuf, hl, he, hbs⟩ := h
  have hbo := FReserve.bufH_old hbuf hsz
  have hc0 : c ≠ 0 := by omega
  simp only [Alloc.Hyps.oldBlocks, hc0, ite_false] at hbo
  subst hbo
  simp only [List.singleton_append, List.cons.injEq] at hbs
  obtain ⟨rfl, rfl⟩ := hbs
  refine ⟨_, ebs ++ [eb], by simp; omega, hc, hw, hbuf, by simp [hl], fun k hk hk' => ?_, by simp⟩
  by_cases hkx : k < xs.length
  · rw [List.getElem_append_left hkx, List.getElem_append_left (by omega)]
    exact hold k hkx _ (fun b hb => List.mem_flatten.2 ⟨_, List.getElem_mem _, hb⟩) (he k hkx (by omega))
  · have e : k = xs.length := by simp at hk; omega
    subst e
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simpa [hl] using hnew

/-- **`TLp` with one more push block**: words written only in push's buffer past its blocks, the new block at its
length owning `TLp`'s extra blocks `Bt`, which move into push's; the frame's slots and the tables' value's blocks
kept. -/
theorem tlp_pushU (hO : Ok V L need) {D t cu cl cc : Nat} {u l c : List BusBlock} {Bt : List Hole}
    {r r' : Reg → Word} {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (h : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r M g lv) (hlt : u.length < cu)
    (hf : FrameW (fun a => (M.getMem (sl V.sp 0x120)).toNat + 48 * u.length ≤ a.toNat ∧
      a.toNat < (M.getMem (sl V.sp 0x120)).toNat + 48 * u.length + 48) M M')
    (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) {x : BusBlock}
    (hnew : Multilinear.ExtendClaims.BK M M' Bt →
      BusBlockAtH M' (M.getMem (sl V.sp 0x120) + BitVec.ofNat 64 (48 * u.length)) x Bt) :
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc (u ++ [x]) l c [] r' M' g lv ∧
      (∀ o, o < 0x240 → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o)) ∧
      ∀ o, o + 8 ≤ 48 → M'.getMem (tP V.sp M' t + BitVec.ofNat 64 (24 + o)) =
        M.getMem (tP V.sp M t + BitVec.ofNat 64 (24 + o)) := by
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB0, hF, hT⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := h
  obtain ⟨u118, u58, u88, hU, v130, hU6, v148, hU8⟩ := hVs
  obtain ⟨buf, ebs, hle, hc64, hw, hbuf, hl, he, hbu⟩ := id hU
  have hbo := FReserve.bufH_old hbuf (by decide : 0 < 48)
  have hc0' : cu ≠ 0 := by omega
  simp only [Alloc.Hyps.oldBlocks, hc0', ite_false] at hbo
  subst hbo
  set P := M.getMem (sl V.sp 0x120) with eP
  set cb : Hole := ⟨P.toNat, alignSize (GenF.Layouts.BusBlock.byteSize * cu)⟩ with ecb
  set E := ebs.flatten with eE
  have hbu' : bu = cb :: E := by rw [hbu]; rfl
  subst hbu'
  have hA := hB0.heap.1
  have hnd0 := hB0.heap.2.1.nodup_iff.1 (canon_nodup hB0.heap.1.1.2.2.1)
  have hnd : (bh ++ (bT ++ cb :: E ++ bl ++ bc ++ Bt)).Nodup := (List.nodup_append.1 hnd0).1
  have hpm : (bh ++ (bT ++ cb :: E ++ bl ++ bc ++ Bt)).Perm (cb :: (bh ++ bT ++ E ++ bl ++ bc ++ Bt)) :=
    List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons]; omega
  have hcn := (List.nodup_cons.1 (hpm.nodup_iff.1 hnd)).1
  have hin : ∀ b ∈ bh ++ (bT ++ cb :: E ++ bl ++ bc ++ Bt), b ∈ lv := fun b hb =>
    hB0.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hcl : cb ∈ lv := hin cb (by simp)
  have hal := le_alignSize (GenF.Layouts.BusBlock.byteSize * cu)
  have hfc : FrameW (fun a => cb.Mem a.toNat) M M' := hf.mono fun a ha => by
    simp only [ecb, Hole.Mem, Hole.stop, GenF.Layouts.BusBlock.byteSize] at ha hal ⊢
    have := Nat.mul_le_mul_left 48 (show u.length + 1 ≤ cu by omega)
    omega
  have bk : ∀ X : List Hole, (∀ b ∈ X, b ∈ bh ++ bT ++ E ++ bl ++ bc ++ Bt) →
      Multilinear.ExtendClaims.BK M M' X := fun X hX y ⟨b, hb, hm⟩ => by
    have hbl : b ∈ lv := hin b (by have := hX b hb; simp only [List.mem_append, List.mem_cons] at this ⊢; tauto)
    have hne : b ≠ cb := fun e => hcn (e ▸ hX b hb)
    exact hfc.getMem (fun hy => store_out hA hcl hbl hne hy hm rfl)
  have hk' : ∀ p, p < 0x240 → M'.getMem (sl V.sp p) = M.getMem (sl V.sp p) := fun p hp =>
    slot_keepB hO.fx.ctx hA hcl hfc hp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
  obtain ⟨bH, hbH, hbHm⟩ := FCH.hts_words hT
  have hP : M'.getMem (sl V.sp 0x120) = P := hk' _ (by decide)
  have tk : ∀ k, k ≤ cu → (P + BitVec.ofNat 64 (48 * k)).toNat = P.toNat + 48 * k := fun k hk => by
    rw [toNat_add_ofNat]; simp only [GenF.Layouts.BusBlock.byteSize] at hw
    have := Nat.mul_le_mul_left 48 hk; omega
  have hU' : BufW GenF.Layouts.BusBlock.byteSize BusBlockAtH M' P cu (u ++ [x]) (cb :: E ++ Bt) := by
    refine bufW_pushX hU (by decide) hlt (fun k hk eb' hsub hel => bbEl_keep _ _ _ _ _ hel ?_ ?_ ?_) (hnew (bk Bt
      fun b hb => by simp [hb]))
    · rw [tk k (by omega)]; simp only [GenF.Layouts.BusBlock.byteSize] at hw ⊢
      have := Nat.mul_le_mul_left 48 (show k + 1 ≤ cu by omega); omega
    · intro y h1 h2
      rw [tk k (by omega)] at h1 h2
      refine hf y fun h3 => ?_
      have := Nat.mul_le_mul_left 48 (show k + 1 ≤ u.length by omega)
      omega
    · exact bk eb' fun b hb => by simp [hsub b hb]
  have hpm2 : (bh ++ (bT ++ cb :: E ++ bl ++ bc ++ Bt)).Perm (bh ++ (bT ++ (cb :: E ++ Bt) ++ bl ++ bc ++ [])) :=
    List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega
  refine ⟨⟨ht, bh, bT, cb :: E ++ Bt, bl, bc, ⟨Frame.base_perm (Frame.base_storeB hO.fx.ctx hB0 (by simp) hfc hc
      h2 trivial) hpm2,
    ⟨g1, g2, (hk' _ (by decide)).trans g3, (hk' _ (by decide)).trans g4, (hk' _ (by decide)).trans g5,
      (hk' _ (by decide)).trans g6, (hk' _ (by decide)).trans g7⟩, ?_⟩,
    tl_keep hTl (fun q hq => hk' q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega))
      (bk bT fun b hb => by simp [hb]),
    ⟨(hk' _ (by decide)).trans u118, (hk' _ (by decide)).trans u58, by rw [hk' _ (by decide), hP]; exact u88,
      by rw [hP]; exact hU', (hk' _ (by decide)).trans v130,
      by rw [hk' _ (by decide)]; exact bufW_keep bbEl_keep hU6 (bk bl fun b hb => by simp [hb]),
      (hk' _ (by decide)).trans v148,
      by rw [hk' _ (by decide)]; exact bufW_keep bbEl_keep hU8 (bk bc fun b hb => by simp [hb])⟩,
    (hk' _ (by decide)).trans hf0, (hk' _ (by decide)).trans hc0, (hk' _ (by decide)).trans hc8, ?_⟩, hk', ?_⟩
  · unfold Hts
    rw [hk' 0x68 (by decide)]
    exact FCH.bufU_keep hT fun i hi => bk bh (fun b hb => by simp [hb]) _
      ⟨bH, hbH, hbHm i (by simp [hts, g2, tableLogFloorsRust] at hi; omega)⟩
  · rw [hk' 0xd0 (by decide), tP, hk' 0x108 (by decide)]
    exact hd0
  · intro o ho
    have hWs : WindowsH V.env V.top M := hO.pre.2.after hB0.code
    obtain ⟨⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, hc64, hpc, hbuf, hel, hE, hbs⟩, -, -, -, -, -⟩ := hTl
    have hp108 : M.getMem (sl V.sp 0x108) = ptr := by
      rw [← hptr]; simp only [sl, GenF.Layouts.Vec.ptr, FOT.aofs]
    have h6 : tablesRust.length = 6 := by decide +kernel
    have hW1 : BufW 80 TableAtH M ptr cap tablesRust bT := ⟨buf, ebs, hle, hc64, hpc, hbuf, hel, hE, hbs⟩
    rw [h6] at hle
    obtain ⟨-, -, -, -, b, hb, -, hm⟩ := buf_acc hWs hW1 hA (fun b hb => hin b (by simp [hb]))
      (t := 80 * t + (24 + o)) (by omega)
    have e : tP V.sp M t + BitVec.ofNat 64 (24 + o) = ptr + BitVec.ofNat 64 (80 * t + (24 + o)) := by
      simp only [tP, hp108, FOT.aofs]
    rw [show tP V.sp M' t = tP V.sp M t by simp only [tP, hk' 0x108 (by decide)], e]
    exact bk bT (fun b hb => by simp [hb]) _ ⟨b, hb, hm⟩

/-- Push's capacity for table `t` holds its flush `j`'s block. -/
theorem capU {rows : List Word} (hr : rows.length = 6) {t j : Nat} (ht : t < 6) (hj : j < nfl false t) :
    (blk rows t).1.length + j < vcap (·.flushes.push.length) (t + 1) := by
  have h1 := (blk_length rows hr t).1
  have h2 := vcap_ge (·.flushes.push.length) (t + 1)
  rw [take_succ_tab ht, List.map_append, List.sum_append] at h2
  simp only [nfl, fls, Bool.false_eq_true, ite_false] at hj
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
  unfold lenU at h1
  omega

/-- Push's blocks with flush `j`'s. -/
theorem take_bb (rows : List Word) {sd : Bool} {t j : Nat} (hj : j < nfl sd t) :
    ((fls sd t).take j).map (bb rows t) ++ [bb rows t (cds sd t j)] = ((fls sd t).take (j + 1)).map (bb rows t) := by
  rw [List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton, cds, List.getD_eq_getElem _ _ hj]

/-- A word in a block in use is not a frame slot. -/
theorem heap_slot (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {b : Hole} (hb : b ∈ lv) {a : Word} (hm : b.Mem a.toNat) {o : Nat}
    (ho : o < 0x240) : a ≠ sl V.sp o := by
  have := Frame.blk_heap hO.fx.ctx hA hb
  simp only [Hole.Mem, Hole.stop] at hm
  exact FOT.heap_ne hO (.inl (by omega)) ho

/-- **Flush `j`'s block stored** (labels 276 to 286): from label 263's facts, push holding flush `j`'s block (the
clone's forms' buffer moved into push's blocks), push's length raised in its slot, the slots kept. -/
theorem uk_post (hO : Ok V L need) {D t j : Nat} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : S526 V D t j r M g lv) (h2 : r' .x2 = V.sp) :
    ∀ A, A = M.getMem (sl V.sp 0x88) + (M.getMem (sl V.sp 0xb8) <<< 5 + M.getMem (sl V.sp 0xb8) <<< 4) →
    ∀ M3, M3 = ((M.setMem A (M.getMem (sl V.sp 0xa8))).setMem (A + 8#64) (r .x24)).setMem (A + 16#64)
      (M.getMem (sl V.sp 0xa8)) →
    ∀ M4, M4 = M3.setMem (A + 24#64) (M3.getMem (sl V.sp 0xc8)) →
    ∀ M6, M6 = (M4.setMem (A + 32#64) (M4.getMem (sl V.sp 0xc0))).setMem (A + 40#64)
      (M.getMem (M.getMem (sl V.sp 0xd0) + 72#64)) →
    ∀ M7, M7 = M6.setMem (sl V.sp 0xb8) (M.getMem (sl V.sp 0xb8) + 1#64) →
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) t) (vcap (·.countColumns.length) t)
      ((blk V.rows t).1 ++ ((fls false t).take (j + 1)).map (bb V.rows t)) (blk V.rows t).2.1 (blk V.rows t).2.2 []
      r' M7 g lv ∧
    M7.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 ((blk V.rows t).1.length + (j + 1)) ∧
    M7.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows t).2.1.length ∧
    M7.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    M7.getMem (sl V.sp 0x98) = BitVec.ofNat 64 (fls false t).length ∧
    M7.getMem (sl V.sp 0xa0) = M7.getMem (tP V.sp M7 t + 0x20#64) ∧
    M7.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t := by
  intro A eA M3 e3 M4 e4 M6 e6 M7 e7
  obtain ⟨hj, bF, hT, hFb, hd8, ha8, hb0, hb8, h140, h158, h98, ha0, h78⟩ := h
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := id hT
  obtain ⟨u118, u58, u88, hU, -⟩ := hVs
  have hA := hB.heap.1
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ bF), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbu : ∀ b ∈ bu, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hl6 : V.rows.length = 6 := hF.2.1
  have hcap := capU hl6 ht hj
  set len := (blk V.rows t).1.length + j with elen
  have hlu : ((blk V.rows t).1 ++ ((fls false t).take j).map (bb V.rows t)).length = len := by
    simp only [List.length_append, List.length_map, List.length_take, elen]; rw [Nat.min_eq_left hj.le]
  set P := M.getMem (sl V.sp 0x120) with eP
  obtain ⟨-, -, -, -, hw, -⟩ := id hU
  simp only [GenF.Layouts.BusBlock.byteSize] at hw
  have h48 : 48 * len < 2 ^ 64 := by have := Nat.mul_le_mul_left 48 hcap.le; omega
  have eA' : A = P + BitVec.ofNat 64 (48 * len) := by rw [eA, u88, hb8, x48 h48]
  have tA : ∀ o, o ≤ 40 → (A + BitVec.ofNat 64 o).toNat = P.toNat + 48 * len + o := fun o ho => by
    have := Nat.mul_le_mul_left 48 (show len + 1 ≤ vcap (·.flushes.push.length) (t + 1) by omega)
    rw [eA', addc _ _ _ (48 * len + o) rfl, toNat_add_ofNat (by omega)]; omega
  have tA0 : A.toNat = P.toNat + 48 * len := by have := tA 0 (by omega); rwa [BitVec.add_zero] at this
  have mA : ∀ o, o ≤ 40 → P.toNat + 48 * len ≤ (A + BitVec.ofNat 64 o).toNat ∧
      (A + BitVec.ofNat 64 o).toNat < P.toNat + 48 * len + 48 := fun o ho => by rw [tA o ho]; omega
  have nA : ∀ a b, a ≤ 40 → b ≤ 40 → a ≠ b → A + BitVec.ofNat 64 a ≠ A + BitVec.ofNat 64 b :=
    fun a b ha hb hab e => by have h1 := tA a ha; rw [e, tA b hb] at h1; omega
  have nA0 : ∀ b, b ≤ 40 → b ≠ 0 → A + BitVec.ofNat 64 b ≠ A := fun b hb hb0 e => by
    have h1 := tA b hb; rw [e, tA0] at h1; omega
  -- every written word is in push's buffer's block, so no slot
  obtain ⟨buf, ebs, -, -, -, hbuf, -, -, hbs⟩ := id hU
  have hbo := FReserve.bufH_old hbuf (by decide : 0 < 48)
  have hcu0 : vcap (·.flushes.push.length) (t + 1) ≠ 0 := by omega
  simp only [Alloc.Hyps.oldBlocks, hcu0, ite_false] at hbo
  subst hbo
  have hcbl := hbu (⟨P.toNat, alignSize (GenF.Layouts.BusBlock.byteSize * vcap (·.flushes.push.length) (t + 1))⟩ :
    Hole) (by rw [hbs]; simp)
  have hal := le_alignSize (GenF.Layouts.BusBlock.byteSize * vcap (·.flushes.push.length) (t + 1))
  have sA : ∀ o, o ≤ 40 → ∀ s, s < 0x240 → A + BitVec.ofNat 64 o ≠ sl V.sp s := fun o ho s hs =>
    heap_slot hO hA hcbl (by
      have := Nat.mul_le_mul_left 48 (show len + 1 ≤ vcap (·.flushes.push.length) (t + 1) by omega)
      simp only [Hole.Mem, Hole.stop, GenF.Layouts.BusBlock.byteSize] at hal ⊢; rw [tA o ho]; omega) hs
  have sA0 : ∀ s, s < 0x240 → A ≠ sl V.sp s := fun s hs => by
    have := sA 0 (by omega) s hs; rwa [BitVec.add_zero] at this
  have hf6 : FrameW (fun a => P.toNat + 48 * len ≤ a.toNat ∧ a.toNat < P.toNat + 48 * len + 48) M M6 := by
    subst e6 e4 e3
    exact ((((((FrameW.refl _ M).setMem (by rw [tA0]; omega)).setMem (mA 8 (by omega))).setMem
      (mA 16 (by omega))).setMem (mA 24 (by omega))).setMem (mA 32 (by omega))).setMem (mA 40 (by omega))
  have hc6 : M6.code = M.code := by subst e6 e4 e3; simp only [MachineState.code_setMem]
  -- the new block
  have hnew : Multilinear.ExtendClaims.BK M M6 bF → BusBlockAtH M6 A (bb V.rows t (cds false t j)) bF := by
    intro hbk
    have hts6 : (hts V.rows).length = 6 := by simp [hts, hl6, tableLogFloorsRust]
    obtain ⟨ebh, hUh, -⟩ := bufW_get hH (k := t) (by rw [List.length_take, hts6]; omega)
    have hlog : (hts V.rows).getD t 0 < 2 ^ 64 := by
      have := hUh.1; rwa [List.getElem_take, ← List.getD_eq_getElem _ 0] at this
    obtain ⟨-, -, hop, wop⟩ := op_at hWs hA hbT hTl ht
    have hF6 := bufW_keep FUC.fEl_keep hFb hbk
    obtain ⟨fb, febs, fle, fc, fw, fbuf, fl, fe, fbs⟩ := hF6
    refine ⟨hlog, BitVec.isLt _, hop, ?_, ?_, ?_, (cds false t j).length, r .x24, fb, febs, ?_, ?_, ?_, fle, fc, fw,
      fbuf, fl, fe, fbs⟩
    · show M6.getMem (A + 24#64) = _
      rw [e6, MachineState.getMem_setMem_ne (nA 24 40 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 24 32 (by omega) (by omega) (by omega)), e4,
        MachineState.getMem_setMem_eq, e3, MachineState.getMem_setMem_ne (sA 16 (by omega) _ (by decide)).symm,
        MachineState.getMem_setMem_ne (sA 8 (by omega) _ (by decide)).symm,
        MachineState.getMem_setMem_ne (sA0 _ (by decide)).symm, hc8]
      rfl
    · show M6.getMem (A + 32#64) = _
      rw [e6, MachineState.getMem_setMem_ne (nA 32 40 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_eq, e4, MachineState.getMem_setMem_ne (sA 24 (by omega) _ (by decide)).symm,
        e3, MachineState.getMem_setMem_ne (sA 16 (by omega) _ (by decide)).symm,
        MachineState.getMem_setMem_ne (sA 8 (by omega) _ (by decide)).symm,
        MachineState.getMem_setMem_ne (sA0 _ (by decide)).symm, hc0]
      exact BitVec.eq_of_toNat_eq (by simp [bb])
    · show M6.getMem (A + 40#64) = _
      rw [e6, MachineState.getMem_setMem_eq, hd0]
      exact wop
    · show M6.getMem (A + 0#64 + 0#64) = _
      rw [BitVec.add_zero, BitVec.add_zero, e6,
        MachineState.getMem_setMem_ne (nA0 40 (by omega) (by omega)).symm,
        MachineState.getMem_setMem_ne (nA0 32 (by omega) (by omega)).symm, e4,
        MachineState.getMem_setMem_ne (nA0 24 (by omega) (by omega)).symm, e3,
        MachineState.getMem_setMem_ne (nA0 16 (by omega) (by omega)).symm,
        MachineState.getMem_setMem_ne (nA0 8 (by omega) (by omega)).symm, MachineState.getMem_setMem_eq, ha8]
    · show M6.getMem (A + 0#64 + 8#64) = _
      rw [BitVec.add_zero, e6, MachineState.getMem_setMem_ne (nA 8 40 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 8 32 (by omega) (by omega) (by omega)), e4,
        MachineState.getMem_setMem_ne (nA 8 24 (by omega) (by omega) (by omega)), e3,
        MachineState.getMem_setMem_ne (nA 8 16 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
    · show M6.getMem (A + 0#64 + 16#64) = _
      rw [BitVec.add_zero, e6, MachineState.getMem_setMem_ne (nA 16 40 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 16 32 (by omega) (by omega) (by omega)), e4,
        MachineState.getMem_setMem_ne (nA 16 24 (by omega) (by omega) (by omega)), e3,
        MachineState.getMem_setMem_eq, ha8]
      rfl
  obtain ⟨hT6, hk6, htp6⟩ := tlp_pushU hO hT (by rw [hlu]; omega) (by rw [hlu]; exact hf6) hc6 h2
    (x := bb V.rows t (cds false t j)) (fun hbk => by rw [hlu, ← eA']; exact hnew hbk)
  have hT7 := FOT.tlp_store hO hT6 (o := 0xb8) (by decide) (by decide) (by decide) (M.getMem (sl V.sp 0xb8) + 1#64)
    h2
  rw [← e7, List.append_assoc, take_bb V.rows hj] at hT7
  have k7 : ∀ o, o < 0x240 → o ≠ 0xb8 → M7.getMem (sl V.sp o) = M.getMem (sl V.sp o) := fun o ho hne => by
    rw [e7, sl, sl, getMem_sl_ne (FOT.ofNat_ne (by omega) (by decide) hne), ← sl, hk6 o ho]
  obtain ⟨⟨bP, hbPT, hbPl, hmP⟩, -⟩ := FUF.fl_at hWs hA hbT hTl false ht hj
  simp only [Bool.false_eq_true, ite_false] at hmP
  have etp : tP V.sp M7 t = tP V.sp M t := by simp only [tP, k7 0x108 (by decide) (by decide)]
  have etp6 : tP V.sp M6 t = tP V.sp M t := by simp only [tP, hk6 0x108 (by decide)]
  refine ⟨hT7, ?_, (k7 _ (by decide) (by decide)).trans h140, (k7 _ (by decide) (by decide)).trans h158,
    (k7 _ (by decide) (by decide)).trans h98, ?_, (k7 _ (by decide) (by decide)).trans h78⟩
  · rw [e7, MachineState.getMem_setMem_eq, hb8, BitVec.ofNat_add_ofNat, elen, Nat.add_assoc]
  · have h32 := htp6 8 (by decide)
    rw [etp6] at h32
    rw [k7 0xa0 (by decide) (by decide), ha0, etp, e7,
      MachineState.getMem_setMem_ne (heap_slot hO hA hbPl hmP (by decide))]
    exact h32.symm

/-- **Label 402** after push's last flush of table `t`: push complete for the first `t + 1` tables (its length at
`sp + 0xb8`), pull and count as at `UF`, `t` at `sp + 0x78`, `s4`, `s5` as at `OT`. -/
def S804 (V : Ent) (D t : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) t) (vcap (·.countColumns.length) t) (blk V.rows (t + 1)).1 (blk V.rows t).2.1
      (blk V.rows t).2.2 [] r M g lv ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows t).2.1.length ∧
    M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t ∧ r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64

/-- The registers' and the flush count's facts at labels 263 and 287. -/
theorem uk_regs {D t j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : S526 V D t j r M g lv) :
    M.getMem (sl V.sp 0xb0) + 1#64 = BitVec.ofNat 64 (j + 1) ∧
    M.getMem (sl V.sp 0x98) = BitVec.ofNat 64 (fls false t).length ∧
    M.getMem (sl V.sp 0xf8) = 0xa0002008#64 ∧ M.getMem (sl V.sp 0xf0) = 0xa0002010#64 ∧
    (fls false t).length < 2 ^ 64 := by
  obtain ⟨hj, bF, ⟨ht, bh, bT, bu, bl, bc, -, hTl, -, hf0, -⟩, -, -, -, hb0, -, -, -, h98, -⟩ := h
  refine ⟨by rw [hb0, BitVec.ofNat_add_ofNat], h98, hTl.2.2.2.2.2, hf0, ?_⟩
  have := FUF.nfm_lt
  have hn : (fls false t).length < 1000 := by interval_cases t <;> decide +kernel
  omega

/-- `uk_post` at the next flush: `UF` at `j + 1`. -/
theorem uk_UF (hO : Ok V L need) {D t j : Nat} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : S526 V D t j r M g lv) (hj1 : j + 1 < (fls false t).length) (h2 : r' .x2 = V.sp)
    (e14 : r' .x14 = M.getMem (sl V.sp 0xb0) + 1#64) (e8 : r' .x8 = M.getMem (sl V.sp 0x98))
    (e20 : r' .x20 = M.getMem (sl V.sp 0xf8)) (e21 : r' .x21 = M.getMem (sl V.sp 0xf0)) :
    ∀ A, A = M.getMem (sl V.sp 0x88) + (M.getMem (sl V.sp 0xb8) <<< 5 + M.getMem (sl V.sp 0xb8) <<< 4) →
    ∀ M3, M3 = ((M.setMem A (M.getMem (sl V.sp 0xa8))).setMem (A + 8#64) (r .x24)).setMem (A + 16#64)
      (M.getMem (sl V.sp 0xa8)) →
    ∀ M4, M4 = M3.setMem (A + 24#64) (M3.getMem (sl V.sp 0xc8)) →
    ∀ M6, M6 = (M4.setMem (A + 32#64) (M4.getMem (sl V.sp 0xc0))).setMem (A + 40#64)
      (M.getMem (M.getMem (sl V.sp 0xd0) + 72#64)) →
    ∀ M7, M7 = M6.setMem (sl V.sp 0xb8) (M.getMem (sl V.sp 0xb8) + 1#64) → V.on UF D t (j + 1) r' M7 g lv := by
  intro A eA M3 e3 M4 e4 M6 e6 M7 e7
  obtain ⟨hT, hb8, h140, h158, h98, ha0, h78⟩ := uk_post hO h h2 A eA M3 e3 M4 e4 M6 e6 M7 e7
  obtain ⟨r14, r98, rf8, rf0, -⟩ := uk_regs h
  exact ⟨hj1, hT, hb8, h140, h158, e14.trans r14, e8.trans r98, h98, ha0, h78, e20.trans rf8, e21.trans rf0⟩

/-- `uk_post` past push's flushes: label 402's facts. -/
theorem uk_804 (hO : Ok V L need) {D t j : Nat} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : S526 V D t j r M g lv) (hj1 : j + 1 = (fls false t).length) (h2 : r' .x2 = V.sp)
    (e20 : r' .x20 = M.getMem (sl V.sp 0xf8)) (e21 : r' .x21 = M.getMem (sl V.sp 0xf0)) :
    ∀ A, A = M.getMem (sl V.sp 0x88) + (M.getMem (sl V.sp 0xb8) <<< 5 + M.getMem (sl V.sp 0xb8) <<< 4) →
    ∀ M3, M3 = ((M.setMem A (M.getMem (sl V.sp 0xa8))).setMem (A + 8#64) (r .x24)).setMem (A + 16#64)
      (M.getMem (sl V.sp 0xa8)) →
    ∀ M4, M4 = M3.setMem (A + 24#64) (M3.getMem (sl V.sp 0xc8)) →
    ∀ M6, M6 = (M4.setMem (A + 32#64) (M4.getMem (sl V.sp 0xc0))).setMem (A + 40#64)
      (M.getMem (M.getMem (sl V.sp 0xd0) + 72#64)) →
    ∀ M7, M7 = M6.setMem (sl V.sp 0xb8) (M.getMem (sl V.sp 0xb8) + 1#64) → S804 V D t r' M7 g lv := by
  intro A eA M3 e3 M4 e4 M6 e6 M7 e7
  obtain ⟨hT, hb8, h140, h158, -, -, h78⟩ := uk_post hO h h2 A eA M3 e3 M4 e4 M6 e6 M7 e7
  obtain ⟨-, -, rf8, rf0, -⟩ := uk_regs h
  have ht := hT.1
  have hl6 : V.rows.length = 6 := hT.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.2.1.2.1
  have eb : (blk V.rows t).1 ++ ((fls false t).take (j + 1)).map (bb V.rows t) = (blk V.rows (t + 1)).1 := by
    rw [hj1, List.take_length, (GCommon.blk_succ V.rows hl6 ht).1]
  have el : (blk V.rows t).1.length + (j + 1) = (blk V.rows (t + 1)).1.length := by
    rw [← eb, List.length_append, List.length_map, List.length_take, hj1, Nat.min_self]
  rw [eb] at hT
  rw [el] at hb8
  exact ⟨hT, hb8, h140, h158, h78, e20.trans rf8, e21.trans rf0⟩

set_option maxHeartbeats 350000 in
set_option rv_sym.heap true in
/-- **Labels 263 to 287**: flush `j`'s block (`nf`, the forms' buffer, `nf`, the height, the rows, the opcode)
stored at push's length, the length raised, to `UF` at `j + 1` or past push's flushes (label 402). -/
theorem segK (hO : Ok V L need) {D t j : Nat}
    (kU : j + 1 < (fls false t).length → From V (V.on UF D t (j + 1)) 576)
    (kR : j + 1 = (fls false t).length → ∀ r M g lv, S804 V D t r M g lv → At V 804 r M) :
    ∀ r M g lv, S526 V D t j r M g lv → At V 526 r M := by
  intro r M g lv hK
  obtain ⟨hj, bF, hT, hFb, hd8, ha8, hb0, hb8, h140, h158, h98, ha0, h78⟩ := id hK
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := id hT
  obtain ⟨u118, u58, u88, hU, -⟩ := hVs
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hA := hB.heap.1
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ bF), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbu : ∀ b ∈ bu, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hl6 : V.rows.length = 6 := hF.2.1
  have hcap := capU hl6 ht hj
  obtain ⟨-, -, -, -, hw, -⟩ := id hU
  simp only [GenF.Layouts.BusBlock.byteSize] at hw
  have h48 : 48 * ((blk V.rows t).1.length + j) < 2 ^ 64 := by have := Nat.mul_le_mul_left 48 hcap.le; omega
  have eA : M.getMem (V.sp + 136#64) + (M.getMem (V.sp + 184#64) <<< 5 + M.getMem (V.sp + 184#64) <<< 4) =
      M.getMem (sl V.sp 0x120) + BitVec.ofNat 64 (48 * ((blk V.rows t).1.length + j)) := by
    simp only [sl] at u88 hb8; rw [u88, hb8, x48 h48]
  have hacc : ∀ o, o ≤ 40 → o % 8 = 0 →
      inWindow (M.getMem (sl V.sp 0x120) + BitVec.ofNat 64 (48 * ((blk V.rows t).1.length + j))
        + BitVec.ofNat 64 o) 8 = true ∧
      (M.getMem (sl V.sp 0x120) + BitVec.ofNat 64 (48 * ((blk V.rows t).1.length + j))
        + BitVec.ofNat 64 o).toNat % 8 = 0 := fun o ho ho8 => by
    have := Nat.mul_le_mul_left 48 (show (blk V.rows t).1.length + j + 1 ≤ vcap (·.flushes.push.length) (t + 1) by
      omega)
    obtain ⟨-, w, l, -, -⟩ := buf_acc hWs hU hA hbu (t := 48 * ((blk V.rows t).1.length + j) + o) (by
      simp only [GenF.Layouts.BusBlock.byteSize]; omega)
    rw [addc _ _ _ _ rfl]
    exact ⟨w, l (by omega)⟩
  have hacc0 := hacc 0 (by omega) rfl
  rw [BitVec.add_zero] at hacc0
  obtain ⟨wo, lo, -, -⟩ := op_at hWs hA hbT hTl ht
  simp only [sl] at hd0
  unfold At Frame.At
  have hR := And.intro h2 hd8
  rv_introT hR
  rv_symTH hp stop [576, 804] with [hL]
  rv_symTH hp stop [576, 804] with [hL]
  all_goals try first
    | (side_head inWindow => rw [hd0]; exact wo)
    | (side_head inWindow => rw [eA]; exact hacc0.1)
    | (side_head noCodeAt => rw [eA]; exact hWs.noCodeAt hacc0.1 (by decide))
    | (side_head inWindow => rw [eA]; exact (hacc _ (by decide) (by decide)).1)
    | (side_head noCodeAt =>
        rw [eA]; exact (hWs.after (by simp only [MachineState.code_setMem])).noCodeAt (hacc _ (by decide) (by decide)).1
          (by decide))
  all_goals try (rw [hd0]; done)
  all_goals obtain ⟨r14, r98, -, -, hn⟩ := uk_regs hK
  all_goals simp only [sl] at r14 r98
  all_goals rw [r14, r98] at hc
  · have hc' := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn] at hc'
    exact kR hc' _ _ g lv (uk_804 hO hK hc' (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) _ rfl
      _ rfl _ rfl _ rfl _ rfl)
  · have hj1 : j + 1 < (fls false t).length := by
      refine Nat.lt_of_le_of_ne hj fun e => hc ?_
      rw [e]
    exact kU hj1 _ _ g lv (uk_UF hO hK hj1 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) _ rfl _ rfl _ rfl _ rfl _ rfl)

/-- **Label 415** after pull's room is made: push complete for table `t`, pull's capacity reserved for the table,
its fields in the slots (its pointer at `sp + 0x90`, its flushes' pointer at `sp + 0x98`), its length in `a4`, its
flush count in `s0`; `s4`, `s5` as at `OT`. -/
def S830 (V : Ent) (D t : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) (t + 1)) (vcap (·.countColumns.length) t) (blk V.rows (t + 1)).1
      (blk V.rows t).2.1 (blk V.rows t).2.2 [] r M g lv ∧
    M.getMem (sl V.sp 0x128) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0x90) = M.getMem (sl V.sp 0x138) ∧ r .x14 = BitVec.ofNat 64 (blk V.rows t).2.1.length ∧
    M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    r .x8 = BitVec.ofNat 64 (fls true t).length ∧ M.getMem (sl V.sp 0x98) = M.getMem (tP V.sp M t + 0x38#64) ∧
    M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t ∧ r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64 ∧
    (tP V.sp M t + 0x38#64).toNat < 0x78000000

set_option rv_sym.heap true in
/-- **Labels 415 to 417**: the flush counter `0` and pull's flush count into its slot, to `LF` at flush `0`. -/
theorem segS (hO : Ok V L need) {D t : Nat} (k : From V (V.on LF D t 0) 884) :
    ∀ r M g lv, S830 V D t r M g lv → At V 830 r M := by
  intro r M g lv ⟨hT, h128, hb8, h90, h14, h158, h8, h98, h78, h20, h21, hA⟩
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hT.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.1.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after
    hT.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.1.code
  have hpos := (counts_pos.1 t hT.1).2.1
  have hA' : (tP V.sp M t + 0x38#64) ≠ V.sp + BitVec.ofNat 64 0x80 := FOT.heap_ne hO (.inl hA) (by decide)
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h8 (And.intro h14 (And.intro h20 h21)))
  rv_introT hR
  rv_symTH hp stop [884] with [hL]
  refine k _ _ g lv ⟨hpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Tactic.rf_get_x8 .., ?_, ?_, ?_,
    Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..⟩
  · simpa using FOT.tlp_store hO hT (o := 0x80) (by decide) (by decide) (by decide) (BitVec.ofNat 64 (nfl true t))
      (Tactic.rf_get_x2 ..)
  all_goals simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq, tP,
    MachineState.getMem_setMem_ne hA', Nat.add_zero, h128, hb8, h158, h78, Tactic.rf_get_x13, Tactic.rf_get_x14]
  all_goals simp only [sl, tP] at h90 h98
  · exact h90
  · exact h98

/-- **Table `t`'s pull flushes** in the tables' value: the words of their vector's pointer and length (at `tP + 56`,
`tP + 64`), their windows, alignment and blocks, and the length. -/
theorem pl_at {env : EnvH} {top sp : Word} {M : MachineState} {g : LHeap} {lv bT : List Hole}
    (hW : WindowsH env top M) (hA : AllocAt env.alloc M g lv) (hbT : ∀ b ∈ bT, b ∈ lv) (hTl : Tl sp M bT)
    {t : Nat} (ht : t < 6) :
    (∀ o, o = 56 ∨ o = 64 → inWindow (tP sp M t + BitVec.ofNat 64 o) 8 = true ∧
      (tP sp M t + BitVec.ofNat 64 o).toNat % 8 = 0 ∧
      ∃ b ∈ bT, b ∈ lv ∧ b.Mem (tP sp M t + BitVec.ofNat 64 o).toNat) ∧
    M.getMem (tP sp M t + 64#64) = BitVec.ofNat 64 (nfl true t) := by
  obtain ⟨⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, hc64, hpc, hbuf, hel, hE, hbs⟩, -, -, -, -, -⟩ := hTl
  have hp108 : M.getMem (sl sp 0x108) = ptr := by
    rw [← hptr]; simp only [sl, GenF.Layouts.Vec.ptr, FOT.aofs]
  have h6 : tablesRust.length = 6 := by decide +kernel
  have hW1 : BufW 80 TableAtH M ptr cap tablesRust bT := ⟨buf, ebs, hle, hc64, hpc, hbuf, hel, hE, hbs⟩
  rw [h6] at hle
  have e : ∀ o, tP sp M t + BitVec.ofNat 64 o = ptr + BitVec.ofNat 64 (80 * t + o) := fun o => by
    simp only [tP, hp108, FOT.aofs]
  refine ⟨fun o ho => ?_, ?_⟩
  · obtain ⟨-, w, l, -, b, hb, hbl, hm⟩ := buf_acc hW hW1 hA hbT (t := 80 * t + o)
      (by rcases ho with rfl | rfl <;> omega)
    rw [e]
    exact ⟨w, l (by rcases ho with rfl | rfl <;> omega), b, hb, hbl, hm⟩
  · obtain ⟨-, -, b1, b2, -, ⟨c1, c2, -, hpl, -⟩, -⟩ := hE t (by omega) (by omega)
    obtain ⟨-, -, -, -, -, -, hpl, -⟩ := hpl
    have e' : tP sp M t + 64#64 = ptr + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * t) +
        BitVec.ofNat 64 GenF.Layouts.Table.flushes + BitVec.ofNat 64 GenF.Layouts.Flushes.pull +
        BitVec.ofNat 64 GenF.Layouts.Vec.len := by
      rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, e]
      simp only [FOT.aofs, GenF.Layouts.Table.byteSize, GenF.Layouts.Table.flushes, GenF.Layouts.Flushes.pull,
        GenF.Layouts.Vec.len]
    rw [e', hpl]
    simp only [nfl, fls, tab, ite_true, List.getD_eq_getElem _ _ (show t < tablesRust.length by omega)]

/-- **Pull's room holds the table's flushes** (labels 402 to 414): label 415's facts, nothing charged. -/
theorem r_room (hO : Ok V L need) {D t : Nat} {r r' : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : S804 V D t r M g lv) (hroom : nfl true t ≤ vcap (·.flushes.pull.length) t - lenL t) (h2 : r' .x2 = V.sp)
    (e14 : r' .x14 = M.getMem (sl V.sp 0x140)) (e8 : r' .x8 = M.getMem (M.getMem (sl V.sp 0xd0) + 64#64))
    (e20 : r' .x20 = 0xa0002008#64) (e21 : r' .x21 = 0xa0002010#64) :
    S830 V (D + rsvC 48 (vcap (·.flushes.pull.length) t) (lenL t) (nfl true t)) t r'
      (((M.setMem (sl V.sp 0x98) (M.getMem (M.getMem (sl V.sp 0xd0) + 56#64))).setMem (sl V.sp 0x128)
        (M.getMem (sl V.sp 0xb8))).setMem (sl V.sp 0x90) (M.getMem (sl V.sp 0x138))) g lv := by
  obtain ⟨hT, hb8, h140, h158, h78, -, -⟩ := h
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := id hT
  have hA := hB.heap.1
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp [hb]))
  obtain ⟨hpa, hpv⟩ := pl_at hWs hA hbT hTl ht
  obtain ⟨-, -, b38, -, hb38l, hm38⟩ := hpa 56 (.inl rfl)
  have n38 : (tP V.sp M t + 0x38#64).toNat < 0x78000000 := by
    have := Frame.blk_heap hO.fx.ctx hA hb38l; simp only [Hole.Mem, Hole.stop] at hm38; exact by omega
  obtain ⟨e1, e2⟩ := FOT.rsv_room hroom
  have hl6 : V.rows.length = 6 := hF.2.1
  have hcl : vcap (·.flushes.pull.length) (t + 1) = vcap (·.flushes.pull.length) t := by
    rw [vcap_succ _ ht]; exact e1
  rw [e2, Nat.add_zero]
  unfold S830
  rw [hcl]
  have hT3 := FOT.tlp_store hO (FOT.tlp_store hO (FOT.tlp_store hO hT (o := 0x98) (by decide) (by decide)
    (by decide) (M.getMem (M.getMem (sl V.sp 0xd0) + 56#64)) h2) (o := 0x128) (by decide) (by decide) (by decide)
    (M.getMem (sl V.sp 0xb8)) h2) (o := 0x90) (by decide) (by decide) (by decide) (M.getMem (sl V.sp 0x138)) h2
  have hA' : ∀ o, o < 0x240 → tP V.sp M t + 0x38#64 ≠ V.sp + BitVec.ofNat 64 o := fun o ho =>
    FOT.heap_ne hO (.inl n38) ho
  simp only [sl] at hd0
  have etP : tP V.sp (((M.setMem (sl V.sp 0x98) (M.getMem (M.getMem (sl V.sp 0xd0) + 56#64))).setMem (sl V.sp 0x128)
      (M.getMem (sl V.sp 0xb8))).setMem (sl V.sp 0x90) (M.getMem (sl V.sp 0x138))) t = tP V.sp M t := by
    simp (disch := decide) only [tP, sl, getMem_sl_ne]
  refine ⟨hT3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e20, e21, by rw [etP]; exact n38⟩
  rotate_left 6
  · rw [etP, MachineState.getMem_setMem_ne (hA' _ (by decide)), MachineState.getMem_setMem_ne (hA' _ (by decide)),
      MachineState.getMem_setMem_ne (hA' _ (by decide))]
    simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq, hd0]
  all_goals simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq, e14, e8, hd0, hpv, hb8,
    h140, h158, h78]

set_option rv_sym.heap true in
/-- **Labels 402 to 417, 732 to 741**: pull's fields, its room for the table's flushes checked, `reserve` where it
is short, to `LF` at flush `0`. -/
theorem segR (hO : Ok V L need) {D t : Nat}
    (hS : Stops V (D + rsvC 48 (vcap (·.flushes.pull.length) t) (lenL t) (nfl true t)))
    (k : From V (V.on LF (D + rsvC 48 (vcap (·.flushes.pull.length) t) (lenL t) (nfl true t)) t 0) 884) :
    ∀ r M g lv, S804 V D t r M g lv → At V 804 r M := by
  intro r M g lv hK
  obtain ⟨hT, hb8, h140, h158, h78, h20, h21⟩ := id hK
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := id hT
  obtain ⟨u118, u58, u88, hU, v130, hU6, v148, hU8⟩ := id hVs
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hA := hB.heap.1
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp [hb]))
  have hl6 : V.rows.length = 6 := hF.2.1
  obtain ⟨-, hlL, -⟩ := blk_length V.rows hl6 t
  obtain ⟨hpa, hpv⟩ := pl_at hWs hA hbT hTl ht
  have hn64 : nfl true t < 2 ^ 64 := by interval_cases t <;> decide +kernel
  have hpos := (counts_pos.1 t ht).2.1
  have hcl : lenL t ≤ vcap (·.flushes.pull.length) t := vcap_ge _ t
  obtain ⟨-, -, -, hc64, -⟩ := id hU6
  simp only [sl] at hd0 hpv v130 h140
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h20 h21)
  rv_introT hR
  rv_symTH hp stop [884, 1475, 1114] with [hL]
  all_goals try (rw [hd0]; first
    | exact (hpa 56 (.inl rfl)).1
    | exact (hpa 56 (.inl rfl)).2.1
    | exact (hpa 64 (.inr rfl)).1
    | exact (hpa 64 (.inr rfl)).2.1)
  rotate_left
  · rw [hd0, hpv] at hc
    exact absurd (ofNat_eq_zero hn64 hc) (by omega)
  · rw [hd0, hpv, v130, h140, hlL] at hc_1
    have hroom : nfl true t ≤ vcap (·.flushes.pull.length) t - lenL t :=
      Nat.not_lt.1 fun h => absurd hc_1 (by rw [← BitVec.not_lt, not_not]; exact (FOT.room_lt hcl hc64 hn64).2 h)
    exact segS hO k _ _ g lv (r_room hO hK hroom (Tactic.rf_get_x2 ..) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..))
  -- the reserve
  rw [hd0, hpv, v130, h140] at hc
  have hroom : ¬ nfl true t ≤ vcap (·.flushes.pull.length) t - (blk V.rows t).2.1.length := by
    rw [hlL] at hc ⊢; have := (FOT.room_lt hcl hc64 hn64).1 hc; omega
  have hTc := FOT.tlp_store hO (FOT.tlp_store hO hT (o := 0x98) (by decide) (by decide) (by decide)
    (M.getMem (M.getMem (V.sp + 208#64) + 56#64)) h2) (o := 0x128) (by decide) (by decide) (by decide)
    (M.getMem (V.sp + 184#64)) h2
  obtain ⟨-, bh', bT', bu', bl', bc', ⟨hBc, hFc, hHc⟩, hTlc, hVsc, hf0c, hc0c, hc8c, hd0c⟩ := hTc
  obtain ⟨u118c, u58c, u88c, hUc, v130c, hU6c, v148c, hU8c⟩ := hVsc
  obtain ⟨buf, ebs, -, -, -, hbuf, -, -, hbl⟩ := id hU6c
  have hold := FReserve.bufH_old hbuf (by decide : 0 < 48)
  have hnd0 := hBc.heap.2.1.nodup_iff.1 (canon_nodup hBc.heap.1.1.2.2.1)
  have hpb : (bh' ++ (bT' ++ bu' ++ bl' ++ bc' ++ [])).Perm (bl' ++ (bh' ++ bT' ++ bu' ++ bc')) :=
    List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_nil]; omega
  have hblN : bl'.Nodup := (List.nodup_append.1 (hpb.nodup_iff.1 (List.nodup_append.1 hnd0).1)).1
  obtain ⟨nR, hRC, hnR⟩ := hO.callees.reserve
  rw [← hlL] at hS k
  refine FReserve.reserve_call (El := BusBlockAtH) (sz := 48) (Bo := bh' ++ (bT' ++ bu' ++ ebs.flatten ++ bc'))
    hO.fx.ctx hRC (by show 0x240 + nR ≤ need; omega)
    (fun _ _ _ _ _ _ h hw hb => Multilinear.ExtendClaims.busBlock_move h hw hb)
    (by decide) (by decide) hroom hn64 (by decide) hS
    (Frame.base_perm { hBc with hsp := Tactic.rf_get_x2 .. } (List.perm_iff_count.2 fun a => by
      rw [hbl, hold]; simp only [List.count_append, List.count_nil, GenF.Layouts.BusBlock.byteSize]; omega)) hU6c
    (fun b hb => by
      rw [hbl, hold] at hb
      rcases List.mem_append.1 hb with h | h
      · exact .inr h
      · exact .inl (by simp [h]))
    hblN (pc := 1475) (by body_at) (callee_site hL.doReserveAndHandleGlobal hL.s19 (Tactic.rf_get_x1 ..))
    (o := 0x130) (by decide) (by decide) (by decide) v130c rfl (Tactic.rf_get_x10 ..)
    ((Tactic.rf_get_x11 ..).trans h140) ((Tactic.rf_get_x12 ..).trans (by rw [hd0]; exact hpv))
    (Tactic.rf_get_x13 ..) ?_
  intro r' M' g' lv' q hB' hc' hq' ⟨E', hE', hbsE, hV'⟩ habi hK
  clear hWs
  have hWs : WindowsH V.env V.top M' := hO.pre.2.after hB'.code
  unfold Frame.At
  have hR' := And.intro habi.1 (And.intro (habi.2.1.trans (Tactic.rf_get_x8 ..)) (And.intro
    (habi.2.2.2.2.2.1.trans (Tactic.rf_get_x20 ..)) (habi.2.2.2.2.2.2.1.trans (Tactic.rf_get_x21 ..))))
  have eE : E' = ebs.flatten := List.append_cancel_left (hbsE.symm.trans (hbl.trans (by rw [hold])))
  subst eE
  rv_introT hR'
  rv_symTH hp stop [830] with [hL]
  have hK1 : ∀ o', o' < 0x130 ∨ 0x140 ≤ o' ∧ o' < 0x240 →
      M'.getMem (V.sp + BitVec.ofNat 64 o') = _ := fun o' h => hK.1 o' (by show o' < 0x240; omega) (by omega)
  have bkM : ∀ X : List Hole, (∀ b ∈ X, b ∈ bh' ++ (bT' ++ bu' ++ ebs.flatten ++ bc')) →
      Multilinear.ExtendClaims.BK _ M' X := fun X hX y ⟨b, hb, hm⟩ => hK.2 b (hX b hb) y hm
  have hbT' : ∀ b ∈ bT', b ∈ lv := fun b hb => hBc.heap.2.1.symm.subset (List.mem_append_left _ (by simp [hb]))
  obtain ⟨hpa', -⟩ := pl_at (hO.pre.2.after hBc.code) hBc.heap.1 hbT' hTlc ht
  obtain ⟨-, -, b38, hb38T, hb38l, hm38⟩ := hpa' 56 (.inl rfl)
  have e : tP V.sp ((M.setMem (sl V.sp 0x98) (M.getMem (M.getMem (V.sp + 208#64) + 56#64))).setMem (sl V.sp 0x128)
      (M.getMem (V.sp + 184#64))) t = tP V.sp M t := by simp (disch := decide) only [tP, sl, getMem_sl_ne]
  rw [e] at hm38
  have n38 : (tP V.sp M t + 0x38#64).toNat < 0x78000000 := by
    have := Frame.blk_heap hO.fx.ctx hBc.heap.1 hb38l
    simp only [Hole.Mem, Hole.stop] at hm38
    omega
  obtain ⟨bH, hbH, hbHm⟩ := FCH.hts_words hHc
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hFc
  simp only [sl, tP] at u88c hd0c
  have e1 : vcap (·.flushes.pull.length) (t + 1) =
      rsvCap (vcap (·.flushes.pull.length) t) (blk V.rows t).2.1.length (nfl true t) := by
    rw [vcap_succ _ ht, hlL]; rfl
  have hT' : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows
      (D + rsvC 48 (vcap (·.flushes.pull.length) t) (blk V.rows t).2.1.length (nfl true t)) t
      (vcap (·.flushes.push.length) (t + 1)) (vcap (·.flushes.pull.length) (t + 1)) (vcap (·.countColumns.length) t)
      (blk V.rows (t + 1)).1 (blk V.rows t).2.1 (blk V.rows t).2.2 [] r' M' g' lv' := by
    refine ⟨ht, bh', bT', bu', ⟨q.toNat, alignSize (48 * rsvCap (vcap (·.flushes.pull.length) t)
      (blk V.rows t).2.1.length (nfl true t))⟩ :: ebs.flatten, bc', ⟨Frame.base_perm hB'
      (List.perm_iff_count.2 fun a => by
        simp only [List.count_append, List.count_cons, List.count_nil]; omega), ⟨g1, g2, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩,
      tl_keep hTlc ?_ (bkM bT' fun b hb => by simp [hb]), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals try simp (disch := decide) only [sl, tP, hK1, g3, g4, g5, g6, g7, hf0c, hc0c, hc8c, u118c, u58c,
      v148c, hc', hq', e1]
    · unfold Hts
      rw [show M'.getMem (sl V.sp 0x68) = _ from hK1 0x68 (by decide)]
      exact FCH.bufU_keep hHc fun i hi => bkM bh' (fun b hb => by simp [hb]) _
        ⟨bH, hbH, hbHm i (by simp [hts, g2, tableLogFloorsRust] at hi; omega)⟩
    · intro o ho
      exact hK1 o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
    · exact u88c
    · exact bufW_keep bbEl_keep hUc (bkM bu' fun b hb => by simp [hb])
    · exact hV'
    · exact bufW_keep bbEl_keep hU8c (bkM bc' fun b hb => by simp [hb])
    · exact hd0c
  have nh : ∀ o, o < 0x240 → tP V.sp M t + 0x38#64 ≠ V.sp + BitVec.ofNat 64 o := fun o ho =>
    FOT.heap_ne hO (.inl n38) ho
  have ek : M'.getMem (tP V.sp M t + 0x38#64) = M.getMem (tP V.sp M t + 0x38#64) := by
    rw [bkM bT' (fun b hb => by simp [hb]) _ ⟨b38, hb38T, hm38⟩]
    exact (MachineState.getMem_setMem_ne (nh 0x128 (by decide))).trans
      (MachineState.getMem_setMem_ne (nh 0x98 (by decide)))
  have etP : tP V.sp (M'.setMem (sl V.sp 0x90) (M'.getMem (sl V.sp 0x138))) t = tP V.sp M t := by
    simp (disch := decide) only [tP, sl, getMem_sl_ne, hK1]
  simp only [sl] at hb8 h158 h78
  refine segS hO k _ _ g' lv' ⟨FOT.tlp_store hO hT' (o := 0x90) (by decide) (by decide) (by decide) _
    (Tactic.rf_get_x2 ..), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., ?_⟩
  rotate_left 6
  · rw [etP, MachineState.getMem_setMem_ne (nh 0x90 (by decide)), ek]
    simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq, hK1, hd0]
  rotate_left
  · rw [etP]; exact n38
  all_goals simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq, hK1, Tactic.rf_get_x14,
    Tactic.rf_get_x8, hd0, hpv, h140, hb8, h158, h78]

/-- **`TLp` at a larger charge**: its blocks and the ghost heap end below `τ + D'`. -/
theorem tlp_up {D D' t cu cl cc : Nat} {u l c : List BusBlock} {Bt : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (h : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r M g lv)
    (hD : D ≤ D') : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D' t cu cl cc u l c Bt r M g lv := by
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hR⟩ := h
  obtain ⟨hA, hp, hb, hg⟩ := hB.heap
  exact ⟨ht, bh, bT, bu, bl, bc, ⟨{ hB with heap := ⟨hA, hp, fun b hm => ⟨(hb b hm).1, by
    have := (hb b hm).2; omega⟩, by omega⟩ }, hF, hH⟩, hR⟩

/-- A part's states at a larger charge, from those at a smaller one. -/
theorem from_up {C C' : (Reg → Word) → MachineState → LHeap → List Hole → Prop} {pc : Nat}
    (hC : ∀ r M g lv, C r M g lv → C' r M g lv) (h : From V C' pc) : From V C pc :=
  fun r M g lv hc => h r M g lv (hC r M g lv hc)

/-- **The term loop's tail** at a charge `D ≤ D'` (labels 361 to 372, 321 to 333, 263 to 287, 402 to 417, 732 to
741): from label 361 to the continuations at `D'`. -/
theorem tail (hO : Ok V L need) {D D' t j k q : Nat} (hD : D ≤ D') (hS : Stops V (D' + cB false t j))
    (kU : q + 1 < ntm false t j k → From V (V.on UT D' t j k (q + 1)) 746)
    (kC : q + 1 = ntm false t j k → k + 1 < nfm false t j → From V (V.on UC D' t j (k + 1)) 668)
    (kN : q + 1 = ntm false t j k → k + 1 = nfm false t j → NextU V (D' + cB false t j) t j) :
    ∀ r M g lv, GUT.S722 V D t j k q r M g lv → At V 722 r M := by
  refine GUT.segT hO (fun h => from_up (fun r M g lv ⟨a, b, c, bF, bQ, hT, e⟩ =>
    ⟨a, b, c, bF, bQ, tlp_up hT hD, e⟩) (kU h)) (fun h => ?_)
  rw [h]
  refine GUT.segF hO (fun h' => from_up (fun r M g lv ⟨a, b, bF, hT, e⟩ => ⟨a, b, bF, tlp_up hT hD, e⟩)
    (kC h h')) (fun h' => segK hO (fun h'' => from_up (fun r M g lv ⟨a, hT, e⟩ => ⟨a, tlp_up hT (by omega), e⟩)
    ((kN h h').1 h'')) (fun h'' => ?_))
  have ecB : cB false t j = rsvC 48 (vcap (·.flushes.pull.length) t) (lenL t) (nfl true t) := by
    simp only [cB, h'', ite_true, Bool.false_eq_true, ite_false]
  rw [ecB] at hS kN
  exact segR hO (Frame.stops_mono hS (by omega)) (from_up (fun r M g lv ⟨a, hT, e⟩ =>
    ⟨a, tlp_up hT (by omega), e⟩) ((kN h h').2 h''))

end HUT

/-- **UT** (labels 373 to 397, 360 to 372, 321 to 333, 263 to 287, 402 to 417, 732 to 741). -/
theorem gUT : GUT := fun _ _ _ hO _ _ _ _ _ _ hS kU kC kN =>
  GUT.segA hO (GUT.segM hO (Frame.stops_mono hS (by omega)) (HUT.tail hO le_rfl hS kU kC kN))
    (HUT.tail hO (Nat.le_add_right _ _) hS kU kC kN)


end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gUT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gUT
