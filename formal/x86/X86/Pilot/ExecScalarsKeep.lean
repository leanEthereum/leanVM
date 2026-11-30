module

public import X86.Pilot.ExecScalarsCongr
public import X86.Pilot.ExecScalarsCuts

/-!
# `cpu::execute::execute_scalars`: what survives the frame's scratch writes

`Scr m`: the frame bytes no cut reads, `[8, 24)`, `[48, 272)`, `[416, 440)`, `[448, 496)`, `[504, 640)`,
`[960, 1688)` from `Fr m`. A change confined to them (a walk's frame writes, a callee's frame inside them) keeps
`Body` and the decoded structures (`keep_scr`): the frame words a cut reads lie outside them, and every block the loop
owns is apart from the stack window (`Rep.fresh`: the window is the entry's data memory, the blocks are not).
-/

namespace X86.Pilot.ExecScalarsKeep

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr

@[expose] public section

/-- The frame's scratch ranges `(offset, length)`. -/
def scrR : List (Nat × Nat) := [(8, 16), (48, 224), (416, 24), (448, 48), (504, 136), (960, 728)]

/-- `[o, o + n)` misses every scratch range. -/
def avoid (o n : Nat) : Bool := scrR.all fun r => decide (o + n ≤ r.1) || decide (r.1 + r.2 ≤ o)

/-- The ranges `(region, lo, hi)` of a walk's frame writes lie in scratch ranges. -/
def inScr (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => scrR.any fun r => decide (r.1 ≤ p.2.1) && decide (p.2.2 ≤ r.1 + r.2)

theorem scrR_le : ∀ r ∈ scrR, r.1 + r.2 ≤ 1744 := by decide

variable [AllocModel]

/-- The scratch bytes: the frame's scratch ranges and the callees' stack below the frame. -/
def Scr (m : MachineData) (q : BitVec 64) : Prop :=
  (∃ r ∈ scrR, InRange (at' (Fr m) r.1) r.2 q) ∨ InRange (Wn m) (stack + cStk) q

section
variable {m : MachineData} (hs : Stk (1736 + cStk) m)
include hs

theorem fr_nat : (Fr m).toNat = (rspOf m).toNat - 1736 := toNat_below (by have := hs.sp; omega)
theorem wn_nat : (Wn m).toNat = (rspOf m).toNat - (stack + (1736 + cStk)) := hs.nat.1

theorem fr_nw : (Fr m).toNat + 1744 ≤ 2 ^ 64 := by
  have h := hs.wNw
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have := hs.sp
  unfold NoWrap at h
  change (Wn m).toNat + _ ≤ _ at h
  omega

theorem win_facts : NoWrap (Wn m) nWn ∧ Apart base size (Wn m) nWn := by
  have h1 := hs.wNw
  have h2 := hs.wG
  unfold NoWrap Apart at *
  unfold Wn nWn
  omega

theorem fr_map : Mapped m.dmem (Fr m) 1744 ∧ NoWrap (Fr m) 1744 := by
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have := hs.sp
  have hw := hs.wNw
  unfold NoWrap at hw
  change (Wn m).toNat + _ ≤ _ at hw
  have e : Wn m + BitVec.ofNat 64 (stack + cStk) = Fr m := by
    apply BitVec.eq_of_toNat_eq
    rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨?_, by unfold NoWrap; omega⟩
  rw [← e]
  exact hs.wMap.shift (by omega)

/-- A frame byte outside the scratch ranges. -/
theorem fr_out {o n : Nat} (hon : o + n ≤ 1744) (hav : avoid o n = true) {i : Nat} (hi : i < n) :
    ¬Scr m (at' (Fr m) o + BitVec.ofNat 64 i) := by
  rintro (⟨⟨lo, len⟩, hr, hin⟩ | hin)
  rotate_left
  · have hF := fr_nw hs
    have e1 := fr_nat hs
    have e2 := wn_nat hs
    have := hs.sp
    have hW := (win_facts hs).1
    unfold NoWrap nWn at hW
    unfold at' at hin
    rw [X86.Sym.inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      X86.Sym.toNat_add_ofNat _ _ (by omega)] at hin
    omega
  have ha : (decide (o + n ≤ lo) || decide (lo + len ≤ o)) = true := List.all_eq_true.mp hav _ hr
  have hb : lo + len ≤ 1744 := scrR_le _ hr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ha
  have hF := fr_nw hs
  unfold at' at hin
  revert hin
  range_omega

/-- The scratch bytes lie in the stack window. -/
theorem scr_win {q : BitVec 64} (hq : Scr m q) : InRange (Wn m) nWn q := by
  rcases hq with ⟨⟨lo, len⟩, hr, hin⟩ | hin
  rotate_left
  · have hW := (win_facts hs).1
    unfold NoWrap at hW
    rw [X86.Sym.inRange_iff hW]
    rw [X86.Sym.inRange_iff (by unfold nWn at hW; omega)] at hin
    unfold nWn
    omega
  have hb : lo + len ≤ 1744 := scrR_le _ hr
  have hF := fr_nw hs
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hW := (win_facts hs).1
  unfold at' at hin
  rw [inRange_add_iff (by omega)] at hin
  unfold NoWrap at hW
  rw [X86.Sym.inRange_iff hW]
  dsimp only at hin
  unfold nWn
  omega

/-- A walk's frame writes (`frR`'s form) are scratch. -/
theorem scr_of {lim : List (Nat × Nat × Nat)} (hl : inScr lim = true) {q : BitVec 64}
    (hq : ∃ p ∈ lim, (Fr m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (Fr m).toNat + p.2.2) : Scr m q := by
  obtain ⟨p, hp, h1, h2⟩ := hq
  obtain ⟨⟨lo, len⟩, hr, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp hl p hp)
  have hb' : lo ≤ p.2.1 ∧ p.2.2 ≤ lo + len := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hb
  have hle : lo + len ≤ 1744 := scrR_le _ hr
  have hF := fr_nw hs
  refine .inl ⟨(lo, len), hr, ?_⟩
  unfold at'
  rw [inRange_add_iff (by dsimp only; omega)]
  dsimp only
  omega

/-- A byte of a block the loop owns is not scratch. -/
theorem blk_out {S : Sem} {GR : GRep S} {d : DataMem} {n ns : Nat}
    (hr : Rep GR m (Wn m) nWn d (Fr m) n ns) {b : BitVec 64 × Nat} (hb : b ∈ blocks GR d (Fr m) n) {i : Nat}
    (hi : i < b.2) : ¬Scr m (b.1 + BitVec.ofNat 64 i) := fun hq => by
  obtain ⟨hk, he⟩ := inRange_eq (scr_win hs hq)
  have hm := hs.wMap _ (show (b.1 + BitVec.ofNat 64 i - Wn m).toNat < stack + (1736 + cStk) + 8 by
    unfold nWn at hk; omega)
  change (m.dmem.get? (Wn m + _)).isSome at hm
  rw [he, hr.fresh b hb i hi] at hm
  exact absurd hm (by decide)

variable {d d' : DataMem} (hf : SameOutside d d' (Scr m))
include hf

theorem fr_agree {o n : Nat} (hon : o + n ≤ 1744) (hav : avoid o n = true) : Agree d d' (at' (Fr m) o) n :=
  fun _ hi => hf _ (fr_out hs hon hav hi)

theorem fw {o : Nat} (hon : o + 8 ≤ 1744) (hav : avoid o 8 = true) :
    word d' (at' (Fr m) o) = word d (at' (Fr m) o) := (fr_agree hs hf hon hav).wd (Nat.le_refl 8)

theorem fu {o : Nat} (hon : o + 4 ≤ 1744) (hav : avoid o 4 = true) :
    u32 d' (at' (Fr m) o) = u32 d (at' (Fr m) o) := by
  unfold u32
  rw [(fr_agree hs hf hon hav).wdN (Nat.le_refl 4)]

theorem blk_agree {S : Sem} {GR : GRep S} {n ns : Nat} (hr : Rep GR m (Wn m) nWn d (Fr m) n ns)
    {b : BitVec 64 × Nat} (hb : b ∈ blocks GR d (Fr m) n) : Agree d d' b.1 b.2 :=
  fun _ hi => hf _ (blk_out hs hr hb hi)

theorem live_keep : ∀ q, live d' q = live d q := by
  have e : live d' = live d := live_congr fun i hi => hf _ fun hq =>
    not_inRange_of_apart (win_facts hs).2 base_nw (win_facts hs).1 hi (scr_win hs hq)
  intro q
  rw [e]

theorem w0_eq : word d' (Fr m) = word d (Fr m) := by
  have e := fw hs hf (o := 0) (by decide) (by decide)
  rwa [at0] at e

end

/-! ## Blocks and vectors -/

omit [AllocModel] in
theorem agree_mono {d d' : DataMem} {a : BitVec 64} {n k : Nat} (h : Agree d d' a n) (hk : k ≤ n) :
    Agree d d' a k := fun i hi => h i (by omega)

omit [AllocModel] in
theorem vec_hdr {d d' : DataMem} {v : BitVec 64} (h : Agree d d' v 24) :
    word d' v = word d v ∧ ptrAt d' v = ptrAt d v ∧ lenAt d' v = lenAt d v := by
  refine ⟨h.wd (by decide), h.atR (o := 8) (by decide), ?_⟩
  unfold lenAt
  rw [h.atR (o := 16) (by decide)]

theorem vecAt_keep {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (hA : Agree d d' v 24)
    (hl : ∀ q, live d' q = live d q) (hk : Kept d d') : VecAt d' v e :=
  have ⟨a, b, c⟩ := vec_hdr hA
  h.keep a b c hl hk

omit [AllocModel] in
/-- The rows' capacity bound through headers kept. -/
theorem rcap_of {d d' : DataMem} {F : BitVec 64} (hA : ∀ t < 6, Agree d d' (at' F (736 + 24 * t)) 24)
    (h : ∀ t < 6, capAt d (at' F (736 + 24 * t)) ≤ 2 * lenAt d (at' F (736 + 24 * t)) + 58) :
    ∀ t < 6, capAt d' (at' F (736 + 24 * t)) ≤ 2 * lenAt d' (at' F (736 + 24 * t)) + 58 := fun t ht => by
  obtain ⟨a, -, c⟩ := vec_hdr (hA t ht)
  have e : capAt d' (at' F (736 + 24 * t)) = capAt d (at' F (736 + 24 * t)) := by unfold capAt; rw [a]
  rw [e, c]
  exact h t ht

omit [AllocModel] in
theorem vblk_eq {d d' : DataMem} {v : BitVec 64} {e : Nat} (hA : Agree d d' v 24) : vblk d' v e = vblk d v e := by
  have ⟨a, b, _⟩ := vec_hdr hA
  unfold vblk blkAt capAt
  rw [a, b]

theorem vec_part {d : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) : e * lenAt d v ≤ (vblk d v e).2 := by
  have hle := h.le
  show e * lenAt d v ≤ blkAt d v e
  unfold blkAt
  by_cases hc : capAt d v = 0
  · rw [hc] at hle
    have h0 : lenAt d v = 0 := by omega
    simp only [hc, h0, ↓reduceIte, Nat.mul_zero, Nat.le_refl]
  · simp only [hc, ↓reduceIte]
    rw [Nat.mul_comm (capAt d v)]
    exact Nat.mul_le_mul_left e hle

section
variable {S : Sem} (GR : GRep S) (d : DataMem) (F : BitVec 64) (n : Nat)

omit [AllocModel] in
theorem mem_M {b : BitVec 64 × Nat}
    (h : b ∈ [vblk d (at' F 272) 24, (GPowX.mP d (at' (at' F 272) 24), 24 * GPowX.mN d (at' (at' F 272) 24)),
      vblk d (at' (at' F 272) 56) 8, vblk d (at' (at' F 272) 80) 8, vblk d (at' (at' F 272) 104) 4]) :
    b ∈ blocks GR d F n :=
  List.mem_append_left _ (List.mem_append_right _ h)

omit [AllocModel] in
theorem mem_page {j : Nat} (hj : j < lenAt d (at' F 272)) : (pptr d (at' F 272) j, 1572864) ∈ blocks GR d F n :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

omit [AllocModel] in
theorem mem_O {b : BitVec 64 × Nat} (h : b ∈ [vblk d (at' F 912) 8, vblk d (at' F 880) 4, (word d F, 16 * n)]) :
    b ∈ blocks GR d F n :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))

omit [AllocModel] in
theorem mem_row {t : Nat} (ht : t < 6) : vblk d (at' F (736 + 24 * t)) 4 ∈ blocks GR d F n :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)))

omit [AllocModel] in
theorem mem_g {b : BitVec 64 × Nat} (h : b ∈ GR.blk d (at' F 640)) : b ∈ blocks GR d F n :=
  List.mem_append_right _ (List.mem_append_right _ h)

end

omit [AllocModel] in
theorem rows_ok : ∀ t < 6, 736 + 24 * t + 24 ≤ 1744 ∧ avoid (736 + 24 * t) 24 = true := by decide

omit [AllocModel] in
theorem e296 (F : BitVec 64) : at' (at' F 272) 24 = at' F 296 := at_add F 272 24

/-! ## The keep -/

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {d d' : DataMem} {n ns : Nat} (hs : Stk (1736 + cStk) m)
  (hr : Rep GR m (Wn m) nWn d (Fr m) n ns) (hf : SameOutside d d' (Scr m)) (hk : Kept d d')
include hs hr hf hk

theorem pages_keep : PagesAt d' (at' (Fr m) 272) ∧ ptrAt d' (at' (Fr m) 272) = ptrAt d (at' (Fr m) 272) ∧
    lenAt d' (at' (Fr m) 272) = lenAt d (at' (Fr m) 272) ∧
    ∀ j < lenAt d (at' (Fr m) 272), pptr d' (at' (Fr m) 272) j = pptr d (at' (Fr m) 272) j := by
  have hX : Outside d (at' (Fr m) 272) (Scr m) :=
    ⟨fun _ hi => fr_out hs (o := 272) (n := 24) (by decide) (by decide) hi,
      fun _ hi => blk_out hs hr (b := vblk d (at' (Fr m) 272) 24) (mem_M GR d (Fr m) n (by simp)) hi,
      fun j hj _ hi => blk_out hs hr (b := (pptr d (at' (Fr m) 272) j, 1572864)) (mem_page GR d (Fr m) n hj) hi⟩
  have ⟨h1, _, h3, h4, h5⟩ := hr.pages.keep hf hX (live_keep hs hf) hk
  exact ⟨h1, h3, h4, h5⟩

omit hk in
theorem g_keep : GR.dec d' (at' (Fr m) 640) = GR.dec d (at' (Fr m) 640) ∧
    (GR.ok d' (at' (Fr m) 640) ↔ GR.ok d (at' (Fr m) 640)) ∧
      GR.blk d' (at' (Fr m) 640) = GR.blk d (at' (Fr m) 640) :=
  GR.congr d d' _ (fr_agree hs hf (o := 640) (n := 88) (by decide) (by decide))
    fun b hb => blk_agree hs hf hr (mem_g GR d (Fr m) n hb)

omit hr hk in
theorem map_hdr : GPowX.mP d' (at' (Fr m) 296) = GPowX.mP d (at' (Fr m) 296) ∧
    GPowX.mN d' (at' (Fr m) 296) = GPowX.mN d (at' (Fr m) 296) := by
  have hh := fr_agree hs hf (o := 296) (n := 32) (by decide) (by decide)
  refine ⟨hh.atR (o := 8) (by decide), ?_⟩
  unfold GPowX.mN
  rw [hh.atR (o := 16) (by decide)]

omit hr hk in
theorem map_len : GPowX.mL d' (at' (Fr m) 296) = GPowX.mL d (at' (Fr m) 296) := by
  unfold GPowX.mL
  rw [(fr_agree hs hf (o := 296) (n := 32) (by decide) (by decide)).atR (o := 24) (by decide)]

theorem blocks_keep : blocks GR d' (Fr m) n = blocks GR d (Fr m) n := by
  obtain ⟨-, -, hl, hpp⟩ := pages_keep hs hr hf hk
  have hA : (List.range (lenAt d' (at' (Fr m) 272))).map (fun j => (pptr d' (at' (Fr m) 272) j, 1572864)) =
      (List.range (lenAt d (at' (Fr m) 272))).map (fun j => (pptr d (at' (Fr m) 272) j, 1572864)) := by
    rw [hl]
    exact List.map_congr_left fun j hj => by rw [hpp j (List.mem_range.mp hj)]
  have hR : (List.range 6).map (fun t => vblk d' (at' (Fr m) (736 + 24 * t)) 4) =
      (List.range 6).map (fun t => vblk d (at' (Fr m) (736 + 24 * t)) 4) :=
    List.map_congr_left fun t ht => by
      have h := rows_ok t (List.mem_range.mp ht)
      exact vblk_eq (fr_agree hs hf h.1 h.2)
  have ⟨eP, eN⟩ := map_hdr hs hf
  unfold blocks memBlocks othBlocks
  rw [hA, hR, (g_keep hs hr hf).2.2, w0_eq hs hf, e296, eP, eN,
    vblk_eq (fr_agree hs hf (o := 272) (n := 24) (by decide) (by decide)),
    vblk_eq (fr_agree hs hf (o := 912) (n := 24) (by decide) (by decide)),
    vblk_eq (fr_agree hs hf (o := 880) (n := 24) (by decide) (by decide)),
    at_add _ 272 56, at_add _ 272 80, at_add _ 272 104,
    vblk_eq (fr_agree hs hf (o := 272 + 56) (n := 24) (by decide) (by decide)),
    vblk_eq (fr_agree hs hf (o := 272 + 80) (n := 24) (by decide) (by decide)),
    vblk_eq (fr_agree hs hf (o := 272 + 104) (n := 24) (by decide) (by decide))]

theorem rep_keep : Rep GR m (Wn m) nWn d' (Fr m) n ns := by
  have hl := live_keep hs hf
  have ⟨hp, _, hlen, _⟩ := pages_keep hs hr hf hk
  have eB := blocks_keep hs hr hf hk
  have ⟨eP, eN⟩ := map_hdr hs hf
  have eL := map_len hs hf
  have v := fun (o : Nat) (h1 : o + 24 ≤ 1744) (h2 : avoid o 24 = true) => fr_agree hs hf h1 h2
  refine ⟨hp, ?_, ?_, vecAt_keep hr.chains (v 328 (by decide) (by decide)) hl hk,
    vecAt_keep hr.edges (v 352 (by decide) (by decide)) hl hk,
    vecAt_keep hr.unread (v 376 (by decide) (by decide)) hl hk, (g_keep hs hr hf).2.1.mpr hr.g,
    vecAt_keep hr.next (v 912 (by decide) (by decide)) hl hk,
    by rw [(vec_hdr (v 912 (by decide) (by decide))).2.2]; exact hr.nextLen,
    fun t ht => vecAt_keep (hr.rows t ht) (v _ (rows_ok t ht).1 (rows_ok t ht).2) hl hk,
    vecAt_keep hr.bc (v 880 (by decide) (by decide)) hl hk,
    by rw [(vec_hdr (v 880 (by decide) (by decide))).2.2]; exact hr.bcLen, ?_,
    by rw [eB]; exact hr.apart, by rw [eB]; exact hr.win, by rw [eB]; exact hr.fresh,
    fun b hb h0 => by rw [eB] at hb; exact ⟨(hr.own b hb h0).1.of_kept hk, (hr.own b hb h0).2⟩,
    by rw [eN, eL]; exact hr.half, by rw [eB]; exact hr.gh,
    fun b hb h0 => by rw [(g_keep hs hr hf).2.2] at hb; rw [hl]; exact hr.glive b hb h0,
    rcap_of (fun t ht => v _ (rows_ok t ht).1 (rows_ok t ht).2) hr.rcap⟩
  · unfold UsedOk usedAt
    rw [hlen, (fr_agree hs hf (o := 272) (n := 144) (by decide) (by decide)).atR (o := 128) (by decide)]
    exact hr.used
  · have hX : ∀ q, Scr m q → ¬InRange (at' (Fr m) 296) 32 q ∧
        (GPowX.mN d (at' (Fr m) 296) ≠ 0 →
          ¬InRange (GPowX.mP d (at' (Fr m) 296)) (24 * GPowX.mN d (at' (Fr m) 296)) q) := fun q hq => by
      refine ⟨fun hin => ?_, fun _ hin => ?_⟩
      · obtain ⟨hk', he⟩ := inRange_eq hin
        exact fr_out hs (o := 296) (n := 32) (by decide) (by decide) hk' (by rw [he]; exact hq)
      · obtain ⟨hk', he⟩ := inRange_eq hin
        have hb := mem_M GR d (Fr m) n (b := (GPowX.mP d (at' (at' (Fr m) 272) 24),
          24 * GPowX.mN d (at' (at' (Fr m) 272) 24))) (by simp)
        rw [e296] at hb
        exact blk_out hs hr hb hk' (by rw [he]; exact hq)
    exact (hr.links.keep hf hX fun _ => hl _).1
  · rw [fw hs hf (o := 440) (by decide) (by decide), w0_eq hs hf, hl]
    obtain ⟨h1, h2, h3, h4⟩ := hr.hints
    exact ⟨h1, h2, h3.of_kept hk, h4⟩

omit hk in
theorem dec_keep {x : MemW × S.G × AdvW} {tr : TrW} (hd : DecAt GR m d x tr) : DecAt GR m d' x tr := by
  have hM : MemFoot d d' (at' (Fr m) 272) := by
    have hc : VecAt d (at' (at' (Fr m) 272) 56) 8 := by rw [at_add]; exact hr.chains
    have he : VecAt d (at' (at' (Fr m) 272) 80) 8 := by rw [at_add]; exact hr.edges
    have hu : VecAt d (at' (at' (Fr m) 272) 104) 4 := by rw [at_add]; exact hr.unread
    exact ⟨fr_agree hs hf (by decide) (by decide),
      agree_mono (blk_agree hs hf hr (mem_M GR d (Fr m) n (b := vblk d (at' (Fr m) 272) 24) (by simp)))
        (vec_part hr.pages.vec),
      fun j hj => blk_agree hs hf hr (mem_page GR d (Fr m) n hj),
      blk_agree hs hf hr (mem_M GR d (Fr m) n (b := (GPowX.mP d (at' (at' (Fr m) 272) 24),
        24 * GPowX.mN d (at' (at' (Fr m) 272) 24))) (by simp)),
      agree_mono (blk_agree hs hf hr (mem_M GR d (Fr m) n (b := vblk d (at' (at' (Fr m) 272) 56) 8) (by simp)))
        (vec_part hc),
      agree_mono (blk_agree hs hf hr (mem_M GR d (Fr m) n (b := vblk d (at' (at' (Fr m) 272) 80) 8) (by simp)))
        (vec_part he),
      agree_mono (blk_agree hs hf hr (mem_M GR d (Fr m) n (b := vblk d (at' (at' (Fr m) 272) 104) 4) (by simp)))
        (vec_part hu)⟩
  refine ⟨by rw [memOf_congr hM]; exact hd.1, by rw [(g_keep hs hr hf).1]; exact hd.2.1, ?_, ?_⟩
  · rw [advOf_congr (fr_agree hs hf (o := 912) (n := 48) (by decide) (by decide))
      (agree_mono (blk_agree hs hf hr (mem_O GR d (Fr m) n (b := vblk d (at' (Fr m) 912) 8) (by simp)))
        (vec_part hr.next))]
    exact hd.2.2.1
  · have hb : VecAt d (at' (at' (Fr m) 736) 144) 4 := by rw [at_add]; exact hr.bc
    rw [trOf_congr (fr_agree hs hf (o := 736) (n := 168) (by decide) (by decide)) (fun t ht => by
        have hv : VecAt d (at' (at' (Fr m) 736) (24 * t)) 4 := by rw [at_add]; exact hr.rows t ht
        have hm := mem_row GR d (Fr m) n ht
        rw [← at_add] at hm
        exact agree_mono (blk_agree hs hf hr hm) (vec_part hv))
      (by
        have hm := mem_O GR d (Fr m) n (b := vblk d (at' (Fr m) 880) 4) (by simp)
        rw [show at' (Fr m) 880 = at' (at' (Fr m) 736) 144 from (at_add _ 736 144).symm] at hm
        exact agree_mono (blk_agree hs hf hr hm) (vec_part hb))]
    exact hd.2.2.2

end

omit [AllocModel] in
/-- The words of `ws` miss the scratch ranges. -/
theorem ws_ok (m : MachineData) : ∀ p ∈ ws m, p.1 + 8 ≤ 1744 ∧ avoid p.1 8 = true := by
  have h : ∀ o ∈ (ws m).map Prod.fst, o + 8 ≤ 1744 ∧ avoid o 8 = true := by
    show ∀ o ∈ [1688, 1696, 1704, 1712, 1720, 1728, 1736], o + 8 ≤ 1744 ∧ avoid o 8 = true
    decide
  exact fun p hp => h p.1 (List.mem_map_of_mem hp)

/-- **`Body` and the decoded structures through a change confined to the frame's scratch bytes**, data memory kept,
DF and RSP unchanged. -/
theorem keep_scr {S : Sem} {GR : GRep S} {m : MachineData} {st st' : MachineState} {x : MemW × S.G × AdvW}
    {tr : TrW} (bd : Body GR m st) (hd : DecAt GR m st.data.dmem x tr)
    (hf : SameOutside st.data.dmem st'.data.dmem (Scr m)) (hk : Kept st.data.dmem st'.data.dmem)
    (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = rspOf st.data) :
    Body GR m st' ∧ DecAt GR m st'.data.dmem x tr := by
  have hs := bd.stk
  refine ⟨⟨hs, hrsp.trans bd.rsp, bd.cf.keep hf (fun p hp _ hi => fr_out hs (ws_ok m p hp).1 (ws_ok m p hp).2 hi)
    hdf hk, fun q hq hb hq' => (hf q fun h => hq (scr_win hs h)).trans (bd.keep q hq hb hq'),
    rep_keep hs bd.rep hf hk, bd.pos, bd.hlen, by rw [fw hs hf (by decide) (by decide)]; exact bd.w24,
    by rw [fw hs hf (by decide) (by decide)]; exact bd.w32, by rw [fu hs hf (by decide) (by decide)]; exact bd.w40,
    by rw [fw hs hf (by decide) (by decide)]; exact bd.w496, bd.prog, fun pc hpc => ?_, bd.al⟩,
    dec_keep hs bd.rep hf hd⟩
  have ht := blk_agree hs hf bd.rep (mem_O GR _ (Fr m) _ (b := (word st.data.dmem (Fr m), 16 * (ctx m).nops))
    (by simp))
  rw [w0_eq hs hf, ht.at (o := 16 * pc) (by omega), ht.at (o := 16 * pc + 8) (by omega)]
  exact bd.tbl pc hpc

end

end X86.Pilot.ExecScalarsKeep
