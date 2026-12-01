module

public import X86.Pilot.NewCall0CTf

/-!
# `New_call`: the summary in the frame, the point's copy

`GS`: `gen_verify`'s start, the replay's summary stored at frame 336..400 (the rows' vector at 336 with its block's
words, the point's vector at 360 with its elements, `log_memory` and the rate at 384 and 392), the point's pointer
also at 56, `log_memory` at 64, the rows' block in RBX. `NV`: the point's copy at frame 1232 (capacity at least the
point's length, its first `j` elements the point's). Both through writes missing them (`GS.keep`, `NV.keep`).
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

/-- **A vector's header in the frame** at `o` without its blocks' apartness: length `n`, at most the capacity
(`16 cap` below `2 ^ 63`), a nonzero capacity's block fresh since the head and nonzero. -/
structure VG (m : MachineData) (d0 : DataMem) (o n : Nat) (d : DataMem) : Prop where
  len : lenAt d (vA m o) = n
  le : n ≤ capAt d (vA m o)
  cap : capAt d (vA m o) * 16 < 2 ^ 63
  blk : capAt d (vA m o) ≠ 0 → FB d0 d (ptrAt d (vA m o)) (capAt d (vA m o) * 16)
  nz : capAt d (vA m o) ≠ 0 → ptrAt d (vA m o) ≠ 0

/-- **The point's copy** at frame 1232: capacity at least the point's length (`16 cap` below `2 ^ 63`), a nonzero
capacity's block fresh since the head, nonzero, apart from the point's and the rows' blocks, its first `j` elements
the point's. -/
structure NV (m : MachineData) (d0 : DataMem) (pt : List E) (j : Nat) (d : DataMem) : Prop where
  le : pt.length ≤ capAt d (vA m 1232)
  cap : capAt d (vA m 1232) * 16 < 2 ^ 63
  blk : capAt d (vA m 1232) ≠ 0 → FB d0 d (ptrAt d (vA m 1232)) (capAt d (vA m 1232) * 16)
  nz : capAt d (vA m 1232) ≠ 0 → ptrAt d (vA m 1232) ≠ 0
  apP : capAt d (vA m 1232) ≠ 0 → capAt d (vA m 360) ≠ 0 →
    Apart (ptrAt d (vA m 1232)) (capAt d (vA m 1232) * 16) (ptrAt d (vA m 360)) (capAt d (vA m 360) * 16)
  apR : capAt d (vA m 1232) ≠ 0 → Apart (ptrAt d (vA m 1232)) (capAt d (vA m 1232) * 16) (word d (vA m 344)) 48
  el : elems d (ptrAt d (vA m 1232)) 2 j = ews (pt.take j)

/-- What a write must miss to keep `GS`: frame 56..72 and 336..400, the point's and the rows' blocks. -/
def GSok (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  ¬((R m).toNat + 40 ≤ q.toNat ∧ q.toNat < (R m).toNat + 48 ∨ (R m).toNat + 56 ≤ q.toNat ∧
    q.toNat < (R m).toNat + 72) ∧
    ¬((R m).toNat + 336 ≤ q.toNat ∧ q.toNat < (R m).toNat + 400) ∧
    (capAt d (vA m 360) ≠ 0 → ¬InRange (ptrAt d (vA m 360)) (capAt d (vA m 360) * 16) q) ∧
    ¬InRange (word d (vA m 344)) 48 q

/-- What a write must miss to keep `NV`: frame 336..400 and 1232..1256, the copy's block. -/
def NVok (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  ¬((R m).toNat + 336 ≤ q.toNat ∧ q.toNat < (R m).toNat + 400) ∧
    ¬((R m).toNat + 1232 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1256) ∧
    (capAt d (vA m 1232) ≠ 0 → ¬InRange (ptrAt d (vA m 1232)) (capAt d (vA m 1232) * 16) q)

variable {m : MachineData} {i : Nat} {d0 : DataMem}

omit [AllocModel] in
theorem vA_add (m : MachineData) (o k : Nat) : vA m o + BitVec.ofNat 64 k = vA m (o + k) := by
  unfold vA
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A frame word through writes missing it. -/
theorem fw_keep (hpre : Pre m) {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) {o : Nat}
    (ho : o + 8 ≤ 3392) (hY : ∀ q, Y q → ¬((R m).toNat + o ≤ q.toNat ∧ q.toNat < (R m).toNat + o + 8)) :
    word d' (vA m o) = word d (vA m o) :=
  Cfg.keepW hf (by
    obtain ⟨g0, -, -, g3, -, -, g6⟩ := geo hpre
    unfold vA
    rw [r_off hpre (by omega)]
    omega) fun q hq => by
    have := hY q hq
    unfold vA
    rw [r_off hpre (by omega)]
    omega

omit [AllocModel] in
/-- A header's capacity, pointer, length through equal words. -/
theorem hdr_eq {d d' : DataMem} {o o' : Nat} (h0 : word d' (vA m o') = word d (vA m o))
    (h8 : word d' (vA m (o' + 8)) = word d (vA m (o + 8))) (h16 : word d' (vA m (o' + 16)) = word d (vA m (o + 16))) :
    capAt d' (vA m o') = capAt d (vA m o) ∧ ptrAt d' (vA m o') = ptrAt d (vA m o) ∧
      lenAt d' (vA m o') = lenAt d (vA m o) := by
  unfold capAt ptrAt lenAt
  rw [vA_add, vA_add, vA_add, vA_add, h0, h8, h16]
  exact ⟨rfl, rfl, rfl⟩

/-- **`VG` through a header copied and its block kept**. -/
theorem VG.copy {o o' n : Nat} {d d' : DataMem} (h : VG m d0 o n d) (hc : capAt d' (vA m o') = capAt d (vA m o))
    (hp : ptrAt d' (vA m o') = ptrAt d (vA m o)) (hl : lenAt d' (vA m o') = lenAt d (vA m o)) (hk : Kept d d')
    (hlv : capAt d (vA m o) ≠ 0 → live d' (ptrAt d (vA m o)) = live d (ptrAt d (vA m o))) : VG m d0 o' n d' := by
  refine ⟨by rw [hl]; exact h.len, by rw [hc]; exact h.le, by rw [hc]; exact h.cap, fun h0 => ?_, fun h0 => ?_⟩
  · rw [hc] at h0 ⊢
    rw [hp]
    exact (h.blk h0).keep hk (hlv h0)
  · rw [hc] at h0
    rw [hp]
    exact h.nz h0

theorem VH.toG {o n : Nat} {st : MachineState} (h : VH m d0 o n st) : VG m d0 o n st.data.dmem :=
  ⟨h.len, h.le, h.cap, h.blk, h.nz⟩

/-- **`NV` through writes missing it**. -/
theorem NV.keep (hpre : Pre m) {pt : List E} {j : Nat} {d d' : DataMem} (h : NV m d0 pt j d) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hY : ∀ q, Y q → NVok m d q) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) : NV m d0 pt j d' := by
  have kw : ∀ o, (336 ≤ o ∧ o + 8 ≤ 400 ∨ 1232 ≤ o ∧ o + 8 ≤ 1256) → word d' (vA m o) = word d (vA m o) :=
    fun o ho => fw_keep hpre hf (by omega) fun q hq => by
      have h1 := (hY q hq).1
      have h2 := (hY q hq).2.1
      omega
  obtain ⟨hc, hp, -⟩ := hdr_eq (m := m) (d := d) (d' := d') (o := 1232) (o' := 1232)
    (kw 1232 (by decide)) (kw 1240 (by decide)) (kw 1248 (by decide))
  obtain ⟨hc', hp', -⟩ := hdr_eq (m := m) (d := d) (d' := d') (o := 360) (o' := 360)
    (kw 360 (by decide)) (kw 368 (by decide)) (kw 376 (by decide))
  have h344 := kw 344 (by decide)
  refine ⟨by rw [hc]; exact h.le, by rw [hc]; exact h.cap, fun h0 => ?_, fun h0 => ?_, fun h0 h1 => ?_,
    fun h0 => ?_, ?_⟩
  · rw [hc] at h0 ⊢
    rw [hp]
    exact (h.blk h0).keep hk (hlv _ (fb_base (h.blk h0)))
  · rw [hc] at h0
    rw [hp]
    exact h.nz h0
  · rw [hc] at h0 ⊢
    rw [hc'] at h1 ⊢
    rw [hp, hp']
    exact h.apP h0 h1
  · rw [hc] at h0 ⊢
    rw [hp, h344]
    exact h.apR h0
  · rw [hp, elems_keep hf fun t ht hq => ?_]
    · exact h.el
    · by_cases h0 : capAt d (vA m 1232) = 0
      · have hj : j ≤ pt.length ∨ pt.length < j := by omega
        have hel := h.el
        have hj0 : j = 0 := by
          rcases hj with hj | hj
          · have := h.le
            omega
          · refine Classical.byContradiction fun hne => ?_
            have hl := congrArg List.length hel
            simp only [elems, ews, List.length_map, List.length_range, List.length_take] at hl
            omega
        subst hj0
        omega
      · have hnw := (h.blk h0).nw
        unfold NoWrap at hnw
        have hjl : j ≤ capAt d (vA m 1232) := by
          have hl := congrArg List.length h.el
          simp only [elems, ews, List.length_map, List.length_range, List.length_take] at hl
          have := h.le
          omega
        refine (hY _ hq).2.2 h0 ?_
        rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
        omega

variable [XHostV]

/-- **The summary in the frame** with the point `pt`: the replay's result, the rows' vector (capacity and length
6, its block's words the announced rows) and the point's (its elements, its block apart from the rows'), `log_memory`
and the rate at 384 and 392; the point's pointer also at 56, `log_memory` at 64, the rows' block in RBX. -/
structure GS (m : MachineData) (i : Nat) (d0 : DataMem) (pt : List E) (st : MachineState) : Prop where
  rp : rpl (cIn m i) (s0 m i) = some (smOf m i pt)
  vg : VG m d0 360 pt.length st.data.dmem
  el : elems st.data.dmem (ptrAt st.data.dmem (vA m 360)) 2 pt.length = ews pt
  apR : capAt st.data.dmem (vA m 360) ≠ 0 →
    Apart (ptrAt st.data.dmem (vA m 360)) (capAt st.data.dmem (vA m 360) * 16) (word st.data.dmem (vA m 344)) 48
  w336 : word st.data.dmem (vA m 336) = BitVec.ofNat 64 6
  w352 : word st.data.dmem (vA m 352) = BitVec.ofNat 64 6
  rw : ∀ k < 6, word st.data.dmem (word st.data.dmem (vA m 344) + BitVec.ofNat 64 (8 * k)) = RVKc.c0 (cIn m i).z (k + 1)
  blk : FB d0 st.data.dmem (word st.data.dmem (vA m 344)) 48
  w384 : word st.data.dmem (vA m 384) = RVKc.c0 (cIn m i).z 0
  w392 : word st.data.dmem (vA m 392) = RVKc.c0 (cIn m i).z 7
  w56 : word st.data.dmem (vA m 56) = word st.data.dmem (vA m 368)
  w64 : word st.data.dmem (vA m 64) = RVKc.c0 (cIn m i).z 0
  rbx : st.data.regs.get64 .rbx = word st.data.dmem (vA m 344)
  w40 : word st.data.dmem (vA m 40) = chA m i

/-- **`GS` through writes missing it**, the same RBX. -/
theorem GS.keep (hpre : Pre m) {pt : List E} {st st' : MachineState} (h : GS m i d0 pt st) {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem Y) (hY : ∀ q, Y q → GSok m st.data.dmem q)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : GS m i d0 pt st' := by
  have kw : ∀ o, (40 ≤ o ∧ o + 8 ≤ 48 ∨ 56 ≤ o ∧ o + 8 ≤ 72 ∨ 336 ≤ o ∧ o + 8 ≤ 400) →
      word st'.data.dmem (vA m o) = word st.data.dmem (vA m o) := fun o ho =>
    fw_keep hpre hf (by omega) fun q hq => by
      have h1 := (hY q hq).1
      have h2 := (hY q hq).2.1
      omega
  obtain ⟨hc, hp, hl⟩ := hdr_eq (m := m) (d := st.data.dmem) (d' := st'.data.dmem) (o := 360) (o' := 360)
    (kw 360 (by decide)) (kw 368 (by decide)) (kw 376 (by decide))
  have h344 := kw 344 (by decide)
  have kb : ∀ {p : BitVec 64} {N : Nat}, FB d0 st.data.dmem p N → (∀ q, Y q → ¬InRange p N q) → ∀ o, o + 8 ≤ N →
      word st'.data.dmem (p + BitVec.ofNat 64 o) = word st.data.dmem (p + BitVec.ofNat 64 o) := by
    intro p N hF hp o ho
    have hnw := hF.nw
    unfold NoWrap at hnw
    refine Cfg.keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
    have hn := hp q hq
    rw [toNat_add_ofNat _ _ (by omega)]
    refine Classical.byContradiction fun hc => hn ?_
    rw [inRange_iff hnw]
    omega
  refine ⟨h.rp, h.vg.copy hc hp hl hk fun h0 => hlv _ (fb_base (h.vg.blk h0)), ?_, fun h0 => ?_,
    (kw 336 (by decide)).trans h.w336, (kw 352 (by decide)).trans h.w352, fun k hk => ?_,
    by rw [h344]; exact h.blk.keep hk (hlv _ (fb_base h.blk)), (kw 384 (by decide)).trans h.w384,
    (kw 392 (by decide)).trans h.w392, (kw 56 (by decide)).trans (h.w56.trans (kw 368 (by decide)).symm),
    (kw 64 (by decide)).trans h.w64, hbx.trans (h.rbx.trans h344.symm), (kw 40 (by decide)).trans h.w40⟩
  · rw [hp, elems_keep hf fun j hj hq => ?_]
    · exact h.el
    · have hle := h.vg.le
      have h0 : capAt st.data.dmem (vA m 360) ≠ 0 := by
        intro e
        rw [e] at hle
        have : pt.length = 0 := by omega
        rw [this] at hj
        omega
      have hnw := (h.vg.blk h0).nw
      unfold NoWrap at hnw
      refine (hY _ hq).2.2.1 h0 ?_
      rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
      omega
  · rw [hc] at h0 ⊢
    rw [hp, h344]
    exact h.apR h0
  · rw [h344, kb h.blk (fun q hq => (hY q hq).2.2.2) (8 * k) (by omega)]
    exact h.rw k hk

end

end X86.Pilot.NewCall0CCuts
