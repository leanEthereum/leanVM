module

public import X86.Pilot.NewCall0CSw
public import X86.Pilot.TmDefs

/-!
# `New_call`: the state back from `layout_of`

`CV`: the point's copy once its header at frame 1232 is overwritten by the layout (capacity `c`, kept in R15, pointer
at frame 96, length at frame 88), as `NV` with all elements; `NV.toCV` at 1932, `CV.keep` through writes missing it.
`LoIn`: the machine at `layout_of`'s call: the result at frame 1232, `log_bytecode` the child's `kbc`, `log_memory`
the announced one, the rows at frame 480 the announced ones, the image loaded, the head's data memory kept. `LoX`:
what later code may write while the layout stays as `layout_of` returned it. `TmIn`: the machine at `try_map`'s call.
`GM`: `GS` without RBX. `MB`: the summary's and the copy's blocks data memory at `try_map`'s call.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

/-- **The point's copy** with capacity `c`, its pointer at frame 96 and length at frame 88: `c` at least the point's
length (`16 c` below `2 ^ 63`), a nonzero capacity's block fresh since the head, nonzero, apart from the point's and the
rows' blocks, its elements the point's. -/
structure CV (m : MachineData) (d0 : DataMem) (pt : List E) (c : Nat) (d : DataMem) : Prop where
  len : word d (vA m 88) = BitVec.ofNat 64 pt.length
  le : pt.length ≤ c
  cap : c * 16 < 2 ^ 63
  blk : c ≠ 0 → FB d0 d (word d (vA m 96)) (c * 16)
  nz : c ≠ 0 → word d (vA m 96) ≠ 0
  apP : c ≠ 0 → capAt d (vA m 360) ≠ 0 →
    Apart (word d (vA m 96)) (c * 16) (ptrAt d (vA m 360)) (capAt d (vA m 360) * 16)
  apR : c ≠ 0 → Apart (word d (vA m 96)) (c * 16) (word d (vA m 344)) 48
  el : elems d (word d (vA m 96)) 2 pt.length = ews pt

/-- What a write must miss to keep `CV`: frame 88..104 and 336..400, the copy's block. -/
def CVok (m : MachineData) (c : Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  ¬((R m).toNat + 88 ≤ q.toNat ∧ q.toNat < (R m).toNat + 104) ∧
    ¬((R m).toNat + 336 ≤ q.toNat ∧ q.toNat < (R m).toNat + 400) ∧
    (c ≠ 0 → ¬InRange (word d (vA m 96)) (c * 16) q)

variable {m : MachineData} {d0 : DataMem}

/-- **`NV` with every element is `CV`** given the copy's length and pointer at frame 88 and 96. -/
theorem NV.toCV {pt : List E} {d : DataMem} (h : NV m d0 pt pt.length d)
    (h88 : word d (vA m 88) = BitVec.ofNat 64 pt.length) (h96 : word d (vA m 96) = ptrAt d (vA m 1232)) :
    CV m d0 pt (capAt d (vA m 1232)) d := by
  refine ⟨h88, h.le, h.cap, fun h0 => ?_, fun h0 => ?_, fun h0 h1 => ?_, fun h0 => ?_, ?_⟩
  · rw [h96]; exact h.blk h0
  · rw [h96]; exact h.nz h0
  · rw [h96]; exact h.apP h0 h1
  · rw [h96]; exact h.apR h0
  · rw [h96, h.el, List.take_length]

/-- **`CV` through writes missing it**. -/
theorem CV.keep (hpre : Pre m) {pt : List E} {c : Nat} {d d' : DataMem} (h : CV m d0 pt c d)
    {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) (hY : ∀ q, Y q → CVok m c d q) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) : CV m d0 pt c d' := by
  have kw : ∀ o, (88 ≤ o ∧ o + 8 ≤ 104 ∨ 336 ≤ o ∧ o + 8 ≤ 400) → word d' (vA m o) = word d (vA m o) :=
    fun o ho => fw_keep hpre hf (by omega) fun q hq => by
      have h1 := (hY q hq).1
      have h2 := (hY q hq).2.1
      omega
  obtain ⟨hc', hp', -⟩ := hdr_eq (m := m) (d := d) (d' := d') (o := 360) (o' := 360)
    (kw 360 (by decide)) (kw 368 (by decide)) (kw 376 (by decide))
  have h96 := kw 96 (by decide)
  have h344 := kw 344 (by decide)
  refine ⟨(kw 88 (by decide)).trans h.len, h.le, h.cap, fun h0 => ?_, fun h0 => ?_, fun h0 h1 => ?_,
    fun h0 => ?_, ?_⟩
  · rw [h96]
    exact (h.blk h0).keep hk (hlv _ (fb_base (h.blk h0)))
  · rw [h96]
    exact h.nz h0
  · rw [hc'] at h1 ⊢
    rw [h96, hp']
    exact h.apP h0 h1
  · rw [h96, h344]
    exact h.apR h0
  · rw [h96, elems_keep hf fun t ht hq => ?_]
    · exact h.el
    · have h0 : c ≠ 0 := by
        have := h.le
        omega
      have hnw := (h.blk h0).nw
      unfold NoWrap at hnw
      refine (hY _ hq).2.2 h0 ?_
      rw [inRange_iff hnw, toNat_add_ofNat _ _ (by have := h.le; omega)]
      have := h.le
      omega

/-- What later code may write while the layout stays as `layout_of` returned it (memory `d1`): the stack window but
the result's 208 bytes at frame 1232, the registry, bytes not data memory in `d1`. -/
def LoX (m : MachineData) (d1 : DataMem) (q : BitVec 64) : Prop :=
  ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 1232) ∨
    ((R m).toNat + 1440 ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392) ∨ InRange base size q ∨ d1.get? q = none

/-- **The machine at `try_map`'s call**: the result at frame 2256, the array of the layout's three `Vec<Block>`s'
slices (pointer, length) at frame 1184, memory as at `layout_of`'s return (`d1`) off `LoX`. -/
structure TmIn (m : MachineData) (d1 : DataMem) (m2 : MachineData) : Prop where
  out : TryMap.outOf m2 = vA m 2256
  arr : TryMap.arrOf m2 = vA m 1184
  bp : ∀ t < 3, TryMap.bpT m2 t = ptrAt d1 (vA m (1232 + 24 * t))
  n : ∀ t < 3, TryMap.nW m2 t = word d1 (vA m (1232 + 24 * t + 16))
  k : SameOutside d1 m2.dmem (LoX m d1)

/-- The summary's and the copy's blocks data memory at `try_map`'s call `m2` (so apart from its new blocks). -/
structure MB (m : MachineData) (c : Nat) (m2 : MachineData) (d : DataMem) : Prop where
  p : capAt d (vA m 360) ≠ 0 → Mapped m2.dmem (ptrAt d (vA m 360)) (capAt d (vA m 360) * 16)
  r : Mapped m2.dmem (word d (vA m 344)) 48
  c : c ≠ 0 → Mapped m2.dmem (word d (vA m 96)) (c * 16)

variable [XHostV]

/-- **The machine at `layout_of`'s call**: the result at frame 1232, `log_bytecode` the child's `kbc`, `log_memory`
the announced one, the rows at frame 480 the announced ones, the image loaded, the head's data memory kept. -/
structure LoIn (m : MachineData) (i : Nat) (d0 : DataMem) (m1 : MachineData) : Prop where
  out : LayoutOf.outOf m1 = vA m 1232
  lb : LayoutOf.lbOf m1 = kbcOf m
  lm : LayoutOf.lmOf m1 = RVKc.c0 (cIn m i).z 0
  rows : LayoutOf.rowsP m1 = vA m 480
  rw : ∀ t < 6, LayoutOf.rowW m1 t = RVKc.c0 (cIn m i).z (t + 1)
  img : Loaded X86.Code.image m1.dmem
  kp : Kept d0 m1.dmem


/-- **`GS` without RBX** (`try_map`'s walk moves the layout's `push` pointer into RBX): the summary in memory `d`. -/
structure GM (m : MachineData) (i : Nat) (d0 : DataMem) (pt : List E) (d : DataMem) : Prop where
  rp : rpl (cIn m i) (s0 m i) = some (smOf m i pt)
  vg : VG m d0 360 pt.length d
  el : elems d (ptrAt d (vA m 360)) 2 pt.length = ews pt
  apR : capAt d (vA m 360) ≠ 0 → Apart (ptrAt d (vA m 360)) (capAt d (vA m 360) * 16) (word d (vA m 344)) 48
  w336 : word d (vA m 336) = BitVec.ofNat 64 6
  w352 : word d (vA m 352) = BitVec.ofNat 64 6
  rw : ∀ k < 6, word d (word d (vA m 344) + BitVec.ofNat 64 (8 * k)) = RVKc.c0 (cIn m i).z (k + 1)
  blk : FB d0 d (word d (vA m 344)) 48
  w384 : word d (vA m 384) = RVKc.c0 (cIn m i).z 0
  w392 : word d (vA m 392) = RVKc.c0 (cIn m i).z 7
  w56 : word d (vA m 56) = word d (vA m 368)
  w64 : word d (vA m 64) = RVKc.c0 (cIn m i).z 0
  w40 : word d (vA m 40) = chA m i

variable {i : Nat}

theorem GS.toM {pt : List E} {st : MachineState} (h : GS m i d0 pt st) : GM m i d0 pt st.data.dmem :=
  ⟨h.rp, h.vg, h.el, h.apR, h.w336, h.w352, h.rw, h.blk, h.w384, h.w392, h.w56, h.w64, h.w40⟩

/-- **`GM` through writes missing it**. -/
theorem GM.keep (hpre : Pre m) {pt : List E} {d d' : DataMem} (h : GM m i d0 pt d) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hY : ∀ q, Y q → GSok m d q) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) : GM m i d0 pt d' := by
  have kw : ∀ o, (40 ≤ o ∧ o + 8 ≤ 48 ∨ 56 ≤ o ∧ o + 8 ≤ 72 ∨ 336 ≤ o ∧ o + 8 ≤ 400) →
      word d' (vA m o) = word d (vA m o) := fun o ho =>
    fw_keep hpre hf (by omega) fun q hq => by
      have h1 := (hY q hq).1
      have h2 := (hY q hq).2.1
      omega
  obtain ⟨hc, hp, hl⟩ := hdr_eq (m := m) (d := d) (d' := d') (o := 360) (o' := 360)
    (kw 360 (by decide)) (kw 368 (by decide)) (kw 376 (by decide))
  have h344 := kw 344 (by decide)
  have kb : ∀ {p : BitVec 64} {N : Nat}, FB d0 d p N → (∀ q, Y q → ¬InRange p N q) → ∀ o, o + 8 ≤ N →
      word d' (p + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) := by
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
    (kw 64 (by decide)).trans h.w64, (kw 40 (by decide)).trans h.w40⟩
  · rw [hp, elems_keep hf fun j hj hq => ?_]
    · exact h.el
    · have hle := h.vg.le
      have h0 : capAt d (vA m 360) ≠ 0 := by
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


omit [XHostV] in
/-- **`MB` through a change** missing frame 88..104 and 336..400. -/
theorem MB.keep (hpre : Pre m) {c : Nat} {m2 : MachineData} {d d' : DataMem} (h : MB m c m2 d)
    {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y)
    (hY : ∀ q, Y q → ¬((R m).toNat + 88 ≤ q.toNat ∧ q.toNat < (R m).toNat + 104) ∧
      ¬((R m).toNat + 336 ≤ q.toNat ∧ q.toNat < (R m).toNat + 400)) : MB m c m2 d' := by
  have kw : ∀ o, (88 ≤ o ∧ o + 8 ≤ 104 ∨ 336 ≤ o ∧ o + 8 ≤ 400) → word d' (vA m o) = word d (vA m o) :=
    fun o ho => fw_keep hpre hf (by omega) fun q hq => by
      have h1 := (hY q hq).1
      have h2 := (hY q hq).2
      omega
  have h360 := kw 360 (by decide)
  have h368 : ptrAt d' (vA m 360) = ptrAt d (vA m 360) := by
    unfold ptrAt
    rw [vA_add]
    exact kw 368 (by decide)
  refine ⟨fun hc => ?_, ?_, fun hc => ?_⟩
  · unfold capAt at hc ⊢
    rw [h360] at hc ⊢
    rw [h368]
    exact h.p hc
  · rw [kw 344 (by decide)]
    exact h.r
  · rw [kw 96 (by decide)]
    exact h.c hc
end

end X86.Pilot.NewCall0CCuts
