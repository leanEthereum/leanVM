module

public import X86.Pilot.SpecExtendDefs
public import X86.Pilot.GrowNNInlineKit
public import X86.Pilot.GrowNNOne4
public import X86.Spec.CallFrame
public import X86.Cfg.Tac2

/-!
# A `Vec<u8>` built in a frame through its calls

`ToBytes2Kit` over any frame. `Geo`: the caller's RSP at its calls is the entry RSP less `c`, the vector's header `h`
bytes above it. `Win`: the window (the callees' stack, the frame, the return address) data memory. `VecOk`: the frame's
vector holds `bs`, its buffer not data memory at the entry. `Mid`: the caller's words (`CallFrame` at `B`, every word
off the callees' window and the header: `WsOk`), the vector, every byte outside the window, the registry and the
bytes that were not data memory. `extCall`: a call to a `spec_extend` copy appends a slice's bytes; `growCall`: a call
to `grow_one` on a full vector leaves room; `VecOk.push`: a byte written at the end; `Mid.step`: `Mid` through a change
inside the callees' window, the header, the registry and bytes that were not data memory.
-/

namespace X86.Pilot.ByteVecKit

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit

@[expose] public section

/-- The frame: the caller's RSP at its calls is the entry RSP less `c`, the header `h` bytes above it. -/
structure Geo where
  c : Nat
  h : Nat

/-- Region 0's base, 16 below the caller's RSP at its calls (the callee's RSP is `B + 8`). -/
def B (G : Geo) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (G.c + 16)
/-- The vector's header. -/
def V (G : Geo) (m : MachineData) : BitVec 64 := B G m + BitVec.ofNat 64 (G.h + 16)

/-- `u64::to_le_bytes`. -/
def le8 (x : BitVec 64) : List UInt8 := (List.range 8).map (byteOf x)

/-- The caller's words: above the callees' window, off the header, below the return address's end. -/
def WsOk (G : Geo) (ws : List (Nat × BitVec 64)) : Prop :=
  ∀ p ∈ ws, 16 ≤ p.1 ∧ (p.1 + 8 ≤ G.h + 16 ∨ G.h + 40 ≤ p.1) ∧ p.1 + 8 ≤ G.c + 24

/-- `WsOk`'s offsets as a decision. -/
def wsCheck (G : Geo) (os : List Nat) : Bool :=
  os.all fun o => decide (16 ≤ o) && (decide (o + 8 ≤ G.h + 16) || decide (G.h + 40 ≤ o)) && decide (o + 8 ≤ G.c + 24)

theorem WsOk.of_check {G : Geo} {ws : List (Nat × BitVec 64)} (h : wsCheck G (ws.map Prod.fst) = true) :
    WsOk G ws := by
  intro p hp
  have := List.all_eq_true.mp h p.1 (List.mem_map_of_mem hp)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-! ## Bytes -/

theorem byteOf_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {t : Nat} (ht : t < 8) :
    byteOf (word d a) t = (d.get? (a + BitVec.ofNat 64 t)).getD 0 := by
  have hl := loadInt_of_get? d a 8 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) (fun i hi => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hy]
    rfl)
  have hlt := natOfBytes_lt ((List.range 8).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0)
  simp only [List.length_map, List.length_range, Nat.reduceMul] at hlt
  unfold word
  rw [hl, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast, byteOf_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, natOfBytes_div _ t (by simp only [List.length_map, List.length_range]; omega)]
  simp

theorem bytes8 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) : bytesOf d a 8 = le8 (word d a) := by
  unfold bytesOf le8
  exact List.map_congr_left fun i hi => (byteOf_word hm (List.mem_range.mp hi)).symm

theorem bytesOf_length (d : DataMem) (a : BitVec 64) (n : Nat) : (bytesOf d a n).length = n := by
  simp [bytesOf]

theorem bytesOf_append (d : DataMem) (a : BitVec 64) (x y : Nat) :
    bytesOf d a (x + y) = bytesOf d a x ++ bytesOf d (a + BitVec.ofNat 64 x) y := by
  simp only [bytesOf, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, BitVec.add_assoc, BitVec.ofNat_add]

theorem bytesOf_congr {d d' : DataMem} {R : BitVec 64 → Prop} (hf : SameOutside d d' R) {a : BitVec 64} {n : Nat}
    (hR : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : bytesOf d' a n = bytesOf d a n := by
  unfold bytesOf
  exact List.map_congr_left fun i hi => by rw [hf _ (hR i (List.mem_range.mp hi))]

/-- Sixteen bytes as two words. -/
theorem bytes16 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 16) :
    bytesOf d a 16 = le8 (word d a) ++ le8 (word d (a + BitVec.ofNat 64 8)) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, bytesOf_append, bytes8 (hm.mono (by decide)),
    bytes8 (hm.shift (o := 8) (by decide))]

/-- Thirty-two bytes as four words. -/
theorem bytes32 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 32) :
    bytesOf d a 32 = le8 (word d a) ++ le8 (word d (a + BitVec.ofNat 64 8)) ++
      le8 (word d (a + BitVec.ofNat 64 16)) ++ le8 (word d (a + BitVec.ofNat 64 24)) := by
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, bytesOf_append, bytesOf_append, bytesOf_append]
  simp only [← add_ofNat_add, Nat.reduceAdd, List.append_assoc]
  rw [bytes8 (hm.mono (by decide)), bytes8 (hm.shift (o := 8) (by decide)), bytes8 (hm.shift (o := 16) (by decide)),
    bytes8 (hm.shift (o := 24) (by decide))]

/-! ## Buffers that were not data memory -/

theorem of_inRange {p x : BitVec 64} {n : Nat} (h : InRange p n x) : ∃ j < n, x = p + BitVec.ofNat 64 j :=
  ⟨(x - p).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem fresh_not {d : DataMem} {p x : BitVec 64} {n : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hx : (d.get? x).isSome) : ¬InRange p n x := fun h => by
  obtain ⟨j, hj, rfl⟩ := of_inRange h
  rw [hf j hj] at hx
  exact absurd hx (by decide)

theorem none_of_in {d : DataMem} {p x : BitVec 64} {n : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (h : InRange p n x) : d.get? x = none := by
  obtain ⟨j, hj, rfl⟩ := of_inRange h
  exact hf j hj

theorem apart_out {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hn : 0 < n) (hn' : 0 < n')
    (h : ∀ i < n', ¬InRange a n (b + BitVec.ofNat 64 i)) : Apart a n b n' := by
  unfold NoWrap at ha
  unfold Apart
  by_cases h1 : a.toNat + n ≤ b.toNat
  · exact .inl h1
  by_cases h2 : b.toNat + n' ≤ a.toNat
  · exact .inr h2
  exfalso
  by_cases hab : a.toNat ≤ b.toNat
  · have := h 0 hn'
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)] at this
    omega
  · have := h (a.toNat - b.toNat) (by omega)
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)] at this
    omega

theorem fresh_apart {d : DataMem} {p a : BitVec 64} {n k : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hp : NoWrap p n) (hm : Mapped d a k) (hn : 0 < n) (hk : 0 < k) : Apart p n a k :=
  apart_out hp hn hk fun i hi => fresh_not hf (hm i hi)

theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hq : d.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

section
variable [AllocModel]

/-- The window: the callees' stack, region 0 and the return address end at the entry RSP plus 8. -/
def Wc (G : Geo) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + G.c + 256)

/-- **The window**: data memory, not wrapping, apart from the registry; the stack aligned as at a call, the frame's
calls aligned, the header inside the frame; DF clear. -/
structure Win (G : Geo) (m : MachineData) : Prop where
  c8 : G.c % 16 = 8
  hc : G.h + 24 ≤ G.c
  sp : stack + G.c + 256 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (Wc G m) (stack + G.c + 264)
  wNw : NoWrap (Wc G m) (stack + G.c + 264)
  wG : Apart (Wc G m) (stack + G.c + 264) base size
  df : m.df = false

/-- What may change before the return: the stack below the return address, the registry, the bytes that were not
data memory at the entry. -/
def Xf (G : Geo) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (Wc G m) (stack + G.c + 256) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- What the callees and the pushes change: the callees' window (up to the caller's RSP), the header, the registry,
bytes that were not data memory. -/
def Xc (G : Geo) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (Wc G m) (stack + 256) q ∨ InRange (V G m) 24 q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- **The frame's vector holds `bs`**: its header (`Hdr`, the callees' window apart), its length and bytes, its buffer
not data memory at the entry. -/
structure VecOk (G : Geo) (m : MachineData) (d : DataMem) (bs : List UInt8) : Prop where
  hdr : Hdr 1 d (V G m) (Wc G m) (stack + 256)
  len : lenW d (V G m) = bs.length
  bytes : bytesOf d (ptrW d (V G m)) bs.length = bs
  fresh : ∀ i < capW d (V G m), m.dmem.get? (ptrW d (V G m) + BitVec.ofNat 64 i) = none

/-- **What every cut keeps**: the caller's words, the vector holding `bs`, every byte outside `Xf`. -/
structure Mid (G : Geo) (ws : List (Nat × BitVec 64)) (m : MachineData) (bs : List UInt8) (d : MachineData) :
    Prop where
  cf : CallFrame m (B G m) ws d
  vec : VecOk G m d.dmem bs
  fr : SameOutside m.dmem d.dmem (Xf G m)

/-- The numbers of the stack. -/
theorem geo {G : Geo} {m : MachineData} (h : Win G m) :
    (Wc G m).toNat = (rspOf m).toNat - (stack + G.c + 256) ∧ (B G m).toNat = (rspOf m).toNat - (G.c + 16) ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ (B G m).toNat % 16 = 0 := by
  have h0 := h.sp
  have h1 := h.wNw
  have h2 := h.al
  have h3 := h.c8
  unfold NoWrap at h1
  have e1 : (Wc G m).toNat = (rspOf m).toNat - (stack + G.c + 256) := toNat_below h0
  have e2 : (B G m).toNat = (rspOf m).toNat - (G.c + 16) := toNat_below (by omega)
  exact ⟨e1, e2, by omega, by omega⟩

/-- A part of region 0 as a number. -/
theorem bN {G : Geo} {m : MachineData} (h : Win G m) {o : Nat} (ho : o < G.c + 24) :
    (B G m + BitVec.ofNat 64 o).toNat = (B G m).toNat + o := by
  obtain ⟨-, e, hE, -⟩ := geo h
  have := h.sp
  exact toNat_add_ofNat _ _ (by omega)

/-- Region 0 in the window: data memory, not wrapping, apart from the registry. -/
theorem frame_ok {G : Geo} {m : MachineData} (h : Win G m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B G m) (G.c + 24) ∧ NoWrap (B G m) (G.c + 24) ∧ Apart (B G m) (G.c + 24) base size := by
  obtain ⟨hW, hB, hE, -⟩ := geo h
  have h0 := h.sp
  have g := h.wG
  unfold Apart at g
  obtain ⟨hm, hn⟩ := part_ok h.wMap h.wNw hk (b := B G m) (n := G.c + 24) (by omega) (by omega)
  exact ⟨hm, hn, by unfold Apart; omega⟩

/-- The header's place. -/
theorem vN {G : Geo} {m : MachineData} (h : Win G m) : (V G m).toNat = (B G m).toNat + G.h + 16 := by
  have := h.hc
  unfold V
  rw [bN h (by omega)]
  omega

/-- The header in the window: data memory at the entry, not wrapping. -/
theorem hdr_mapped {G : Geo} {m : MachineData} (h : Win G m) : Mapped m.dmem (V G m) 24 := by
  obtain ⟨fM, -, -⟩ := frame_ok h (Kept.refl m.dmem)
  have := h.hc
  exact fM.shift (o := G.h + 16) (by omega)

/-- A window byte as a number. -/
theorem winR {G : Geo} {m : MachineData} (h : Win G m) {q : BitVec 64} :
    InRange (Wc G m) (stack + G.c + 256) q ↔
      (Wc G m).toNat ≤ q.toNat ∧ q.toNat < (Wc G m).toNat + stack + G.c + 256 := by
  rw [inRange_iff (h.wNw.mono (by omega))]
  omega

/-- A header byte as a number. -/
theorem hdrR {G : Geo} {m : MachineData} (h : Win G m) {q : BitVec 64} :
    InRange (V G m) 24 q ↔ (V G m).toNat ≤ q.toNat ∧ q.toNat < (V G m).toNat + 24 := by
  obtain ⟨hW, hB, hE, -⟩ := geo h
  have e := vN h
  have := h.hc
  have := h.sp
  rw [inRange_iff (by omega)]

/-- The frame's words miss `Xc`. -/
theorem ws_not {G : Geo} {m : MachineData} {ws : List (Nat × BitVec 64)} (h : Win G m) (hws : WsOk G ws) :
    ∀ p ∈ ws, ∀ j < 8, ¬Xc G m (B G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj hx
  obtain ⟨hW, hB, hE, -⟩ := geo h
  obtain ⟨fM, fN, fG⟩ := frame_ok h (Kept.refl m.dmem)
  obtain ⟨ho1, ho2, ho3⟩ := hws p hp
  have e := vN h
  have hc := h.hc
  have h0 := h.sp
  have ha : (B G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B G m).toNat + p.1 + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have b0 := base_nw (self := ‹AllocModel›)
  have g := fG
  unfold NoWrap at b0 fN
  unfold Apart at g
  rcases hx with hx | hx | hx | hx
  · rw [inRange_iff (h.wNw.mono (by omega)), ha] at hx
    omega
  · rw [hdrR h, ha] at hx
    omega
  · rw [inRange_iff b0, ha] at hx
    omega
  · have := fM (p.1 + j) (by omega)
    rw [← add_ofNat_add] at hx
    rw [hx] at this
    exact absurd this (by decide)

theorem xc_xf {G : Geo} {m : MachineData} (h : Win G m) {q : BitVec 64} (hq : Xc G m q) : Xf G m q := by
  rcases hq with hq | hq | hq | hq
  · exact .inl (hq.mono (by omega))
  · obtain ⟨hW, hB, hE, -⟩ := geo h
    have e := vN h
    have := h.hc
    have := h.sp
    rw [hdrR h] at hq
    exact .inl ((winR h).mpr ⟨by omega, by omega⟩)
  · exact .inr (.inl hq)
  · exact .inr (.inr hq)

/-- **`Mid` through a change inside `Xc`** that keeps the entry's data memory and DF, the vector now `bs'`. -/
theorem Mid.step {G : Geo} {ws : List (Nat × BitVec 64)} {m d d' : MachineData} {bs bs' : List UInt8} (h : Win G m)
    (hws : WsOk G ws) (hM : Mid G ws m bs d) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → Xc G m q) (hk : Kept m.dmem d'.dmem) (hdf : d'.df = m.df) (hv : VecOk G m d'.dmem bs') :
    Mid G ws m bs' d' :=
  ⟨⟨hM.cf.words.keep hf fun p hp j hj hx => ws_not h hws p hp j hj (hX _ hx), hdf, hk⟩, hv,
    (hM.fr.trans hf).mono fun q hq => hq.elim id fun hq => xc_xf h (hX q hq)⟩

/-- The old buffer's bytes were not data memory. -/
theorem old_none {G : Geo} {m : MachineData} {d : DataMem} {bs : List UInt8} (hv : VecOk G m d bs) {q : BitVec 64}
    (hq : InRange (ptrW d (V G m)) (oszW 1 d (V G m)) q) : m.dmem.get? q = none := by
  unfold oszW at hq
  split at hq
  · exact absurd hq (Nat.not_lt_zero _)
  · exact none_of_in hv.fresh (by rwa [Nat.mul_one] at hq)

/-- A new buffer's bytes were not data memory: each in the old one or not data memory before. -/
theorem new_fresh {G : Geo} {m : MachineData} {d : DataMem} {bs : List UInt8} (hv : VecOk G m d bs)
    (hk : Kept m.dmem d) {p : BitVec 64} {n : Nat}
    (h : ∀ i < n, ¬InRange (ptrW d (V G m)) (oszW 1 d (V G m)) (p + BitVec.ofNat 64 i) →
      d.get? (p + BitVec.ofNat 64 i) = none) :
    ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none := by
  intro i hi
  by_cases hin : InRange (ptrW d (V G m)) (oszW 1 d (V G m)) (p + BitVec.ofNat 64 i)
  · exact old_none hv hin
  · exact none_of_kept hk (h i hi hin)

/-- The vector's header and buffer, its length and capacity, at a new state. -/
theorem vecOk_of {G : Geo} {m : MachineData} {d d' : DataMem} {bs : List UInt8} (h : Win G m) (hv : VecOk G m d bs)
    (hk : Kept m.dmem d') {L : Nat} (hlen : lenW d' (V G m) = L) (hle : L ≤ capW d' (V G m))
    (hcap : capW d' (V G m) < 2 ^ 63)
    (hbuf : capW d' (V G m) ≠ 0 → ptrW d' (V G m) ≠ 0 ∧ live d' (ptrW d' (V G m)) = some (capW d' (V G m)) ∧
      Mapped d' (ptrW d' (V G m)) (capW d' (V G m)) ∧ NoWrap (ptrW d' (V G m)) (capW d' (V G m)) ∧
      Apart (ptrW d' (V G m)) (capW d' (V G m)) base size)
    (hfr : ∀ i < capW d' (V G m), m.dmem.get? (ptrW d' (V G m) + BitVec.ofNat 64 i) = none) {bs' : List UInt8}
    (hl : bs'.length = L) (hb : bytesOf d' (ptrW d' (V G m)) L = bs') : VecOk G m d' bs' := by
  have hd := hv.hdr
  have hsM := hdr_mapped h
  have hwM : Mapped m.dmem (Wc G m) (stack + 256) := h.wMap.mono (by omega)
  refine ⟨⟨hsM.of_kept hk, hd.sNw, hd.sG, hd.sW, by omega, by omega, fun hc => ?_⟩, by omega,
    by rw [hl]; exact hb, hfr⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hbuf hc
  have hc0 : 0 < capW d' (V G m) := Nat.pos_of_ne_zero hc
  simp only [Nat.mul_one]
  exact ⟨a1, a2, a3, a4, a5, fresh_apart hfr a4 hwM hc0 (by omega), fresh_apart hfr a4 hsM hc0 (by decide)⟩

/-- **A byte pushed**: the header's capacity and pointer kept, its length one more, the byte at the end, the old bytes
and the registry kept. -/
theorem VecOk.push {G : Geo} {m : MachineData} {d d' : DataMem} {bs : List UInt8} (h : Win G m)
    (hv : VecOk G m d bs) (hk : Kept m.dmem d') (hk2 : Kept d d') (hlt : bs.length < capW d (V G m))
    (hc : word d' (V G m) = word d (V G m)) (hp : ptrW d' (V G m) = ptrW d (V G m))
    (hl : word d' (V G m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (bs.length + 1))
    (hbuf : ∀ i < bs.length,
      d'.get? (ptrW d (V G m) + BitVec.ofNat 64 i) = d.get? (ptrW d (V G m) + BitVec.ofNat 64 i))
    {b : UInt8} (hb : bytesOf d' (ptrW d (V G m) + BitVec.ofNat 64 bs.length) 1 = [b])
    (hlive : ∀ q, live d' q = live d q) : VecOk G m d' (bs ++ [b]) := by
  have hd := hv.hdr
  have hcap : capW d' (V G m) = capW d (V G m) := by unfold capW; rw [hc]
  have hco := hd.capOk
  refine vecOk_of h hv hk (L := bs.length + 1) (by unfold lenW; rw [hl, BitVec.toNat_ofNat]; omega)
    (by rw [hcap]; omega) (by rw [hcap]; omega) (fun h0 => ?_) (by rw [hcap, hp]; exact hv.fresh)
    (by simp) ?_
  · rw [hcap] at h0 ⊢
    rw [hp, hlive]
    obtain ⟨o1, o2, o3, o4, o5, -, -⟩ := hd.own h0
    simp only [Nat.mul_one] at o2 o3 o4 o5
    exact ⟨o1, o2, o3.of_kept hk2, o4, o5⟩
  · have hkeep : bytesOf d' (ptrW d (V G m)) bs.length = bytesOf d (ptrW d (V G m)) bs.length := by
      unfold bytesOf
      exact List.map_congr_left fun j hj => by rw [hbuf j (List.mem_range.mp hj)]
    rw [hp, bytesOf_append, hkeep, hv.bytes, hb]

end

section
variable [AllocModel] [XHostV]

/-- **A call to a `spec_extend` copy** (label `L`) at the frame's base, `self` the frame's vector, the slice data
memory at the entry and apart from the callee's window, the header and the registry: the vector holds the slice's
bytes appended. -/
theorem extCall {G : Geo} {ws : List (Nat × BitVec 64)} {L : Label} {k i : Nat} {env : Env} {st : MachineState}
    {R : MachineState → Prop} {m : MachineData} {bs : List UInt8} (hwin : Win G m) (hws : WsOk G ws)
    (hse : Spec (Labels.label L) SpecExtend.Pre SpecExtend.Post) (hpc : Stop.Ok env k st (.call L i))
    (hM : Mid G ws m bs st.data) (hsp : rspOf st.data = B G m + BitVec.ofNat 64 8) (hdi : reg st.data .rdi = V G m)
    {src : BitVec 64} {n : Nat} (hsi : reg st.data .rsi = src) (hdx : reg st.data .rdx = src + BitVec.ofNat 64 n)
    (hn : 0 < n) (hsM : Mapped m.dmem src n) (hsN : NoWrap src n) (hsW : Apart src n (Wc G m) (stack + 256))
    (hsV : Apart src n (V G m) 24) (hsG : Apart src n base size) (hlen : bs.length + n ≤ 2 ^ 60)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B G m + BitVec.ofNat 64 16 →
      Mid G ws m (bs ++ bytesOf st.data.dmem src n) st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hwin
  have h0 := hwin.sp
  have hk := hM.cf.kept
  have hV := hM.vec
  have hd := hV.hdr
  have hL := hV.len
  have hrsp : (rspOf st.data).toNat = (B G m).toNat + 8 := by rw [hsp]; exact bN hwin (by omega)
  have hWS : SpecExtend.WS st.data = Wc G m := by
    unfold SpecExtend.WS
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), hrsp, hW, hB]
    omega
  have hself : SpecExtend.selfOf st.data = V G m := hdi
  have hsrc : SpecExtend.srcOf st.data = src := hsi
  have hnB : SpecExtend.nOf st.data = n := by
    unfold SpecExtend.nOf SpecExtend.nB
    rw [hdx, hsi, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  have hlenO : SpecExtend.lenOf st.data = bs.length := by unfold SpecExtend.lenOf; rw [hself, hL]
  have hcapO : SpecExtend.capOf st.data = capW st.data.dmem (V G m) := by unfold SpecExtend.capOf; rw [hself]
  have hP : SpecExtend.Pre st.data := by
    refine ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, by rw [hWS]; exact (hwin.wMap.mono (by omega)).of_kept hk,
      by rw [hWS]; exact hwin.wNw.mono (by omega), by rw [hWS]; exact hwin.wG.mono (by omega) (Nat.le_refl _),
      by rw [hWS, hself]; exact hd, by rw [hsrc, hnB]; exact hsM.of_kept hk, by rw [hsrc, hnB]; exact hsN,
      by rw [hsrc, hnB, hWS]; exact hsW, by rw [hsrc, hnB, hself]; exact hsV, by rw [hsrc, hnB]; exact hsG,
      fun hc => ?_, fun hlt => ?_, hM.cf.df.trans hwin.df⟩
    · rw [hcapO] at hc
      obtain ⟨-, -, -, hnw, -, -, -⟩ := hd.own hc
      rw [hsrc, hnB, hcapO]
      unfold SpecExtend.ptrOf
      rw [hself]
      exact (fresh_apart hV.fresh (by rwa [Nat.mul_one] at hnw) hsM (Nat.pos_of_ne_zero hc) hn).symm.mono
        (Nat.le_refl _) (by omega)
    · rw [hcapO, hlenO, hnB] at hlt ⊢
      exact ⟨by omega, Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩⟩
  refine call_leaf hpc hse hP fun st' hpc' hsp' hQ => ?_
  obtain ⟨hR, hlw, hby, hfr, hsv⟩ := hQ
  unfold SpecExtend.Chg SpecExtend.Old SpecExtend.ptrOf at hfr
  rw [hself, hnB] at hR
  rw [hself, hlenO, hnB] at hlw
  rw [hself, hlenO, hnB, hsrc] at hby
  rw [hself, hWS] at hfr
  unfold SpecExtend.Old SpecExtend.ptrOf at hsv
  rw [hself] at hsv
  have hk' : Kept m.dmem st'.data.dmem := fun q hq =>
    hsv.2.1 q (fun hin => by rw [old_none hV hin] at hq; exact absurd hq (by decide)) (hk q hq)
  have hfr' : ∀ i < capW st'.data.dmem (V G m),
      m.dmem.get? (ptrW st'.data.dmem (V G m) + BitVec.ofNat 64 i) = none :=
    new_fresh hV hk fun i hi hn' => hR.fresh i (by omega) hn'
  have hlen' : lenW st'.data.dmem (V G m) = bs.length + n := by
    unfold lenW
    rw [hlw, BitVec.toNat_ofNat]
    omega
  have hroom := hR.room
  rw [hL] at hroom
  have hv' : VecOk G m st'.data.dmem (bs ++ bytesOf st.data.dmem src n) := by
    refine vecOk_of hwin hV hk' hlen' (by omega) (by have := hR.capOk; omega) (fun hc => ?_) hfr'
      (by rw [List.length_append, bytesOf_length]) ?_
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hR.buf hc
      simp only [Nat.mul_one] at a2 a3 a4 a5
      exact ⟨a1, a5, a3, a2, a4⟩
    · have hkeep : bytesOf st'.data.dmem (ptrW st'.data.dmem (V G m)) bs.length =
          bytesOf st.data.dmem (ptrW st.data.dmem (V G m)) bs.length := by
        unfold bytesOf
        exact List.map_congr_left fun j hj => by
          rw [hR.keep j (by rw [hL, Nat.mul_one]; exact List.mem_range.mp hj)]
      rw [bytesOf_append, hby, hkeep, hV.bytes]
  refine cont st' hpc' ?_ ?_ hsv.1
  · rw [hsp', hsp, BitVec.add_assoc]
    rfl
  · refine hM.step hwin hws hfr (fun q hq => ?_) hk' (hsv.2.2.trans (hM.cf.df)) hv'
    rcases hq with hq | hq | hq | hq | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inr (old_none hV hq)))
    · exact .inr (.inr (.inr (none_of_in hfr' (by rwa [Nat.mul_one] at hq))))
    · exact .inr (.inr (.inl hq))
    · exact .inl (hq.mono (by omega))

/-- **A call to `grow_one`** (label `L`) at the frame's base on the frame's full vector: room for one more byte. -/
theorem growCall {G : Geo} {ws : List (Nat × BitVec 64)} {L : Label} {k i : Nat} {env : Env} {st : MachineState}
    {R : MachineState → Prop} {m : MachineData} {bs : List UInt8} (hwin : Win G m) (hws : WsOk G ws)
    (hgo : Spec (Labels.label L) (GrowNNInline.Pre 1 1 GrowNNOne4.nc) (GrowNNInline.Post 1 1 GrowNNOne4.nc))
    (hpc : Stop.Ok env k st (.call L i)) (hM : Mid G ws m bs st.data)
    (hsp : rspOf st.data = B G m + BitVec.ofNat 64 8) (hdi : reg st.data .rdi = V G m)
    (hfull : capW st.data.dmem (V G m) = bs.length) (hlen : bs.length + 1 ≤ 2 ^ 60)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B G m + BitVec.ofNat 64 16 →
      Mid G ws m bs st'.data → bs.length < capW st'.data.dmem (V G m) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      SameOutside st.data.dmem st'.data.dmem (Xc G m) → Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hwin
  have h0 := hwin.sp
  have hk := hM.cf.kept
  have hV := hM.vec
  have hd := hV.hdr
  have hL := hV.len
  have wN := hwin.wNw
  have wG := hwin.wG
  have b0 := base_nw (self := ‹AllocModel›)
  have e := vN hwin
  have hc := hwin.hc
  unfold NoWrap at wN b0
  unfold Apart at wG
  simp only [Nat.reducePow, ← Nat.add_assoc] at wN wG b0
  have hrsp : (rspOf st.data).toNat = (B G m).toNat + 8 := by rw [hsp]; exact bN hwin (by omega)
  have hGW : (GrowNNInline.W st.data).toNat = (Wc G m).toNat + 168 := by
    unfold GrowNNInline.W
    rw [toNat_below (by omega), hrsp, hW, hB]
    omega
  have hself : GrowNNInline.selfOf st.data = V G m := hdi
  have hcap : GrowNNInline.capOf st.data = capW st.data.dmem (V G m) := by
    unfold GrowNNInline.capOf; rw [hself]; rfl
  have hptr : GrowNNInline.ptrOf st.data = ptrW st.data.dmem (V G m) := by
    unfold GrowNNInline.ptrOf; rw [hself]; rfl
  have hosz : GrowNNInline.osz 1 st.data = oszW 1 st.data.dmem (V G m) := by
    unfold GrowNNInline.osz oszW
    rw [hcap]
  have hnc : GrowNNOne4.nc st.data = max 8 (2 * bs.length) := by unfold GrowNNOne4.nc; rw [hcap, hfull]
  have apW : ∀ {x : BitVec 64} {n : Nat}, Apart x n (Wc G m) (stack + 256) →
      Apart x n (GrowNNInline.W st.data) (stack + 88) := fun ha => by
    unfold Apart at ha ⊢
    rw [hGW]
    omega
  have hP : GrowNNInline.Pre 1 1 GrowNNOne4.nc st.data := by
    obtain ⟨wm, wn⟩ := part_ok hwin.wMap hwin.wNw hk (b := GrowNNInline.W st.data) (n := stack + 88) (by omega)
      (by omega)
    refine ⟨by rw [hcap]; exact hd.capOk, by rw [hnc, Nat.mul_one]; exact Nat.max_le.mpr ⟨by omega, by omega⟩,
      by rw [hrsp]; omega, wm, wn, by unfold Apart; rw [hGW]; omega,
      by rw [hself]; exact ((hdr_mapped hwin).of_kept hk).mono (by decide),
      by rw [hself]; exact hd.sNw.mono (by decide),
      by rw [hself]; exact hd.sG.mono (by decide) (Nat.le_refl _), by rw [hself]; exact apW (hd.sW.mono (by decide)
      (Nat.le_refl _)), fun hc => ?_, hM.cf.df.trans hwin.df⟩
    rw [hcap] at hc
    rw [hcap, hptr, hself]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hd.own hc
    exact ⟨o1, o2, o3, o4, o5, apW o6, o7.mono (Nat.le_refl _) (by decide)⟩
  refine call_leaf hpc hgo hP fun st' hpc' hsp' hQ => ?_
  obtain ⟨hcw, hmv, hfr, hsv⟩ := hQ
  rw [hself, hnc] at hcw
  rw [hptr, hosz, hnc, hself] at hmv
  rw [hself, hptr, hosz, hnc] at hfr
  rw [hptr, hosz] at hsv
  have hk' : Kept m.dmem st'.data.dmem := fun q hq =>
    hsv.2.1 q (fun hin => by rw [old_none hV hin] at hq; exact absurd hq (by decide)) (hk q hq)
  have hcap' : capW st'.data.dmem (V G m) = max 8 (2 * bs.length) := by
    unfold capW
    rw [hcw, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨by omega, by omega⟩)
  have hfr' : ∀ i < capW st'.data.dmem (V G m),
      m.dmem.get? (ptrW st'.data.dmem (V G m) + BitVec.ofNat 64 i) = none :=
    new_fresh hV hk fun i hi hn' => hmv.2.2.2.2.2.2.1 i (by rw [hcap'] at hi; omega) hn'
  have hsM := hdr_mapped hwin
  have hlen' : lenW st'.data.dmem (V G m) = bs.length := by
    rw [← hL]
    unfold lenW
    rw [hfr.word fun j hj hx => ?_]
    have hq : (m.dmem.get? (V G m + BitVec.ofNat 64 16 + BitVec.ofNat 64 j)).isSome := by
      rw [← add_ofNat_add]
      exact hsM _ (by omega)
    have ha : (V G m + BitVec.ofNat 64 16 + BitVec.ofNat 64 j).toNat = (V G m).toNat + 16 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega), ha] at hx
      omega
    · rw [old_none hV hx] at hq
      exact absurd hq (by decide)
    · rw [Nat.mul_one, ← hcap'] at hx
      rw [none_of_in hfr' hx] at hq
      exact absurd hq (by decide)
    · rw [inRange_iff b0, ha] at hx
      have := hd.sG
      unfold Apart at this
      omega
    · rw [inRange_iff (by rw [hGW]; omega), ha, hGW] at hx
      omega
  have hv' : VecOk G m st'.data.dmem bs := by
    refine vecOk_of hwin hV hk' hlen' (by rw [hcap']; omega)
      (by rw [hcap']; exact Nat.max_lt.mpr ⟨by omega, by omega⟩) (fun _ => ?_) hfr' rfl ?_
    · rw [hcap']
      rw [Nat.mul_one] at hmv
      exact ⟨hmv.1, hmv.2.2.2.2.2.2.2.2.1, hmv.2.2.1, hmv.2.1, hmv.2.2.2.1⟩
    · refine Eq.trans ?_ hV.bytes
      unfold bytesOf
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.mp hj
      have hcp := hmv.2.2.2.2.2.1 j (by
        rw [Nat.lt_min]
        unfold oszW
        rw [hfull]
        split <;> omega)
      rw [show ptrW st'.data.dmem (V G m) = word st'.data.dmem (V G m + BitVec.ofNat 64 8) from rfl, hcp]
  have hfrX : SameOutside st.data.dmem st'.data.dmem (Xc G m) := hfr.mono fun q hq => by
    rcases hq with hq | hq | hq | hq | hq
    · exact .inr (.inl (hq.mono (by decide)))
    · exact .inr (.inr (.inr (old_none hV hq)))
    · rw [Nat.mul_one, ← hcap'] at hq
      exact .inr (.inr (.inr (none_of_in hfr' hq)))
    · exact .inr (.inr (.inl hq))
    · rw [inRange_iff (by rw [hGW]; omega), hGW] at hq
      exact .inl ((inRange_iff (hwin.wNw.mono (by omega))).mpr ⟨by omega, by omega⟩)
  refine cont st' hpc' ?_ (hM.step hwin hws hfrX (fun q hq => hq) hk' (hsv.2.2.trans (hM.cf.df)) hv')
    (by rw [hcap']; omega) hsv.1 hfrX
  rw [hsp', hsp, BitVec.add_assoc]
  rfl

end

end

end X86.Pilot.ByteVecKit
