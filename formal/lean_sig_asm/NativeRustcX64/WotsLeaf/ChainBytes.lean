module

public import NativeRustcX64.WotsLeaf.ChainFrame
public import NativeRustcX64.WotsLeaf.Bswap
public import NativeRustcX64.InlineTh.ByteNF

/-!
# Bytes in the frame, for the chains (x86-64)

`BytesAt` of concatenations and slices (`BytesAt.append_c`, `BytesAt.slice_c`, `BytesAt.cat_c`,
`take_of_bytesAt_c`); a symbolic state that also holds a literal write the memory already has
(`match_withLit`); the bytes a block's write leaves (`covers_c`): of a load (`bytesAt_write_load_c`),
of a literal (`bytesAt_write_lit`), of a value (`bytesAt_write_val_c`); 16 bytes copied by two
loads and stores (`copy16_c`); a slice of a `memcpy`'s copy (`copy_slice_c`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

public section

/-! ## `BytesAt` -/

theorem addr_add_add_c (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem BytesAt.append_c {d : DataMem} {a : BitVec 64} {bs cs : List UInt8} (h₁ : BytesAt d a bs)
    (h₂ : BytesAt d (a + BitVec.ofNat 64 bs.length) cs) : BytesAt d a (bs ++ cs) := by
  intro i hi
  by_cases h : i < bs.length
  · rw [List.getElem_append_left h]
    exact h₁ i h
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (i - bs.length) (by simp at hi; omega)
    rwa [addr_add_add_c, show bs.length + (i - bs.length) = i by omega] at this

theorem BytesAt.slice_c {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (o n : Nat) : BytesAt d (a + BitVec.ofNat 64 o) ((bs.drop o).take n) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  rw [addr_add_add_c, h (o + i) (by omega)]
  simp

theorem BytesAt.left_c {d : DataMem} {a : BitVec 64} {bs cs : List UInt8}
    (h : BytesAt d a (bs ++ cs)) : BytesAt d a bs := fun i hi ↦ by
  rw [h i (by simp; omega), List.getElem_append_left hi]

theorem take_of_bytesAt_c {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (n : Nat) : BytesAt d a (bs.take n) :=
  BytesAt.left_c (cs := bs.drop n) (by rwa [List.take_append_drop])

theorem bytesAt_add_zero_c {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    BytesAt d (a + BitVec.ofNat 64 0) bs := by
  simpa using h

theorem BytesAt.of_add_zero_c {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d (a + BitVec.ofNat 64 0) bs) : BytesAt d a bs := by
  simpa using h

/-- **Bytes side by side** in the frame. -/
theorem BytesAt.cat_c {r : Run} {d : DataMem} {o o' : Nat} {a b : List UInt8}
    (h1 : BytesAt d (r.off o) a) (h2 : BytesAt d (r.off o') b) (ho : o' = o + a.length) :
    BytesAt d (r.off o) (a ++ b) :=
  BytesAt.append_c h1 (by rw [Run.off_add, ← ho]; exact h2)

/-- **A slice of a copy**: bytes `c .. c + t` of a copy of the `n` bytes at `o'` are those at
`o' + c`. -/
theorem copy_slice_c {r : Run} {d d' : DataMem} {o o' n c : Nat} {bs : List UInt8}
    (hB : BytesAt d' (r.off o) (bytesOf d (r.off o') n)) (hc : c + bs.length ≤ n)
    (h : BytesAt d (r.off (o' + c)) bs) : BytesAt d' (r.off (o + c)) bs := by
  have := BytesAt.slice_c hB c bs.length
  rw [← Hasher.bytesOf_add _ _ hc, Run.off_add, Run.off_add, bytesOf_of_bytesAt h] at this
  exact this

/-! ## Writes -/

variable [Labels] {r : Run}

/-- The newest write covering each of the `n` bytes at `o` in region `r` is `v`'s, from its byte
0 (decided on a literal state). -/
@[expose] def covers_c (ws : List Write) (r o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun i ↦ findWrite r (o + i) ws == some (v, i)

omit [Labels] in
theorem findWrite_of_covers_c {ws : List Write} {r o n : Nat} {v : Sym}
    (h : covers_c ws r o n v = true) : ∀ i < n, findWrite r (o + i) ws = some (v, i) := by
  intro i hi
  simp only [covers_c, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h i hi

/-- **A load written back**: the `n ≤ 8` bytes at `o` in region `r` whose newest write is the
load of the `n` bytes at `o'` of region `r'`, which were `bs`. -/
theorem bytesAt_write_load_c {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {r' o' : Nat} (hw : covers_c S.mem r o n (.load r' o' n) = true)
    {bs : List UInt8} (hlen : bs.length = n) (hn : n ≤ 8)
    (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) bs := by
  have := hm.bytesAt_write hb hle (findWrite_of_covers_c hw)
  intro i hi
  have h1 := this i (by simp; omega)
  simp only [List.getElem_map, List.getElem_range] at h1
  rw [h1]
  show some (byteOf (env.load r' o' n) i) = _
  rw [byteOf_load (by omega) hn, ← addr_add_add_c, h i hi]
  rfl

/-- **A value written**: the bytes of the value. -/
theorem bytesAt_write_val_c {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {v : Sym} (hw : covers_c S.mem r o n v = true) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env))) :=
  hm.bytesAt_write hb hle (findWrite_of_covers_c hw)

/-- **16 bytes copied** between regions by two 8-byte loads and stores. -/
theorem copy16_c {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {k : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[k]? = some (b, sz)) {o : Nat}
    (ho : o + 16 ≤ sz) {k' o' : Nat} (hw1 : covers_c S.mem k o 8 (.load k' o' 8) = true)
    (hw2 : covers_c S.mem k (o + 8) 8 (.load k' (o' + 8) 8) = true) {bs : List UInt8}
    (hlen : bs.length = 16) (h : BytesAt env.mem0 (env.base k' + BitVec.ofNat 64 o') bs) :
    BytesAt m'.dmem (b + BitVec.ofNat 64 o) bs := by
  rw [← List.take_append_drop 8 bs]
  have h1 := bytesAt_write_load_c hm hb (by omega) hw1 (bs := bs.take 8) (by simp [hlen])
    (by decide) (by simpa using BytesAt.slice_c h 0 8)
  have h2 := bytesAt_write_load_c hm hb (by omega) hw2 (bs := bs.drop 8) (by simp [hlen])
    (by decide) (by
      have := BytesAt.slice_c h 8 8
      rwa [addr_add_add_c, List.take_of_length_le (by simp [hlen])] at this)
  refine BytesAt.append_c h1 ?_
  rw [List.length_take, Nat.min_eq_left (by omega), addr_add_add_c]
  exact h2

/-- **A state with a write the memory already holds**: where `S` has no write, the state with
`v`'s low `n` bytes at `o` in region `r` describes `m` too, when `m` has those bytes there. -/
theorem Match.withWrite_c {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hS : S.mem = []) {r o n : Nat} {v : Sym} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz))
    (hv : ∀ i < n, m.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf (v.eval env) i)) :
    Match env { S with mem := [⟨r, o, n, v⟩] } m where
  regs := hm.regs
  flags := hm.flags
  regions := hm.regions
  labels := hm.labels
  bounds := hm.bounds
  aliases := hm.aliases
  outside := hm.outside
  known := hm.known
  mem r' b' n' hb' i hi := by
    have h0 := hm.mem r' b' n' hb' i hi
    rw [hS] at h0
    show _ = memByte env [⟨r, o, n, v⟩] r' b' i
    by_cases hc : r = r' ∧ o ≤ i ∧ i < o + n
    · obtain ⟨rfl, h1, h2⟩ := hc
      rw [hb] at hb'
      cases hb'
      have := hv (i - o) (by omega)
      rw [show o + (i - o) = i by omega] at this
      rw [this]
      simp [memByte, findWrite, h1, h2]
    · rw [h0]
      simp only [memByte, findWrite, hc, ↓reduceIte]


omit [Labels] in
theorem off_add_ofInt_c {r : Run} (a : Nat) {c : Int} {b : Nat} (h : (a : Int) + c = b) :
    r.off a + BitVec.ofInt 64 c = r.off b := by
  unfold Run.off
  have ha : BitVec.ofNat 64 a = BitVec.ofInt 64 (a : Int) := by simp
  have hb : BitVec.ofNat 64 b = BitVec.ofInt 64 (b : Int) := by simp
  rw [BitVec.add_assoc, ha, hb, ← BitVec.ofInt_add, h]

omit [Labels] in
theorem off_zero'_c (r : Run) : r.off 0 = r.base := by simp [Run.off]

/-- **A block writing only region `k`** changes only its bytes. -/
theorem sameOutside_region {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    (hwf : env.WF) {k : Nat} {a : BitVec 64} {n : Nat} (hk : env.regions[k]? = some (a, n))
    (hall : S.mem.all (fun w ↦ w.r == k && decide (w.off + w.n ≤ n)) = true) :
    SameOutside env.mem0 m'.dmem (InRange a n) := by
  refine SameOutside.mono (hm.sameOutside hwf) fun p ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  obtain ⟨hr, hn⟩ := hall w hw
  rw [hr, hk] at hb
  cases hb
  have := hwf.noWrap k a n hk
  rw [Sym.inRange_iff this]
  omega

/-- **A block writing region 0 (the frame from its base) at `a .. a + n`, `a' .. a' + n'` and
`a'' .. a'' + n''`** changes only those bytes. -/
theorem written_three {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    (hwf : env.WF) (hpre : r.Pre) {n0 : Nat} (h0 : env.regions[0]? = some (r.base, n0))
    {a n a' n' a'' n'' : Nat} (ha : a + n ≤ 3688) (ha' : a' + n' ≤ 3688)
    (ha'' : a'' + n'' ≤ 3688)
    (hall : S.mem.all (fun w ↦ w.r == 0 && ((decide (a ≤ w.off) && decide (w.off + w.n ≤ a + n)) ||
      (decide (a' ≤ w.off) && decide (w.off + w.n ≤ a' + n')) ||
      (decide (a'' ≤ w.off) && decide (w.off + w.n ≤ a'' + n'')))) = true) :
    SameOutside env.mem0 m'.dmem (fun p ↦ InRange (r.off a) n p ∨ InRange (r.off a') n' p ∨
      InRange (r.off a'') n'' p) := by
  have hb := r.base_toNat hpre
  refine SameOutside.mono (hm.sameOutside hwf) fun p ⟨w, hw, b, sz, hbw, h1, h2⟩ ↦ ?_
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hall
  obtain ⟨hr, hn⟩ := hall w hw
  rw [hr, h0] at hbw
  cases hbw
  have ho := r.off_toNat hpre (a := a) (by omega)
  have ho' := r.off_toNat hpre (a := a') (by omega)
  have ho'' := r.off_toNat hpre (a := a'') (by omega)
  rcases hn with (⟨g1, g2⟩ | ⟨g1, g2⟩) | ⟨g1, g2⟩
  · left
    rw [Sym.inRange_iff (by rw [ho]; omega), ho]
    omega
  · right; left
    rw [Sym.inRange_iff (by rw [ho']; omega), ho']
    omega
  · right; right
    rw [Sym.inRange_iff (by rw [ho'']; omega), ho'']
    omega

/-- A register a block keeps, in the environment of the state it starts from. -/
theorem reg_same {m m' : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine m regions vars ret) S m') {y : Reg64} (h : S.reg y = some (.reg y)) :
    m'.regs.get64 y = m.regs.get64 y :=
  hm.regs y _ h

/-! ## Values stored by the step's blocks -/

omit [Labels] in
theorem byteOf_trunc (w : Width) (x : BitVec 64) {t : Nat} (ht : t < w.bytes) :
    byteOf (UnOp.apply .trunc w x) t = byteOf x t := by
  have h : UnOp.apply .trunc w x = ext w (low w x) := rfl
  rw [h]
  exact NativeRustcX64.InlineTh.byteOf_ext_low w x ht

omit [Labels] in
theorem zext_W32 (w : Width) (hw : w.bits ≤ 32) (x : BitVec 64) :
    UnOp.apply (.zext w) .W32 x = ext w (low w x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UnOp.apply, ext, low, BitVec.getLsbD_setWidth, Width.bits] at hw ⊢
  simp [hi]
  omega

omit [Labels] in
theorem byteOf_trunc_zext (w : Width) (hw : w.bits ≤ 32) (x : BitVec 64) {t : Nat}
    (ht : t < w.bytes) :
    byteOf (UnOp.apply .trunc w (UnOp.apply (.zext w) .W32 x)) t = byteOf x t := by
  rw [byteOf_trunc w _ ht, zext_W32 w hw]
  exact NativeRustcX64.InlineTh.byteOf_ext_low w x ht

/-- **A 2-byte store of the low half of an 8-byte load** (`movw`) writes its first two bytes. -/
theorem bytesAt_write_trunc16 {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {k o : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[k]? = some (b, sz))
    (hle : o + 2 ≤ sz) {k' o' : Nat}
    (hw : covers_c S.mem k o 2 (.un .trunc .W16 (.load k' o' 8)) = true) {bs : List UInt8}
    (hlen : bs.length = 8) (h : BytesAt env.mem0 (env.base k' + BitVec.ofNat 64 o') bs) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) (bs.take 2) := by
  have := hm.bytesAt_write hb hle (findWrite_of_covers_c hw)
  intro i hi
  have hi2 : i < 2 := by simpa [hlen] using hi
  have h1 := this i (by simp; omega)
  simp only [List.getElem_map, List.getElem_range] at h1
  rw [h1]
  show some (byteOf (UnOp.apply .trunc .W16 (env.load k' o' 8)) i) = _
  rw [byteOf_trunc .W16 _ (by simpa [Width.bytes] using hi2), byteOf_load (by omega) (by omega),
    ← addr_add_add_c, h i (by omega)]
  simp [List.getElem_take]

/-- **A 2-byte store of a zero-extended 2-byte load.** -/
theorem bytesAt_write_trunc16_zext {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {k o : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[k]? = some (b, sz))
    (hle : o + 2 ≤ sz) {k' o' : Nat}
    (hw : covers_c S.mem k o 2 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load k' o' 2))) = true)
    {bs : List UInt8} (hlen : bs.length = 2)
    (h : BytesAt env.mem0 (env.base k' + BitVec.ofNat 64 o') bs) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) bs := by
  have := hm.bytesAt_write hb hle (findWrite_of_covers_c hw)
  intro i hi
  have hi2 : i < 2 := by omega
  have h1 := this i (by simp; omega)
  simp only [List.getElem_map, List.getElem_range] at h1
  rw [h1]
  show some (byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 (env.load k' o' 2))) i) = _
  rw [byteOf_trunc_zext .W16 (by decide) _ (by simpa [Width.bytes] using hi2), byteOf_load (by omega) (by omega),
    ← addr_add_add_c, h i (by omega)]
  rfl

/-- **A 1-byte store of a zero-extended byte load.** -/
theorem bytesAt_write_trunc8_zext {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {k o : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[k]? = some (b, sz))
    (hle : o + 1 ≤ sz) {k' o' : Nat}
    (hw : covers_c S.mem k o 1 (.un .trunc .W8 (.un (.zext .W8) .W32 (.load k' o' 1))) = true)
    {c : UInt8} (h : BytesAt env.mem0 (env.base k' + BitVec.ofNat 64 o') [c]) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) [c] := by
  have := hm.bytesAt_write hb hle (findWrite_of_covers_c hw)
  intro i hi
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  have h1 := this 0 (by simp)
  simp only [List.getElem_map, List.getElem_range] at h1
  rw [h1]
  show some (byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (env.load k' o' 1))) 0) = _
  rw [byteOf_trunc_zext .W8 (by decide) _ (by simp [Width.bytes]), byteOf_load (by omega) (by omega)]
  have := h 0 (by simp)
  simp only [BitVec.add_zero, List.getElem_cons_zero, Nat.add_zero] at this h1 ⊢
  rw [this]
  rfl

omit [Labels] in
/-- A frame word as the bytes a literal store writes. -/
theorem wordAt_lit {m : MachineData} {o c : Nat} (h : r.WordAt m o c.toUInt64) :
    BytesAt m.dmem (r.off o) ((List.range 8).map (byteOf (BitVec.ofNat 64 c))) := by
  rw [bytes_word]
  exact h

omit [Labels] in
/-- A word's bytes loaded: the word. -/
theorem ofInt_ofBytes_wordBytes_c (v : UInt64) :
    BitVec.ofInt 64 (Int.ofBytes (wordBytes v)) = v.toBitVec := by
  have hw := bytes_word v.toBitVec
  have hb := Sym.ofBytes_byteOf v.toBitVec 0 8
  simp only [Nat.zero_add] at hb
  rw [show UInt64.ofBitVec v.toBitVec = v from rfl] at hw
  rw [← hw, hb, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have := v.toBitVec.isLt
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

omit [Labels] in
theorem wordAt_of_lit {r : Run} {m : MachineData} {o c : Nat}
    (h : BytesAt m.dmem (r.off o) ((List.range 8).map (byteOf (BitVec.ofNat 64 c)))) :
    r.WordAt m o c.toUInt64 := by
  unfold Run.WordAt
  rw [show c.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 c) from rfl, ← bytes_word]
  exact h

/-! ## The step's environment -/

section
variable {m m' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}

theorem fwLoad (hm : Match (r.envS m vars ret) S m') {o o' n : Nat} (ho : o + n ≤ frameRegion)
    (hw : covers_c S.mem 0 o n (.load 0 o' n) = true) {bs : List UInt8} (hlen : bs.length = n)
    (hn : n ≤ 8) (h : BytesAt m.dmem (r.off o') bs) : BytesAt m'.dmem (r.off o) bs :=
  bytesAt_write_load_c hm (b := r.base) (sz := frameRegion) rfl ho hw hlen hn h

theorem fwVal (hm : Match (r.envS m vars ret) S m') {o n : Nat} (ho : o + n ≤ frameRegion)
    {v : Sym} (hw : covers_c S.mem 0 o n v = true) :
    BytesAt m'.dmem (r.off o) ((List.range n).map (byteOf (v.eval (r.envS m vars ret)))) :=
  bytesAt_write_val_c hm (b := r.base) (sz := frameRegion) rfl ho hw

theorem fwTrunc16 (hm : Match (r.envS m vars ret) S m') {o o' : Nat} (ho : o + 2 ≤ frameRegion)
    (hw : covers_c S.mem 0 o 2 (.un .trunc .W16 (.load 0 o' 8)) = true) {bs : List UInt8}
    (hlen : bs.length = 8) (h : BytesAt m.dmem (r.off o') bs) : BytesAt m'.dmem (r.off o) (bs.take 2) :=
  bytesAt_write_trunc16 hm (b := r.base) (sz := frameRegion) rfl ho hw hlen h

theorem fwTrunc16z (hm : Match (r.envS m vars ret) S m') {o o' : Nat} (ho : o + 2 ≤ frameRegion)
    (hw : covers_c S.mem 0 o 2 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load 0 o' 2))) = true)
    {bs : List UInt8} (hlen : bs.length = 2) (h : BytesAt m.dmem (r.off o') bs) :
    BytesAt m'.dmem (r.off o) bs :=
  bytesAt_write_trunc16_zext hm (b := r.base) (sz := frameRegion) rfl ho hw hlen h

theorem fwTrunc8z (hm : Match (r.envS m vars ret) S m') {o o' : Nat} (ho : o + 1 ≤ frameRegion)
    (hw : covers_c S.mem 0 o 1 (.un .trunc .W8 (.un (.zext .W8) .W32 (.load 0 o' 1))) = true)
    {c : UInt8} (h : BytesAt m.dmem (r.off o') [c]) : BytesAt m'.dmem (r.off o) [c] :=
  bytesAt_write_trunc8_zext hm (b := r.base) (sz := frameRegion) rfl ho hw h

/-- **18 bytes copied** by two 8-byte loads and a 2-byte one, or by `copy` of the three pieces. -/
theorem fwCopy18 (hm : Match (r.envS m vars ret) S m') {o o' : Nat} (ho : o + 18 ≤ frameRegion)
    (hw1 : covers_c S.mem 0 o 8 (.load 0 o' 8) = true)
    (hw2 : covers_c S.mem 0 (o + 8) 8 (.load 0 (o' + 8) 8) = true)
    (hw3 : covers_c S.mem 0 (o + 16) 2 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load 0 (o' + 16) 2))) = true)
    {bs : List UInt8} (hlen : bs.length = 18) (h : BytesAt m.dmem (r.off o') bs) :
    BytesAt m'.dmem (r.off o) bs := by
  rw [← List.take_append_drop 16 bs]
  have h1 : BytesAt m'.dmem (r.off o) (bs.take 16) := by
    have := copy16_c hm (k := 0) (b := r.base) (sz := frameRegion) rfl (o := o) (by omega) hw1 hw2
      (k' := 0) (o' := o') (bs := bs.take 16) (by simp [hlen]) (by
        have := take_of_bytesAt_c h 16
        exact this)
    exact this
  have h2 : BytesAt m'.dmem (r.off (o + 16)) (bs.drop 16) :=
    fwTrunc16z hm (o := o + 16) (o' := o' + 16) (by omega) hw3 (by simp [hlen]) (by
      have := BytesAt.slice_c h 16 18
      rwa [Run.off_add, List.take_of_length_le (by simp [hlen])] at this)
  exact BytesAt.cat_c h1 h2 (by simp [hlen])

/-- **18 bytes copied from region `k'` into region `k`** by two 8-byte loads and a 2-byte one. -/
theorem copy18_c {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m') {k : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[k]? = some (b, sz)) {o : Nat} (ho : o + 18 ≤ sz)
    {k' o' : Nat} (hw1 : covers_c S.mem k o 8 (.load k' o' 8) = true)
    (hw2 : covers_c S.mem k (o + 8) 8 (.load k' (o' + 8) 8) = true)
    (hw3 : covers_c S.mem k (o + 16) 2 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load k' (o' + 16) 2))) = true)
    {bs : List UInt8} (hlen : bs.length = 18)
    (h : BytesAt env.mem0 (env.base k' + BitVec.ofNat 64 o') bs) :
    BytesAt m'.dmem (b + BitVec.ofNat 64 o) bs := by
  rw [← List.take_append_drop 16 bs]
  have h1 : BytesAt m'.dmem (b + BitVec.ofNat 64 o) (bs.take 16) :=
    copy16_c hm (k := k) hb (o := o) (by omega) hw1 hw2
      (k' := k') (o' := o') (bs := bs.take 16) (by simp [hlen]) (take_of_bytesAt_c h 16)
  have h2 : BytesAt m'.dmem (b + BitVec.ofNat 64 (o + 16)) (bs.drop 16) :=
    bytesAt_write_trunc16_zext hm (k := k) hb (o := o + 16)
      (by omega) (k' := k') (o' := o' + 16) hw3 (by simp [hlen]) (by
        have := BytesAt.slice_c h 16 18
        rwa [addr_add_add_c, List.take_of_length_le (by simp [hlen])] at this)
  exact BytesAt.append_c h1 (by rw [List.length_take, Nat.min_eq_left (by omega), addr_add_add_c]; exact h2)

/-- **18 bytes copied from region `k'`** in the step's environment. -/
theorem fwCopy18X (hm : Match (r.envS m vars ret) S m') {o : Nat} (ho : o + 18 ≤ frameRegion)
    {k' o' : Nat} (hw1 : covers_c S.mem 0 o 8 (.load k' o' 8) = true)
    (hw2 : covers_c S.mem 0 (o + 8) 8 (.load k' (o' + 8) 8) = true)
    (hw3 : covers_c S.mem 0 (o + 16) 2 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load k' (o' + 16) 2))) = true)
    {bs : List UInt8} (hlen : bs.length = 18)
    (h : BytesAt (r.envS m vars ret).mem0 ((r.envS m vars ret).base k' + BitVec.ofNat 64 o') bs) :
    BytesAt m'.dmem (r.off o) bs :=
  copy18_c hm (b := r.base) (sz := frameRegion) rfl ho hw1 hw2 hw3 hlen h

/-- **A frame word loaded.** -/
theorem loadWordS {o : Nat} {w : UInt64} (h : BytesAt m.dmem (r.off o) (wordBytes w)) :
    (Sym.load 0 o 8).eval (r.envS m vars ret) = w.toBitVec := by
  show Env.load _ 0 o 8 = _
  rw [Env.load_of_bytesAt (NativeRustc.length_wordBytes _) h, ofInt_ofBytes_wordBytes_c]

/-- **A literal word the memory holds**, as a write of the symbolic state. -/
theorem match_withLitS (hm : Match (r.envS m vars ret) S m) (hS : S.mem = []) {o n c : Nat}
    (h : BytesAt m.dmem (r.off o) ((List.range n).map (byteOf (BitVec.ofNat 64 c)))) :
    Match (r.envS m vars ret) { S with mem := [⟨0, o, n, .lit c⟩] } m :=
  Match.withWrite_c hm hS (b := r.base) (sz := frameRegion) rfl fun i hi ↦ by
    have := h i (by simp; omega)
    rw [Run.off_add] at this
    show m.dmem.get? (r.off (o + i)) = _
    rw [this]
    simp [Sym.eval]

end

end

end NativeRustcX64.WotsLeafProof
