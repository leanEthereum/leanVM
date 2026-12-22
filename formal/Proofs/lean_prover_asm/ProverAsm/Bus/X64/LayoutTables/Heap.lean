module

public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import Common.ByteArray

/-!
# The bytes a `Table` reads

`TableAt d a t s` reads the 104 bytes of the record at `a` and bytes of the blocks the table owns
(`TableShape.blocks`), and no other: a column name's header lies in the columns' buffer, a form's in its
`Vec<Form>`'s buffer, a node's fields in the node. So a record copied byte for byte to `a'`, its blocks
unchanged, is the same `Table` at `a'` (`TableAt.move`); in place, a `Table` whose record and blocks no
write reaches is unchanged (`a' = a`). The same holds of each part: `VecHdrAt`, `StringAt`, `UsizesAt`,
`NodeAt`, `FormAt`, `FormsAt`, `FormssAt`, `FlushesAt`, `TablesAt`.

`Same d d' a a' n`: the `n` bytes at `a'` in `d'` are those at `a` in `d`. `Agree d d' bs`: `d'` agrees with
`d` on the blocks `bs`.
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier LeanVM.Parameters ProverAsm.Runtime

@[expose] public section

/-- The `n` bytes at `a'` in `d'` are those at `a` in `d`. -/
def Same (d d' : DataMem) (a a' : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

/-- `d'` agrees with `d` on the blocks `bs`. -/
def Agree (d d' : DataMem) (bs : List (BitVec 64 × Nat)) : Prop :=
  ∀ p, InRegions bs p → d'.get? p = d.get? p

variable {d d' : DataMem} {a a' : BitVec 64}

/-! ## Addresses and blocks -/

theorem Same.sub {n : Nat} (h : Same d d' a a' n) {k m : Nat} (hk : k + m ≤ n) :
    Same d d' (off a k) (off a' k) m := fun i hi => by
  simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (k + i) (by omega)

theorem Same.head {n : Nat} (h : Same d d' a a' n) {m : Nat} (hm : m ≤ n) : Same d d' a a' m :=
  fun i hi => h i (by omega)

/-- **A form's 24 bytes moved**: at offset `o` from `b` in `d`, the words of `d0` at `q`. -/
theorem moved_bytes {d d0 : DataMem} {b q : BitVec 64} {o : Nat} (hmap : Mapped d0 q 24)
    (h : ∀ j < 3, ∀ t < 8,
      d.get? (b + BitVec.ofNat 64 (o + 8 * j + t)) = some (Sym.byteOf (word d0 (off q (8 * j))) t)) :
    ∀ i < 24, d.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d0.get? (q + BitVec.ofNat 64 i) :=
  fun i hi => by
    have e := Sym.get?_of_word (hmap.shift (o := 8 * (i / 8)) (n' := 8) (by omega)) (i := i % 8) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at e
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o + i = o + 8 * (i / 8) + i % 8 by omega,
      h _ (by omega) _ (by omega)]
    exact e.symm

theorem Agree.mono {bs bs' : List (BitVec 64 × Nat)} (h : Agree d d' bs) (hs : ∀ r ∈ bs', r ∈ bs) :
    Agree d d' bs' :=
  fun p ⟨r, hr, hp⟩ => h p ⟨r, hs r hr, hp⟩

/-- The bytes of a range whose every byte is in the blocks. -/
theorem Same.of_agree {bs : List (BitVec 64 × Nat)} (h : Agree d d' bs) {n : Nat}
    (hr : ∀ i < n, InRegions bs (a + BitVec.ofNat 64 i)) : Same d d' a a n :=
  fun i hi => h _ (hr i hi)

theorem inRange_add {b : BitVec 64} {n i : Nat} (h : i < n) : InRange b n (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [add_ofNat_sub]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- **A byte of a buffer's elements**: byte `j` of element `i < len` (of `size` bytes), `len` at most the
capacity, is in the buffer's block. -/
theorem Buf.inElem {b : Buf} {size len i j : Nat} (hl : len ≤ b.cap) (hi : i < len) (hj : j < size) :
    InRegions (b.block size) (off (off b.ptr (size * i)) j) := by
  have hc : b.cap ≠ 0 := by omega
  simp only [Buf.block, hc, ↓reduceIte, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨_, List.mem_singleton_self _, inRange_add ?_⟩
  have : size * i + j < size * (i + 1) := by rw [Nat.mul_succ]; omega
  exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_left _ (by omega))

/-- A byte of a buffer's first `n ≤ size · len` bytes. -/
theorem Buf.inBytes {b : Buf} {size len i : Nat} (hl : len ≤ b.cap) (hi : i < size * len) :
    InRegions (b.block size) (b.ptr + BitVec.ofNat 64 i) := by
  have hc : b.cap ≠ 0 := by
    intro h0
    have : len = 0 := by omega
    subst this
    simp at hi
  simp only [Buf.block, hc, ↓reduceIte]
  exact ⟨_, List.mem_singleton_self _, inRange_add (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hl))⟩

/-! ## Words, headers, strings, scalars -/

theorem BytesAt.move {xs : List UInt8} (h : BytesAt d a xs) (hs : Same d d' a a' xs.length) : BytesAt d' a' xs :=
  fun i hi => (hs i hi).trans (h i hi)

theorem UsizeAt.move {n : Nat} (h : UsizeAt d a n) (hs : Same d d' a a' 8) : UsizeAt d' a' n :=
  ⟨h.1, fun i hi => by
    have hl : i < 8 := by
      simp only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] at hi
      exact hi
    rw [hs i hl]
    exact h.2 i hi⟩

theorem WordAt.move {n v : Nat} (h : WordAt d a n v) (hs : Same d d' a a' n) : WordAt d' a' n v := by
  refine ⟨fun i hi => by rw [hs i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi => by rw [hs i (List.mem_range.mp hi)]

theorem VecHdrAt.move {b : Buf} {len : Nat} (h : VecHdrAt d a b len) (hs : Same d d' a a' 24) :
    VecHdrAt d' a' b len :=
  let ⟨h0, h8, h16, hr⟩ := h
  ⟨UsizeAt.move h0 (hs.head (by omega)), UsizeAt.move h8 (hs.sub (k := 8) (by omega)),
    UsizeAt.move h16 (hs.sub (k := 16) (by omega)), hr⟩

theorem esBytes_length (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, E_toBytes_length, ih, List.length_cons]; omega

theorem EsAt.same {xs : List E} (h : EsAt d a xs) (hs : Same d d' a a (24 * xs.length)) : EsAt d' a xs :=
  ⟨h.1, BytesAt.move h.2 (by rw [esBytes_length]; exact hs)⟩

/-- Scalars in a buffer's first elements, the buffer's block unchanged. -/
theorem EsAt.agree {b : Buf} {xs : List E} (h : EsAt d b.ptr xs) (hl : xs.length ≤ b.cap)
    (hb : Agree d d' (b.block 24)) : EsAt d' b.ptr xs :=
  EsAt.same h (Same.of_agree hb fun _ hi => Buf.inBytes hl hi)

theorem StringAt.move {b : Buf} {s : String} (h : StringAt d a b s) (hs : Same d d' a a' 24)
    (hb : Agree d d' (b.block 1)) : StringAt d' a' b s := by
  obtain ⟨h0, h8, h16, hle, hcap, hp, hby⟩ := h
  refine ⟨UsizeAt.move h0 (hs.head (by omega)), UsizeAt.move h8 (hs.sub (k := 8) (by omega)),
    UsizeAt.move h16 (hs.sub (k := 16) (by omega)), hle, hcap, hp, BytesAt.move hby fun i hi => ?_⟩
  have hl := String.length_toList_toUTF8 s
  exact hb _ (Buf.inBytes (size := 1) hle (by rw [hl] at hi; omega))

theorem UsizesAt.move {b : Buf} {xs : List Nat} (h : UsizesAt d a b xs) (hs : Same d d' a a' 24)
    (hb : Agree d d' (b.block 8)) : UsizesAt d' a' b xs :=
  ⟨h.1.move hs, fun i hi => UsizeAt.move (h.2 i hi) (Same.of_agree hb fun _ hj => Buf.inElem h.1.2.2.2.1 hi hj)⟩

/-! ## Forms -/

theorem Node.size_ge (edges : List Node) : 544 ≤ Node.size edges := by
  unfold Node.size; split <;> omega

/-- `NodeAt`'s step: a node's own bytes and its keys' buffers unchanged, its children's facts carried by
`hc`. -/
theorem NodeAt.agree_step {h : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {keys : List (Buf × List Nat × E)} {edges : List Node} (hn : NodeAt d h par (.mk a keys edges))
    (hag : Agree d d' (Node.mk a keys edges).blocks)
    (hc : 0 < h → ∀ c ∈ edges, ∀ par', NodeAt d (h - 1) par' c → Agree d d' c.blocks →
      NodeAt d' (h - 1) par' c) :
    NodeAt d' h par (.mk a keys edges) := by
  unfold Node.blocks at hag
  have hbyte : ∀ i < Node.size edges, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
    fun i hi => hag _ ⟨_, List.mem_cons_self .., inRange_add hi⟩
  have hself : ∀ o m, o + m ≤ Node.size edges → Same d d' (off a o) (off a o) m := fun o m hom i hi => by
    simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hbyte (o + i) (by omega)
  have hge := Node.size_ge edges
  unfold NodeAt at hn ⊢
  obtain ⟨hlen, hw, hpar, hkeys, hleaf, hint⟩ := hn
  refine ⟨hlen, WordAt.move hw (hself 538 2 (by omega)), ?_, fun i hi => ?_, hleaf, fun h0 => ?_⟩
  · rcases par with _ | ⟨p, j⟩
    · exact UsizeAt.move hpar fun i hi => hbyte i (by omega)
    · exact ⟨UsizeAt.move hpar.1 fun i hi => hbyte i (by omega), WordAt.move hpar.2 (hself 536 2 (by omega))⟩
  · obtain ⟨hk, hv⟩ := hkeys i hi
    refine ⟨hk.move (hself _ _ (by omega)) (hag.mono fun r hr => ?_), EsAt.same hv (hself _ _ (by simp; omega))⟩
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, hr⟩))
  · obtain ⟨hel, hedge⟩ := hint h0
    have hne : edges ≠ [] := fun he => by rw [he] at hel; simp at hel
    have h640 : Node.size edges = 640 := by simp [Node.size, hne]
    refine ⟨hel, fun j hj => ⟨UsizeAt.move (hedge j hj).1 (hself _ _ (by omega)), hc h0 _ (List.getElem_mem hj) _
      (hedge j hj).2 (hag.mono fun r hr => ?_)⟩⟩
    refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨_, ?_, hr⟩))
    exact List.mem_map.mpr ⟨⟨edges[j], List.getElem_mem hj⟩, List.mem_attach .., rfl⟩

/-- **A tree's facts hold on its blocks alone.** -/
theorem NodeAt.agree (h : Nat) : ∀ {par : Option (BitVec 64 × Nat)} {n : Node}, NodeAt d h par n →
    Agree d d' n.blocks → NodeAt d' h par n := by
  induction h with
  | zero =>
    intro par n hn hag
    obtain ⟨a, keys, edges⟩ := n
    exact NodeAt.agree_step hn hag fun h0 => absurd h0 (Nat.lt_irrefl 0)
  | succ h ih =>
    intro par n hn hag
    obtain ⟨a, keys, edges⟩ := n
    exact NodeAt.agree_step (h := h + 1) hn hag fun _ c _ par' hc hcag => by
      rw [Nat.add_sub_cancel] at hc ⊢
      exact ih hc hcag

theorem FormAt.move {f : FormRs} {n : Option Node} (h : FormAt d a f n) (hs : Same d d' a a' 24)
    (hb : Agree d d' (formBlocks n)) : FormAt d' a' f n := by
  rcases n with _ | n
  · exact ⟨UsizeAt.move h.1 (hs.head (by omega)), UsizeAt.move h.2.1 (hs.sub (k := 16) (by omega)), h.2.2⟩
  · obtain ⟨ht, h0, h8, h16, hn, he⟩ := h
    exact ⟨ht, UsizeAt.move h0 (hs.head (by omega)), UsizeAt.move h8 (hs.sub (k := 8) (by omega)),
      UsizeAt.move h16 (hs.sub (k := 16) (by omega)), NodeAt.agree _ hn hb, he⟩

theorem FormsAt.move {fs : List FormRs} {s : FormsShape} (h : FormsAt d a fs s) (hs : Same d d' a a' 24)
    (hb : Agree d d' s.blocks) : FormsAt d' a' fs s := by
  obtain ⟨hv, hl, hf⟩ := h
  refine ⟨hv.move hs, hl, fun i hi hi' => (hf i hi hi').move
    (Same.of_agree (hb.mono fun r hr => List.mem_append_left _ hr) fun _ hj => Buf.inElem hv.2.2.2.1 hi hj)
    (hb.mono fun r hr => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hr⟩))⟩

theorem FormssAt.move {fss : List (List FormRs)} {s : FormssShape} (h : FormssAt d a fss s)
    (hs : Same d d' a a' 24) (hb : Agree d d' s.blocks) : FormssAt d' a' fss s := by
  obtain ⟨hv, hl, hf⟩ := h
  refine ⟨hv.move hs, hl, fun i hi hi' => (hf i hi hi').move
    (Same.of_agree (hb.mono fun r hr => List.mem_append_left _ hr) fun _ hj => Buf.inElem hv.2.2.2.1 hi hj)
    (hb.mono fun r hr => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hr⟩))⟩

theorem FlushesAt.move {f : FlushesRs} {s : FlushesShape} (h : FlushesAt d a f s) (hs : Same d d' a a' 48)
    (hb : Agree d d' s.blocks) : FlushesAt d' a' f s :=
  ⟨h.1.move (hs.head (by omega)) (hb.mono fun _ hr => List.mem_append_left _ hr),
    h.2.move (hs.sub (k := 24) (by omega)) (hb.mono fun _ hr => List.mem_append_right _ hr)⟩

/-- The bytes a `Vec`'s first `l` elements of `24` bytes copied: as a `FormAt` moves. -/
theorem same_of_bytesOf {p q : BitVec 64} {n : Nat} (h : BytesAt d' q (bytesOf d p n))
    (hmap : Mapped d p n) {o m : Nat} (hom : o + m ≤ n) : Same d d' (off p o) (off q o) m := fun i hi => by
  have hl : (NativeRustcX64.bytesOf d p n).length = n := by simp [NativeRustcX64.bytesOf]
  have hget : ∀ j (hj : j < (NativeRustcX64.bytesOf d p n).length),
      (NativeRustcX64.bytesOf d p n)[j] = (d.get? (p + BitVec.ofNat 64 j)).getD 0 := by
    simp [NativeRustcX64.bytesOf]
  rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, h (o + i) (by rw [hl]; omega), hget]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap (o + i) (by omega))
  rw [hy]
  rfl

/-- **A `Vec<Vec<Form>>` with a row pushed**: the old rows' 24-byte headers copied to the new buffer `b'`, their
blocks unchanged, the new row at the end. -/
theorem FormssAt.snoc {fss : List (List FormRs)} {s : FormssShape} (h : FormssAt d a fss s)
    (hmap : Mapped d s.buf.ptr (24 * fss.length)) (hag : Agree d d' (s.rows.flatMap FormsShape.blocks))
    {b' : Buf} (hv : VecHdrAt d' a' b' (fss.length + 1))
    (hby : BytesAt d' b'.ptr (bytesOf d s.buf.ptr (24 * fss.length))) {row : List FormRs} {sr : FormsShape}
    (hr : FormsAt d' (off b'.ptr (24 * fss.length)) row sr) :
    FormssAt d' a' (fss ++ [row]) ⟨b', s.rows ++ [sr]⟩ := by
  obtain ⟨-, hl, hf⟩ := h
  refine ⟨by simpa using hv, by simp [hl], fun i hi hi' => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi hi'
  rcases Nat.lt_or_ge i fss.length with h1 | h1
  · simp only [List.getElem_append_left h1, List.getElem_append_left (show i < s.rows.length by omega)]
    exact (hf i h1 (by omega)).move (same_of_bytesOf hby hmap (by omega))
      (hag.mono fun x hx => List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hx⟩)
  · obtain rfl : i = fss.length := by omega
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
      List.getElem_append_right (show s.rows.length ≤ fss.length by omega), hl]
    exact hr

/-- **A `Flushes` after `pair`**, from its two `Vec<Vec<Form>>`s with a row pushed. -/
theorem FlushesAt.pair {f : FlushesRs} {s : FlushesShape} (h : FlushesAt d a f s)
    (hmP : Mapped d s.push.buf.ptr (24 * f.push.length)) (hmL : Mapped d s.pull.buf.ptr (24 * f.pull.length))
    (hag : Agree d d' (s.push.rows.flatMap FormsShape.blocks ++ s.pull.rows.flatMap FormsShape.blocks))
    {bP bL : Buf} (hvP : VecHdrAt d' a bP (f.push.length + 1)) (hvL : VecHdrAt d' (off a 24) bL (f.pull.length + 1))
    (hbyP : BytesAt d' bP.ptr (bytesOf d s.push.buf.ptr (24 * f.push.length)))
    (hbyL : BytesAt d' bL.ptr (bytesOf d s.pull.buf.ptr (24 * f.pull.length))) {push pull : List FormRs}
    {sP sL : FormsShape} (hfP : FormsAt d' (off bP.ptr (24 * f.push.length)) push sP)
    (hfL : FormsAt d' (off bL.ptr (24 * f.pull.length)) pull sL) :
    FlushesAt d' a (f.pair push pull) ⟨⟨bP, s.push.rows ++ [sP]⟩, ⟨bL, s.pull.rows ++ [sL]⟩⟩ :=
  ⟨h.1.snoc hmP (hag.mono fun _ hx => List.mem_append_left _ hx) hvP hbyP hfP,
    h.2.snoc hmL (hag.mono fun _ hx => List.mem_append_right _ hx) hvL hbyL hfL⟩

/-! ## Tables -/

/-- Column names copied: the `Vec<String>`'s 24 bytes moved, the buffer's and the names' blocks unchanged. -/
theorem ColumnsAt.move {cs : List String} {b : Buf} {names : List Buf} (h : ColumnsAt d a cs b names)
    (hs : Same d d' a a' 24) (hb : Agree d d' (b.block 24 ++ names.flatMap (·.block 1))) :
    ColumnsAt d' a' cs b names := by
  obtain ⟨hc, hnl, hn⟩ := h
  exact ⟨hc.move hs, hnl, fun i hi hi' => (hn i hi hi').move
    (Same.of_agree (hb.mono fun r hr => List.mem_append_left _ hr) fun _ hj => Buf.inElem hc.2.2.2.1 hi hj)
    (hb.mono fun r hr => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hr⟩))⟩

/-- **A `Table` copied byte for byte** to `a'`, its blocks unchanged, is the same `Table` at `a'`. -/
theorem TableAt.move {t : TableRs} {s : TableShape} (h : TableAt d a t s) (hs : Same d d' a a' 104)
    (hb : Agree d d' s.blocks) : TableAt d' a' t s := by
  obtain ⟨hc, hp, hpe, hf, ho⟩ := h
  unfold TableShape.blocks at hb
  exact ⟨hc.move (hs.head (by omega)) (hb.mono fun r hr => by simp only [List.mem_append] at hr ⊢; tauto),
    hp.move (hs.sub (k := 24) (by omega)), EsAt.agree hpe hp.2.2.2.1 (hb.mono fun r hr => by simp [hr]),
    hf.move (hs.sub (k := 48) (by omega)) (hb.mono fun r hr => by simp [hr]),
    UsizeAt.move ho (hs.sub (k := 96) (by omega))⟩

/-- **A `Vec<Table>` copied** to `a'`, its blocks unchanged. -/
theorem TablesAt.move {ts : List TableRs} {s : TablesShape} (h : TablesAt d a ts s) (hs : Same d d' a a' 24)
    (hb : Agree d d' s.blocks) : TablesAt d' a' ts s := by
  obtain ⟨hv, hl, ht⟩ := h
  refine ⟨hv.move hs, hl, fun i hi hi' => (ht i hi hi').move
    (Same.of_agree (hb.mono fun r hr => List.mem_append_left _ hr) fun _ hj => Buf.inElem hv.2.2.2.1 hi hj)
    (hb.mono fun r hr => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hr⟩))⟩

end

end ProverAsm.Bus.X64.LayoutTables
