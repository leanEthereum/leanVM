module

public import ProverAsm.Layout.X64.Build.Pool

/-!
# The bytes the build's arguments are read from

`Table::fill` reads the trace, the memory and the program through its context (`FillCtxAt`), and
`TableFillPre` asks for the bytes `reads` that determine them. These lemmas give the bytes each structure of
`Contract.Layout.Build` is read from, as the agreement of two memories on them:

- `traceAt_agree`: a `Trace`, its 224 bytes and its heap blocks (`traceBlocks`);
- `cellsAt_agree`: a `Memory`, its 32 bytes, its pages' `Vec`'s buffer and its pages;
- `progAt_agree`: a `Program`, its `Vec<Op>`'s 24 bytes and its instructions, 48 bytes each at the buffer word.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout LeanVM.Parameters LeanVM.Semantics

@[expose] public section

variable {d d' : DataMem}

/-! ## Words within agreeing bytes -/

/-- The `m` bytes `o` into the `n` from `a` agree, when the `n` do. -/
theorem ag_off {a : BitVec 64} {n o m : Nat} (hag : ∀ q, InRange a n q → d'.get? q = d.get? q) (h : o + m ≤ n) :
    ∀ i < m, d'.get? (off a o + BitVec.ofNat 64 i) = d.get? (off a o + BitVec.ofNat 64 i) :=
  fun _ hi => hag _ (inR2 a (by omega))

/-- The first `m` bytes from `a` agree, when the `n` do. -/
theorem ag_base {a : BitVec 64} {n m : Nat} (hag : ∀ q, InRange a n q → d'.get? q = d.get? q) (h : m ≤ n) :
    ∀ i < m, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
  fun _ hi => hag _ (inR a (by omega))

theorem usize_ag {a : BitVec 64} {n o v : Nat} (hag : ∀ q, InRange a n q → d'.get? q = d.get? q)
    (h : UsizeAt d (off a o) v) (ho : o + 8 ≤ n) : UsizeAt d' (off a o) v :=
  usizeAt_agree h (ag_off hag ho)

theorem u32_ag {a : BitVec 64} {n o v : Nat} (hag : ∀ q, InRange a n q → d'.get? q = d.get? q)
    (h : U32At d (off a o) v) (ho : o + 4 ≤ n) : U32At d' (off a o) v :=
  wordAt_agree h (ag_off hag ho)

theorem word_ag {a : BitVec 64} {n o w v : Nat} (hag : ∀ q, InRange a n q → d'.get? q = d.get? q)
    (h : WordAt d (off a o) w v) (ho : o + w ≤ n) : WordAt d' (off a o) w v :=
  wordAt_agree h (ag_off hag ho)

theorem bytes_ag {a : BitVec 64} {n o : Nat} {bs : List UInt8} (hag : ∀ q, InRange a n q → d'.get? q = d.get? q)
    (h : BytesAt d (off a o) bs) (ho : o + bs.length ≤ n) : BytesAt d' (off a o) bs :=
  bytesAt_agree h (ag_off hag ho)

/-- A `Vec`'s 24 bytes. -/
theorem vecAt_ag {a p : BitVec 64} {len : Nat} (h : VecAt d a p len)
    (hag : ∀ q, InRange a 24 q → d'.get? q = d.get? q) : VecAt d' a p len := by
  obtain ⟨cap, h0, h8, h16, hle⟩ := h
  exact ⟨cap, usizeAt_agree h0 (ag_base hag (by omega)), usize_ag hag h8 (by omega), usize_ag hag h16 (by omega),
    hle⟩

/-- The buffer word of a `Vec`. -/
theorem vec_buf {a p : BitVec 64} {len : Nat} (h : VecAt d a p len) :
    BitVec.ofNat 64 (wordOf d (off a 8) 8) = p := by
  obtain ⟨_, -, h8, -⟩ := h
  rw [wordOf_usizeAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The block a `Vec` of `len > 0` entries owns** (`ownedBlock`) holds entry `j < len`'s `elem` bytes. -/
theorem vec_owned {a p : BitVec 64} {len elem j i : Nat} (h : VecAt d a p len) (hj : j < len) (hi : i < elem) :
    InRegions (ownedBlock d a elem) (off p (elem * j) + BitVec.ofNat 64 i) := by
  have hb := vec_buf h
  obtain ⟨cap, h0, -, -, hle, -⟩ := h
  have hc : wordOf d a 8 = cap := wordOf_usizeAt h0
  unfold ownedBlock
  simp only [hc, show cap ≠ 0 by omega, ↓reduceIte]
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  show InRange (BitVec.ofNat 64 (wordOf d (off a 8) 8)) (elem * cap) _
  rw [hb]
  refine inR2 p ?_
  have : elem * (j + 1) ≤ elem * cap := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at this
  omega

/-! ## A `Trace` -/

/-- Rows whose entries are read from their `size` bytes are read from the rows' 32 bytes and blocks. -/
theorem rowsAt_agree {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop}
    (hrow : ∀ {d d' : DataMem} {b : BitVec 64} {r : α}, rowAt d b r →
      (∀ q, InRange b size q → d'.get? q = d.get? q) → rowAt d' b r)
    {a : BitVec 64} {rows : Array α} (h : RowsAt size rowAt d a rows)
    (hag : ∀ q, InRange a 32 q ∨ InRegions (rowsBlocks d a size) q → d'.get? q = d.get? q) :
    RowsAt size rowAt d' a rows := by
  obtain ⟨hnw, h24, cp, nc, hv, hr⟩ := h
  have ha : ∀ q, InRange a 32 q → d'.get? q = d.get? q := fun q hq => hag q (.inl hq)
  have hcp : BitVec.ofNat 64 (wordOf d (off a 8) 8) = cp := vec_buf hv
  have hnc : wordOf d (off a 16) 8 = nc := by
    obtain ⟨_, -, -, h16, -⟩ := hv
    exact wordOf_usizeAt h16
  refine ⟨hnw, usize_ag ha h24 (by omega), cp, nc, vecAt_ag hv fun q hq => ha q (by
    unfold InRange at hq ⊢; omega), fun i hi => ?_⟩
  obtain ⟨hlt, hnw2, p, len, hv2, hl, hnw3, hra⟩ := hr i hi
  refine ⟨hlt, hnw2, p, len, vecAt_ag hv2 fun q hq => hag q (.inr ?_), hl, hnw3, hrow hra fun q hq => hag q (.inr ?_)⟩
  · obtain ⟨t, ht, rfl⟩ := inRange_eq hq
    obtain ⟨x, hx, hin⟩ := vec_owned (elem := 24) (i := t) hv hlt ht
    exact ⟨x, List.mem_append_left _ hx, hin⟩
  · obtain ⟨t, ht, rfl⟩ := inRange_eq hq
    obtain ⟨x, hx, hin⟩ := vec_owned (elem := size) (i := t) hv2 hl ht
    refine ⟨x, List.mem_append_right _ (List.mem_flatMap.mpr ⟨i / 2 ^ 14, ?_, ?_⟩), hin⟩
    · rw [List.mem_range, hnc]
      exact hlt
    · rw [hcp]
      exact hx

theorem xrowAt_agree {b : BitVec 64} {r : ProverAsm.Model.Witness.Tables.Xrow} (h : XrowAt d b r)
    (hag : ∀ q, InRange b 24 q → d'.get? q = d.get? q) : XrowAt d' b r := by
  obtain ⟨h0, h4, h8, h12, h16, h20⟩ := h
  exact ⟨wordAt_agree h0 (ag_base hag (by omega)), u32_ag hag h4 (by omega), u32_ag hag h8 (by omega),
    u32_ag hag h12 (by omega), u32_ag hag h16 (by omega), u32_ag hag h20 (by omega)⟩

theorem srowAt_agree {b : BitVec 64} {r : ProverAsm.Model.Witness.Tables.Srow} (h : SrowAt d b r)
    (hag : ∀ q, InRange b 16 q → d'.get? q = d.get? q) : SrowAt d' b r := by
  obtain ⟨h0, h4, h8, h12⟩ := h
  exact ⟨wordAt_agree h0 (ag_base hag (by omega)), u32_ag hag h4 (by omega), u32_ag hag h8 (by omega),
    u32_ag hag h12 (by omega)⟩

theorem drowAt_agree {b : BitVec 64} {r : ProverAsm.Model.Witness.Tables.Drow} (h : DrowAt d b r)
    (hag : ∀ q, InRange b 24 q → d'.get? q = d.get? q) : DrowAt d' b r := by
  obtain ⟨h0, h4, h8, h12, h16, h20⟩ := h
  exact ⟨wordAt_agree h0 (ag_base hag (by omega)), u32_ag hag h4 (by omega), u32_ag hag h8 (by omega),
    u32_ag hag h12 (by omega), u32_ag hag h16 (by omega), u32_ag hag h20 (by omega)⟩

theorem jrowAt_agree {b : BitVec 64} {r : ProverAsm.Model.Witness.Tables.Jrow} (h : JrowAt d b r)
    (hag : ∀ q, InRange b 24 q → d'.get? q = d.get? q) : JrowAt d' b r := by
  obtain ⟨h0, h4, h8, h12, h16, h20⟩ := h
  exact ⟨wordAt_agree h0 (ag_base hag (by omega)), u32_ag hag h4 (by omega), u32_ag hag h8 (by omega),
    u32_ag hag h12 (by omega), u32_ag hag h16 (by omega), u32_ag hag h20 (by omega)⟩

theorem krowAt_agree {b : BitVec 64} {r : ProverAsm.Model.Witness.Tables.Krow} (h : KrowAt d b r)
    (hag : ∀ q, InRange b 176 q → d'.get? q = d.get? q) : KrowAt d' b r := by
  obtain ⟨hp, hpw, hr, hrw, h152, h160, h164, h168⟩ := h
  exact ⟨hp, fun j hj => word_ag hag (hpw j hj) (by omega), hr, fun j hj => u32_ag hag (hrw j hj) (by omega),
    word_ag hag h152 (by omega), u32_ag hag h160 (by omega), u32_ag hag h164 (by omega), u32_ag hag h168 (by omega)⟩

/-- **A `Trace` is read from its 224 bytes and its heap blocks** (`traceBlocks`). -/
theorem traceAt_agree {a : BitVec 64} {tr : ProverAsm.Model.Witness.Tables.Trace} {bc : Array Nat} {n : Nat}
    (h : TraceAt d a tr bc n)
    (hag : ∀ q, InRange a 224 q ∨ InRegions (traceBlocks d a) q → d'.get? q = d.get? q) :
    TraceAt d' a tr bc n := by
  obtain ⟨h0, h1, h2, h3, h4, h5, ⟨p, hv, hc⟩, h216⟩ := h
  have tb0 : ∀ {x}, x ∈ rowsBlocks d a 24 → x ∈ traceBlocks d a := fun hx => by
    unfold traceBlocks
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hx)))))
  have tb1 : ∀ {x}, x ∈ rowsBlocks d (off a 32) 24 → x ∈ traceBlocks d a := fun hx => by
    unfold traceBlocks
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hx)))))
  have tb2 : ∀ {x}, x ∈ rowsBlocks d (off a 64) 16 → x ∈ traceBlocks d a := fun hx => by
    unfold traceBlocks
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hx))))
  have tb3 : ∀ {x}, x ∈ rowsBlocks d (off a 96) 24 → x ∈ traceBlocks d a := fun hx => by
    unfold traceBlocks
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  have tb4 : ∀ {x}, x ∈ rowsBlocks d (off a 128) 24 → x ∈ traceBlocks d a := fun hx => by
    unfold traceBlocks
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  have tb5 : ∀ {x}, x ∈ rowsBlocks d (off a 160) 176 → x ∈ traceBlocks d a := fun hx => by
    unfold traceBlocks
    exact List.mem_append_left _ (List.mem_append_right _ hx)
  have ha : ∀ q, InRange a 224 q → d'.get? q = d.get? q := fun q hq => hag q (.inl hq)
  have rs : ∀ {o : Nat}, o + 32 ≤ 224 → ∀ {size : Nat},
      (∀ x ∈ rowsBlocks d (off a o) size, x ∈ traceBlocks d a) →
      ∀ q, InRange (off a o) 32 q ∨ InRegions (rowsBlocks d (off a o) size) q → d'.get? q = d.get? q :=
    fun {o} ho _ hsub q hq => hq.elim (fun hq => by
        obtain ⟨t, ht, rfl⟩ := inRange_eq hq
        exact ha _ (inR2 a (k := o) (j := t) (by omega)))
      fun ⟨x, hx, hin⟩ => hag q (.inr ⟨x, hsub x hx, hin⟩)
  have r0 : ∀ q, InRange a 32 q ∨ InRegions (rowsBlocks d a 24) q → d'.get? q = d.get? q :=
    fun q hq => hq.elim (fun hq => ha q (by unfold InRange at hq ⊢; omega))
      fun ⟨x, hx, hin⟩ => hag q (.inr ⟨x, tb0 hx, hin⟩)
  refine ⟨rowsAt_agree (rowAt := XrowAt) xrowAt_agree h0 r0,
    rowsAt_agree (rowAt := XrowAt) xrowAt_agree h1 (rs (o := 32) (by omega) fun x hx => tb1 hx),
    rowsAt_agree (rowAt := SrowAt) srowAt_agree h2 (rs (o := 64) (by omega) fun x hx => tb2 hx),
    rowsAt_agree (rowAt := DrowAt) drowAt_agree h3 (rs (o := 96) (by omega) fun x hx => tb3 hx),
    rowsAt_agree (rowAt := JrowAt) jrowAt_agree h4 (rs (o := 128) (by omega) fun x hx => tb4 hx),
    rowsAt_agree (rowAt := KrowAt) krowAt_agree h5 (rs (o := 160) (by omega) fun x hx => tb5 hx),
    ⟨p, vecAt_ag hv fun q hq => by
      obtain ⟨t, ht, rfl⟩ := inRange_eq hq
      exact ha _ (inR2 a (k := 192) (j := t) (by omega)), fun i hi => wordAt_agree (hc i hi) fun j hj => ?_⟩,
    usize_ag ha h216 (by omega)⟩
  obtain ⟨x, hx, hin⟩ := vec_owned (elem := 4) (i := j) hv hi hj
  exact hag _ (.inr ⟨x, by unfold traceBlocks; exact List.mem_append_right _ hx, hin⟩)

/-! ## A `Memory` -/

theorem cellAt_agree {b : BitVec 64} {c : ProverAsm.Model.Witness.Columns.Cell} (h : CellAt d b c)
    (hag : ∀ q, InRange b 32 q → d'.get? q = d.get? q) : CellAt d' b c := by
  obtain ⟨hw, hc⟩ := h
  refine ⟨bytesAt_agree hw (ag_base hag ?_), u32_ag hag hc (by omega)⟩
  simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- **A `Memory` is read from its 32 bytes, its pages' `Vec`'s buffer and its pages.** -/
theorem cellsAt_agree {a : BitVec 64} {mem : ProverAsm.Model.Witness.Columns.Memory} {pages : Nat → BitVec 64}
    {buf : BitVec 64} (h : CellsAt d a mem pages buf)
    (hag : ∀ q, InRange a 32 q ∨ InRange buf (8 * mem.pages.size) q ∨
      (∃ p < mem.pages.size, InRange (pages p) (32 * 2 ^ 16) q) → d'.get? q = d.get? q) :
    CellsAt d' a mem pages buf := by
  obtain ⟨hnw, h24, hv, hnwb, hp⟩ := h
  have ha : ∀ q, InRange a 32 q → d'.get? q = d.get? q := fun q hq => hag q (.inl hq)
  refine ⟨hnw, usize_ag ha h24 (by omega), vecAt_ag hv fun q hq => ha q (by unfold InRange at hq ⊢; omega), hnwb,
    fun p hp' => ?_⟩
  obtain ⟨hsz, hw, hne, hnwp, hc⟩ := hp p hp'
  refine ⟨hsz, usizeAt_agree hw fun i hi => hag _ (.inr (.inl (inR2 buf (by omega)))), hne, hnwp, fun i hi =>
    cellAt_agree (hc i hi) fun q hq => hag q (.inr (.inr ⟨p, hp', ?_⟩))⟩
  obtain ⟨t, ht, rfl⟩ := inRange_eq hq
  exact inR2 _ (by omega)

/-! ## A `Program` -/

theorem keccakFlagsAt_agree {b : BitVec 64} {f : KeccakFlags} (h : KeccakFlagsAt d b f)
    (hag : ∀ q, InRange b 7 q → d'.get? q = d.get? q) : KeccakFlagsAt d' b f := by
  obtain ⟨h0, hp⟩ := h
  refine ⟨bytesAt_agree h0 (ag_base hag (by simp)), ?_⟩
  revert hp
  split <;> exact fun hp => bytes_ag hag hp (by simp)

theorem opAt_agree {b : BitVec 64} {op : ProverAsm.Model.Witness.Tables.Op} (h : OpAt d b op)
    (hag : ∀ q, InRange b 48 q → d'.get? q = d.get? q) : OpAt d' b op := by
  obtain ⟨hm, hnw, hop⟩ := h
  have b0 : ∀ {bs : List UInt8}, BytesAt d b bs → bs.length ≤ 48 → BytesAt d' b bs :=
    fun h hl => bytesAt_agree h (ag_base hag hl)
  refine ⟨fun i hi => by rw [hag _ (inR b hi)]; exact hm i hi, hnw, ?_⟩
  cases op with
  | xor x y z => exact ⟨b0 hop.1 (by simp), u32_ag hag hop.2.1 (by omega), u32_ag hag hop.2.2.1 (by omega),
      u32_ag hag hop.2.2.2 (by omega)⟩
  | mul x y z => exact ⟨b0 hop.1 (by simp), u32_ag hag hop.2.1 (by omega), u32_ag hag hop.2.2.1 (by omega),
      u32_ag hag hop.2.2.2 (by omega)⟩
  | set o k => exact ⟨b0 hop.1 (by simp), u32_ag hag hop.2.1 (by omega), bytes_ag hag hop.2.2 (by
      simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes])⟩
  | deref o1 o2 o3 mode => exact ⟨b0 hop.1 (by simp), u32_ag hag hop.2.1 (by omega), u32_ag hag hop.2.2.1 (by omega),
      u32_ag hag hop.2.2.2 (by omega)⟩
  | jump oc od of => exact ⟨b0 hop.1 (by simp), u32_ag hag hop.2.1 (by omega), u32_ag hag hop.2.2.1 (by omega),
      u32_ag hag hop.2.2.2 (by omega)⟩
  | keccak mm tail b8 cap out x flags =>
    obtain ⟨h0, hf, hm', ht, hb8, hc, ho, hx⟩ := hop
    exact ⟨b0 h0 (by simp), keccakFlagsAt_agree hf fun q hq => by
        obtain ⟨t, ht', rfl⟩ := inRange_eq hq
        exact hag _ (inR2 b (k := 1) (j := t) (by omega)),
      fun j => u32_ag hag (hm' j) (by omega), u32_ag hag ht (by omega), u32_ag hag hb8 (by omega),
      u32_ag hag hc (by omega), u32_ag hag ho (by omega), fun j => u32_ag hag (hx j) (by omega)⟩

/-- **A `Program` is read from its `Vec<Op>`'s 24 bytes and its instructions**, 48 bytes each at the buffer
word (`buildReads`' fourth region). -/
theorem progAt_agree {a : BitVec 64} {prog : Array ProverAsm.Model.Witness.Tables.Op} (h : ProgAt d a prog)
    (hag : ∀ q, InRange a 24 q ∨ InRange (BitVec.ofNat 64 (wordOf d (off a 8) 8)) (48 * prog.size) q →
      d'.get? q = d.get? q) :
    ProgAt d' a prog := by
  obtain ⟨p, hv, hops⟩ := h
  rw [vec_buf hv] at hag
  exact ⟨p, vecAt_ag hv fun q hq => hag q (.inl hq), fun i hi => opAt_agree (hops i hi) fun q hq => hag q (.inr (by
    obtain ⟨t, ht, rfl⟩ := inRange_eq hq
    have : 48 * (i + 1) ≤ 48 * prog.size := Nat.mul_le_mul_left _ (by omega)
    exact inR2 p (by omega)))⟩

end

end ProverAsm.Layout.X64.Build
