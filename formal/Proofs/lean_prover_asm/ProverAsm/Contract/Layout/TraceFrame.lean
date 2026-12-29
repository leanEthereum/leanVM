module

public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A trace in memory reads only its 224 bytes and its heap blocks

`TraceAt d a …` (`Contract.Layout.Build`) reads the trace's 224 bytes and bytes inside its heap blocks
(`traceBlocks d a`): each table's rows' chunk headers inside the chunks' buffer, each row inside its chunk's buffer,
the bytecode counts inside their buffer (each `Vec` within its capacity, as `VecAt` says). `TraceAt.congr`: in a memory
that agrees there, the trace and its blocks are the same. `prove_execution` frees other blocks of the run before it
drops the trace, and its drop's precondition (`DropTracePre`) is then this.
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym (addr_add)

@[expose] public section

section
variable {d d' : DataMem}

/-- `d'` reads at the `n` bytes from `a` what `d` reads. -/
def Agree (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

theorem wordOf_usizeAt {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : wordOf d a 8 = n :=
  (ProverAsm.Bus.X64.wordAt_of_usizeAt h).2

/-- `Agree` on a part. -/
theorem Agree.sub {a : BitVec 64} {n o k : Nat} (h : Agree d d' a n) (hk : o + k ≤ n) : Agree d d' (off a o) k :=
  fun i hi ↦ by rw [addr_add]; exact h (o + i) (by omega)

/-- `Agree` from the bytes of a region `R` agreeing, the bytes in `R`. -/
theorem Agree.of {R : BitVec 64 → Prop} (hag : ∀ q, R q → d'.get? q = d.get? q) {a : BitVec 64} {n : Nat}
    (hR : ∀ i < n, R (a + BitVec.ofNat 64 i)) : Agree d d' a n :=
  fun i hi ↦ hag _ (hR i hi)

theorem Agree.wordAt {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) (he : Agree d d' a n) : WordAt d' a n v :=
  ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, by rw [wordOf_congr (d := d') (d' := d) fun i hi ↦ he i hi]; exact h.2⟩

theorem Agree.usizeAt {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) (he : Agree d d' a 8) : UsizeAt d' a n :=
  usizeAt_congr h he

theorem off_zero (a : BitVec 64) : off a 0 = a := BitVec.add_zero a

theorem vecAt_agree {a p : BitVec 64} {n : Nat} (h : VecAt d a p n) (he : Agree d d' a 24) : VecAt d' a p n := by
  obtain ⟨cap, h0, h1, h2, h3⟩ := h
  have e0 : Agree d d' a 8 := fun i hi ↦ he i (by omega)
  exact ⟨cap, Agree.usizeAt h0 e0, Agree.usizeAt h1 (he.sub (by omega)), Agree.usizeAt h2 (he.sub (by omega)), h3⟩

/-- The block a `Vec` at `a` owns, from its `VecAt`. -/
theorem ownedBlock_of {a p : BitVec 64} {cap : Nat} (h0 : UsizeAt d a cap) (h1 : UsizeAt d (off a 8) p.toNat)
    (elem : Nat) : ownedBlock d a elem = if cap = 0 then [] else [(p, elem * cap)] := by
  unfold ownedBlock
  rw [wordOf_usizeAt h0, wordOf_usizeAt h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `ownedBlock` reads the `Vec`'s first 16 bytes. -/
theorem ownedBlock_agree {a : BitVec 64} (he : Agree d d' a 16) (elem : Nat) :
    ownedBlock d' a elem = ownedBlock d a elem := by
  unfold ownedBlock
  rw [wordOf_congr (d := d') (d' := d) (a := a) fun i hi ↦ he i (by omega),
    wordOf_congr (d := d') (d' := d) (a := off a 8) fun i hi ↦ he.sub (o := 8) (k := 8) (by omega) i hi]

/-- Byte `k < elem·cap` of the block a non-empty `Vec` at `a` owns. -/
theorem mem_ownedBlock {a p : BitVec 64} {cap : Nat} (h0 : UsizeAt d a cap) (h1 : UsizeAt d (off a 8) p.toNat)
    (hc : cap ≠ 0) {elem k : Nat} (hk : k < elem * cap) :
    InRegions (ownedBlock d a elem) (p + BitVec.ofNat 64 k) := by
  rw [ownedBlock_of h0 h1, ite_eq_right_of_eq_false _ _ (eq_false hc)]
  exact ⟨_, List.mem_singleton_self _, inRange_add hk⟩

end

/-! ## Rows -/

/-- A row predicate reads `size` bytes. -/
def RowLocal {α : Type} (size : Nat) (rowAt : DataMem → BitVec 64 → α → Prop) : Prop :=
  ∀ d d' a r, rowAt d a r → Agree d d' a size → rowAt d' a r

theorem u32_agree {d d' : DataMem} {a : BitVec 64} {n o : Nat} (h : U32At d (off a o) n) {size : Nat}
    (he : Agree d d' a size) (ho : o + 4 ≤ size) : U32At d' (off a o) n :=
  Agree.wordAt h (he.sub ho)

theorem u32_agree0 {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : U32At d a n) {size : Nat}
    (he : Agree d d' a size) (ho : 4 ≤ size) : U32At d' a n :=
  Agree.wordAt h fun i hi ↦ he i (by omega)

theorem xrowLocal : RowLocal 24 XrowAt := fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5⟩ he ↦
  ⟨u32_agree0 h0 he (by omega), u32_agree h1 he (by omega), u32_agree h2 he (by omega), u32_agree h3 he (by omega),
    u32_agree h4 he (by omega), u32_agree h5 he (by omega)⟩

theorem srowLocal : RowLocal 16 SrowAt := fun _ _ _ _ ⟨h0, h1, h2, h3⟩ he ↦
  ⟨u32_agree0 h0 he (by omega), u32_agree h1 he (by omega), u32_agree h2 he (by omega), u32_agree h3 he (by omega)⟩

theorem drowLocal : RowLocal 24 DrowAt := fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5⟩ he ↦
  ⟨u32_agree0 h0 he (by omega), u32_agree h1 he (by omega), u32_agree h2 he (by omega), u32_agree h3 he (by omega),
    u32_agree h4 he (by omega), u32_agree h5 he (by omega)⟩

theorem jrowLocal : RowLocal 24 JrowAt := fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5⟩ he ↦
  ⟨u32_agree0 h0 he (by omega), u32_agree h1 he (by omega), u32_agree h2 he (by omega), u32_agree h3 he (by omega),
    u32_agree h4 he (by omega), u32_agree h5 he (by omega)⟩

theorem krowLocal : RowLocal 176 KrowAt := fun _ _ _ _ ⟨hp, hpw, hr, hrw, hf, hpc, hfp, hbr⟩ he ↦
  ⟨hp, fun j hj ↦ Agree.wordAt (hpw j hj) (he.sub (by omega)), hr,
    fun j hj ↦ u32_agree (hrw j hj) he (by omega), Agree.wordAt hf (he.sub (by omega)),
    u32_agree hpc he (by omega), u32_agree hfp he (by omega), u32_agree hbr he (by omega)⟩

section
variable {d d' : DataMem} {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop}

/-- **A table's rows read their 32 bytes and their blocks**, and their blocks are the same. -/
theorem RowsAt.congr (hloc : RowLocal size rowAt) {a : BitVec 64} {rows : Array α} (h : RowsAt size rowAt d a rows)
    (he : Agree d d' a 32) (hag : ∀ q, InRegions (rowsBlocks d a size) q → d'.get? q = d.get? q) :
    RowsAt size rowAt d' a rows ∧ rowsBlocks d' a size = rowsBlocks d a size := by
  obtain ⟨hnw, hlen, cp, nc, hv, hrows⟩ := h
  obtain ⟨cap, h0, h1, h2, hrest⟩ := hv
  have hnc := hrest.1
  have hob : ∀ q, InRegions (ownedBlock d a 24) q → InRegions (rowsBlocks d a size) q := fun q ⟨b, hb, hq⟩ ↦
    ⟨b, List.mem_append_left _ hb, hq⟩
  -- the chunk headers: chunk `c < nc` at `cp + 24 c`, inside the chunks' buffer
  have hhdr : ∀ c < nc, Agree d d' (off cp (24 * c)) 24 := fun c hc i hi ↦ by
    rw [addr_add]
    exact hag _ (hob _ (mem_ownedBlock h0 h1 (by omega) (by omega)))
  have hcb : ∀ c < nc, ownedBlock d' (off cp (24 * c)) size = ownedBlock d (off cp (24 * c)) size :=
    fun c hc ↦ ownedBlock_agree (fun i hi ↦ hhdr c hc i (by omega)) size
  have hblocks : rowsBlocks d' a size = rowsBlocks d a size := by
    unfold rowsBlocks
    dsimp only
    have e8 : wordOf d' (off a 8) 8 = wordOf d (off a 8) 8 :=
      wordOf_congr (d := d') (d' := d) fun i hi ↦ (he.sub (o := 8) (k := 8) (by omega)) i hi
    have e16 : wordOf d' (off a 16) 8 = wordOf d (off a 16) 8 :=
      wordOf_congr (d := d') (d' := d) fun i hi ↦ (he.sub (o := 16) (k := 8) (by omega)) i hi
    rw [ownedBlock_agree (fun i hi ↦ he i (by omega)) 24, e8, e16]
    congr 1
    apply List.flatMap_congr
    intro c hc
    rw [List.mem_range, wordOf_usizeAt h2] at hc
    rw [wordOf_usizeAt h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hcb c hc
  refine ⟨⟨hnw, Agree.usizeAt hlen (he.sub (by omega)), cp, nc,
    vecAt_agree ⟨cap, h0, h1, h2, hrest⟩ (fun i hi ↦ he i (by omega)), fun i hi ↦ ?_⟩, hblocks⟩
  obtain ⟨hc, hnwc, p, len, hvc, hr, hnwr, hrow⟩ := hrows i hi
  obtain ⟨capc, c0, c1, c2, hrc⟩ := hvc
  have hlc := hrc.1
  refine ⟨hc, hnwc, p, len, vecAt_agree ⟨capc, c0, c1, c2, hrc⟩ (hhdr _ hc), hr, hnwr, hloc _ _ _ _ hrow ?_⟩
  -- the row, inside its chunk's buffer
  intro j hj
  rw [addr_add]
  refine hag _ ⟨(p, size * capc), ?_, inRange_add ?_⟩
  · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i / 2 ^ 14, ?_, ?_⟩)
    · rw [List.mem_range, wordOf_usizeAt h2]
      exact hc
    · rw [wordOf_usizeAt h1, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        ownedBlock_of c0 c1, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      exact List.mem_singleton_self _
  · have : size * (i % 2 ^ 14) + size ≤ size * capc := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

end

/-! ## The trace -/

/-- **The trace reads its 224 bytes and its blocks** (`traceBlocks`): in a memory that agrees there, it is the same
trace, with the same blocks. -/
theorem TraceAt.congr {d d' : DataMem} {a : BitVec 64} {tr : ProverAsm.Model.Witness.Tables.Trace}
    {bc : Array Nat} {n : Nat} (h : TraceAt d a tr bc n)
    (hag : ∀ q, (InRange a 224 q ∨ InRegions (traceBlocks d a) q) → d'.get? q = d.get? q) :
    TraceAt d' a tr bc n ∧ traceBlocks d' a = traceBlocks d a := by
  obtain ⟨hx, hm, hs, hd, hj, hk, ⟨p, hv, hbc⟩, hn⟩ := h
  have he : Agree d d' a 224 := fun i hi ↦ hag _ (.inl (inRange_add hi))
  have sub : ∀ {bs : List (BitVec 64 × Nat)}, (∀ b ∈ bs, b ∈ traceBlocks d a) →
      ∀ q, InRegions bs q → d'.get? q = d.get? q := fun hs q ⟨b, hbm, hq⟩ ↦ hag q (.inr ⟨b, hs b hbm, hq⟩)
  open List in
  have m1 : ∀ b ∈ rowsBlocks d a 24, b ∈ traceBlocks d a := fun b hb ↦
    mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_left _ hb)))))
  open List in
  have m2 : ∀ b ∈ rowsBlocks d (off a 32) 24, b ∈ traceBlocks d a := fun b hb ↦
    mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_right _ hb)))))
  open List in
  have m3 : ∀ b ∈ rowsBlocks d (off a 64) 16, b ∈ traceBlocks d a := fun b hb ↦
    mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_right _ hb))))
  open List in
  have m4 : ∀ b ∈ rowsBlocks d (off a 96) 24, b ∈ traceBlocks d a := fun b hb ↦
    mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_right _ hb)))
  open List in
  have m5 : ∀ b ∈ rowsBlocks d (off a 128) 24, b ∈ traceBlocks d a := fun b hb ↦
    mem_append_left _ (mem_append_left _ (mem_append_right _ hb))
  open List in
  have m6 : ∀ b ∈ rowsBlocks d (off a 160) 176, b ∈ traceBlocks d a := fun b hb ↦
    mem_append_left _ (mem_append_right _ hb)
  have m7 : ∀ b ∈ ownedBlock d (off a 192) 4, b ∈ traceBlocks d a := fun b hb ↦ List.mem_append_right _ hb
  have rx := hx.congr xrowLocal (fun i hi ↦ he i (by omega)) (sub m1)
  have rm := hm.congr xrowLocal (he.sub (by omega)) (sub m2)
  have rs := hs.congr srowLocal (he.sub (by omega)) (sub m3)
  have rd := hd.congr drowLocal (he.sub (by omega)) (sub m4)
  have rj := hj.congr jrowLocal (he.sub (by omega)) (sub m5)
  have rk := hk.congr krowLocal (he.sub (by omega)) (sub m6)
  obtain ⟨cap, h0, h1, h2, hrest⟩ := hv
  have hbcb : ownedBlock d' (off a 192) 4 = ownedBlock d (off a 192) 4 :=
    ownedBlock_agree (he.sub (by omega)) 4
  refine ⟨⟨rx.1, rm.1, rs.1, rd.1, rj.1, rk.1, ⟨p, ⟨cap, Agree.usizeAt h0 (he.sub (by omega)),
    Agree.usizeAt h1 ((he.sub (o := 192) (k := 24) (by omega)).sub (by omega)),
    Agree.usizeAt h2 ((he.sub (o := 192) (k := 24) (by omega)).sub (by omega)), hrest⟩,
    fun i hi ↦ Agree.wordAt (hbc i hi) fun j hj ↦ ?_⟩, Agree.usizeAt hn (he.sub (by omega))⟩, ?_⟩
  · rw [addr_add]
    exact sub m7 _ (mem_ownedBlock h0 h1 (by omega) (by omega))
  · unfold traceBlocks
    rw [rx.2, rm.2, rs.2, rd.2, rj.2, rk.2, hbcb]

end

#guard_axioms TraceAt.congr

end ProverAsm.Contract.Layout
