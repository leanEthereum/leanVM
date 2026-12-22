module

public import ProverAsm.Commit.X64.Merkle.Gen
public import ProverAsm.Commit.X64.Merkle.EvalA
public import NativeRustcX64.Hasher.Bytes

/-!
# A leaf's memory in `MerkleBuilder::new`

The bytes a walk's leaf writes, as statements on memory: a word (`usize_write`), zeros (`zeros_write`),
a copy of the bytes the environment held elsewhere in the region (`copy_write`). The checks on the leaf
(`zeroOk`, `copyOk`) are closed computations.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement.Commit

@[expose] public section

/-- The `n` bytes at `o` of region `r` are zero words of the leaf. -/
def zeroOk (S : SState) (r o n : Nat) : Bool :=
  (List.range n).all fun j => findWrite r (o + j) S.mem == some (.lit 0, j % 8)

/-- The `n` bytes at `o` of region `r` are the environment's words at `src`. -/
def copyOk (S : SState) (r o src n : Nat) : Bool :=
  (List.range n).all fun j => findWrite r (o + j) S.mem == some (.load r (src + 8 * (j / 8)) 8, j % 8)

/-- The leaf wrote none of the `n` bytes at `o` of region `r`. -/
def keptOk (S : SState) (r o n : Nat) : Bool :=
  (List.range n).all fun j => findWrite r (o + j) S.mem == none

/-- The `n` bytes at `o` of region `r` are the environment's words at `src` of region `r'`. -/
def copyOk2 (S : SState) (r o r' src n : Nat) : Bool :=
  (List.range n).all fun j => findWrite r (o + j) S.mem == some (.load r' (src + 8 * (j / 8)) 8, j % 8)

/-- `x << 8`. -/
def shl8S (x : Sym) : Sym := .bin .shl .W64 x (.lit 8)

/-- `3` plus `w << 32`: a word whose low 32 bits are `3`. -/
def lo3S (w : Sym) : Sym := .bin .add .W64 (.lit 3) (shl8S (shl8S (shl8S (shl8S w))))

/-- A binary operation's left and right operands. -/
def argL : Sym → Sym
  | .bin _ _ a _ => a
  | s => s

def argR : Sym → Sym
  | .bin _ _ _ b => b
  | s => s

/-- `v` is `lo3S w`, `w` read off `v`. -/
def lo3 (v : Sym) : Bool := v == lo3S (argL (argL (argL (argL (argR v)))))

/-- The 8 bytes at `o` of region `r` are a word of the leaf whose low 32 bits are `3`. -/
def word3Ok (S : SState) (r o : Nat) : Bool :=
  match findWrite r o S.mem with
  | some (v, 0) => lo3 v && (List.range 8).all fun t => findWrite r (o + t) S.mem == some (v, t)
  | _ => false

/-- The 8 bytes at `o` of region `r` are the word `v` of the leaf. -/
def wordOk (S : SState) (r o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun t => findWrite r (o + t) S.mem == some (v, t)

end

public section

variable [Kraken.Labels] {env : Env} {S : SState} {d : MachineData}

omit [Kraken.Labels] in
theorem toUInt64_toNat (x : BitVec 64) : x.toNat.toUInt64 = UInt64.ofBitVec x := by
  apply UInt64.toNat_inj.mp
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt x.isLt]
  rfl

/-- **A word the leaf wrote** is a `usize`. -/
theorem usize_write (hm : Match env S d) {r o : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + 8 ≤ sz) {v : Sym} (hw : wordOk S r o v = true)
    {n : Nat} (hv : (v.eval env).toNat = n) : UsizeAt d.dmem (b + BitVec.ofNat 64 o) n := by
  have hw' : ∀ t < 8, findWrite r (o + t) S.mem = some (v, t) := fun t ht =>
    beq_iff_eq.mp (List.all_eq_true.mp hw t (List.mem_range.mpr ht))
  refine ⟨hv ▸ (v.eval env).isLt, ?_⟩
  rw [← hv, toUInt64_toNat, NativeRustcX64.Hasher.wordBytes_ofBitVec]
  exact hm.bytesAt_write hb hle hw'

/-- **Zero words the leaf wrote.** -/
theorem zeros_write (hm : Match env S d) {r o n : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) (hw : zeroOk S r o n = true) :
    BytesAt d.dmem (b + BitVec.ofNat 64 o) (List.replicate n 0) := by
  intro j hj
  rw [List.length_replicate] at hj
  have h := beq_iff_eq.mp (List.all_eq_true.mp hw j (List.mem_range.mpr hj))
  rw [addr_add, hm.mem r b sz hb (o + j) (by omega)]
  unfold memByte
  rw [h, List.getElem_replicate]
  show some (byteOf (BitVec.ofNat 64 0) (j % 8)) = some 0
  simp [byteOf]

/-- **A byte the leaf did not write** is as the environment held it. -/
theorem kept_get (hm : Match env S d) {r o n : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) (hw : keptOk S r o n = true)
    {j : Nat} (hj : j < n) :
    d.dmem.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      env.mem0.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp hw j (List.mem_range.mpr hj))
  rw [addr_add, hm.mem r b sz hb (o + j) (by omega)]
  unfold memByte
  rw [h]

/-- **Bytes the leaf did not write** are as the environment held them. -/
theorem kept_write (hm : Match env S d) {r o n : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) (hw : keptOk S r o n = true)
    {bs : List UInt8} (hn : bs.length = n) (hsrc : BytesAt env.mem0 (b + BitVec.ofNat 64 o) bs) :
    BytesAt d.dmem (b + BitVec.ofNat 64 o) bs := fun j hj => by
  rw [kept_get hm hb hle hw (hn ▸ hj)]
  exact hsrc j hj

/-- **A byte the leaf copied** from region `r'`. -/
theorem copy_get2 (hm : Match env S d) {r o r' src n : Nat} {b b' : BitVec 64} {sz sz' : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) (hb' : env.regions[r']? = some (b', sz'))
    (hw : copyOk2 S r o r' src n = true) {j : Nat} (hj : j < n)
    (hmap : (env.mem0.get? (b' + BitVec.ofNat 64 (src + j))).isSome) :
    d.dmem.get? (b + BitVec.ofNat 64 (o + j)) = env.mem0.get? (b' + BitVec.ofNat 64 (src + j)) := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp hw j (List.mem_range.mpr hj))
  rw [hm.mem r b sz hb (o + j) (by omega)]
  unfold memByte
  rw [h]
  show some (byteOf (env.load r' (src + 8 * (j / 8)) 8) (j % 8)) = _
  rw [byteOf_load (Nat.mod_lt _ (by decide)) (Nat.le_refl 8), Env.base_eq hb',
    show src + 8 * (j / 8) + j % 8 = src + j by omega]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hmap
  rw [hv]
  rfl

theorem lo3_eval {v : Sym} (h : lo3 v = true) : (v.eval env).toNat % 2 ^ 32 = 3 := by
  rw [lo3, beq_iff_eq] at h
  have e : ∀ x : Sym, ((shl8S x).eval env).toNat = (x.eval env).toNat * 256 % 2 ^ 64 := by
    intro x
    show (ext .W64 (low .W64 (x.eval env) <<< shiftCount .W64 (BitVec.ofNat 64 8))).toNat = _
    rw [low_W64, ext_W64, BitVec.toNat_shiftLeft, shiftCount_8, Nat.shiftLeft_eq]
  generalize argL (argL (argL (argL (argR v)))) = w at h
  subst h
  show (ext .W64 (low .W64 (BitVec.ofNat 64 3) + low .W64 (Sym.eval env _))).toNat % 2 ^ 32 = 3
  rw [low_W64, low_W64, ext_W64, BitVec.toNat_add, e, e, e, e, BitVec.toNat_ofNat]
  have := (w.eval env).isLt
  omega

/-- **A word the leaf wrote whose low 32 bits are `3`**: the 4 bytes hold `3`. -/
theorem word3_write (hm : Match env S d) {r o : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + 8 ≤ sz) (hw : word3Ok S r o = true) :
    ProverAsm.Runtime.WordAt d.dmem (b + BitVec.ofNat 64 o) 4 3 := by
  unfold word3Ok at hw
  split at hw
  · rename_i v hv
    simp only [Bool.and_eq_true] at hw
    have h3 := lo3_eval (env := env) hw.1
    have hx : ∀ t < 4, d.dmem.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 t) =
        some (byteOf (v.eval env) t) := fun t ht => by
      have h := beq_iff_eq.mp (List.all_eq_true.mp hw.2 t (List.mem_range.mpr (by omega)))
      rw [addr_add, hm.mem r b sz hb (o + t) (by omega)]
      unfold memByte
      rw [h]
    refine ⟨fun t ht => by rw [hx t ht]; rfl, ?_⟩
    unfold ProverAsm.Runtime.wordOf
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.map_append, List.sum_append]
    rw [hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 3 (by decide)]
    simp only [Option.getD_some, byteOf, UInt8.toNat_ofNat', Nat.reducePow, Nat.reduceMul]
    omega
  · cases hw

/-- **A copy the leaf wrote** of the environment's words at `src` in the same region. -/
theorem copy_write (hm : Match env S d) {r o src n : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) (hw : copyOk S r o src n = true)
    {bs : List UInt8} (hn : bs.length = n) (hsrc : BytesAt env.mem0 (b + BitVec.ofNat 64 src) bs) :
    BytesAt d.dmem (b + BitVec.ofNat 64 o) bs := by
  intro j hj
  have h := beq_iff_eq.mp (List.all_eq_true.mp hw j (List.mem_range.mpr (hn ▸ hj)))
  rw [addr_add, hm.mem r b sz hb (o + j) (by omega)]
  unfold memByte
  rw [h]
  simp only [Option.some.injEq]
  show byteOf (env.load r (src + 8 * (j / 8)) 8) (j % 8) = _
  rw [byteOf_load (Nat.mod_lt _ (by decide)) (Nat.le_refl 8), Env.base_eq hb,
    show src + 8 * (j / 8) + j % 8 = src + j by omega, ← addr_add, hsrc j hj]
  rfl

end

end ProverAsm.Commit.X64.Merkle
