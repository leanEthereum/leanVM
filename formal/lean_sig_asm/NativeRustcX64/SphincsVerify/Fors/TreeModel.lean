module

public import NativeRustcX64.SphincsVerify.Fors.TreeSpec
public import NativeRustcX64.SphincsVerify.Fors.TreeGlue
public import NativeRustcX64.InlineTh.Model
public import NativeRustc.Sphincs.SigMem
public import NativeRustc.Sphincs.Address

/-!
# One FORS tree's model facts (x86-64)

Tree `c`'s leaf index (`leafOf`, below `2 ^ 10`), opening (`openingOf`), a level's step (`forsStep`:
`th` of the node's address and the children, the bit `z` of the leaf index saying which is left),
the value after `z` steps (`forsUpTo`) and the root (`forsRoot_eq`: after 10); the lengths of the
signature's pieces in memory (`length_sigImage`), tree `c`'s path nodes and secret in the image
(`Inputs.pathNode`, `Inputs.secret`); `th` of a short input (`th_short`); a node's address in its
pieces (`nodeAdrs_eq`, `leafAdrs_eq`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- Tree `c`'s leaf index. -/
def leafOf (r : Run) (c : Nat) : Nat := r.leaves.getD c 0

/-- Tree `c`'s opening. -/
def openingOf (r : Run) (c : Nat) : ForsTreeOpening := r.sig.fors.getD c ⟨[], []⟩

/-- Tree `c`'s path node at height `z`. -/
def pathNode (r : Run) (c z : Nat) : List UInt8 := (openingOf r c).path.getD z []

/-- A step of tree `c` at height `z` from the current value `cur`. -/
def forsStep (r : Run) (c : Nat) (cur : List UInt8) (z : Nat) : List UInt8 :=
  forsNode r.seed r.idx c (z + 1) (leafOf r c >>> (z + 1))
    (if leafOf r c >>> z &&& 1 = 0 then cur ++ pathNode r c z else pathNode r c z ++ cur)

/-- **Tree `c`'s value after `z` steps** from its leaf. -/
def forsUpTo (r : Run) (c z : Nat) : List UInt8 :=
  (List.range z).foldl (forsStep r c)
    (forsLeaf r.seed r.idx c (leafOf r c) (openingOf r c).secret)

/-- The children at height `z`: the current value and the path's node, bit `z` of the leaf index
saying which is left. -/
def childrenOf (r : Run) (c z : Nat) : List UInt8 :=
  if leafOf r c >>> z &&& 1 = 0 then forsUpTo r c z ++ pathNode r c z
  else pathNode r c z ++ forsUpTo r c z

/-- The address of the node above height `z`. -/
def nodeAdrsOf (r : Run) (c z : Nat) : List UInt8 :=
  forsNodeAdrs r.idx c (z + 1) (leafOf r c >>> (z + 1))

/-- The pointer to tree `c`'s opening in the frame, as a word. -/
def addr (r : Run) (o : Nat) : UInt64 := UInt64.ofBitVec (r.off o)

/-- The first `c` roots in memory. -/
theorem forsRoots_succ (r : Run) (c : Nat) : r.forsRoots (c + 1) = r.forsRoots c ++ r.forsRoot c := by
  simp [Run.forsRoots, List.range_succ]

theorem forsStep_eq (r : Run) (c z : Nat) :
    forsStep r c (forsUpTo r c z) z = th r.seed (nodeAdrsOf r c z) (childrenOf r c z) := by
  unfold forsStep childrenOf nodeAdrsOf pathNode forsNode
  split <;> rfl

theorem forsUpTo_succ (r : Run) (c z : Nat) :
    forsUpTo r c (z + 1) = forsStep r c (forsUpTo r c z) z := by
  simp only [forsUpTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## Lengths -/

theorem length_seed (r : Run) : r.seed.length = 18 := by
  show (r.pkB.take 18).length = 18
  simp [r.hpk]

theorem length_th (seed adrs m : List UInt8) : (th seed adrs m).length = 18 := by
  rw [th, List.length_take, length_hashBytes]
  rfl

theorem length_forsUpTo (r : Run) (c z : Nat) : (forsUpTo r c z).length = 18 := by
  induction z with
  | zero => exact length_th _ _ _
  | succ z ih => rw [forsUpTo_succ]; exact length_th _ _ _

theorem length_pathNode (r : Run) {c z : Nat} (hc : c < 28) (hz : z < 10) :
    (pathNode r c z).length = 18 :=
  SigMemBytes.length_forsPath_getD r.sigB r.hsig hc hz

theorem length_secret (r : Run) {c : Nat} (hc : c < 28) : (openingOf r c).secret.length = 18 :=
  SigMemBytes.length_forsSecret r.sigB r.hsig hc

theorem length_childrenOf (r : Run) {c z : Nat} (hc : c < 28) (hz : z < 10) :
    (childrenOf r c z).length = 36 := by
  unfold childrenOf
  split <;> simp [length_forsUpTo, length_pathNode r hc hz]

theorem length_path (r : Run) {c : Nat} (hc : c < 28) : (openingOf r c).path.length = 10 :=
  SigMemBytes.length_forsPath r.sigB hc

/-- **The root** is the value after the path's 10 steps. -/
theorem forsRoot_eq (r : Run) {c : Nat} (hc : c < 28) : r.forsRoot c = forsUpTo r c 10 := by
  unfold Run.forsRoot forsUpTo leafOf openingOf pathFold
  rw [show (r.sig.fors.getD c ⟨[], []⟩).path.length = 10 from length_path r hc]
  rfl

theorem length_forsRoot (r : Run) {c : Nat} (hc : c < 28) : (r.forsRoot c).length = 18 := by
  rw [forsRoot_eq r hc]; exact length_forsUpTo r c 10

theorem length_forsRoots (r : Run) : ∀ {c : Nat}, c ≤ 28 → (r.forsRoots c).length = 18 * c
  | 0, _ => rfl
  | c + 1, h => by
    rw [forsRoots_succ, List.length_append, length_forsRoots r (by omega), length_forsRoot r (by omega)]
    omega

/-- A bit of the digest. -/
theorem digestBit_le (d : List UInt8) (p : Nat) : digestBit d p ≤ 1 := by
  unfold digestBit
  rw [UInt8.toNat_and]
  exact Nat.and_le_right

/-- Folding bits stays below `2 ^ (n + k)`. -/
theorem foldl_bits_lt (g : Nat → Nat) (hg : ∀ j, g j ≤ 1) :
    ∀ (l : List Nat) (v n : Nat), v < 2 ^ n →
      l.foldl (fun v j ↦ v <<< 1 ||| g j) v < 2 ^ (n + l.length)
  | [], v, n, h => by simpa using h
  | j :: l, v, n, h => by
    rw [List.foldl_cons, List.length_cons, show n + (l.length + 1) = (n + 1) + l.length by omega]
    apply foldl_bits_lt g hg l
    have hb : g j < 2 ^ (n + 1) := by
      have := hg j
      have : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
      omega
    apply Nat.or_lt_two_pow _ hb
    rw [Nat.shiftLeft_eq, Nat.pow_succ]
    omega

/-- The 28 leaves. -/
theorem length_leaves (r : Run) : r.leaves.length = 28 := by
  show (digestFields _).2.length = 28
  simp [digestFields]

/-- **A leaf index is ten bits.** -/
theorem leafOf_lt (r : Run) {c : Nat} (hc : c < 28) : leafOf r c < 1024 := by
  have h : r.leaves = (List.range 28).map fun c ↦
      (List.range 10).foldl (fun v j ↦ v <<< 1 ||| digestBit (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msgB) (10 * c + j)) 0 := rfl
  unfold leafOf
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
    Option.map_some, Option.getD_some]
  exact foldl_bits_lt (fun j ↦ digestBit _ (10 * c + j)) (fun j ↦ digestBit_le _ _) _ 0 0
    (by decide)

/-! ## The signature's image -/

theorem length_sigImage (r : Run) : (sigImage r.sig).length = 9930 := by
  have h1 := SigMemBytes.length_forsMem r.sigB r.hsig
  have h2 := SigMemBytes.length_layersMem r.sigB r.hsig
  have h3 := SigMemBytes.length_pathsMem r.sigB r.hsig
  have h4 := SigMemBytes.length_randomizer r.sigB r.hsig
  change (((sigOfBytes r.sigB).fors.map openingMem).flatten ++
    (((sigOfBytes r.sigB).layers.map layerMem).flatten ++
      ((sigOfBytes r.sigB).paths.flatten ++ (sigOfBytes r.sigB).randomizer))).length = 9930
  simp only [List.length_append]
  omega

/-- The openings' bytes of the image are the layout `sigMem` shares. -/
theorem sigImage_prefix (r : Run) {k m : Nat} (h : k + m ≤ 5544) :
    ((sigImage r.sig).drop k).take m = ((sigMem (sigOfBytes r.sigB)).drop k).take m := by
  have h1 := SigMemBytes.length_forsMem r.sigB r.hsig
  change (((((sigOfBytes r.sigB).fors.map openingMem).flatten ++
    (((sigOfBytes r.sigB).layers.map layerMem).flatten ++
      ((sigOfBytes r.sigB).paths.flatten ++ (sigOfBytes r.sigB).randomizer))).drop k).take m) = _
  rw [sigMem, drop_take_append_left _ _ (by omega), drop_take_append_left _ _ (by omega)]

/-- **Tree `c`'s path node `z`** in the signature's image. -/
theorem Inputs.pathNode [Labels] {r : Run} {m : MachineData} (h : r.Inputs m) {c z : Nat}
    (hc : c < 28) (hz : z < 10) :
    BytesAt m.dmem (r.off (14508 + 198 * c + 18 * z)) (pathNode r c z) := by
  have := BytesAt.slice h.2 (198 * c + 18 * z) 18
  rw [Run.off_add, show 14508 + (198 * c + 18 * z) = 14508 + 198 * c + 18 * z by omega,
    sigImage_prefix r (by omega), SigMemBytes.sigMem_path r.sigB r.hsig hc hz] at this
  exact this

/-- **Tree `c`'s secret** in the signature's image. -/
theorem Inputs.secret [Labels] {r : Run} {m : MachineData} (h : r.Inputs m) {c : Nat}
    (hc : c < 28) : BytesAt m.dmem (r.off (14688 + 198 * c)) (openingOf r c).secret := by
  have := BytesAt.slice h.2 (198 * c + 180) 18
  rw [Run.off_add, show 14508 + (198 * c + 180) = 14688 + 198 * c by omega,
    sigImage_prefix r (by omega), SigMemBytes.sigMem_secret r.sigB r.hsig hc] at this
  exact this

/-! ## `th` of a short input -/

/-- **`th` of a short input**: the first 18 bytes of `keccak_f` of the padded input XORed into
the zero state. -/
theorem th_short {seed adrs m : List UInt8} (h : (seed ++ adrs ++ m).length < 136) :
    th seed adrs m =
      (keccakF (xorBlock (List.replicate 200 0) (finalBlock (seed ++ adrs ++ m)))).take 18 := by
  rw [th, NativeRustcX64.InlineTh.hashBytes_short h, List.take_take]
  rfl

/-! ## Addresses -/

/-- A FORS node's address in its pieces: layer 0, the bottom key's tree, type 3, its leaf, the
height, the index across the trees. -/
theorem nodeAdrs_eq' (r : Run) (c z j : Nat) :
    forsNodeAdrs r.idx c z j = 0 :: (be64 (r.key 0).tree ++ (3 :: (be32 (r.key 0).leaf ++
      (be32 z.toUInt32 ++ be32 ((c <<< (10 - z)) + j).toUInt32)))) := rfl

theorem length_forsNodeAdrs (idx : UInt64) (c z j : Nat) : (forsNodeAdrs idx c z j).length = 22 :=
  rfl

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
