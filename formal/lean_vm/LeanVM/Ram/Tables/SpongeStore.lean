module

public import EthLib.Base.DMap
public import EthLib.Cryptography.Proofs.Hash.Keccak.Extract
public import LeanVM.Ram.Tables.Keys
public import LeanVM.Ram.Lang.Shapes

/-!
# The store of Keccak-256's sponge graph in the dictionary

EthLib's replay of a transcript keeps the sponge graph in one lawful map (`MapGraph`), its keys
a family per table. On the RAM that map is the dictionary (`Ram.Dict`):

* each family of keys is a table (`tagKey`), a state or a block packed as one number at fixed
  widths (`packState`, `packBlock`), an index key as its digest's number and its length;
* a value `v` is stored as `v + 1`, so `0`, where never written, reads as absent; a node's
  depth, parent and block are the exception, its state (stored as `v + 1`) marking it present;
* a node's record takes four tables, one per field, each read and written at the price of a
  small key.

The map laws hold (`instDMap`), so EthLib's theorems about the replay hold at the dictionary. The
store uses tables `0` to `9` only, so the replay keeps every other table
(`keepsTags_transcriptGraphOn256`).
-/

@[expose] public section

namespace LeanVM.Ram.SpongeStore

open EthLib.Base EthLib.Cryptography.Sponge
open EthLib.Cryptography.Sponge.MapGraph (Key Val NodeData Hits)

/-- The keys of the store of Keccak-256's sponge graph. -/
abbrev GKey : Type := EthLib.Cryptography.Hash.Keccak.GraphKey256

/-- A Keccak sponge state. -/
abbrev St : Type := SpongeState (BitVec 256) (BitVec 832) (BitVec 512)

/-! ## Numbers of states, blocks and index keys -/

theorem or_shiftLeft {a b n : ℕ} (h : a < 2 ^ n) : a ||| b <<< n = a + b * 2 ^ n := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, Nat.add_comm]

/-- A state as one number: its output, the rest of its rate, its capacity, at fixed widths. -/
def packState (s : St) : ℕ := s.1.1.toNat ||| s.1.2.toNat <<< 256 ||| s.2.toNat <<< 1088

/-- The state of a number's low `1600` bits. -/
def unpackState (n : ℕ) : St :=
  ((BitVec.ofNat 256 n, BitVec.ofNat 832 (n >>> 256)), BitVec.ofNat 512 (n >>> 1088))

theorem add_mul_pow_lt {n m : ℕ} (a : BitVec n) (b : BitVec m) :
    a.toNat + b.toNat * 2 ^ n < 2 ^ (n + m) := by
  have ha := a.isLt
  have hb := b.isLt
  calc a.toNat + b.toNat * 2 ^ n < (b.toNat + 1) * 2 ^ n := by rw [Nat.succ_mul]; omega
    _ ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hb
    _ = 2 ^ (n + m) := by rw [pow_add, Nat.mul_comm]

theorem packState_eq (s : St) :
    packState s = s.1.1.toNat + s.1.2.toNat * 2 ^ 256 + s.2.toNat * 2 ^ 1088 := by
  have h := add_mul_pow_lt s.1.1 s.1.2
  rw [show 256 + 832 = 1088 from rfl] at h
  rw [packState, or_shiftLeft s.1.1.isLt, or_shiftLeft h]

/-- **A state is read back from its number.** -/
theorem unpackState_packState (s : St) : unpackState (packState s) = s := by
  obtain ⟨⟨o, e⟩, c⟩ := s
  have ho := o.isLt
  have he := e.isLt
  have hc := c.isLt
  rw [unpackState, packState_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_ofNat]
  · omega
  · omega
  · omega

theorem packState_inj {s s' : St} : packState s = packState s' ↔ s = s' :=
  ⟨fun h ↦ by rw [← unpackState_packState s, h, unpackState_packState], fun h ↦ h ▸ rfl⟩

/-- A block as one number: its output part, then the rest of the rate. -/
def packBlock (B : BitVec 256 × BitVec 832) : ℕ := B.1.toNat ||| B.2.toNat <<< 256

/-- The block of a number's low `1088` bits. -/
def unpackBlock (n : ℕ) : BitVec 256 × BitVec 832 :=
  (BitVec.ofNat 256 n, BitVec.ofNat 832 (n >>> 256))

theorem unpackBlock_packBlock (B : BitVec 256 × BitVec 832) : unpackBlock (packBlock B) = B := by
  obtain ⟨o, e⟩ := B
  have ho := o.isLt
  have he := e.isLt
  rw [unpackBlock, packBlock, or_shiftLeft ho, Nat.shiftRight_eq_div_pow]
  refine Prod.ext ?_ ?_ <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ofNat]
  · omega
  · omega

/-- The number of an index key: the digest's little-endian number, then the length. -/
def indexKey (k : Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) : ℕ :=
  Lang.bytesNat k.1 ||| k.2 <<< 256

theorem indexKey_inj {k k' : Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ} :
    indexKey k = indexKey k' ↔ k = k' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hb : ∀ v : Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256,
      Lang.bytesNat v < 2 ^ 256 := fun v ↦ Lang.bytesNat_lt v
  rw [indexKey, indexKey, or_shiftLeft (hb _), or_shiftLeft (hb _)] at h
  have h1 : Lang.bytesNat k.1 = Lang.bytesNat k'.1 := by have := hb k.1; have := hb k'.1; omega
  have h2 : k.2 = k'.2 := by have := hb k.1; have := hb k'.1; omega
  refine Prod.ext ?_ h2
  rw [← Lang.bytesOfFin_bytesNat k.1, ← Lang.bytesOfFin_bytesNat k'.1]
  congr 1
  exact Fin.ext h1

/-! ## Values as numbers -/

/-- How many nodes have a key, as a number: `0` for several, `w + 1` for node `w` alone. -/
def encHits : Hits → ℕ
  | .one w => w + 1
  | .many => 0

/-- The count of a number. -/
def decHits (n : ℕ) : Hits := if n = 0 then .many else .one (n - 1)

theorem decHits_encHits (h : Hits) : decHits (encHits h) = h := by
  cases h <;> simp [decHits, encHits]

/-- A node's parent, as a number: `0` at the root, `p + 1` for parent `p`. -/
def encParent : Option (ℕ × (BitVec 256 × BitVec 832)) → ℕ
  | some (p, _) => p + 1
  | none => 0

/-- The block to a node from its parent, as a number (`0` at the root). -/
def encBlock : Option (ℕ × (BitVec 256 × BitVec 832)) → ℕ
  | some (_, B) => packBlock B
  | none => 0

/-- The parent of a parent's number and a block's number. -/
def decParent (p B : ℕ) : Option (ℕ × (BitVec 256 × BitVec 832)) :=
  if p = 0 then none else some (p - 1, unpackBlock B)

theorem decParent_enc (q : Option (ℕ × (BitVec 256 × BitVec 832))) :
    decParent (encParent q) (encBlock q) = q := by
  rcases q with _ | ⟨p, B⟩ <;> simp [decParent, encParent, encBlock, unpackBlock_packBlock]

/-! ## The store in the dictionary

Table `t < 256` holds key `k` at `tagKey t k` (`Ram/Tables/Keys.lean`), a value `v` as `v + 1`
(`0` where never written). A node's record takes four tables, one per field: its state as
`v + 1`, its depth as itself, its parent and block as `encParent` and `encBlock` (`0` at the
root). -/

/-- The value at a key of the store, read from the dictionary. -/
abbrev dictGet? : Dict → (k : GKey) → Option (Val k)
  | d, .input x => if d.get (tagKey tagInput (packState x)) = 0 then none else some ()
  | d, .output y => if d.get (tagKey tagOutput (packState y)) = 0 then none else some ()
  | d, .newest c =>
    let w := d.get (tagKey tagNewest c.toNat)
    if w = 0 then none else some (w - 1)
  | d, .node w =>
    let s := d.get (tagKey tagNodeState w)
    if s = 0 then none
    else some ⟨unpackState (s - 1), d.get (tagKey tagNodeDepth w),
      decParent (d.get (tagKey tagNodeParent w)) (d.get (tagKey tagNodeBlock w))⟩
  | d, .size =>
    let n := d.get (tagKey tagSize 0)
    if n = 0 then none else some (n - 1)
  | d, .forward x =>
    let y := d.get (tagKey tagForward (packState x))
    if y = 0 then none else some (unpackState (y - 1))
  | d, .index k =>
    let h := d.get (tagKey tagIndex (indexKey k))
    if h = 0 then none else some (decHits (h - 1))

/-- The dictionary with a key of the store set to a value. -/
abbrev dictInsert : Dict → (k : GKey) → Val k → Dict
  | d, .input x, _ => d.set (tagKey tagInput (packState x)) 1
  | d, .output y, _ => d.set (tagKey tagOutput (packState y)) 1
  | d, .newest c, w => d.set (tagKey tagNewest c.toNat) (w + 1)
  | d, .node w, v =>
    let d := d.set (tagKey tagNodeState w) (packState v.state + 1)
    let d := d.set (tagKey tagNodeDepth w) v.depth
    let d := d.set (tagKey tagNodeParent w) (encParent v.parent)
    d.set (tagKey tagNodeBlock w) (encBlock v.parent)
  | d, .size, n => d.set (tagKey tagSize 0) (n + 1)
  | d, .forward x, y => d.set (tagKey tagForward (packState x)) (packState y + 1)
  | d, .index k, h => d.set (tagKey tagIndex (indexKey k)) (encHits h + 1)

/-- **The dictionary is a map of the store**: its reads and writes keep the map laws. -/
instance instDMap : DMap Dict GKey Val where
  empty := Dict.empty
  get? := dictGet?
  insert := dictInsert
  get?_empty k := by cases k <;> simp [dictGet?]
  get?_insert_self d k v := by
    cases k <;>
      simp [dictGet?, dictInsert, get_set_tagKey, unpackState_packState, decParent_enc,
        decHits_encHits, tagInput, tagOutput, tagNewest, tagNodeState, tagNodeDepth, tagNodeParent, tagNodeBlock,
        tagSize, tagForward, tagIndex]
  get?_insert_of_ne d k k' v h := by
    cases k <;> cases k' <;>
      simp_all [dictGet?, dictInsert, get_set_tagKey, packState_inj, indexKey_inj,
        BitVec.toNat_inj, eq_comm, tagInput, tagOutput, tagNewest, tagNodeState, tagNodeDepth, tagNodeParent, tagNodeBlock,
        tagSize, tagForward, tagIndex]

/-- The empty dictionary is the store with no entry, where EthLib's replay theorems start. -/
theorem get?_empty_dict (k : GKey) : DMap.get? (V := Val) Dict.empty k = none :=
  DMap.get?_empty k

/-- The replay of a transcript in the dictionary holds its first forward answers. -/
theorem forward256_dict (log : List (EthLib.Cryptography.Sponge.PermEntry
    EthLib.Cryptography.Hash.Keccak.State)) (x : EthLib.Cryptography.Hash.Keccak.State) :
    EthLib.Cryptography.Hash.Keccak.forward256
        (EthLib.Cryptography.Hash.Keccak.transcriptGraphOn256 Dict.empty log) x =
      firstForward log x :=
  EthLib.Cryptography.Hash.Keccak.forward256_transcriptGraphOn256 get?_empty_dict log x

/-! ## The other tables

The store writes only its tables `0` to `9`, so a table from `10` on is kept by the replay. -/

/-- The store's tables. -/
abbrev storeTags : List ℕ := List.range 10

theorem keepsTags_insert (d : Dict) (k : GKey) (v : Val k) :
    KeepsTags storeTags d (DMap.insert d k v) := by
  intro t ht hn k'
  have h10 : 10 ≤ t := by simpa using hn
  cases k <;>
    simp [DMap.insert, dictInsert, get_set_tagKey, ht, show ¬ t = 0 by omega,
      show ¬ t = 1 by omega, show ¬ t = 2 by omega, show ¬ t = 3 by omega, show ¬ t = 4 by omega,
      show ¬ t = 5 by omega, show ¬ t = 6 by omega, show ¬ t = 7 by omega, show ¬ t = 8 by omega,
      show ¬ t = 9 by omega, tagInput, tagOutput, tagNewest, tagNodeState, tagNodeDepth, tagNodeParent, tagNodeBlock,
      tagSize, tagForward, tagIndex]

open EthLib.Cryptography.Hash.Keccak in
/-- **The replay of a transcript keeps every table but the store's.** -/
theorem keepsTags_transcriptGraphOn256 (d : Dict) (log : List (PermEntry State)) :
    KeepsTags storeTags d (transcriptGraphOn256 d log) := by
  have hpair : ∀ (g : Dict) x y, KeepsTags storeTags g (MapGraph.addPair g x y) := fun g x y ↦
    (keepsTags_insert _ _ _).trans (keepsTags_insert _ _ _)
  have hkey : ∀ (g : Dict) k w, KeepsTags storeTags g (MapGraph.addKey g k w) := by
    intro g k w
    unfold MapGraph.addKey
    split <;> exact keepsTags_insert _ _ _
  have hrooted : ∀ (g : Dict) x y v, KeepsTags storeTags g (MapGraph.addRooted key256 g x y v) := by
    intro g x y v
    unfold MapGraph.addRooted
    dsimp only
    have h : ∀ g', KeepsTags storeTags (DMap.insert (DMap.insert (DMap.insert
        (MapGraph.addPair g x y) (Key.node (MapGraph.size g))
          (⟨y, v.2.depth + 1, some (v.1, blockTo v.2.state x)⟩ : NodeData _ _ _))
        (Key.newest y.2) (MapGraph.size g)) Key.size (MapGraph.size g + 1)) g' →
        KeepsTags storeTags g g' := fun g' h' ↦
      (hpair g x y).trans ((keepsTags_insert _ _ _).trans
        ((keepsTags_insert _ _ _).trans ((keepsTags_insert _ _ _).trans h')))
    split
    · exact h _ (hkey _ _ _)
    · exact h _ (KeepsTags.refl _ _)
  have hobs : ∀ (g : Dict) x y, KeepsTags storeTags g (MapGraph.observe g x y) := by
    intro g x y
    unfold MapGraph.observe DMap.insertIfNew
    split
    · exact KeepsTags.refl _ _
    · exact keepsTags_insert _ _ _
  have hstep : ∀ (g : Dict) e,
      KeepsTags storeTags g ((MapGraph.graph (M := Dict) key256).step g e) := by
    rintro g ⟨x | y, z⟩
    · simp only [SpongeGraph.step]
      refine KeepsTags.trans ?_ (hobs _ _ _)
      split
      · exact KeepsTags.refl _ _
      · split
        · exact hrooted _ _ _ _
        · exact hpair _ _ _
    · simp only [SpongeGraph.step]
      split
      · exact KeepsTags.refl _ _
      · exact hpair _ _ _
  have hrun : ∀ (g : Dict) l,
      KeepsTags storeTags g ((MapGraph.graph (M := Dict) key256).run g l) := by
    intro g l
    induction l generalizing g with
    | nil => exact KeepsTags.refl _ _
    | cons e l ih => exact (hstep g e).trans (ih _)
  unfold transcriptGraphOn256 MapGraph.initOn
  exact ((keepsTags_insert _ _ _).trans ((keepsTags_insert _ _ _).trans
    (keepsTags_insert _ _ _))).trans (hrun _ _)

end LeanVM.Ram.SpongeStore
