module

public import X86Bridge.WitXCode

/-!
# leanXMSS's chains, leaves and paths: the x86 model's folds are `formal/`'s

Over Keccak-f[1600] in `Id`, `formal/`'s chain walk, one-time leaf, message digest and path fold are the x86 model's
byte-level folds (`NewCall0XModel`'s `chStep`, `chEnd`, `leafB`, `mdD`, `nodeB`, `rootN`), the public parameter's
bytes in place of `ppB` (`chStepB`, `leafBB`, `nodeBB`, which are those definitions with the parameter's bytes
abstracted): `chain_bytes`, `recover_bytes`, `leafHash_bytes`, `messageDigest_eq`, `treeFold_bytes`.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 X86.Sym LeanVM.FvEntry HashSig HashSig.OverPermutation
open X86.Pilot.NewCall0XModel (thB thD addrT u128B)
open X86.Pilot.WotsMessageDigest (layerHi addrMsg)

/-! ## The x86 model's steps over bytes -/

/-- `chStep` with the parameter's bytes `pp`. -/
def chStepB (pp : List UInt8) (l e i f : ℕ) (v : List UInt8) : List UInt8 :=
  thB (pp ++ addrT (UInt8.ofNat (1 + 32 * f)) (layerHi (BitVec.ofNat 64 l)) (BitVec.ofNat 64 e) ++ v ++ u128B i)

theorem chStep_eq (d : DataMem) (T : BitVec 64) (l e i f : ℕ) (v : List UInt8) :
    X86.Pilot.NewCall0XModel.chStep d T l e i f v = chStepB (X86.Pilot.NewCall0XModel.ppB d T) l e i f v := rfl

/-- `nodeB` with the parameter's bytes `pp` and the path's nodes `sib`. -/
def nodeBB (pp : List UInt8) (sib : ℕ → List UInt8) (e level : ℕ) (cur : List UInt8) : List UInt8 :=
  thB (pp ++ addrT 3 (BitVec.ofNat 64 level) (BitVec.ofNat 64 (e >>> level % 2 ^ 32)) ++
    (if (e >>> (level - 1)) % 2 = 0 then cur ++ sib (level - 1) else sib (level - 1) ++ cur))

theorem nodeB_eq (d : DataMem) (T : BitVec 64) (e level : ℕ) (cur : List UInt8) :
    X86.Pilot.NewCall0XModel.nodeB d T e level cur =
      nodeBB (X86.Pilot.NewCall0XModel.ppB d T)
        (fun k => bytesOf d (X86.Pilot.NewCall0XModel.sibA T 0 k) 16) e level cur := rfl

/-! ## `Id` -/

theorem sequenceFin_id {α : Type} : ∀ {n : ℕ} (f : Fin n → Id α),
    Id.run (sequenceFin f) = fun i => Id.run (f i)
  | 0, _ => funext fun i => i.elim0
  | n + 1, f => by
    funext i
    show (if h : i.val = 0 then Id.run (f 0)
      else Id.run (sequenceFin fun j : Fin n => f j.succ) ⟨i.val - 1, by omega⟩)
      = Id.run (f i)
    by_cases h : i.val = 0
    · rw [dite_eq_left h]
      exact congrArg (fun j => Id.run (f j)) (Fin.ext h.symm)
    · rw [dite_eq_right h, sequenceFin_id]
      exact congrArg (fun j => Id.run (f j)) (Fin.ext (by simp; omega))

/-! ## Chains -/

/-- A walk whose every step is a byte-level step `g` is `g`'s fold over the positions. -/
theorem walk_bytes {S : ℕ} (step : Fin S → Digest → Id Digest) (g : ℕ → List UInt8 → List UInt8)
    (hg : ∀ f (h : f < S) v, littleEndianBytes 16 (Id.run (step ⟨f, h⟩ v)) = g f (littleEndianBytes 16 v)) :
    ∀ (start n : ℕ) (v : Digest), start + n ≤ S →
      littleEndianBytes 16 (Id.run (walkChain step start n v)) =
        (List.range' start n).foldl (fun v f => g f v) (littleEndianBytes 16 v)
  | _, 0, _, _ => rfl
  | start, n + 1, v, h => by
    show littleEndianBytes 16 (if h : start + n < S then Id.run (step ⟨start + n, h⟩
      (Id.run (walkChain step start n v))) else 0) = _
    rw [dite_eq_left (show start + n < S by omega)]
    refine (hg _ _ _).trans ((congrArg (g (start + n)) (walk_bytes step g hg start n v (by omega))).trans ?_)
    rw [List.range'_concat, List.foldl_append, Nat.one_mul]
    rfl

/-- **A chain's walk** (`chain`) is the x86 model's `chStep` fold. -/
theorem chain_bytes (P : PublicParameter) (layer : LeanXmss.Layer) (key : LeanXmss.KeyIndex)
    (c : LeanXmss.ChainIndex) (start n : ℕ) (v : Digest) (h : start + n ≤ 3) :
    littleEndianBytes 16
        (Id.run (LeanXmss.Verification.chainWalk (m := Id) LeanVM.Semantics.keccakF1600 P layer key c start n v)) =
      (List.range' start n).foldl (fun v f => chStepB (littleEndianBytes 16 P) layer.val key.val c.val f v)
        (littleEndianBytes 16 v) := by
  refine walk_bytes _ _ (fun f hf v => ?_) start n v h
  rw [LeanXmss.Verification.tweakableHash, th_bytes, thInput_chain]
  rfl

/-- **The verifier's half of chain `c`** from digit `x`: the x86 model's `chEnd` fold. -/
theorem recover_bytes (P : PublicParameter) (layer : LeanXmss.Layer) (key : LeanXmss.KeyIndex)
    (c : LeanXmss.ChainIndex) (x : WinternitzDigit) (v : Digest) :
    littleEndianBytes 16
        (Id.run (LeanXmss.Verification.recoverChain (m := Id) LeanVM.Semantics.keccakF1600 P layer key c x v)) =
      (List.range' x.val (3 - x.val)).foldl (fun v f => chStepB (littleEndianBytes 16 P) layer.val key.val c.val f v)
        (littleEndianBytes 16 v) := by
  have hx : x.val < 4 := x.isLt
  exact chain_bytes P layer key c x.val (3 - x.val) v (by omega)

/-! ## The leaf and the message digest -/

/-- **A key's leaf** (`wots_leaf_hash`) over its chain ends. -/
theorem leafHash_bytes (P : PublicParameter) (layer : LeanXmss.Layer) (key : LeanXmss.KeyIndex)
    (ends : LeanXmss.ChainIndex → Digest) :
    littleEndianBytes 16
        (Id.run (LeanXmss.Verification.leafHash (m := Id) LeanVM.Semantics.keccakF1600 P layer key ends)) =
      thB (littleEndianBytes 16 P ++ addrT 2 (layerHi (BitVec.ofNat 64 layer.val)) (BitVec.ofNat 64 key.val) ++
        digestsPayload ends) := by
  rw [LeanXmss.Verification.leafHash, LeanXmss.Verification.tweakableHash, th_bytes, thInput_leaf]

/-- The chain ends' bytes, chain by chain. -/
theorem digestsPayload_range (E : ℕ → Digest) :
    digestsPayload (fun c : LeanXmss.ChainIndex => E c.val) =
      (List.range 58).flatMap fun i => littleEndianBytes 16 (E i) := by
  have h : List.ofFn (fun c : LeanXmss.ChainIndex => E c.val) = (List.range 58).map E :=
    List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range]; rfl) fun i _ _ => by simp
  rw [digestsPayload, h]
  exact List.flatMap_map ..

/-- **The message digest** (`message_digest`) is the x86 model's `thD` of its input. -/
theorem messageDigest_eq (P : PublicParameter) (layer : LeanXmss.Layer) (key : LeanXmss.KeyIndex)
    (msg : List UInt8) (rho : Randomizer) :
    Id.run (LeanXmss.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600 P layer key msg rho) =
      thD (littleEndianBytes 16 P ++ addrMsg (layerHi (BitVec.ofNat 64 layer.val)) (BitVec.ofNat 64 key.val) ++
        msg ++ littleEndianBytes 16 rho) := by
  rw [LeanXmss.Verification.messageDigest, LeanXmss.Verification.tweakableHash, th_eq, thInput_message]
  simp only [List.append_assoc]
  rfl

/-! ## The bottom tree's path -/

/-- The path's node `k`'s bytes, none past the path. -/
def sibB (path : Fin LeanXmss.layerHeight → Digest) (k : ℕ) : List UInt8 :=
  if h : k < LeanXmss.layerHeight then littleEndianBytes 16 (path ⟨k, h⟩) else []

/-- One node of the bottom tree, over the current node `cur` and the path's node at its level. -/
theorem node_bytes (P : PublicParameter) (key : LeanXmss.KeyIndex) (path : Fin LeanXmss.layerHeight → Digest)
    (n : ℕ) (hn : n < LeanXmss.layerHeight) (cur : Digest) :
    littleEndianBytes 16 (Id.run (LeanXmss.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 P
        (.node LeanXmss.bottomLayer (n + 1) (key.val / 2 ^ (n + 1)))
        (if key.val.testBit n then nodePayload (path ⟨n, hn⟩) cur else nodePayload cur (path ⟨n, hn⟩)))) =
      nodeBB (littleEndianBytes 16 P) (sibB path) key.val (n + 1) (littleEndianBytes 16 cur) := by
  rw [LeanXmss.Verification.tweakableHash, th_bytes, thInput_node, nodeBB, Nat.add_sub_cancel,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, sibB, dite_eq_left hn, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hb : key.val / 2 ^ n % 2 = 1
  · simp only [decide_eq_true hb, show ¬key.val / 2 ^ n % 2 = 0 by omega, ↓reduceIte]
    rfl
  · simp only [show key.val / 2 ^ n % 2 = 0 by omega, ↓reduceIte]
    rfl

/-- **The bottom tree's fold** (`path_fold`) over `n` levels is the x86 model's `nodeB` fold (`rootN`). -/
theorem treeFold_bytes (P : PublicParameter) (key : LeanXmss.KeyIndex) (path : Fin LeanXmss.layerHeight → Digest) :
    ∀ n, n ≤ LeanXmss.layerHeight → ∀ leaf : Digest,
      littleEndianBytes 16 (Id.run (LeanXmss.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 P
          LeanXmss.bottomLayer key path n leaf)) =
        (List.range n).foldl (fun cur lv => nodeBB (littleEndianBytes 16 P) (sibB path) key.val (lv + 1) cur)
          (littleEndianBytes 16 leaf)
  | 0, _, _ => rfl
  | n + 1, hn, leaf => by
    have hn' : n < LeanXmss.layerHeight := by omega
    have ih := treeFold_bytes P key path n (by omega) leaf
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    show littleEndianBytes 16 (Id.run (LeanXmss.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 P
        (.node LeanXmss.bottomLayer (n + 1) (key.val / 2 ^ (n + 1)))
        (if key.val.testBit n then
          nodePayload (if h : n < LeanXmss.layerHeight then path ⟨n, h⟩ else 0)
            (Id.run (LeanXmss.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 P LeanXmss.bottomLayer key
              path n leaf))
        else
          nodePayload (Id.run (LeanXmss.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 P
              LeanXmss.bottomLayer key path n leaf))
            (if h : n < LeanXmss.layerHeight then path ⟨n, h⟩ else 0)))) = _
    simp only [dite_eq_left hn']
    exact node_bytes P key path n hn' _

/-! ## The one-time leaf -/

/-- Chain value `i`'s bytes, none past the chains. -/
def cvB (values : LeanXmss.ChainIndex → Digest) (i : ℕ) : List UInt8 :=
  if h : i < LeanXmss.chainCount then littleEndianBytes 16 (values ⟨i, h⟩) else []

/-- **`wots_leaf`**: the leaf `formal/`'s `otsLeaf` recovers, as bytes, is the x86 model's `leafB` over the digest
`D`, `none` exactly where `D` is no codeword. -/
theorem otsLeaf_bytes (P : PublicParameter) (layer : LeanXmss.Layer) (key : LeanXmss.KeyIndex) (msg : List UInt8)
    (rho : Randomizer) (values : LeanXmss.ChainIndex → Digest) :
    (Id.run (LeanXmss.Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 P layer key msg rho values)).map
        (littleEndianBytes 16) =
      let D := Id.run (LeanXmss.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600 P layer key msg rho)
      if X86.Pilot.WotsCodeword.isCodeword D then
        some (thB (littleEndianBytes 16 P ++ addrT 2 (layerHi (BitVec.ofNat 64 layer.val)) (BitVec.ofNat 64 key.val) ++
          (List.range 58).flatMap fun i =>
            (List.range' (X86.Pilot.WotsCodeword.digit D i) (3 - X86.Pilot.WotsCodeword.digit D i)).foldl
              (fun v f => chStepB (littleEndianBytes 16 P) layer.val key.val i f v) (cvB values i)))
      else none := by
  dsimp only
  generalize hD : Id.run (LeanXmss.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600 P layer key msg
    rho) = D
  by_cases hv : LeanXmss.Codeword.Valid D
  · have hd : LeanXmss.Codeword.decode D = some (HashSig.digestDigits D) := ite_eq_left hv
    simp only [(isCodeword_iff D).mp hv, ↓reduceIte]
    have e : Id.run (LeanXmss.Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 P layer key msg rho values) =
        some (Id.run (LeanXmss.Verification.leafHash (m := Id) LeanVM.Semantics.keccakF1600 P layer key
          (fun c => Id.run (LeanXmss.Verification.recoverChain (m := Id) LeanVM.Semantics.keccakF1600 P layer key c
            (HashSig.digestDigits D c) (values c))))) := by
      unfold LeanXmss.Verification.otsLeaf
      simp only [Id.run_bind, hD, hd, Id.run_pure, sequenceFin_id]
    refine (congrArg (Option.map (littleEndianBytes 16)) e).trans (congrArg some ?_)
    refine (leafHash_bytes P layer key _).trans ?_
    congr 2
    let E : ℕ → Digest := fun i => if h : i < LeanXmss.chainCount then Id.run
      (LeanXmss.Verification.recoverChain (m := Id) LeanVM.Semantics.keccakF1600 P layer key ⟨i, h⟩
        (HashSig.digestDigits D ⟨i, h⟩) (values ⟨i, h⟩)) else 0
    have hE : (fun c : LeanXmss.ChainIndex => Id.run (LeanXmss.Verification.recoverChain (m := Id)
        LeanVM.Semantics.keccakF1600 P layer key c (HashSig.digestDigits D c) (values c))) = fun c => E c.val := by
      funext c
      simp only [E, c.isLt, ↓reduceDIte]
    rw [hE, digestsPayload_range]
    refine X86Bridge.Wire.flatMap_congr fun i hi => ?_
    have hi' : i < LeanXmss.chainCount := List.mem_range.mp hi
    have he : E i = Id.run (LeanXmss.Verification.recoverChain (m := Id) LeanVM.Semantics.keccakF1600 P layer key
        ⟨i, hi'⟩ (HashSig.digestDigits D ⟨i, hi'⟩) (values ⟨i, hi'⟩)) := by
      simp only [E, hi', ↓reduceDIte]
    refine (congrArg (littleEndianBytes 16) he).trans ?_
    refine (recover_bytes P layer key ⟨i, hi'⟩ _ _).trans ?_
    have hdig : (HashSig.digestDigits (n := LeanXmss.chainCount) D ⟨i, hi'⟩).val =
        X86.Pilot.WotsCodeword.digit D i :=
      digit_eq D ⟨i, hi'⟩
    simp only [hdig, cvB, hi', ↓reduceDIte]
  · have hd : LeanXmss.Codeword.decode D = none := ite_eq_right hv
    have hc : X86.Pilot.WotsCodeword.isCodeword D = false := by
      cases h : X86.Pilot.WotsCodeword.isCodeword D
      · rfl
      · exact absurd ((isCodeword_iff D).mpr h) hv
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have e : Id.run (LeanXmss.Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 P layer key msg rho values) =
        none := by
      unfold LeanXmss.Verification.otsLeaf
      simp only [Id.run_bind, hD, hd, Id.run_pure]
    exact (congrArg (Option.map (littleEndianBytes 16)) e).trans rfl

end X86Bridge.Wit

end
