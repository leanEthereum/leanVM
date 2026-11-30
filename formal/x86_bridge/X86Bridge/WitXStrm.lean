module

public import X86Bridge.WitXLayer

/-!
# `lean_xmss_hints` end to end: the x86 model's streams are `formal/`'s `xmssHints`

`NewCall0XModel.lxHs` pushes `Hints::push` by `Hints::push` (`hPush`) into streams of 128-bit registers. Read as `E`
(`strmE`, entry by entry through `vE`), each push is the same push over `E` (`strmE_hPush`), so the streams are those
of `formal/`'s pushes `xmssHints` pushed in order from none (`pushStrm`): `lx_index` (the index's shifts as words),
`lx_windows` (their low bytes in the exponent, `cnt` as `count`), then per layer, bottom first, 16 `lx_path`, the
`randomizer`, one `lx_digits` push of the 15 digit groups (`digitHints 4`), 58 `chain_starts`; the cells `word128` as
`cell128`. The model fails (`InvalidSignature`) exactly when `formal/`'s `xmssHintsBuild` fails.

`lxHs_rel`: under `XRel` and `count`'s model being `count`; `lxHs_formal`: over a memory with the image loaded holding a
raw signer's element (`xElem`), for the signer `decode` reads (`xSigner`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.FvEntry LeanVM.Parameters LeanVM.Guest.Prover
open X86.Pilot.NewCall0XModel (sibA cvA rdA idxN dgB dgT rootB layerHs hs0 lxHs lxIdx lxWin digHs cnt nm)
open X86.Pilot.ADCallees (Strm hPush)
open X86.Pilot.WotsCodeword (isCodeword digit)
open X86Bridge.BatchAD (vE)

/-! ## Streams over `E` -/

/-- A stream over `E`: its name's bytes and its entries. -/
abbrev StrmE : Type := List UInt8 × List Entry

/-- The streams read as `E`. -/
def strmE (hs : List Strm) : List StrmE := hs.map fun s => (s.1, s.2.map (·.map vE))

/-- `Hints::push` over `E`. -/
def hPushE (hs : List StrmE) (name : List UInt8) (e : Entry) : List StrmE :=
  match hs.findIdx? (·.1 == name) with
  | some i => hs.modify i fun s => (s.1, s.2 ++ [e])
  | none => hs ++ [(name, [e])]

/-- Pushes made in order onto `hs`. -/
def pushFrom (hs : List StrmE) (ps : List (String × Entry)) : List StrmE :=
  ps.foldl (fun hs p => hPushE hs (nm p.1) p.2) hs

/-- **The streams of a list of pushes**, made in order from none. -/
def pushStrm (ps : List (String × Entry)) : List StrmE := pushFrom [] ps

theorem pushFrom_append (hs : List StrmE) (a b : List (String × Entry)) :
    pushFrom hs (a ++ b) = pushFrom (pushFrom hs a) b := List.foldl_append ..

theorem pushStrm_split (a b : String × Entry) (L1 L2 : List (String × Entry)) :
    pushStrm (a :: b :: (L1 ++ L2)) = pushFrom (pushFrom (pushFrom [] [a, b]) L1) L2 := by
  unfold pushStrm
  rw [show a :: b :: (L1 ++ L2) = [a, b] ++ L1 ++ L2 from rfl, pushFrom_append, pushFrom_append]

theorem map_modify {α β : Type} (F : α → β) (f : α → α) (g : β → β) (hfg : ∀ a, F (f a) = g (F a))
    (l : List α) (i : ℕ) : (l.modify i f).map F = (l.map F).modify i g := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_modify, List.getElem?_modify, List.getElem?_map]
  cases l[j]? with
  | none => rfl
  | some a => by_cases hij : i = j <;> simp [hij, hfg]

theorem strmE_hPush (hs : List Strm) (name : List UInt8) (e : List X86.Model.V) :
    strmE (hPush hs name e) = hPushE (strmE hs) name (e.map vE) := by
  unfold hPush hPushE strmE
  rw [List.findIdx?_map]
  have hp : ((fun s : StrmE => s.1 == name) ∘ fun s : Strm => (s.1, s.2.map (·.map vE))) = fun s => s.1 == name :=
    rfl
  rw [hp]
  generalize hs.findIdx? (fun s => s.1 == name) = o
  cases o with
  | none => simp
  | some i => exact map_modify _ _ _ (fun a => by simp) hs i

theorem strmE_foldl {β : Type} (N : List UInt8) (f : β → List X86.Model.V) : ∀ (L : List β) (hs : List Strm),
    strmE (L.foldl (fun hs k => hPush hs N (f k)) hs) = L.foldl (fun hs k => hPushE hs N ((f k).map vE)) (strmE hs)
  | [], _ => rfl
  | k :: L, hs => by
    simp only [List.foldl_cons]
    rw [strmE_foldl N f L, strmE_hPush]

theorem pushFrom_map {β : Type} (hs : List StrmE) (L : List β) (q : β → String × Entry) :
    pushFrom hs (L.map q) = L.foldl (fun hs k => hPushE hs (nm (q k).1) (q k).2) hs := List.foldl_map ..

theorem finRange_map {β : Type} {n : ℕ} (f : Fin n → β) (g : ℕ → β) (hfg : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [hfg]

/-! ## Digits -/

theorem digit_lt (x : BitVec 128) (i : ℕ) : digit x i < 4 := by
  unfold digit
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem foldr4_lt (f : ℕ → ℕ) (hf : ∀ j, f j < 4) :
    ∀ L : List ℕ, L.foldr (fun j a => a * 4 + f j) 0 < 4 ^ L.length
  | [] => by simp
  | j :: L => by
    have ih := foldr4_lt f hf L
    have := hf j
    rw [List.foldr_cons, List.length_cons, Nat.pow_succ]
    omega

theorem drop_take_range (f : ℕ → ℕ) (n a b : ℕ) :
    (((List.range n).map f).drop a).take b = (List.range (min b (n - a))).map fun j => f (a + j) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem flatten_single {β : Type} (L : List ℕ) (c : ℕ → β) : (L.map fun i => [c i]).flatten = L.map c := by
  induction L with
  | nil => rfl
  | cons x t ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]

section
variable {hHost : XHost} {d : DataMem} (hc : ∀ n, n < 2 ^ 32 → vE (cnt d n) = count n)
include hc

/-- **`digit_hints(x, 4)`**: the x86 model's 15 groups are `formal/`'s `digitHints 4` of the codeword's digits. -/
theorem digHs_eq (x : BitVec 128) :
    (digHs d x).map vE = (digitHints lxDigitGroup ((List.finRange LeanXmss.chainCount).map fun i =>
      (HashSig.digestDigits (n := LeanXmss.chainCount) x i).val)).flatten := by
  have e : (List.finRange LeanXmss.chainCount).map (fun i =>
      (HashSig.digestDigits (n := LeanXmss.chainCount) x i).val) = (List.range 58).map (digit x) :=
    finRange_map _ _ fun i => digit_eq x i
  rw [e]
  unfold digitHints
  rw [List.length_map, List.length_range, show lxDigitGroup = 4 from rfl, show (58 + 4 - 1) / 4 = 15 from rfl,
    flatten_single]
  unfold digHs
  rw [List.map_map]
  refine List.map_congr_left fun g hg => ?_
  have hg' := List.mem_range.mp hg
  rw [Function.comp_apply, drop_take_range, List.foldr_map]
  have e : (List.range (min 4 (58 - 4 * g))).foldr (fun j acc => digit x (4 * g + j) + 4 * acc) 0 =
      (List.range (min 4 (58 - 4 * g))).foldr (fun j a => a * 4 + digit x (4 * g + j)) 0 := by
    congr 1
    funext j a
    omega
  rw [e]
  refine hc _ (Nat.lt_of_lt_of_le (foldr4_lt (fun j => digit x (4 * g + j)) (fun j => digit_lt x _) _) ?_)
  rw [List.length_range]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)) (by decide)

end

/-! ## The layers -/

section
variable {hHost : XHost} {d : DataMem} {T : BitVec 64} {pk : HashSig.PublicKey} {msg : HashSig.Message}
  {σ : LeanXmss.Signature}
  (h : XRel d T pk msg σ) (hc : ∀ n, n < 2 ^ 32 → vE (cnt d n) = count n)
include h hc

/-- **One layer's pushes**: `layerHs` with the layer's digest `x` pushes `xmssLayer`'s. -/
theorem layerHs_eq {l : ℕ} (hl : l < 2) (key : LeanXmss.KeyIndex) (message : List UInt8) (x : BitVec 128)
    (hx : x = Id.run (LeanXmss.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600 pk.parameter
      ⟨l, hl⟩ key message (σ.layers ⟨l, hl⟩).randomizer)) (hs : List Strm) :
    strmE (layerHs d T l x hs) =
      pushFrom (strmE hs) (xmssLayer pk.parameter ⟨l, hl⟩ key message (σ.layers ⟨l, hl⟩)).1 := by
  have hL : (xmssLayer pk.parameter ⟨l, hl⟩ key message (σ.layers ⟨l, hl⟩)).1 =
      (List.finRange 16).map (fun k => ("lx_path", [cell128 ((σ.layers ⟨l, hl⟩).authenticationPath k)])) ++
        [("randomizer", [cell128 (σ.layers ⟨l, hl⟩).randomizer]),
          ("lx_digits", (digitHints lxDigitGroup ((List.finRange LeanXmss.chainCount).map fun i =>
            (HashSig.digestDigits (n := LeanXmss.chainCount) x i).val)).flatten)] ++
        (List.finRange 58).map (fun i => ("chain_starts", [cell128 ((σ.layers ⟨l, hl⟩).chainValues i)])) := by
    rw [hx]
    rfl
  have hP : (List.finRange 16).map (fun k => ("lx_path", [cell128 ((σ.layers ⟨l, hl⟩).authenticationPath k)])) =
      (List.range 16).map fun k => ("lx_path", [vE (word128 d (sibA T l k))]) :=
    finRange_map _ _ fun k => by rw [h.sibW l k.val hl k.isLt]
  have hS : (List.finRange 58).map (fun i => ("chain_starts", [cell128 ((σ.layers ⟨l, hl⟩).chainValues i)])) =
      (List.range 58).map fun i => ("chain_starts", [vE (word128 d (cvA T l i))]) :=
    finRange_map _ _ fun i => by rw [h.cvW l i.val hl i.isLt]
  rw [hL, hP, hS, pushFrom_append, pushFrom_append, pushFrom_map, pushFrom_map, ← digHs_eq hc x, ← h.rdW l hl]
  simp only [layerHs]
  rw [strmE_foldl, strmE_hPush, strmE_hPush, strmE_foldl]
  simp only [List.map_cons, List.map_nil, pushFrom, List.foldl_cons, List.foldl_nil]

omit h hc in
theorem shifts_eq (i : ℕ) :
    (List.range (LeanXmss.layerCount * LeanXmss.layerHeight / lxWindow)).map (fun v => i / 2 ^ (lxWindow * v)) =
      [0, 8, 16, 24].map fun s => i >>> s := by
  rw [show LeanXmss.layerCount * LeanXmss.layerHeight / lxWindow = 4 from rfl, show lxWindow = 8 from rfl,
    show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, Nat.shiftRight_eq_div_pow]

omit h hc in
theorem vE_app (a b : BitVec 64) : vE (a ++ b) = X86Bridge.Hash.eOf b a := BatchAD.vE_pair b a

/-- `lx_index`, `lx_windows`. -/
theorem hs0_eq : strmE (hs0 d T) = pushFrom []
    [("lx_index", ((List.range (LeanXmss.layerCount * LeanXmss.layerHeight / lxWindow)).map
        (fun v => σ.leafIndex.val / 2 ^ (lxWindow * v))).map fun x => E.ofLimbs (K.ofBits x) (K.ofBits 0)),
      ("lx_windows", ((List.range (LeanXmss.layerCount * LeanXmss.layerHeight / lxWindow)).map
        (fun v => σ.leafIndex.val / 2 ^ (lxWindow * v))).map fun x => count (x % 2 ^ lxWindow))] := by
  have hc' : ∀ n, vE (cnt d (n % 256)) = count (n % 256) := fun n => hc _ (by omega)
  rw [shifts_eq, show lxWindow = 8 from rfl]
  unfold hs0
  rw [strmE_hPush, strmE_hPush]
  simp only [lxIdx, lxWin, List.map_cons, List.map_nil, vE_app, hc', h.idx]
  rfl

end

/-! ## `lean_xmss_hints` -/

theorem xmssHints_eq (pk : HashSig.PublicKey) (msg : HashSig.Message) (σ : LeanXmss.Signature) :
    xmssHints pk msg σ =
      ("lx_index", ((List.range (LeanXmss.layerCount * LeanXmss.layerHeight / lxWindow)).map
        (fun v => σ.leafIndex.val / 2 ^ (lxWindow * v))).map fun x => E.ofLimbs (K.ofBits x) (K.ofBits 0)) ::
      ("lx_windows", ((List.range (LeanXmss.layerCount * LeanXmss.layerHeight / lxWindow)).map
        (fun v => σ.leafIndex.val / 2 ^ (lxWindow * v))).map fun x => count (x % 2 ^ lxWindow)) ::
      ((xmssLayer pk.parameter LeanXmss.bottomLayer (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer)
          (HashSig.littleEndianBytes 32 msg) (σ.layers LeanXmss.bottomLayer)).1 ++
        (xmssLayer pk.parameter LeanXmss.topLayer (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.topLayer)
          (HashSig.littleEndianBytes 16 (xmssLayer pk.parameter LeanXmss.bottomLayer
            (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer) (HashSig.littleEndianBytes 32 msg)
            (σ.layers LeanXmss.bottomLayer)).2) (σ.layers LeanXmss.topLayer)).1) := rfl

section
variable {hHost : XHost} {d : DataMem} {T : BitVec 64} {pk : HashSig.PublicKey} {msg : HashSig.Message}
  {σ : LeanXmss.Signature}
  (h : XRel d T pk msg σ) (hc : ∀ n, n < 2 ^ 32 → vE (cnt d n) = count n)
include h hc

/-- **`lean_xmss_hints` is `formal/`'s `xmssHints`**: the x86 model's streams read as `E` are those of
`xmssHints`' pushes, and it fails exactly when `xmssHintsBuild` does. -/
theorem lxHs_rel :
    (lxHs d T).map strmE = if xmssHintsBuild (pk, msg, σ) then some (pushStrm (xmssHints pk msg σ)) else none := by
  have hL := otsLeaf_bot h
  unfold lxHs
  by_cases hB : isCodeword (dgB d T) = true
  · simp only [hB, ↓reduceIte] at hL
    obtain ⟨leaf, hleaf, hlb⟩ := Option.map_eq_some_iff.mp hL
    have hr := rootB_eq h leaf hlb
    have hT := otsLeaf_top h _ hr
    have hlr : Id.run (LeanXmss.Verification.layerRoot (m := Id) LeanVM.Semantics.keccakF1600 pk.parameter
        LeanXmss.bottomLayer (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer)
        (HashSig.littleEndianBytes 32 msg) (σ.layers LeanXmss.bottomLayer)) =
        some (Id.run (LeanXmss.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 pk.parameter
          LeanXmss.bottomLayer (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer)
          (σ.layers LeanXmss.bottomLayer).authenticationPath LeanXmss.layerHeight leaf)) := by
      unfold LeanXmss.Verification.layerRoot
      simp only [Id.run_bind, hleaf, Id.run_pure]
    have hbuild : xmssHintsBuild (pk, msg, σ) = isCodeword (dgT d T) := by
      simp only [xmssHintsBuild, hlr]
      exact hT
    have hroot : (xmssLayer pk.parameter LeanXmss.bottomLayer
        (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer) (HashSig.littleEndianBytes 32 msg)
        (σ.layers LeanXmss.bottomLayer)).2 =
        Id.run (LeanXmss.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 pk.parameter
          LeanXmss.bottomLayer (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer)
          (σ.layers LeanXmss.bottomLayer).authenticationPath LeanXmss.layerHeight leaf) := by
      show Id.run (LeanXmss.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 pk.parameter
          LeanXmss.bottomLayer (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer)
          (σ.layers LeanXmss.bottomLayer).authenticationPath LeanXmss.layerHeight
          ((Id.run (LeanXmss.Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 pk.parameter
            LeanXmss.bottomLayer (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer)
            (HashSig.littleEndianBytes 32 msg) (σ.layers LeanXmss.bottomLayer).randomizer
            (σ.layers LeanXmss.bottomLayer).chainValues)).getD 0)) = _
      rw [hleaf]
      rfl
    rw [hbuild]
    by_cases hTc : isCodeword (dgT d T) = true
    · simp only [hB, hTc, Bool.and_self, ↓reduceIte, Option.map_some]
      refine congrArg some ?_
      have e1 := layerHs_eq h hc (l := 0) (by omega) (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer)
        (HashSig.littleEndianBytes 32 msg) (dgB d T) (dgB_eq h) (hs0 d T)
      have e2 := layerHs_eq h hc (l := 1) (by omega) (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.topLayer)
        _ (dgT d T) (dgT_eq h _ hr) (layerHs d T 0 (dgB d T) (hs0 d T))
      rw [e2, e1, hs0_eq h hc, xmssHints_eq, hroot, pushStrm_split]
      rfl
    · have hTc' : isCodeword (dgT d T) = false := by simpa using hTc
      simp only [hB, hTc', Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  · have hn : Id.run (LeanXmss.Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 pk.parameter
        LeanXmss.bottomLayer (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer)
        (HashSig.littleEndianBytes 32 msg) (σ.layers LeanXmss.bottomLayer).randomizer
        (σ.layers LeanXmss.bottomLayer).chainValues) = none := by
      have hB' : isCodeword (dgB d T) = false := by simpa using hB
      simp only [hB', Bool.false_eq_true, ↓reduceIte] at hL
      exact Option.map_eq_none_iff.mp hL
    have hlr : Id.run (LeanXmss.Verification.layerRoot (m := Id) LeanVM.Semantics.keccakF1600 pk.parameter
        LeanXmss.bottomLayer (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer)
        (HashSig.littleEndianBytes 32 msg) (σ.layers LeanXmss.bottomLayer)) = none := by
      unfold LeanXmss.Verification.layerRoot
      simp only [Id.run_bind, hn, Id.run_pure]
    have hbuild : xmssHintsBuild (pk, msg, σ) = false := by simp only [xmssHintsBuild, hlr]
    have hB' : isCodeword (dgB d T) = false := by simpa using hB
    simp only [hB', Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_none, hbuild]

end

/-- **`lean_xmss_hints` of a raw signer**: over a memory with the image loaded holding the signer's element, the x86
model's streams read as `E` are those of `formal/`'s `xmssHints` on the signer `decode` reads, and it fails exactly
when `xmssHintsBuild` does. -/
theorem lxHs_formal {hHost : XHost} {m : MachineData} {T : BitVec 64} {s : List UInt8 × List UInt8 × List UInt8}
    (hi : X86.Code.ImageLoaded m) (hM : Mapped m.dmem T 2468)
    (hb : X86.Pilot.ADCallees.bytesAt m.dmem T 2468 = X86.Pilot.FvPModel.xElem s)
    (h1 : s.1.length = 32) (h2 : s.2.1.length = 32) (h3 : s.2.2.length = 2404) :
    (lxHs m.dmem T).map strmE =
      if xmssHintsBuild (xSigner s) then some (pushStrm (xmssHints (xSigner s).1 (xSigner s).2.1 (xSigner s).2.2))
      else none :=
  lxHs_rel (xrel_of hM hb h1 h2 h3) fun _ hn => vE_cnt hi hn

end X86Bridge.Wit

end
