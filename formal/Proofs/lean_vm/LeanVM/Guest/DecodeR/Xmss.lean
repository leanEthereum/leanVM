module

public import LeanVM.Guest.DecodeR.Window
public import LeanVM.Guest.Fast.Xmss
public import LeanVM.Guest.Fast.XmssTablesCheck
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.ToMathlib.List

/-!
# leanXMSS's check, off the sites

`xmssCheckR T d L fo` reads the raw leanXMSS check `main_loop2`'s iteration makes off its frame
`fo`, the dictionary `d` an argument: each word of its owner table at its cell (`xwR`, the site
`xmssFrame`), the claim and the signature's bytes (the leaf index first) in the statement's layout, each
written once before the rest (`valueOnto`, a value's `20` bytes off its window's number), so no
closure holds the dictionary. The chains' digits come off the digest's number (`xDigitR`), a
chain's value off the grid or its hinted start. **`xmssCheckR_eq`**: it is `Fast.xmssClaimA`,
and `Fast.xmssSigOfA` of the frame map's frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Fast
open LeanVM.Guest.Sites LeanVM.Ram LeanVM.Guest.B1.Sig LeanVM.Guest.Located LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

variable {κ : ℕ}

/-- The word of entry `j` of leanXMSS's owner table, off `main_loop2`'s frame `fo` (`Fast.xWordA`). -/
def xwR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (j : ℕ) : E :=
  fwR d L fo (siteAt T.xmssFrame j)

/-- The word of a name (`Fast.xNameA`). -/
def xnR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (x : XName) : E :=
  match xNameIdx x with
  | some j => xwR T d L fo j
  | none => 0

/-- Grid cell `k`'s word (`xGrid`): the zero cell, the last, the hinted ones, its term evaluated
at the grid's names: no term built. -/
def xGridR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (k : ℕ) : E :=
  if k = 0 then 0
  else if k = 98 then xnR T d L fo (.edge 0) + word 0 1 * (xnR T d L fo (.edge 1) + word (2 ^ 16) 0)
  else xnR T d L fo (.st k)

theorem xGridR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (k : ℕ) :
    xGridR T d L fo k = (xGrid k).eval (xnR T d L fo) := by
  unfold xGridR xGrid
  rw [show guest_const% LX_LAST - gridStart = 98 from rfl]
  split_ifs <;> rfl

/-- The digest's number, its `20` bytes (`xgDigest`). -/
def xDigestR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : ℕ :=
  windowNumR 0 (xwR T d L fo 16) (xwR T d L fo 17) 0

/-- Chain `i`'s digit, off the digest's number (`xDigit`). -/
def xDigitR (D i : ℕ) : ℕ := D / 2 ^ (8 * (i / 4)) % 256 / 4 ^ (3 - i % 4) % 4

/-- Chain `i`'s value's number (`xChainVal`): at its top digit, but for the first two chains, its
end in the grid, else its hinted start. -/
def xChainNumR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (D i : ℕ) : ℕ :=
  if 2 ≤ i ∧ xDigitR D i = 3 then
    windowNumR ((42 + 20 * i) % 16 / 2) (xGridR T d L fo ((42 + 20 * i) / 16 - 4))
      (xGridR T d L fo ((42 + 20 * i) / 16 - 4 + 1)) (xGridR T d L fo ((42 + 20 * i) / 16 - 4 + 2))
  else windowNumR 0 (xwR T d L fo (117 + 2 * i)) (xwR T d L fo (117 + (2 * i + 1))) 0

/-- Chains `i, i + 1, …`, `n` of them, their values' bytes before `tl`. -/
def xChainsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (D : ℕ) :
    ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | n + 1, i, tl => Ram.Decoder.digest20Onto (xChainNumR T d L fo D i) (xChainsOnto T d L fo D n (i + 1) tl)

/-- Siblings `z, z + 1, …`, `n` of them, their bytes before `tl`. -/
def xSibsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | n + 1, z, tl =>
    valueOnto 0 (xwR T d L fo (277 + 2 * z)) (xwR T d L fo (277 + (2 * z + 1))) 0
      (xSibsOnto T d L fo n (z + 1) tl)

/-- **The signature's bytes**: the leaf index (big-endian), the randomizer, the chains' values, the
siblings (`xSigOf`). -/
def xmssBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : List UInt8 :=
  Ram.Decoder.beOnto 4 (kToNat ((xwR T d L fo 15).limb 0))
    (Ram.Decoder.bytesOnto 16 (cellNat (xwR T d L fo 13))
      (Ram.Decoder.bytesOnto 4 (kToNat ((xwR T d L fo 14).limb 0))
        (xChainsOnto T d L fo (xDigestR T d L fo) 80 0 (xSibsOnto T d L fo 32 0 []))))

theorem length_xChainsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (D : ℕ) :
    ∀ n i tl, (xChainsOnto T d L fo D n i tl).length = 20 * n + tl.length
  | 0, _, _ => by simp [xChainsOnto]
  | n + 1, i, tl => by
    rw [xChainsOnto, Ram.Decoder.digest20Onto_eq, Ram.Decoder.length_bytesOnto,
      length_xChainsOnto T d L fo D n (i + 1)]
    ring

theorem length_xSibsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ n z tl, (xSibsOnto T d L fo n z tl).length = 20 * n + tl.length
  | 0, _, _ => by simp [xSibsOnto]
  | n + 1, z, tl => by
    rw [xSibsOnto, length_valueOnto, length_xSibsOnto T d L fo n (z + 1)]
    ring

theorem length_xmssBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    (xmssBytesR T d L fo).length = LeanXmss.signatureByteCount := by
  rw [xmssBytesR, Ram.Decoder.length_beOnto, Ram.Decoder.length_bytesOnto,
    Ram.Decoder.length_bytesOnto, length_xChainsOnto, length_xSibsOnto]
  native_decide

/-- The key's bytes `P ‖ root`: the hint words `h 0` to `h 4` (`4` bytes each), then `h 6`, `h 7`
(`8` each), `h 5` (`xHintOf`, `pkOfHint`). -/
def xKeyBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : List UInt8 :=
  Ram.Decoder.bytesOnto 4 (kToNat ((xwR T d L fo 0).limb 0))
    (Ram.Decoder.bytesOnto 4 (kToNat ((xwR T d L fo 1).limb 0))
      (Ram.Decoder.bytesOnto 4 (kToNat ((xwR T d L fo 2).limb 0))
        (Ram.Decoder.bytesOnto 4 (kToNat ((xwR T d L fo 3).limb 0))
          (Ram.Decoder.bytesOnto 4 (kToNat ((xwR T d L fo 4).limb 0))
            (Ram.Decoder.bytesOnto 8 (kToNat ((xwR T d L fo 6).limb 0))
              (Ram.Decoder.bytesOnto 8 (kToNat ((xwR T d L fo 7).limb 0))
                (Ram.Decoder.bytesOnto 4 (kToNat ((xwR T d L fo 5).limb 0)) [])))))))

/-- The message's bytes: the hint words `h 8` to `h 12`, `8` bytes each (`msgOfHint`). -/
def xMsgBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : List UInt8 :=
  Ram.Decoder.bytesOnto 8 (kToNat ((xwR T d L fo 8).limb 0))
    (Ram.Decoder.bytesOnto 8 (kToNat ((xwR T d L fo 9).limb 0))
      (Ram.Decoder.bytesOnto 8 (kToNat ((xwR T d L fo 10).limb 0))
        (Ram.Decoder.bytesOnto 8 (kToNat ((xwR T d L fo 11).limb 0))
          (Ram.Decoder.bytesOnto 8 (kToNat ((xwR T d L fo 12).limb 0)) []))))

/-- **A raw leanXMSS check, off `main_loop2`'s frame `fo`** (`Fast.xmssClaimA`,
`Fast.xmssSigOfA`): the claim and the signature, its bytes at their length. -/
def xmssCheckR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    LeanXmssClaim × LeanXmss.Signature :=
  ((⟨Ram.Decoder.vec40Of (xKeyBytesR T d L fo).toArray 40 0 0⟩,
      ⟨Ram.Decoder.vec40Of (xMsgBytesR T d L fo).toArray 40 0 0⟩),
    ⟨⟨(xmssBytesR T d L fo).toArray, by rw [List.size_toArray, length_xmssBytesR]⟩⟩)

/-! ## The reader is the frame map's -/

theorem xDigitR_eq (a b : E) {i : ℕ} (hi : i < 80) :
    xDigitR (windowNumR 0 a b 0) i = xDigit (slotValue a b) i := by
  have hs : slotValue a b = leBytes (windowNumR 0 a b 0) 20 := placedBytes_two 0 (by native_decide) a b
  have hl : i / 4 < (leBytes (windowNumR 0 a b 0) 20).length := by simp; omega
  unfold xDigit xDigitR byteDigit
  rw [hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
    getElem_leBytes, toNat_uint8_ofNat, show (256 : ℕ) ^ (i / 4) = 2 ^ (8 * (i / 4)) by
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]]

/-- A value at a grid's cells, off its window's number (`gridValue`). -/
theorem gridValue_eq (st : ℕ → E) (i : ℕ) : gridValue st i = leBytes (windowNumR (gridPlace i).val
    (st ((42 + 20 * i) / 16 - gridStart)) (st ((42 + 20 * i) / 16 - gridStart + 1))
    (st ((42 + 20 * i) / 16 - gridStart + 2))) 20 := by
  unfold gridValue
  rw [placedBytes_windowNum _ _ (by simp)]
  congr 1
  by_cases h7 : (gridPlace i).val = 7
  · have h3 : placedCells (gridPlace i) = 3 := by
      unfold placedCells placedCellsAt keccakValueBytes; omega
    rw [h3]
    simp [List.range_succ]
  · have h2 : placedCells (gridPlace i) = 2 := by
      have := (gridPlace i).isLt
      unfold placedCells placedCellsAt keccakValueBytes; omega
    rw [h2]
    simp [List.range_succ]
    exact windowNumR_of_ne h7 _ _ _ _

theorem vec40Of_self (l : List UInt8) (h : l.length = 40) :
    Ram.Decoder.vec40Of l.toArray 40 0 0 = ⟨l.toArray, by simp [h]⟩ := by
  refine Vector.ext fun i hi ↦ ?_
  have hi' : i < l.length := by omega
  simp [Ram.Decoder.vec40Of, hi']

theorem xChainsOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (D : ℕ) :
    ∀ n i tl, xChainsOnto T d L fo D n i tl =
      (List.range' i n).flatMap (fun i ↦ leBytes (xChainNumR T d L fo D i) 20) ++ tl
  | 0, _, _ => rfl
  | n + 1, i, tl => by
    rw [xChainsOnto, xChainsOnto_eq T d L fo D n (i + 1), Ram.Decoder.digest20Onto_eq,
      Ram.Decoder.bytesOnto_eq_leBytes, List.range'_succ, List.flatMap_cons, List.append_assoc]

theorem xSibsOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ n z tl, xSibsOnto T d L fo n z tl = (List.range' z n).flatMap (fun z ↦
      slotValue (xwR T d L fo (277 + 2 * z)) (xwR T d L fo (277 + (2 * z + 1)))) ++ tl
  | 0, _, _ => rfl
  | n + 1, z, tl => by
    rw [xSibsOnto, xSibsOnto_eq T d L fo n (z + 1), valueOnto_zero, List.range'_succ,
      List.flatMap_cons, List.append_assoc]

theorem xKeyBytesR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (ρ : XName → E)
    (hh : ∀ i < 13, xwR T d L fo i = ρ (.h i)) :
    xKeyBytesR T d L fo = (xHintOf ρ).pBytes ++ (xHintOf ρ).rootBytes := by
  simp only [xKeyBytesR, Hint.rootBytes, Hint.pBytes, xHintOf, Ram.Decoder.bytesOnto_eq_leBytes,
    hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 4 (by omega),
    hh 5 (by omega), hh 6 (by omega), hh 7 (by omega), List.append_nil, List.append_assoc]

theorem xMsgBytesR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (ρ : XName → E)
    (hh : ∀ i < 13, xwR T d L fo i = ρ (.h i)) :
    xMsgBytesR T d L fo = (xHintOf ρ).msgBytes := by
  simp only [xMsgBytesR, Hint.msgBytes, xHintOf, Ram.Decoder.bytesOnto_eq_leBytes,
    hh 8 (by omega), hh 9 (by omega), hh 10 (by omega), hh 11 (by omega), hh 12 (by omega),
    List.append_nil, List.append_assoc]

/-- **Off the frame map's frame, the check is `Fast.xmssClaimA` and `Fast.xmssSigOfA`.** -/
theorem xmssCheckR_eq (L : MemoryImage κ) (d : Dict) (args : List E) :
    xmssCheckR cellTabs d L (frR d (fn_idx% main_loop2) args []) =
      (xmssClaimA xmssTabs (framesR d L (fn_idx% main_loop2) args []),
        xmssSigOfA xmssTabs (framesR d L (fn_idx% main_loop2) args [])) := by
  generalize hσ' : framesR d L (fn_idx% main_loop2) args [] = σ
  generalize hfo : frR d (fn_idx% main_loop2) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% main_loop2) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_xmss]
  have hw : ∀ j < xWordsSize, xwR cellTabs d L fo j = xWordA xmssTabs σ j := fun j hj ↦ by
    rw [xwR, xmssFrame_at hj, ← hσ]
    unfold xWordA
    rw [show xmssTabs.words = xmssWordsList.toArray from rfl, List.getD_toArray]
  have hxn : xnR cellTabs d L fo = xNameA xmssTabs σ := by
    funext x
    unfold xnR xNameA
    cases hj : xNameIdx x with
    | none => rfl
    | some j => exact hw j (xNameIdx_spec hj).1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = xNameA xmssTabs σ := ⟨_, rfl⟩
  have hwn : ∀ x j, xNameIdx x = some j → xwR cellTabs d L fo j = ρ x := fun x j hj ↦ by
    rw [hw j (xNameIdx_spec hj).1, hρ]
    simp [xNameA, hj]
  have hh : ∀ i < 13, xwR cellTabs d L fo i = ρ (.h i) := fun i hi ↦
    hwn _ _ (by simp [xNameIdx, hi])
  have hs : ∀ k < 160, xwR cellTabs d L fo (117 + k) = ρ (.start k) := fun k hk ↦
    hwn _ _ (by simp [xNameIdx, hk])
  have hb : ∀ k < 64, xwR cellTabs d L fo (277 + k) = ρ (.sib k) := fun k hk ↦
    hwn _ _ (by simp [xNameIdx, hk])
  have h13 : xwR cellTabs d L fo 13 = ρ (.rnd 0) := hwn _ _ rfl
  have h14 : xwR cellTabs d L fo 14 = ρ (.rnd 1) := hwn _ _ rfl
  have h15 : xwR cellTabs d L fo 15 = ρ (.his 0) := hwn _ _ rfl
  have h16 : xwR cellTabs d L fo 16 = ρ (.dig 0) := hwn _ _ rfl
  have h17 : xwR cellTabs d L fo 17 = ρ (.dig 1) := hwn _ _ rfl
  have hgrid : ∀ k, xGridR cellTabs d L fo k = (xGrid k).eval ρ := fun k ↦ by
    rw [xGridR_eq, hxn, hρ]
  have hD : xDigestR cellTabs d L fo = windowNumR 0 (ρ (.dig 0)) (ρ (.dig 1)) 0 := by
    rw [xDigestR, h16, h17]
  have hcv : ∀ i < 80, leBytes (xChainNumR cellTabs d L fo (xDigestR cellTabs d L fo) i) 20 =
      xChainVal ρ i (xDigit (xgDigest ρ) i) := fun i hi ↦ by
    have hdig : xDigitR (xDigestR cellTabs d L fo) i = xDigit (xgDigest ρ) i := by
      rw [hD]
      exact xDigitR_eq _ _ hi
    unfold xChainNumR xChainVal
    rw [hdig]
    split_ifs
    · simp only [hgrid]
      rw [gridValue_eq]
      rfl
    · rw [hs (2 * i) (by omega), hs (2 * i + 1) (by omega)]
      exact (placedBytes_two 0 (by native_decide) _ _).symm
  have hsb : ∀ z < 32, slotValue (xwR cellTabs d L fo (277 + 2 * z))
      (xwR cellTabs d L fo (277 + (2 * z + 1))) = xSibl ρ z := fun z hz ↦ by
    rw [hb (2 * z) (by omega), hb (2 * z + 1) (by omega)]
    rfl
  have hidx : leBytes (xIndexOf ρ).val 4 = leBytes (kToNat ((ρ (.his 0)).limb 0)) 4 := by
    simp only [xIndexOf, show LeanXmss.lifetime = 256 ^ 4 by native_decide]
    exact leBytes_mod _ 4
  have hbytes : xmssBytesR cellTabs d L fo =
      sigBytes (xIndexOf ρ).val (Value.Keccak.cellBytes (ρ (.rnd 0)) ++ leBytes (xRn ρ) 4)
        (fun i ↦ xChainVal ρ i (xDigit (xgDigest ρ) i)) (xSibl ρ) := by
    unfold xmssBytesR sigBytes sigTail
    rw [Ram.Decoder.beOnto_eq, Ram.Decoder.bytesOnto_eq_leBytes 16, Ram.Decoder.bytesOnto_eq_leBytes 4,
      xChainsOnto_eq, hidx, h15,
      xSibsOnto_eq, h13, h14, xRn, ← cellBytes_eq_leBytes, ← List.range_eq_range', ← List.range_eq_range',
      List.flatMap_congr fun i hi ↦ hcv i (List.mem_range.mp hi),
      List.flatMap_congr (g := xSibl ρ) fun z hz ↦ hsb z (List.mem_range.mp hz)]
    simp [List.append_assoc]
  unfold xmssCheckR xmssClaimA xmssSigOfA
  rw [← hρ]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · show LeanXmss.PublicKey.mk _ = pkOfHint _
    unfold pkOfHint
    rw [xKeyBytesR_eq _ _ _ _ _ hh, vec40Of_self _ (by simp [length_pBytes, length_rootBytes])]
  · show HashSig.Message.mk _ = msgOfHint _
    unfold msgOfHint
    rw [xMsgBytesR_eq _ _ _ _ _ hh, vec40Of_self _ (by simp [length_msgBytes])]
  · unfold xSigOf sigOfHint
    rw [LeanXmss.Signature.mk.injEq, Vector.mk.injEq, hbytes]

end

end LeanVM.Guest.DecodeR
