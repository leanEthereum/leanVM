/-
  LeanVM.Guest.B1.Sig.ClaimRaw

  The claim a raw signature's check writes (`lxRaw`, `spRaw`) is its claim as the statement carries
  it (`Node.LeanXmssClaim.toClaim`, `Node.LeanSphincsClaim.toClaim`), and that form keeps the key
  and the message.
-/

module

public import LeanVM.Guest.B1.Sig.ClaimCanon
import LeanVM.Parameters.Field
import Common.Codec
import Mathlib.Tactic.IntervalCases

/-!
# A raw signature's claim

* `lxRaw_cells`, `spRaw_cells`: the cells a check writes from a claim's cells are the claim's
  `toClaim`.
* `lx_toClaim_injective`, `sp_toClaim_injective`: `toClaim` is injective, so a declared claim names
  one key and one message.

Byte by byte (`cellByte`): a raw claim's bytes are `rawB` of its key's and message's, a claim's
cells' `lxTpl` or `spTpl` of them (`lx_cellByte`, `sp_cellByte`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## A raw claim's bytes -/

/-- **Byte `j` of a raw claim** (`Node.rawClaim`) from its `P`, root and message bytes, the message
split at byte `s`. -/
private def rawB (P R M : ℕ → UInt8) (s j : ℕ) : UInt8 :=
  if j < 2 then 0 else if j < 20 then P (j - 2) else if j < 38 then R (j - 20) else if j < 40 then 0
  else if j < 76 - s then M (s + (j - 40)) else if j < 80 - s then 0 else M (j - (80 - s))

private theorem claimOfBytes_byte (bytes : List UInt8) {i r : ℕ} (hi : i < 5) (hr : r < 16) :
    cellByte (Node.claimOfBytes bytes)[i] r = bytes.getD (16 * i + r) 0 := by
  rw [Node.claimOfBytes, Vector.getElem_ofFn, cellByte_lanes _ _ _ hr]
  dsimp only
  split_ifs <;> exact congrArg (bytes.getD · 0) (by omega)

private theorem getD_app (l l' : List UInt8) (j : ℕ) :
    (l ++ l').getD j 0 = if j < l.length then l.getD j 0 else l'.getD (j - l.length) 0 := by
  split_ifs with h
  · exact getD_append_left' h
  · exact getD_append_right' (by omega)

private theorem getD_zeros (n j : ℕ) : (List.replicate n (0 : UInt8)).getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

private theorem getD_two (j : ℕ) : ([0, 0] : List UInt8).getD j 0 = 0 := getD_zeros 2 j

private theorem getD_drop (l : List UInt8) (s k : ℕ) : (l.drop s).getD k 0 = l.getD (s + k) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem getD_take (l : List UInt8) {s k : ℕ} (h : k < s) : (l.take s).getD k 0 = l.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ↓reduceIte]

private theorem rawClaim_byte {p r m : List UInt8} (hp : p.length = 18) (hr : r.length = 18)
    (hm : m.length = 36) {s : ℕ} (hs : s ≤ 36) {i b : ℕ} (hi : i < 5) (hb : b < 16) :
    cellByte (Node.rawClaim p r m s)[i] b = rawB (p.getD · 0) (r.getD · 0) (m.getD · 0) s (16 * i + b) := by
  rw [Node.rawClaim, claimOfBytes_byte _ hi hb]
  have hj : 16 * i + b < 80 := by omega
  generalize 16 * i + b = j at hj ⊢
  simp only [getD_app, List.length_append, List.length_cons, List.length_nil, List.length_drop,
    List.length_replicate, hp, hr, hm, getD_two, getD_zeros, getD_drop, rawB]
  split_ifs <;> first | omega | rfl | (rw [getD_take _ (by omega)]; congr 1; omega)

/-- `y` times a word of `K`: its bytes move up a limb. -/
private theorem cellByte_yTowerW_mul {x : E} (h : ∀ r, 8 ≤ r → r < 16 → cellByte x r = 0) {r : ℕ}
    (hr : r < 16) : cellByte (yTowerW * x) r = if r < 8 then 0 else cellByte x (r - 8) := by
  obtain ⟨x0, ⟨x1⟩⟩ := x
  have h1 : x1 = 0 := eq_of_bytes fun k hk ↦ by
    have := h (k + 8) (by omega) (by omega)
    rw [cellByte_hi _ (r := k + 8) (by omega) (by omega), Nat.add_sub_cancel] at this
    rw [byteOf_zero]; exact this
  subst h1
  rw [mul_comm, mul_yTowerW (a := E.ofLimbs x0 (K.ofLane 0)) rfl, cellByte_eq _ hr]
  split_ifs with h8
  · exact byteOf_zero r
  · exact (cellByte_lo (E.ofLimbs x0 (K.ofLane 0)) (r := r - 8) (by omega)).symm

/-! ## leanXMSS -/

private theorem lx_toClaim_byte (cl : Node.LeanXmssClaim) {i b : ℕ} (hi : i < 5) (hb : b < 16) :
    cellByte cl.toClaim[i] b = rawB (fun k ↦ (HashSig.littleEndianBytes 18 cl.1.fields.parameter).getD k 0)
      (fun k ↦ (HashSig.littleEndianBytes 18 cl.1.fields.root).getD k 0) (fun k ↦ cl.2.bytes.toList.getD k 0) 30
      (16 * i + b) := by
  rw [Node.LeanXmssClaim.toClaim]
  exact rawClaim_byte (HashSig.length_littleEndianBytes _ _) (HashSig.length_littleEndianBytes _ _) (by simp)
    (by omega) hi hb

theorem lxRaw_cells (cl : Node.LeanXmssClaim) : lxRaw cl.cells = cl.toClaim := by
  have h7 : ∀ r, 8 ≤ r → r < 16 → cellByte (cl.cells.getD 7 0 + lxPad7) r = 0 := by
    intro r h8 hr
    rw [cellByte_add, lx_cellByte cl (a := 7) (by omega) hr, lxPad7_byte r hr]
    interval_cases r <;> simp [lxTpl, lxBlk, lxBlk0]
  refine Vector.ext fun i hi ↦ eq_of_cellByte fun r hr ↦ ?_
  rw [lx_toClaim_byte cl hi hr]
  interval_cases i
  · show cellByte (cl.cells.getD 2 0) r = _
    rw [lx_cellByte cl (a := 2) (by omega) hr]
    interval_cases r <;> simp [lxTpl, lxBlk, rawB]
  · show cellByte (cl.cells.getD 3 0) r = _
    rw [lx_cellByte cl (a := 3) (by omega) hr]
    interval_cases r <;> simp [lxTpl, lxBlk, rawB]
  · show cellByte (cl.cells.getD 4 0 + lxD3Frame + yTowerW * (cl.cells.getD 7 0 + lxPad7)) r = _
    rw [cellByte_add, cellByte_add, cellByte_yTowerW_mul h7 hr, cellByte_add, lxD3Frame_byte r hr,
      lx_cellByte cl (a := 4) (by omega) hr, lx_cellByte cl (a := 7) (r := r - 8) (by omega) (by omega),
      lxPad7_byte (r - 8) (by omega)]
    interval_cases r <;> simp [lxTpl, lxBlk, lxBlk0, rawB]
  · show cellByte (cl.cells.getD 5 0 + lxM0Frame) r = _
    rw [cellByte_add, lxM0Frame_byte r hr, lx_cellByte cl (a := 5) (by omega) hr]
    interval_cases r <;> simp [lxTpl, lxBlk, lxBlk0, rawB]
  · show cellByte (cl.cells.getD 6 0) r = _
    rw [lx_cellByte cl (a := 6) (by omega) hr]
    interval_cases r <;> simp [lxTpl, lxBlk, rawB]

/-! ## leanSPHINCS -/

private theorem sp_toClaim_byte (cl : Node.LeanSphincsClaim) {i b : ℕ} (hi : i < 5) (hb : b < 16) :
    cellByte cl.toClaim[i] b = rawB (fun k ↦ (cl.1.bytes.toList.take 18).getD k 0)
      (fun k ↦ (cl.1.bytes.toList.drop 18).getD k 0) (fun k ↦ cl.2.bytes.toList.getD k 0) 32 (16 * i + b) := by
  rw [Node.LeanSphincsClaim.toClaim]
  exact rawClaim_byte (by simp) (by simp) (by simp) (by omega) hi hb

theorem spRaw_cells (cl : Node.LeanSphincsClaim) : spRaw cl.cells = cl.toClaim := by
  have h7 : ∀ r, 8 ≤ r → r < 16 → cellByte (cl.cells.getD 7 0 + spPad7) r = 0 := by
    intro r h8 hr
    rw [cellByte_add, sp_cellByte cl (a := 7) (by omega) hr, spPad7_byte r hr]
    interval_cases r <;> simp [spTpl, spBlk, spBlk0]
  refine Vector.ext fun i hi ↦ eq_of_cellByte fun r hr ↦ ?_
  rw [sp_toClaim_byte cl hi hr]
  interval_cases i
  · show cellByte (cl.cells.getD 2 0) r = _
    rw [sp_cellByte cl (a := 2) (by omega) hr]
    interval_cases r <;> simp [spTpl, spBlk, rawB]
  · show cellByte (cl.cells.getD 3 0) r = _
    rw [sp_cellByte cl (a := 3) (by omega) hr]
    interval_cases r <;> simp [spTpl, spBlk, rawB]
  · show cellByte (cl.cells.getD 4 0 + spD3Frame + yTowerW * (cl.cells.getD 7 0 + spPad7)) r = _
    rw [cellByte_add, cellByte_add, cellByte_yTowerW_mul h7 hr, cellByte_add, spD3Frame_byte r hr,
      sp_cellByte cl (a := 4) (by omega) hr, sp_cellByte cl (a := 7) (r := r - 8) (by omega) (by omega),
      spPad7_byte (r - 8) (by omega)]
    interval_cases r <;> simp [spTpl, spBlk, spBlk0, rawB]
  · show cellByte (cl.cells.getD 5 0) r = _
    rw [sp_cellByte cl (a := 5) (by omega) hr]
    interval_cases r <;> simp [spTpl, spBlk, rawB]
  · show cellByte (cl.cells.getD 6 0) r = _
    rw [sp_cellByte cl (a := 6) (by omega) hr]
    interval_cases r <;> simp [spTpl, spBlk, rawB]

/-! ## Injectivity -/

private theorem claimOfBytes_inj {l l' : List UInt8} (hl : l.length = 80) (hl' : l'.length = 80)
    (h : Node.claimOfBytes l = Node.claimOfBytes l') : l = l' := by
  refine List.ext_getElem (hl.trans hl'.symm) fun j h1 h2 ↦ ?_
  have e := claimOfBytes_byte l (i := j / 16) (r := j % 16) (by omega) (by omega)
  rw [h, claimOfBytes_byte l' (by omega) (by omega), Nat.div_add_mod] at e
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] using e.symm

private theorem length_raw {p r m : List UInt8} (hp : p.length = 18) (hr : r.length = 18)
    (hm : m.length = 36) {s : ℕ} (hs : s ≤ 36) :
    ([0, 0] ++ p ++ r ++ [0, 0] ++ m.drop s ++ List.replicate 4 0 ++ m.take s).length = 80 := by
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop, List.length_take,
    List.length_replicate, hp, hr, hm]
  omega

/-- A raw claim keeps its `P`, root and message. -/
private theorem rawClaim_inj {p r m p' r' m' : List UInt8} (hp : p.length = 18) (hr : r.length = 18)
    (hm : m.length = 36) (hp' : p'.length = 18) (hr' : r'.length = 18) (hm' : m'.length = 36) {s : ℕ}
    (hs : s ≤ 36) (h : Node.rawClaim p r m s = Node.rawClaim p' r' m' s) : p = p' ∧ r = r' ∧ m = m' := by
  unfold Node.rawClaim at h
  have e := claimOfBytes_inj (length_raw hp hr hm hs) (length_raw hp' hr' hm' hs) h
  obtain ⟨e, et⟩ := List.append_inj' e (by simp [hm, hm'])
  obtain ⟨e, -⟩ := List.append_inj' e rfl
  obtain ⟨e, ed⟩ := List.append_inj' e (by simp [hm, hm'])
  obtain ⟨e, -⟩ := List.append_inj' e rfl
  obtain ⟨e, er⟩ := List.append_inj' e (hr.trans hr'.symm)
  obtain ⟨-, ep⟩ := List.append_inj' e (hp.trans hp'.symm)
  exact ⟨ep, er, by rw [← List.take_append_drop s m, ← List.take_append_drop s m', et, ed]⟩

private theorem toList_eq_of_halves {v v' : Vector UInt8 36} (h1 : v.toList.take 18 = v'.toList.take 18)
    (h2 : v.toList.drop 18 = v'.toList.drop 18) : v = v' :=
  Vector.toList_inj.mp (by rw [← List.take_append_drop 18 v.toList, h1, h2, List.take_append_drop])

theorem lx_toClaim_injective : Function.Injective Node.LeanXmssClaim.toClaim := by
  rintro ⟨⟨pk⟩, ⟨m⟩⟩ ⟨⟨pk'⟩, ⟨m'⟩⟩ h
  simp only [Node.LeanXmssClaim.toClaim, LeanXmss.PublicKey.fields,
    HashSig.littleEndianBytes_ofLittleEndianBytes (show (pk.toList.drop 18).length = 18 by simp),
    HashSig.littleEndianBytes_ofLittleEndianBytes (show (pk.toList.take 18).length = 18 by simp),
    HashSig.littleEndianBytes_ofLittleEndianBytes (show (pk'.toList.drop 18).length = 18 by simp),
    HashSig.littleEndianBytes_ofLittleEndianBytes (show (pk'.toList.take 18).length = 18 by simp)] at h
  obtain ⟨ep, er, em⟩ := rawClaim_inj (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) h
  have hpk : pk = pk' := toList_eq_of_halves er ep
  have hm : m = m' := Vector.toList_inj.mp em
  subst hpk hm; rfl

theorem sp_toClaim_injective : Function.Injective Node.LeanSphincsClaim.toClaim := by
  rintro ⟨⟨pk⟩, ⟨m⟩⟩ ⟨⟨pk'⟩, ⟨m'⟩⟩ h
  obtain ⟨ep, er, em⟩ := rawClaim_inj (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) h
  have hpk : pk = pk' := toList_eq_of_halves ep er
  have hm : m = m' := Vector.toList_inj.mp em
  subst hpk hm; rfl

end

end LeanVM.Guest.B1.Sig
