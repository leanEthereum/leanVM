module

public import LeanVM.Guest.Located.ReplayFast
public import LeanVM.Ram.Tables.Pow
public import LeanVM.Guest.DecoderTables.Entries
import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Generator
import Clean.Circuit.Explicit

/-!
# The fast decoder's tables, in the dictionary

The fast decoder (`DecodeR/Decode.lean`) keeps its tables in the RAM's dictionary (`Ram.Dict`),
each under a tag (`Ram.tagKey`):

* **the lane table** (`tagLanes`): the first `N` powers of `g` (`Ram.powTableD`, `Ram.PowsOK`).
  Through it, `indexR d n` is `addressIndex? n` for `2^n ≤ N` (`indexR_eq`): the memory read
  `rdR` is `L.read` (`rdR_eq`), the fetch `fetchR` is `prog.fetch` (`fetchR_eq`), and the
  logarithm `dlR` (the table's index, else a fallback) is a `DiscreteLogSpec` (`dlR_spec`);
* **the entry map** (`tagEntries`): from a call's key (`CallKey`) to a frame, written by `emSet`,
  read by `emGet`, the key packed into one number (`callAddr`: its lanes as digits in base
  `keyBase = 2^64 + 1`, most significant first (`packF`), `2^64` separating arguments from
  returns; injective on `KeyOk` keys). `emGet_fileIf`: filed into only where it holds nothing, it
  is a map inserted into if absent. Its writes keep the lane table (`powsOK_emSet`);
* **the pc table**, in the entry map's table below every call's key (`pcKey`): at a pc's code the
  functions entered there (`pcTable`), packed in base `2^64` (`unpackFns`, `PcsOK`), filed once
  (`fillPcs`, `pcsOK_fillPcs`).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Located LeanVM.Ram LeanVM.Extraction.Fast

@[expose] public section

/-- The lane table's tag. -/
abbrev tagLanes : ℕ := 0
/-- The entry map's tag. -/
abbrev tagEntries : ℕ := 1

/-! ## The lane table -/

section Index

variable {d : Dict} {N : ℕ}

theorem lt_64_of_pow_le {n : ℕ} (h : 2 ^ n ≤ N) (hN : N ≤ 2 ^ 64 - 1) : n < 64 := by
  by_contra hn
  have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 64 ≤ n by omega)
  omega

/-- The index of the address `a` below `2^n`, off the lane table (`addressIndex? n`). -/
def indexR (d : Dict) (n : ℕ) (a : K) : Option (Fin (2 ^ n)) :=
  match d.get (tagKey tagLanes (laneCode a)) with
  | 0 => none
  | c + 1 => if h : c < 2 ^ n then some ⟨c, h⟩ else none

/-- **Off a lane table of the first `N ≥ 2^n` powers, the index is `addressIndex? n`.** -/
theorem indexR_eq (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) {n : ℕ} (hn : 2 ^ n ≤ N) :
    indexR d n = addressIndex? n := by
  funext a
  unfold indexR
  rcases hg : d.get (tagKey tagLanes (laneCode a)) with _ | c
  · refine (gLog?_eq_none_iff.mpr fun i hi ↦ ?_).symm
    have := (hd a i).mpr ⟨by omega, hi.symm⟩
    rw [laneCode] at hg
    omega
  · obtain ⟨hc, rfl⟩ := (hd a c).mp hg
    dsimp only
    by_cases hcn : c < 2 ^ n
    · rw [dite_eq_left hcn]
      exact ((gLog?_spec (lt_64_of_pow_le hn hN)).mpr rfl).symm
    · rw [dite_eq_right hcn]
      exact (gLog?_gpow_eq_none (by omega) (by omega)).symm

/-- The word at address `a`, its index off the lane table (`L.read`). -/
def rdR (d : Dict) {κ : ℕ} (L : MemoryImage κ) (a : K) : Option E := (indexR d κ a).map L

/-- The instruction at `pc`, its index off the lane table (`prog.fetch`). -/
def fetchR (d : Dict) (prog : LeanIsaProgram) (pc : K) : Option LeanIsaInstruction :=
  (indexR d prog.logSize pc).map prog.instructions

theorem rdR_eq (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) {κ : ℕ} (hκ : 2 ^ κ ≤ N)
    (L : MemoryImage κ) : rdR d L = L.read := by
  funext a
  rw [rdR, indexR_eq hd hN hκ]
  rfl

theorem fetchR_eq (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) {prog : LeanIsaProgram}
    (hp : 2 ^ prog.logSize ≤ N) : fetchR d prog = prog.fetch := by
  funext pc
  rw [fetchR, indexR_eq hd hN hp]
  rfl

/-- **The logarithm**: the lane table's index, else the fallback `dl₀`. -/
def dlR (d : Dict) (dl₀ : K → Option ℕ) (x : K) : Option ℕ :=
  match d.get (tagKey tagLanes (laneCode x)) with
  | 0 => dl₀ x
  | c + 1 => some c

/-- **The table's logarithm, else a logarithm, is a logarithm.** -/
theorem dlR_spec (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) {dl₀ : K → Option ℕ}
    (hdl : DiscreteLogSpec dl₀) : DiscreteLogSpec (dlR d dl₀) := by
  intro x n
  unfold dlR
  rcases hg : d.get (tagKey tagLanes (laneCode x)) with _ | c
  · exact hdl x n
  · obtain ⟨hc, rfl⟩ := (hd x c).mp hg
    refine ⟨fun h ↦ ?_, fun ⟨h, hn⟩ ↦ ?_⟩
    · obtain rfl := Option.some.inj h
      exact ⟨rfl, by omega⟩
    · rw [gpow_injOn (show c < 2 ^ 64 - 1 by omega) hn h.symm]

/-- The memory's word at `a`, `0` where none. -/
def wordR (d : Dict) {κ : ℕ} (L : MemoryImage κ) (a : K) : E := (rdR d L a).getD 0

end Index

/-! ## The entry map -/

/-- The digits of word codes: each code's two lanes. -/
def codeDigits : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: ps => p.1 :: p.2 :: codeDigits ps

/-- The separator of a key's argument and return digits, above every lane. -/
def keySep : ℕ := 2 ^ 64

/-- The digits of a call key: the callee's index, the arguments' lanes, `keySep`, the returns'. -/
def keyDigits (k : CallKey) : List ℕ := k.1 :: (codeDigits k.2.1 ++ keySep :: codeDigits k.2.2)

/-- Digits below `B` as one number in base `B`, a top digit `1` closing them. -/
def packDigits (B : ℕ) : List ℕ → ℕ
  | [] => 1
  | x :: xs => x + B * packDigits B xs

/-- Digits pushed onto `acc` in base `B`, the most significant first (Horner). -/
def packF (B : ℕ) : ℕ → List ℕ → ℕ
  | acc, [] => acc
  | acc, x :: xs => packF B (acc * B + x) xs

theorem packF_append (B : ℕ) : ∀ (acc : ℕ) (xs ys : List ℕ),
    packF B acc (xs ++ ys) = packF B (packF B acc xs) ys
  | _, [], _ => rfl
  | acc, x :: xs, ys => packF_append B (acc * B + x) xs ys

/-- Pushed onto a packing, the digits come first, reversed. -/
theorem packF_packDigits (B : ℕ) : ∀ (xs ys : List ℕ),
    packF B (packDigits B ys) xs = packDigits B (xs.reverse ++ ys)
  | [], _ => rfl
  | x :: xs, ys => by
    rw [packF, show packDigits B ys * B + x = packDigits B (x :: ys) by
      rw [packDigits, Nat.mul_comm]; omega, packF_packDigits B xs (x :: ys)]
    simp

/-- Pushed onto `1`, the digits packed, reversed. -/
theorem packF_one (B : ℕ) (xs : List ℕ) : packF B 1 xs = packDigits B xs.reverse := by
  rw [← List.append_nil xs.reverse, ← packF_packDigits]
  rfl

theorem le_packF {B : ℕ} (hB : 1 ≤ B) : ∀ (acc : ℕ) (xs : List ℕ), acc ≤ packF B acc xs
  | _, [] => le_rfl
  | acc, x :: xs => (show acc ≤ acc * B + x from (Nat.le_mul_of_pos_right acc hB).trans
      (Nat.le_add_right _ _)).trans (le_packF hB _ xs)

/-- The base of the entry map's keys: above every lane and the separator. -/
def keyBase : ℕ := 2 ^ 64 + 1

/-- The entry map's key of a call: its digits packed in base `keyBase`. -/
def callAddr (k : CallKey) : ℕ := tagKey tagEntries (packF keyBase 1 (keyDigits k))

/-- A key the entry map tells apart from the others: its callee's index and codes below `2^64`. -/
def KeyOk (k : CallKey) : Prop := k.1 < 2 ^ 64 ∧ ∀ p ∈ k.2.1 ++ k.2.2, p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64

theorem packDigits_pos {B : ℕ} (hB : 0 < B) : ∀ xs, 0 < packDigits B xs
  | [] => Nat.one_pos
  | x :: xs => by
    have := Nat.mul_pos hB (packDigits_pos hB xs)
    rw [packDigits]
    omega

/-- **Packing is injective** on digits below `B`. -/
theorem packDigits_inj {B : ℕ} (hB : 1 < B) : ∀ {xs ys : List ℕ}, (∀ x ∈ xs, x < B) →
    (∀ y ∈ ys, y < B) → packDigits B xs = packDigits B ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by
    have := Nat.le_mul_of_pos_right B (packDigits_pos (Nat.zero_lt_of_lt hB) ys)
    simp only [packDigits] at h
    omega
  | x :: xs, [], _, _, h => by
    have := Nat.le_mul_of_pos_right B (packDigits_pos (Nat.zero_lt_of_lt hB) xs)
    simp only [packDigits] at h
    omega
  | x :: xs, y :: ys, hx, hy, h => by
    rw [packDigits, packDigits] at h
    have hx0 := hx x List.mem_cons_self
    have hy0 := hy y List.mem_cons_self
    have hm := congrArg (· % B) h
    have hd := congrArg (· / B) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hy0] at hm
    simp only [Nat.add_mul_div_left _ _ (by omega : 0 < B), Nat.div_eq_of_lt hx0,
      Nat.div_eq_of_lt hy0, Nat.zero_add] at hd
    rw [hm, packDigits_inj hB (fun z hz ↦ hx z (List.mem_cons_of_mem _ hz))
      (fun z hz ↦ hy z (List.mem_cons_of_mem _ hz)) hd]

theorem lt_of_mem_codeDigits {M : ℕ} : ∀ {ps : List (ℕ × ℕ)}, (∀ p ∈ ps, p.1 < M ∧ p.2 < M) →
    ∀ x ∈ codeDigits ps, x < M
  | [], _, _, h => nomatch h
  | p :: ps, hps, x, hx => by
    have hp := hps p List.mem_cons_self
    rw [codeDigits, List.mem_cons, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    exacts [hp.1, hp.2, lt_of_mem_codeDigits (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) x hx]

theorem codeDigits_inj : ∀ {ps qs : List (ℕ × ℕ)}, codeDigits ps = codeDigits qs → ps = qs
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | p :: ps, q :: qs, h => by
    simp only [codeDigits, List.cons.injEq] at h
    rw [Prod.ext h.1 h.2.1, codeDigits_inj h.2.2]

/-- Lists split at a separator neither holds are split alike. -/
theorem append_sep_inj {s : ℕ} : ∀ {xs xs' ys ys' : List ℕ}, s ∉ xs → s ∉ xs' →
    xs ++ s :: ys = xs' ++ s :: ys' → xs = xs' ∧ ys = ys'
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], x :: _, _, _, _, h', h => absurd (List.cons.inj h).1 fun hx ↦ h' (hx ▸ List.mem_cons_self)
  | x :: _, [], _, _, h', _, h => absurd (List.cons.inj h).1.symm fun hx ↦
      h' (hx ▸ List.mem_cons_self)
  | x :: xs, x' :: xs', _, _, h1, h2, h => by
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    obtain ⟨rfl, rfl⟩ := append_sep_inj (fun hs ↦ h1 (List.mem_cons_of_mem _ hs))
      (fun hs ↦ h2 (List.mem_cons_of_mem _ hs)) h'
    exact ⟨rfl, rfl⟩

/-- **Keys the map tells apart are told apart.** -/
theorem callAddr_inj {k k' : CallKey} (hk : KeyOk k) (hk' : KeyOk k') :
    callAddr k = callAddr k' ↔ k = k' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hdig : ∀ {k : CallKey}, KeyOk k → ∀ x ∈ keyDigits k, x < keyBase := by
    intro k hk x hx
    rw [keyDigits, List.mem_cons, List.mem_append, List.mem_cons] at hx
    have hl := lt_of_mem_codeDigits (M := 2 ^ 64) (ps := k.2.1)
      fun p hp ↦ hk.2 p (List.mem_append_left _ hp)
    have hr := lt_of_mem_codeDigits (M := 2 ^ 64) (ps := k.2.2)
      fun p hp ↦ hk.2 p (List.mem_append_right _ hp)
    unfold keyBase
    rcases hx with rfl | hx | rfl | hx
    · exact hk.1.trans (by omega)
    · exact (hl x hx).trans (by omega)
    · exact Nat.lt_succ_self _
    · exact (hr x hx).trans (by omega)
  have hsep : ∀ {ps : List (ℕ × ℕ)}, (∀ p ∈ ps, p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64) →
      keySep ∉ codeDigits ps := fun hps hs ↦ by
    have := lt_of_mem_codeDigits hps _ hs
    rw [keySep] at this
    omega
  rw [callAddr, callAddr, tagKey_inj (by decide) (by decide)] at h
  rw [packF_one, packF_one] at h
  have h := List.reverse_inj.mp (packDigits_inj (by unfold keyBase; omega)
    (fun x hx ↦ hdig hk x (List.mem_reverse.mp hx))
    (fun x hx ↦ hdig hk' x (List.mem_reverse.mp hx)) h.2)
  rw [keyDigits, keyDigits, List.cons.injEq] at h
  obtain ⟨h1, h⟩ := h
  obtain ⟨h2, h3⟩ := append_sep_inj (hsep fun p hp ↦ hk.2 p (List.mem_append_left _ hp))
    (hsep fun p hp ↦ hk'.2 p (List.mem_append_left _ hp)) h
  obtain ⟨j, a, r⟩ := k
  obtain ⟨j', a', r'⟩ := k'
  dsimp only at h1 h2 h3
  rw [h1, codeDigits_inj h2, codeDigits_inj h3]

/-- The frame the entry map holds at key `k`, if any (stored as its lane, plus one). -/
def emGet (d : Dict) (k : CallKey) : Option K :=
  match d.get (callAddr k) with
  | 0 => none
  | c + 1 => some (K.ofLane (UInt64.ofNat c))

/-- The entry map with the frame `fp` at key `k`. -/
def emSet (d : Dict) (k : CallKey) (fp : K) : Dict := d.set (callAddr k) (laneCode fp + 1)

theorem emGet_emSet (d : Dict) {k k' : CallKey} (hk : KeyOk k) (hk' : KeyOk k') (fp : K) :
    emGet (emSet d k fp) k' = if k = k' then some fp else emGet d k' := by
  rw [emSet, emGet, Dict.get_set]
  by_cases hkk : k = k'
  · rw [ite_eq_left ((callAddr_inj hk' hk).mpr hkk.symm), ite_eq_left hkk]
    simp [laneCode]
  · rw [ite_eq_right (mt (callAddr_inj hk' hk).mp (Ne.symm hkk)), ite_eq_right hkk, emGet]

/-- **The law of a map filed into if absent**: `fp` at `k₀` if the map holds nothing there and
`b` holds (`b` tested only then). -/
theorem emGet_fileIf (d : Dict) {k₀ k : CallKey} (hk₀ : KeyOk k₀) (hk : KeyOk k) (b : Bool)
    (fp : K) :
    emGet (if (emGet d k₀).isSome then d else if b then emSet d k₀ fp else d) k =
      (emGet d k).or (if (b && decide (k₀ = k)) = true then some fp else none) := by
  by_cases he : k₀ = k
  · subst he
    by_cases hs : (emGet d k₀).isSome
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      rw [ite_eq_left hs, hv]
      rfl
    · have hn := Option.not_isSome_iff_eq_none.mp hs
      rw [ite_eq_right hs]
      cases b <;> simp [hn, emGet_emSet d hk₀ hk₀]
  · simp only [he, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.or_none]
    split
    · rfl
    · split
      · rw [emGet_emSet d hk₀ hk, ite_eq_right he]
      · rfl

/-- The entry map's writes keep the lane table. -/
theorem powsOK_emSet {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N) (k : CallKey) (fp : K) :
    PowsOK (emSet d k fp) tagLanes N := by
  intro x c
  rw [DecodeR.emSet, callAddr, get_set_ne_tag d (by decide) (by decide) (by decide)]
  exact hd x c

theorem powsOK_fileIf {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N) (k : CallKey) (b : Bool)
    (fp : K) :
    PowsOK (if (emGet d k).isSome then d else if b then DecodeR.emSet d k fp else d) tagLanes N
    := by
  split
  · exact hd
  · split
    · exact powsOK_emSet hd _ _
    · exact hd

/-- A call's key is one the map tells apart, its callee's index below `2^64`. -/
theorem keyOk_callKey {j : ℕ} (hj : j < 2 ^ 64) (args rets : List E) :
    KeyOk (callKey j args rets) := by
  refine ⟨hj, fun p hp ↦ ?_⟩
  simp only [callKey, List.mem_append, List.mem_map] at hp
  obtain ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ := hp <;>
    exact ⟨UInt64.toNat_lt_size _, UInt64.toNat_lt_size _⟩

/-! ## The pc table -/

theorem nFns_lt : nFns < 2 ^ 64 := by
  unfold nFns
  omega

/-- The pc table's key of a pc's code `l`: the entry map's table, below every call's key
(`pcKey_ne_callAddr`). -/
def pcKey (l : ℕ) : ℕ := tagKey tagEntries l

theorem pcKey_ne_callAddr {l : ℕ} (hl : l < 2 ^ 64) (k : CallKey) : pcKey l ≠ callAddr k := by
  intro h
  rw [pcKey, callAddr, tagKey_inj (by decide) (by decide), keyDigits, packF] at h
  have := le_packF (B := keyBase) (by unfold keyBase; omega) (1 * keyBase + k.1)
    (codeDigits k.2.1 ++ keySep :: codeDigits k.2.2)
  unfold keyBase at this h
  omega

/-- The functions packed in `v`: digits `j + 1` in base `2^64`, the lowest first. -/
def unpackFns (v : ℕ) : List ℕ :=
  if v = 0 then [] else (v % 2 ^ 64 - 1) :: unpackFns (v / 2 ^ 64)
termination_by v
decreasing_by exact Nat.div_lt_self (by omega) (by norm_num)

theorem unpackFns_zero : unpackFns 0 = [] := by
  rw [unpackFns, ite_eq_left rfl]

theorem unpackFns_push {j : ℕ} (hj : j + 1 < 2 ^ 64) (v : ℕ) :
    unpackFns (j + 1 + 2 ^ 64 * v) = j :: unpackFns v := by
  rw [unpackFns, ite_eq_right (by omega), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_sub_cancel]

/-- **The pc table**: at each pc's code, the functions entered there (`pcTable`). -/
def PcsOK (d : Dict) : Prop := ∀ l < 2 ^ 64, unpackFns (d.get (pcKey l)) = pcTable.getD l []

/-- The pc table with functions `j, …, j + n − 1` filed, each at its entry's code
(`Guest.DecoderTables.addEntry`). -/
def fillPcs : Dict → ℕ → ℕ → Dict
  | d, _, 0 => d
  | d, j, n + 1 =>
    let k := pcKey (laneCode (addressOfIndex (Guest.DecoderTables.guestEntries.getD j 0)))
    fillPcs (d.set k (j + 1 + 2 ^ 64 * d.get k)) (j + 1) n

/-- The fill leaves every key but the pc table's. -/
theorem get_fillPcs {x : ℕ} (hx : ∀ l < 2 ^ 64, x ≠ pcKey l) :
    ∀ (n j : ℕ) (d : Dict), (fillPcs d j n).get x = d.get x
  | 0, _, _ => rfl
  | n + 1, j, d => by
    rw [fillPcs, get_fillPcs hx n,
      Dict.get_set_of_ne _ _ (hx (laneCode _) (UInt64.toNat_lt_size _))]

theorem fillPcs_spec : ∀ (n j : ℕ) (d : Dict) (m : SortedMap ℕ (List ℕ)), j + n ≤ nFns →
    (∀ l < 2 ^ 64, unpackFns (d.get (pcKey l)) = m.getD l []) →
    ∀ l < 2 ^ 64, unpackFns ((fillPcs d j n).get (pcKey l)) =
      ((List.range' j n).foldl Guest.DecoderTables.addEntry m).getD l []
  | 0, _, _, _, _, hd => hd
  | n + 1, j, d, m, hn, hd => by
    rw [fillPcs, List.range'_succ, List.foldl_cons]
    refine fillPcs_spec n (j + 1) _ _ (by omega) fun l hl ↦ ?_
    rw [Guest.DecoderTables.addEntry, addAt, SortedMap.getD_insert, Dict.get_set]
    have hlt := nFns_lt
    by_cases he : laneCode (addressOfIndex (Guest.DecoderTables.guestEntries.getD j 0)) = l
    · rw [ite_eq_left (by rw [he]), ite_eq_left he, he, unpackFns_push (by omega), hd l hl]
    · rw [ite_eq_right fun h : pcKey l = pcKey _ ↦
        he ((tagKey_inj (by decide) (by decide)).mp h).2.symm, ite_eq_right he,
        hd l hl]

/-- **The fill files the guest's functions**, from a fresh entry map. -/
theorem pcsOK_fillPcs {d : Dict} (hd : Fresh d tagEntries) : PcsOK (fillPcs d 0 nFns) := by
  intro l hl
  have h := fillPcs_spec nFns 0 d .empty (by omega)
    (fun l _ ↦ by rw [pcKey, hd, unpackFns_zero, SortedMap.getD_empty]) l hl
  have hT := Guest.DecoderTables.pcTableT_eq
  unfold Guest.DecoderTables.pcTableT at hT
  rwa [← List.range_eq_range', hT] at h

/-- A write at a call's key keeps the pc table. -/
theorem PcsOK.set {d : Dict} (hd : PcsOK d) (k : CallKey) (v : ℕ) : PcsOK (d.set (callAddr k) v) :=
  fun l hl ↦ by rw [Dict.get_set_of_ne _ _ (pcKey_ne_callAddr hl k), hd l hl]


/-! ## The hinted values' index -/

/-- The hinted values' index's tag. -/
abbrev tagRows : ℕ := 2

/-- The hinted values' index's key of the registers `(pc, fp)`: their lanes, `pc`'s the low digit. -/
def rowKey (pc fp : K) : ℕ := tagKey tagRows (laneCode pc + 2 ^ 64 * laneCode fp)

theorem rowKey_inj {pc fp pc' fp' : K} (h : rowKey pc fp = rowKey pc' fp') : pc = pc' ∧ fp = fp' := by
  have h := ((tagKey_inj (by decide) (by decide)).mp h).2
  have h1 : laneCode pc < 2 ^ 64 := UInt64.toNat_lt_size _
  have h2 : laneCode pc' < 2 ^ 64 := UInt64.toNat_lt_size _
  have hp : laneCode pc = laneCode pc' := by omega
  have hf : laneCode fp = laneCode fp' := by omega
  exact ⟨laneCode_injective hp, laneCode_injective hf⟩

theorem rowKey_ne_tag {t : ℕ} (ht : t < 256) (h : t ≠ tagRows) (pc fp : K) (k : ℕ) :
    rowKey pc fp ≠ tagKey t k := fun hk ↦ h ((tagKey_inj (by decide) ht).mp hk).1.symm

/-- A hinted value packed: its bytes in base `256`, the first the lowest digit, a top digit `1`
closing them (`packDigits`), so never `0`. -/
def packRow (v : Vector UInt8 18) : ℕ := packDigits 256 (v.toList.map UInt8.toNat)

/-- **The hinted values' index**: each entry's value packed at its registers' key, the first
entry's where several share their registers. -/
def fileRows : Dict → List (Registers K × Vector UInt8 18) → Dict
  | d, [] => d
  | d, (r, v) :: R =>
    fileRows (if d.get (rowKey r.pc r.fp) = 0 then d.set (rowKey r.pc r.fp) (packRow v) else d) R

/-- `n` bytes of `c`, the lowest digit first. -/
def unpackBytes : ℕ → ℕ → List UInt8
  | 0, _ => []
  | n + 1, c => UInt8.ofNat (c % 256) :: unpackBytes n (c / 256)

/-- **The hinted value at `(pc, fp)`**, off the index: eighteen zeros if none. -/
def rowValR (d : Dict) (pc fp : K) : List UInt8 :=
  if d.get (rowKey pc fp) = 0 then List.replicate 18 0 else unpackBytes 18 (d.get (rowKey pc fp))

theorem unpackBytes_packDigits : ∀ bs : List UInt8,
    unpackBytes bs.length (packDigits 256 (bs.map UInt8.toNat)) = bs
  | [] => rfl
  | b :: bs => by
    have hb : b.toNat < 256 := b.toNat_lt
    rw [List.map_cons, packDigits, List.length_cons, unpackBytes,
      show (b.toNat + 256 * packDigits 256 (bs.map UInt8.toNat)) % 256 = b.toNat by omega,
      show (b.toNat + 256 * packDigits 256 (bs.map UInt8.toNat)) / 256 =
        packDigits 256 (bs.map UInt8.toNat) by omega, unpackBytes_packDigits bs, UInt8.ofNat_toNat]

theorem packRow_ne_zero (v : Vector UInt8 18) : packRow v ≠ 0 :=
  Nat.pos_iff_ne_zero.mp (packDigits_pos (by decide) _)

theorem unpackBytes_packRow (v : Vector UInt8 18) : unpackBytes 18 (packRow v) = v.toList := by
  have h := unpackBytes_packDigits v.toList
  rwa [Vector.length_toList] at h

/-- The packed value of the first row at `(pc, fp)`, `0` if none. -/
def firstRow (R : List (Registers K × Vector UInt8 18)) (pc fp : K) : ℕ :=
  match R.find? (fun r ↦ decide (r.1 = ⟨pc, fp⟩)) with
  | some r => packRow r.2
  | none => 0

/-- **The index files the first entry**: where `d` held nothing, the first entry's packed value. -/
theorem get_fileRows : ∀ (R : List (Registers K × Vector UInt8 18)) (d : Dict) (pc fp : K),
    (fileRows d R).get (rowKey pc fp) =
      if d.get (rowKey pc fp) = 0 then firstRow R pc fp else d.get (rowKey pc fp)
  | [], d, pc, fp => by simp [fileRows, firstRow]
  | (r, v) :: R, d, pc, fp => by
    rw [fileRows, get_fileRows R]
    by_cases hr : r = ⟨pc, fp⟩
    · subst hr
      have hf : firstRow ((⟨pc, fp⟩, v) :: R) pc fp = packRow v := by simp [firstRow]
      rw [hf]
      by_cases h0 : d.get (rowKey pc fp) = 0
      · simp [h0, packRow_ne_zero]
      · simp [h0]
    · have hk : rowKey r.pc r.fp ≠ rowKey pc fp := fun h ↦ hr (by
        obtain ⟨h1, h2⟩ := rowKey_inj h
        cases r
        simp_all)
      have hf : firstRow ((r, v) :: R) pc fp = firstRow R pc fp := by simp [firstRow, hr]
      rw [hf]
      split <;> simp [Dict.get_set_of_ne _ _ hk.symm]

/-- The index leaves every other table. -/
theorem get_fileRows_of_ne {t : ℕ} (ht : t < 256) (h : t ≠ tagRows) (k : ℕ) :
    ∀ (R : List (Registers K × Vector UInt8 18)) (d : Dict),
      (fileRows d R).get (tagKey t k) = d.get (tagKey t k)
  | [], _ => rfl
  | (r, v) :: R, d => by
    rw [fileRows, get_fileRows_of_ne ht h k R]
    split
    · exact Dict.get_set_of_ne _ _ (rowKey_ne_tag ht h _ _ k).symm
    · rfl

/-- **The digest of the row at `(pc, fp)`**, off the index: its packed value's low `18` bytes as a
number, `0` if none (`rowDigR_eq`: the digest of `rowValR`'s bytes). -/
def rowDigR (d : Dict) (pc fp : K) : BitVec (8 * 18) :=
  BitVec.ofFin ⟨d.get (rowKey pc fp) % 2 ^ (8 * 18), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem foldr_unpackBytes : ∀ n c,
    (unpackBytes n c).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 = c % 256 ^ n
  | 0, c => by simp [unpackBytes, Nat.mod_one]
  | n + 1, c => by
    rw [unpackBytes, List.foldr_cons, foldr_unpackBytes n, pow_succ', Nat.mod_mul]
    simp

theorem rowDigR_eq (d : Dict) (pc fp : K) :
    HashSig.ofLittleEndianBytes 18 (rowValR d pc fp) = rowDigR d pc fp := by
  apply BitVec.eq_of_toNat_eq
  simp only [HashSig.ofLittleEndianBytes, rowDigR, BitVec.toNat_ofNat, BitVec.toNat_ofFin]
  unfold rowValR
  split
  · rename_i h
    rw [h]
    simp
  · rw [foldr_unpackBytes, show (256 : ℕ) ^ 18 = 2 ^ (8 * 18) by norm_num, Nat.mod_mod]

/-- **The positions as `pc`s**, `g` to each, computed once (`getD_pcsK`). -/
def pcsK (pcs : Array ℕ) : Array K :=
  ((List.range pcs.size).map fun i ↦ addressOfIndex (pcs.getD i 0)).toArray

theorem getD_pcsK (pcs : Array ℕ) (i : ℕ) : (pcsK pcs).getD i 1 = addressOfIndex (pcs.getD i 0) := by
  unfold pcsK
  by_cases h : i < pcs.size
  · simp [Array.getD, h]
  · have h0 : pcs.getD i 0 = 0 := by simp [Array.getD, h]
    rw [h0, show addressOfIndex 0 = 1 from pow_zero _]
    simp [Array.getD, h]

/-- **Off a fresh index, the value read is the first entry's** (`Extraction.freeAt`). -/
theorem rowValR_fileRows {d : Dict} (hd : Fresh d tagRows) (R : List (Registers K × Vector UInt8 18))
    (pc fp : K) : rowValR (fileRows d R) pc fp = (Extraction.freeAt R ⟨pc, fp⟩).toList := by
  have h0 : d.get (rowKey pc fp) = 0 := hd _
  rw [rowValR, get_fileRows, h0, ite_eq_left rfl]
  unfold firstRow Extraction.freeAt
  split
  · rename_i r hr
    rw [ite_eq_right (packRow_ne_zero _), unpackBytes_packRow]
    simp [hr]
  · rename_i hr
    simp [hr]

end

end LeanVM.Guest.DecodeR
