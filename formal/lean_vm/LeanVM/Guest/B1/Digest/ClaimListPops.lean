/-
  LeanVM.Guest.B1.Digest.ClaimListPops

  The entries `claim_list_digest` pops: `list_split`'s split, then each claim's six cells and its two values' tail
  bytes (`claim_tails`), and on a list's honest cells the honest pushes.
-/

module

public import LeanVM.Guest.B1.Digest.ValidPops
public import LeanVM.Guest.B1.Digest.Tails
public import LeanVM.Guest.Hints
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.list_split
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.MutePops
import LeanVM.Guest.B1.Digest.Chain
import LeanVM.Guest.B1.Digest.ClaimListAt
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# `claim_list_digest`'s pops

* `list_split_pops`: a valid `list_split` pops its returns (`signers_split`);
* `tailEntry x`: a tail cell's two bytes, each in the exponent (`claim_tail`); `claimPops cells j`: claim `j`'s
  entries, its six cells, then its two values' tail entries; `claimsPops cells s k`: claims `s ..< s + k`'s
  (`claimsPops_append`, `claimsPops_frames`); `clPops n cells`: a list's, its split, then its claims';
* `claimTailEntry_eq`: the honest `claim_tail` entry of a value is its tail cell's; `clPops_listPushes`: on the cells
  of a list of claims, `clPops` is `Hints.listPushes "claims"`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader}

/-- A heap destination through `g^a` reads the words from `g^(a + off)`. -/
theorem words_heap (σ : Val) {p : V} {a : ℕ} (hp : σ p = gen ^ a) (off len : ℕ) :
    Dest.words rd σ (.heap p off len) = (List.range len).map fun c => (rd (addressOfIndex (a + (off + c)))).getD 0 := by
  simp only [Dest.words, hp, gen_pow_eq_ofK, Main.addr_ofK]

/-! ## `list_split` -/

/-- `list_split`'s atoms. -/
noncomputable def lsAtoms : List Atom := (((atomsRet (fn% «list_split»).body).map Prod.fst).getD [])

theorem atomsRet_of {body : List Stmt} {vs : List V} (h : (atomsRet body).map Prod.snd = some vs) :
    atomsRet body = some (((atomsRet body).map Prod.fst).getD [], vs) := by
  cases e : atomsRet body with
  | none => rw [e] at h; exact absurd h (by simp)
  | some p => rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; rfl

theorem ls_ok : (atomsRet (fn% «list_split»).body).map Prod.snd = some [.n (val% «list_split» "s9#0"), .n (val% «list_split» "s9#0[1]"), .n (val% «list_split» "s9#0[2]")] ∧
    lsAtoms.flatMap atomWit = [("signers_split", .stack [.n (val% «list_split» "split[0]"), .n (val% «list_split» "split[1]"), .n (val% «list_split» "split[2]")])] ∧
    lsAtoms.any (isCopyAt (.n (val% «list_split» "s9#0")) (.n (val% «list_split» "split[0]"))) = true ∧ lsAtoms.any (isCopyAt (.n (val% «list_split» "s9#0[1]")) (.n (val% «list_split» "split[1]"))) = true ∧
    lsAtoms.any (isCopyAt (.n (val% «list_split» "s9#0[2]")) (.n (val% «list_split» "split[2]"))) = true := by
  decide +kernel

/-- **A valid `list_split` pops its returns.** -/
theorem list_split_pops {t : Tree} {args rets : List E} (hn : t.name = fn_idx% «list_split»)
    (hv : t.Valid coreProgram rd args rets) : t.pops coreProgram rd = [("signers_split", rets)] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ls_ok
  obtain ⟨σ, -, hr, hat, hp⟩ := valid_pops_atomsRet find_list_split (atomsRet_of h0) hn hv
  rw [hp, flatMap_atom_pops, ← lsAtoms, h1, ← hr]
  simp only [List.map_cons, List.map_nil, Dest.words, copy_sound h2 hat, copy_sound h3 hat, copy_sound h4 hat]

/-! ## A claim's entries -/

/-- **A tail cell's `claim_tail` entry**: its number's two bytes, low first, each in the exponent. -/
noncomputable def tailEntry (x : E) : List E := [gen ^ (Sig.cellNat x % 256), gen ^ (Sig.cellNat x / 256)]

/-- **Claim `j`'s entries** in the cells `cells`: its six cells (`claims`), then its two values' tail entries
(`claim_tail`, cells `1` and `3`). -/
noncomputable def claimPops (cells : List E) (j : ℕ) : List Pop :=
  [("claims", (List.range 6).map fun c => cells.getD (6 * j + c) 0),
    ("claim_tail", tailEntry (cells.getD (6 * j + 1) 0)), ("claim_tail", tailEntry (cells.getD (6 * j + 3) 0))]

/-- **Claims `s ..< s + k`'s entries.** -/
noncomputable def claimsPops (cells : List E) (s k : ℕ) : List Pop := (List.range' s k).flatMap (claimPops cells)

theorem claimsPops_append (cells : List E) (s A B : ℕ) :
    claimsPops cells s A ++ claimsPops cells (s + A) B = claimsPops cells s (A + B) := by
  simp only [claimsPops, ← List.flatMap_append, List.range'_append_1]

/-- **Frames of `m` claims**: frames `0 ..< M` after `s` are claims `s ..< s + m M`. -/
theorem claimsPops_frames (cells : List E) (s m : ℕ) : ∀ M : ℕ,
    (List.range' 0 M).flatMap (fun q => claimsPops cells (s + m * q) m) = claimsPops cells s (m * M)
  | 0 => by simp [claimsPops]
  | M + 1 => by
    rw [← List.range'_append_1 (s := 0) (m := M) (n := 1), List.flatMap_append, claimsPops_frames cells s m M]
    simp only [Nat.zero_add, List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [claimsPops_append, Nat.mul_succ]

/-- **A list's entries**: none when empty, else its split, then its claims'. -/
noncomputable def clPops (n : ℕ) (cells : List E) : List Pop :=
  (if n = 0 then [] else [("signers_split", [gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17)])]) ++
    claimsPops cells 0 n

/-! ## The honest pushes -/

/-- **The honest `claim_tail` entry of a value** is its tail cell's (`Sig.valueCellsOf`). -/
theorem claimTailEntry_eq (v : BitVec 144) : Hints.claimTailEntry v = tailEntry (Sig.valueCellsOf v).2 := by
  have hv := v.isLt
  have hq : v.toNat / 2 ^ 128 < 2 ^ 16 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hv
  have hc : Sig.cellNat (Sig.valueCellsOf v).2 = v.toNat / 2 ^ 128 := by
    show Sig.cellNat (Sig.cellOf128 _) = _
    rw [Sig.cellNat_cellOf128, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (lt_trans hq (by norm_num))]
  have e : Sig.leBytes v.toNat 18 = Sig.leBytes v.toNat 16 ++ Sig.leBytes (v.toNat / 256 ^ 16) 2 :=
    (Sig.leBytes_append _ 16 2).symm
  rw [Hints.claimTailEntry, Sig.bytesLE_eq, e, List.drop_left' (Sig.length_leBytes _ _), tailEntry, hc,
    show (256 : ℕ) ^ 16 = 2 ^ 128 by norm_num]
  simp only [Sig.leBytes, List.ofFn_succ, List.ofFn_zero, Hints.exponentBytes, List.map_cons, List.map_nil,
    Hints.count, gpow, Sig.toNat_uint8_ofNat]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, Nat.div_one, Nat.zero_add, pow_one]
  rw [Nat.mod_eq_of_lt (a := v.toNat / 2 ^ 128 / 256) (Nat.div_lt_of_lt_mul (by omega))]

theorem claimsPops_succ (cells : List E) (s k : ℕ) :
    claimsPops cells s (k + 1) = claimPops cells s ++ claimsPops cells (s + 1) k := by
  simp only [claimsPops, List.range'_succ, List.flatMap_cons]

/-- **A list's claims' entries, on its cells, are its claims' pushes**: each claim six cells whose cells `1` and `3`
are its values' tail cells. -/
theorem claimsPops_flatMap {α : Type} (f : α → Hints.Entry × BitVec 144 × BitVec 144)
    (hl : ∀ a, (f a).1.length = 6) (h1 : ∀ a, (f a).1.getD 1 0 = (Sig.valueCellsOf (f a).2.1).2)
    (h3 : ∀ a, (f a).1.getD 3 0 = (Sig.valueCellsOf (f a).2.2).2) :
    ∀ (L : List α) (pre : List E) (s : ℕ), pre.length = 6 * s →
      claimsPops (pre ++ L.flatMap fun a => (f a).1) s L.length = (L.map f).flatMap (Hints.claimPushes "claims")
  | [], _, _, _ => by simp [claimsPops]
  | a :: L, pre, s, hpre => by
    have hget : ∀ c < 6, (pre ++ ((f a).1 ++ L.flatMap fun a => (f a).1)).getD (6 * s + c) 0 = (f a).1.getD c 0 := by
      intro c hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [hl]; exact hc), ← List.getD_eq_getElem?_getD]
    have hrest := claimsPops_flatMap f hl h1 h3 L (pre ++ (f a).1) (s + 1)
      (by rw [List.length_append, hpre, hl]; ring)
    rw [List.append_assoc] at hrest
    rw [List.length_cons, claimsPops_succ, List.map_cons, List.flatMap_cons, List.flatMap_cons, hrest]
    refine congrArg (· ++ _) ?_
    simp only [claimPops, Hints.claimPushes, hget 1 (by norm_num), hget 3 (by norm_num), h1, h3,
      claimTailEntry_eq]
    congr 2
    refine List.ext_getElem (by simp [hl]) fun c hc _ => ?_
    simp only [List.length_map, List.length_range] at hc
    rw [List.getElem_map, List.getElem_range, hget c hc, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hl]; exact hc), Option.getD_some]

/-- **A list's entries, on its claims' cells, are `Hints.listPushes`.** -/
theorem clPops_listPushes {α : Type} (f : α → Hints.Entry × BitVec 144 × BitVec 144)
    (hl : ∀ a, (f a).1.length = 6) (h1 : ∀ a, (f a).1.getD 1 0 = (Sig.valueCellsOf (f a).2.1).2)
    (h3 : ∀ a, (f a).1.getD 3 0 = (Sig.valueCellsOf (f a).2.2).2) (L : List α) :
    clPops L.length (L.flatMap fun a => (f a).1) = Hints.listPushes "claims" (L.map f) := by
  have e := claimsPops_flatMap f hl h1 h3 L [] 0 rfl
  rw [List.nil_append] at e
  rw [clPops, Hints.listPushes, e]
  refine congrArg (· ++ _) ?_
  by_cases h0 : L = []
  · subst h0; rfl
  · have hn : L.length ≠ 0 := fun h => h0 (List.eq_nil_of_length_eq_zero h)
    have hm : L.map f ≠ [] := fun h => h0 (List.map_eq_nil_iff.mp h)
    simp only [hn, hm, ↓reduceIte, List.length_map, Hints.listSplit, Hints.count, gpow]
    rw [show Hints.claimBig = 136 from rfl, show Hints.claimGroup = 17 from rfl,
      Nat.mod_mod_of_dvd _ (by norm_num : 17 ∣ 136)]

end
end LeanVM.Guest.B1.Digest
