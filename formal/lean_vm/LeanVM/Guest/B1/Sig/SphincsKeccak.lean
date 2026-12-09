/-
  LeanVM.Guest.B1.Sig.SphincsKeccak

  `main_loop3`'s `KECCAK` atoms are exact: its node obligation of `KeccakChainExact`, the leanSPHINCS
  check inline in it.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsForsKeccak
public import LeanVM.Guest.B1.Sig.SphincsAt
public import LeanVM.Guest.B1.Sig.SphincsDigest
import LeanVM.Guest.B1.Sig.SphincsLinks2
import LeanVM.Guest.B1.Common.Find
import Mathlib.Tactic.IntervalCases

/-!
# `main_loop3`'s chain

`main_loop3` runs `verify_lean_sphincs` inline: its statements `sphSeg` are linked to `sphincsRef`
(`SphincsLinks*.lean`), its `KECCAK` atoms all among them (the layers' are `sp_layer`'s, a callee's).
At the names' words `ρ = sphMap.rho σ`, each command is exact when its written words and token words
carry the check's states (`SphK`):

* the claim's hash and `H_msg`'s two rows (fresh plain blocks): their written cells;
* the FORS trees (`SphincsForsKeccak.lean`): each tree's states from its hinted secret and siblings,
  the top node's value at its root's window;
* the FORS key's five rows: the first from its prefix (`kw_kp`), each later one absorbing its block
  into the state before (`spKeyState`);
* the top tree's two nodes: the first continuing the state `Sl` the last layer's token `.t 2` names,
  the second writing the root into the claim's cells `3` and `4`.

`main_loop3_keccakExact`: a node of `main_loop3` whose path holds on a reader of the memory is exact on
`rd` under those hypotheses.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## Fresh plain rows -/

/-- **A fresh plain row is exact** when its written cells are its output's. -/
theorem kOk_fresh {X : Type} {ρ : X → E} {ms : List (Tm X)} {t : Tm X} {os : List (Tm X)} {imm : ℕ}
    {flags : KeccakFlags} (hf : plainFlags flags = true) (hc : flags.cont = false) (hsw : flags.sw = none)
    (hm : flags.more = false)
    (h0 : flags.w0 = true →
      (os.map (Tm.eval ρ)).getD 0 0 = firstOutputCell (plainOut flags (cells9 (ms.map (Tm.eval ρ))) imm zeroState))
    (h1 : flags.w1 = true → (os.map (Tm.eval ρ)).getD 1 0 =
      secondOutputCell flags.trunc (plainOut flags (cells9 (ms.map (Tm.eval ρ))) imm zeroState)) :
    KOk rd ρ (.keccak ms t os imm flags) :=
  kw_plain hf hsw (fun h => by rw [hc] at h; cases h) (fun _ => rfl) h0 h1 fun h => by rw [hm] at h; cases h

/-- A fresh plain row's output, on the names' words. -/
noncomputable def freshOut (ρ : SphName → E) (ms : List (Tm SphName)) (flags : KeccakFlags) : KeccakState :=
  plainOut flags (cells9 (ms.map (Tm.eval ρ))) 0 zeroState

/-- The claim's hash's message words. -/
def spClaimMsgs : List (Tm SphName) := (List.range 8).map (fun i => .v (.c i)) ++ [nc (2 ^ 63 + 1)]

/-- `H_msg`'s rows' message words, the second's last cell its block's. -/
def spHmsgMsgs (last : Tm SphName) : List (Tm SphName) :=
  [.v .r0, .v .d1c, .v (.c 3), .v (.c 4), .const spFrame0, .const spFrame1, .v (.c 5), .v (.c 6), last]

theorem spPrologue_key : spPrologue.filter cmdKey =
    [.keccak spClaimMsgs (nc (2 ^ 63 + 1)) [.v (.sk 0), .v (.sk 1)] 0 spW01Flags,
      .keccak (spHmsgMsgs (.v (.c 7))) (.v (.c 7)) [.v (.d0 0), .v (.d0 1)] 0 spW01Flags,
      .keccak (spHmsgMsgs (.add (.v (.c 7)) (nc (2 ^ 40)))) (.add (.v (.c 7)) (nc (2 ^ 40))) [.v .d1] 0
        spW0Flags] := rfl

/-! ## The FORS key -/

/-- The key's first row's message words. -/
def spKeyMsgs0 : List (Tm SphName) :=
  [.v (.c 0), .v (.c 1), .add (.v (.hx spK0)) (nc spRootsType)] ++ (List.range 6).map fun j => .v (.root j)

/-- Block `b`'s message words, `1 ≤ b ≤ 4`: nine roots' cells, the last block the padding alone. -/
def spKeyMsgsB (b : ℕ) : List (Tm SphName) :=
  if b = 4 then [yShl 0, nc 0, nc 0, nc 0, nc 0, nc 0, nc 0, nc 0, nLast]
  else (List.range 9).map fun j => .v (.root ((17 * b + 1) / 2 - 3 + j))

/-- **The FORS key's states**: the first row's the permutation of its prefix state, each later row
absorbing its block into the state before. -/
noncomputable def spKeyState (ρ : SphName → E) : ℕ → KeccakState
  | 0 => keccakF1600 (prefixState spKeyFlags0 (cellsOf spKeyFlags0 (spKeyMsgs0.map (Tm.eval ρ))) (K.ofBits 0))
  | b + 1 => plainOut (spKeyFlagsB (b + 1)) (cells9 ((spKeyMsgsB (b + 1)).map (Tm.eval ρ))) 0 (spKeyState ρ b)

theorem spForsKey_eq' : spForsKey =
    .keccak spKeyMsgs0 (.v (.root 5)) [.v (.fk 0), .v (.fk 1), .v (.fk 2)] 0 spKeyFlags0 ::
      (List.range' 1 4).map fun b => .keccak (spKeyMsgsB b) (.v (.fk (b + 1)))
        [.v (.fk b), .v (.fk (b + 1)), .v (.fk (b + 2))] 0 (spKeyFlagsB b) := by
  rw [spForsKey_eq]; rfl

theorem spKeyFlagsB_plain (b : ℕ) : plainFlags (spKeyFlagsB b) = true := by
  unfold spKeyFlagsB KeccakFlags.ofBits; cases (b % 2 == 0) <;> rfl

/-- **The FORS key's rows are exact** when row `b`'s token `fk[b + 2]` names its state. -/
theorem spForsKey_ok (htok : ∀ b < 5, rd.TokenOf (ρ (.fk (b + 2))) (spKeyState ρ b)) :
    ∀ c ∈ spForsKey, KOk rd ρ c := by
  rw [spForsKey_eq']
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact kw_kp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (kOutOk_more (by decide) (by decide) (by decide) (htok 0 (by decide)))
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hb1, hb5⟩ : 1 ≤ b ∧ b < 5 := by simpa using List.mem_range'_1.mp hb
    have hfb := spKeyFlagsB_bits b
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact kw_plain (spKeyFlagsB_plain _) (congrArg KeccakFlagBits.sw hfb) (fun _ => htok b' (by omega))
      (fun h => by rw [congrArg KeccakFlagBits.cont hfb] at h; cases h)
      (fun h => by rw [congrArg KeccakFlagBits.w0 hfb] at h; cases h)
      (fun h => by rw [congrArg KeccakFlagBits.w1 hfb] at h; cases h)
      fun _ => htok (b' + 1) hb5

/-! ## The top tree -/

/-- The top tree's first node's state: the parent of `Sl`'s value and the sibling `v0` at height `9`. -/
noncomputable def spTop9 (P : Sphincs.PublicParameter) (h : ℕ) (Sl : KeccakState) (v0 : Vector UInt8 18) :
    KeccakState :=
  kstate (spPrefix P (spTopAddr 9 (h / 2 % 2))) (spOrder (h % 2 == 0) (outputValue Sl) v0.toList)

/-- The top tree's root row's state, at height `10`. -/
noncomputable def spTop10 (P : Sphincs.PublicParameter) (h : ℕ) (Sl : KeccakState) (v0 v1 : Vector UInt8 18) :
    KeccakState :=
  kstate (spPrefix P (spTopAddr 10 0)) (spOrder (h / 2 % 2 == 0) (outputValue (spTop9 P h Sl v0)) v1.toList)

/-- A top row's prefix: layer `2`'s tree `0` at height `z`, index `y`, under the shift `sv`. -/
theorem spTop_prefix {f : KeccakFlags} {sv : ℕ} (hk : f.kp = true) (hsh : f.shift = some (fin8 sv)) (hs : sv < 8)
    {P : Sphincs.PublicParameter} (hq : SpQP (ρ (.c 0)) (spC2.eval ρ) P 2) {z y : ℕ} (hy : y < 2 ^ sv)
    (hz : z < 2 ^ 24) (hd : f.dig = false) :
    RowPrefix f (cellsOf f ((spNodeMsgs spC2 (nc spTreeType)).map (Tm.eval ρ)))
      (K.ofBits (2 ^ (8 - sv) * (2 ^ 32 * z + y))) (spPrefix P (spTopAddr z y)) := by
  obtain ⟨e0, e1, e2, -⟩ := spTop_cells (ρ := ρ) f hd
  have hsv : (fin8 sv).val = sv := Nat.mod_eq_of_lt hs
  have h8 : 2 ^ sv ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : 2 ^ sv * 0 + y < 2 ^ 32 := by omega
  have hp := rowPrefix_shift (t := .tree) (e := 0) (τ := 0) (w := 0) (l := 2) (P := P) hk hsh
    (by norm_num) (by norm_num) (by norm_num) (e0 ▸ e1 ▸ hq)
    (by rw [e2]; simp [word, spTreeType_eq]) (by rw [e2]; rfl)
    (by rw [hsv]) (by rw [hsv]; exact hy) (by rw [hsv]; exact hb) hz
  simp only [hsv, Nat.mul_zero, Nat.zero_add] at hp
  exact hp

theorem spOrder_eq (l : Bool) (a b : List UInt8) : spOrder l a b = if !l then b ++ a else a ++ b := by
  cases l <;> rfl

/-- **The top arm `h`'s level-`9` row is exact with `v0`**: it continues the last layer's state `Sl`. -/
theorem spTop9_okV {P : Sphincs.PublicParameter} (hq : SpQP (ρ (.c 0)) (spC2.eval ρ) P 2) {h : ℕ}
    {Sl : KeccakState} (hT : rd.TokenOf (ρ (.t 2)) Sl) (v0 : Vector UInt8 18)
    (h9 : rd.TokenOf (ρ (.tt h 2)) (spTop9 P h Sl v0)) :
    KOkV rd ρ v0 (.keccak (spNodeMsgs spC2 (nc spTreeType)) (.v (.t 2)) [.v (.tt h 0), .v (.tt h 1), .v (.tt h 2)]
      ((9 * 2 ^ 32 + h / 2 % 2) * 2 ^ 7) (spNodeFlags (h % 2 == 0) 1)) := by
  obtain ⟨hk, hsh, hl, hr, -⟩ := spNodeFlags_facts (h % 2 == 0) 1
  obtain ⟨hsw, hw0, hw1⟩ := spNodeFlags_out (h % 2 == 0) 1
  have hd : (spNodeFlags (h % 2 == 0) 1).dig = false := by
    cases hh : (h % 2 == 0) <;> simp [spNodeFlags, KeccakFlags.ofBits, KeccakFlagBits.valid]
  have hp := spTop_prefix (z := 9) (y := h / 2 % 2) hk hsh (by norm_num) hq (by omega) (by norm_num) hd
  rw [show 2 ^ (8 - 1) * (2 ^ 32 * 9 + h / 2 % 2) = (9 * 2 ^ 32 + h / 2 % 2) * 2 ^ 7 by omega] at hp
  have ht := (spTop_cells (ρ := ρ) _ hd).2.2.2
  have hout := kOutOk_more (ρ := ρ) (a := Tm.v (SphName.tt h 0)) (b := .v (.tt h 1)) (c := .v (.tt h 2))
    (c0 := cellsOf (spNodeFlags (h % 2 == 0) 1) ((spNodeMsgs spC2 (nc spTreeType)).map (Tm.eval ρ)) 0)
    hsw hw0 hw1 h9
  unfold spTop9 at hout
  rw [spOrder_eq] at hout
  exact fors_node_row hp ht hr (by rw [hl, Bool.not_not]) Sl hT v0 hout

/-- **The top arm `h`'s level-`10` row is exact with `v1`**: it writes the root into the claim's cells `3` and
`4`, cell `c[0]` without a low limb. -/
theorem spTop10_okV {P : Sphincs.PublicParameter} (hq : SpQP (ρ (.c 0)) (spC2.eval ρ) P 2)
    (hl0 : (ρ (.c 0)).limb 0 = 0) {h : ℕ} {Sl : KeccakState} (v0 v1 : Vector UInt8 18)
    (h9 : rd.TokenOf (ρ (.tt h 2)) (spTop9 P h Sl v0))
    (h10 : streamWindow 2 (ρ (.c 3)) (ρ (.c 4)) = outputValue (spTop10 P h Sl v0 v1)) :
    KOkV rd ρ v1 (.keccak (spNodeMsgs spC2 (nc spTreeType)) (.v (.tt h 2)) [.v (.c 3), .v (.c 4)]
      (10 * 2 ^ 32 * 2 ^ 8) (spTopFlags (h / 2 % 2 == 0) 0 2)) := by
  obtain ⟨hk, hsh, hl, hr, hsw⟩ := spTopFlags_facts (h / 2 % 2 == 0) 0 2
  have hd : (spTopFlags (h / 2 % 2 == 0) 0 2).dig = false := by
    cases hh : (h / 2 % 2 == 0) <;> simp [spTopFlags, KeccakFlags.ofBits, KeccakFlagBits.valid]
  have hp := spTop_prefix (z := 10) (y := 0) hk hsh (by norm_num) hq (by norm_num) (by norm_num) hd
  rw [show 2 ^ (8 - 0) * (2 ^ 32 * 10 + 0) = 10 * 2 ^ 32 * 2 ^ 8 by norm_num] at hp
  have ht := (spTop_cells (ρ := ρ) _ hd).2.2.2
  have hout : KOutOk rd (spTopFlags (h / 2 % 2 == 0) 0 2)
      (cellsOf (spTopFlags (h / 2 % 2 == 0) 0 2) ((spNodeMsgs spC2 (nc spTreeType)).map (Tm.eval ρ)) 0)
      (([.v (.c 3), .v (.c 4)] : List (Tm SphName)).map (Tm.eval ρ)) (spTop10 P h Sl v0 v1) :=
    kOutOk_stream hsw (by rw [(spTop_cells (ρ := ρ) _ hd).1]; exact hl0) h10
  unfold spTop10 at hout
  rw [spOrder_eq] at hout
  exact fors_node_row hp ht hr (by rw [hl, Bool.not_not]) _ h9 v1 hout

/-- **The top arm `h`'s rows are exact**, cell `c[0]` without a low limb. -/
theorem spTopArm_ok {P : Sphincs.PublicParameter} (hq : SpQP (ρ (.c 0)) (spC2.eval ρ) P 2)
    (hl0 : (ρ (.c 0)).limb 0 = 0) {h : ℕ}
    {Sl : KeccakState} (hT : rd.TokenOf (ρ (.t 2)) Sl) (v0 v1 : Vector UInt8 18)
    (h9 : rd.TokenOf (ρ (.tt h 2)) (spTop9 P h Sl v0))
    (h10 : streamWindow 2 (ρ (.c 3)) (ρ (.c 4)) = outputValue (spTop10 P h Sl v0 v1)) :
    ∀ c ∈ spTopArm h, KOk rd ρ c := by
  intro c hc
  simp only [spTopArm, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact (spTop9_okV hq hT v0 h9).kOk
  · exact (spTop10_okV hq hl0 v0 v1 h9 h10).kOk
  all_goals trivial

/-! ## The FORS windows -/

/-- A command no key statement answers is exact. -/
theorem kOk_of_noKey {X : Type} {ρ : X → E} {c : Cmd X} (h : cmdKey c = false) : KOk rd ρ c := by
  cases c <;> simp_all [cmdKey, KOk]

/-- **What `verify_lean_sphincs`'s commands need** at the names' words `ρ`: the claim's words its
hash, `H_msg`'s cells its rows', the FORS cells (the QP cells of layer `0`, the first without a low limb, the
base at the index `idx`, the windows' arms and high halves), each FORS tree's tokens from its hinted secret and
siblings and its root at its window, the FORS key's tokens, the top tree's QP cells, the token `.t 2`
naming the last layer's state `Sl`, the top nodes' token and root from the hinted siblings. -/
structure SphK (rd : Reader) (ρ : SphName → E) (P : Sphincs.PublicParameter) (idx : Sphincs.Index)
    (secs : ℕ → Vector UInt8 18) (fsib : ℕ → ℕ → Vector UInt8 18) (Sl : KeccakState)
    (v0 v1 : Vector UInt8 18) : Prop where
  claim : ρ (.sk 0) = firstOutputCell (freshOut ρ spClaimMsgs spW01Flags) ∧
    ρ (.sk 1) = secondOutputCell false (freshOut ρ spClaimMsgs spW01Flags)
  hmsg : ρ (.d0 0) = firstOutputCell (freshOut ρ (spHmsgMsgs (.v (.c 7))) spW01Flags) ∧
    ρ (.d0 1) = secondOutputCell false (freshOut ρ (spHmsgMsgs (.v (.c 7))) spW01Flags) ∧
    ρ .d1 = firstOutputCell (freshOut ρ (spHmsgMsgs (.add (.v (.c 7)) (nc (2 ^ 40)))) spW0Flags)
  qp0 : SpQP (ρ (.c 0)) (ρ (.c 1)) P 0
  c0 : (ρ (.c 0)).limb 0 = 0
  base : spBase.eval ρ = word (2 ^ 40 * (idx.val / 2 ^ 8) + 2 ^ 32 * Sphincs.AddressType.forsTree.word +
    idx.val % 2 ^ 8) 0
  fh : ∀ ch < spTrees, ρ (.fh ch) = word (spFw ρ (2 * ch + 1)) 0
  fwLt : ∀ i < 2 * spTrees, spFw ρ i < spArms
  forsTok : ∀ ch (hch : ch < spTrees), ∀ z < spHeight, rd.TokenOf (ρ (.ftk ch (z + 2)))
    (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) (secs ch) (fsib ch) z)
  forsRoot : ∀ ch (hch : ch < spTrees), spRootWindow ρ ch =
    outputValue (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) (secs ch) (fsib ch) spHeight)
  keyTok : ∀ b < 5, rd.TokenOf (ρ (.fk (b + 2))) (spKeyState ρ b)
  qp2 : SpQP (ρ (.c 0)) (spC2.eval ρ) P 2
  tIn : rd.TokenOf (ρ (.t 2)) Sl
  top9 : rd.TokenOf (ρ (.tt (spTopH ρ) 2)) (spTop9 P (spTopH ρ) Sl v0)
  top10 : streamWindow 2 (ρ (.c 3)) (ρ (.c 4)) = outputValue (spTop10 P (spTopH ρ) Sl v0 v1)

variable {P : Sphincs.PublicParameter} {idx : Sphincs.Index} {secs : ℕ → Vector UInt8 18}
  {fsib : ℕ → ℕ → Vector UInt8 18} {Sl : KeccakState} {v0 v1 : Vector UInt8 18}

theorem spArms_le : spArms ≤ 2 ^ 64 - 1 := by simp only [spArms]; norm_num

/-- Node `z + 1`'s row of FORS tree `ch`, from the hypotheses. -/
theorem spForsSib_okK (h : SphK rd ρ P idx secs fsib Sl v0 v1) {ch : ℕ} (hch : ch < spTrees) {z : ℕ}
    (hz : z < spHeight) : KOk rd ρ (spForsSibCmd ρ ch z) :=
  spForsSib_ok hch h.qp0 h.c0 h.base (h.fwLt _ (by omega)) (h.fwLt _ (by omega)) (h.fh ch hch) (secs ch) (fsib ch) hz
    (h.forsTok ch hch z hz) (fun hz' => h.forsTok ch hch (z + 1) hz')
    (fun he => by rw [he]; exact h.forsRoot ch hch)

/-- **FORS tree `ch`'s low window is exact.** -/
theorem spForsLow_ok (h : SphK rd ρ P idx secs fsib Sl v0 v1) {ch : ℕ} (hch : ch < spTrees) :
    COk rd ρ (.match_ (.v (.fw (2 * ch))) ((List.range spArms).map (spForsLow ch))) := by
  simp only [COk]
  intro j hj hx c hc
  have hj' : j < spArms := by simpa using hj
  rw [getElem_map_range] at hc
  have hk : spFw ρ (2 * ch) = j := logG_eq hj' spArms_le hx
  simp only [spForsLow, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | ⟨z, hz, rfl⟩ | hacc
  · have t := spSecret_ok (rd := rd) hch h.qp0 h.base (h.fwLt _ (by omega)) (h.fwLt _ (by omega)) (h.fh ch hch)
      (secs ch) (fsib ch) (h.forsTok ch hch 0 (by simp only [spHeight]; omega))
    rw [spSecretCmd_eq, hk] at t
    exact t
  · obtain ⟨hz1, hz2⟩ : 1 ≤ z ∧ z < 1 + spHalf := List.mem_range'_1.mp hz
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    have t := spForsSib_okK h hch (z := z') (by simp only [spHeight, spHalf] at hz2 ⊢; omega)
    rw [spForsSibCmd_low ρ (by omega), hk] at t
    exact t
  · exact kOk_of_noKey (spAccCmds_key _ _ c hacc)

/-- **FORS tree `ch`'s high window is exact.** -/
theorem spForsHigh_ok (h : SphK rd ρ P idx secs fsib Sl v0 v1) {ch : ℕ} (hch : ch < spTrees) :
    COk rd ρ (.match_ (.v (.fw (2 * ch + 1))) ((List.range spArms).map (spForsHigh ch))) := by
  simp only [COk]
  intro j hj hx c hc
  have hj' : j < spArms := by simpa using hj
  rw [getElem_map_range] at hc
  have hk : spFw ρ (2 * ch + 1) = j := logG_eq hj' spArms_le hx
  simp only [spForsHigh, List.mem_append, List.mem_cons, List.mem_map] at hc
  rcases hc with ⟨z, hz, rfl⟩ | rfl | hacc
  · obtain ⟨hz1, hz2⟩ : spHalf + 1 ≤ z ∧ z < spHalf + 1 + spHalf := List.mem_range'_1.mp hz
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    have t := spForsSib_okK h hch (z := z') (by simp only [spHeight, spHalf] at hz2 ⊢; omega)
    by_cases htop : z' + 1 = spHeight
    · have e : z' = spHeight - 1 := by omega
      subst e
      rw [spForsSibCmd_top, hk] at t
      simp only [htop, ↓reduceIte]
      exact t
    · rw [spForsSibCmd_mid ρ (by omega) (by simp only [spHeight, spHalf] at hz2 htop ⊢; omega), hk] at t
      simp only [htop, ↓reduceIte]
      exact t
  · trivial
  · exact kOk_of_noKey (spAccCmds_key _ _ c hacc)

/-- **The top window is exact.** -/
theorem spTop_ok (h : SphK rd ρ P idx secs fsib Sl v0 v1) :
    COk rd ρ (.match_ (.v (.win 3)) ((List.range 256).map spTopArm)) := by
  simp only [COk]
  intro j hj hx c hc
  have hj' : j < 256 := by simpa using hj
  rw [getElem_map_range] at hc
  have ht : spTopH ρ = j := logG_eq hj' (by norm_num) hx
  have h9 := h.top9
  have h10 := h.top10
  rw [ht] at h9 h10
  exact spTopArm_ok h.qp2 h.c0 h.tIn v0 v1 h9 h10 c hc

/-- **`verify_lean_sphincs`'s key commands are exact.** -/
theorem sphincs_cmds_ok (h : SphK rd ρ P idx secs fsib Sl v0 v1) :
    ∀ c ∈ sphincsRef.filter cmdKey, COk rd ρ c := by
  rw [sphincsRef_key, spPrologue_key, spLayers_key]
  intro c hc
  simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false,
    spTop] at hc
  rcases hc with ((((rfl | rfl | rfl) | ⟨ch, hch, hc⟩) | hc) | (rfl | rfl | rfl)) | rfl
  · exact kOk_fresh (by decide) (by decide) (by decide) (by decide) (fun _ => h.claim.1) (fun _ => h.claim.2)
  · exact kOk_fresh (by decide) (by decide) (by decide) (by decide) (fun _ => h.hmsg.1) (fun _ => h.hmsg.2.1)
  · exact kOk_fresh (by decide) (by decide) (by decide) (by decide) (fun _ => h.hmsg.2.2)
      (fun h' => absurd h' (by decide))
  · simp only [spForsTree, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact spForsLow_ok h hch
    · exact spForsHigh_ok h hch
  · have hm : ∀ tc arms, c ≠ .match_ tc arms := by
      intro tc arms he
      subst he
      simp [spForsKey_eq'] at hc
    exact cOk_of_kOk hm (spForsKey_ok h.keyTok c hc)
  all_goals first | trivial | exact spTop_ok h

/-! ## `main_loop3` -/

theorem find_main_loop3_k : coreProgram.find? fn_idx% «main_loop3» = some fn% «main_loop3» :=
  coreProgram_find?_at (j := idx% «main_loop3») rfl

theorem l3_shapeB : ((fn% «main_loop3»).body.all flatS &&
    (((fn% «main_loop3»).body.take sphPP).filter stmtKey).isEmpty &&
    (((fn% «main_loop3»).body.drop sphEndPos).filter stmtKey).isEmpty &&
    Stmt.noRetList ((fn% «main_loop3»).body.take sphPP) && Nat.ble sphPP sphEndPos) = true := by
  decide +kernel

/-- `main_loop3`'s body around the check: flat, no key statement and no `ret` before it, no key
statement after it. -/
theorem l3_shape : (fn% «main_loop3»).body.all flatS = true ∧
    ((fn% «main_loop3»).body.take sphPP).filter stmtKey = [] ∧
    ((fn% «main_loop3»).body.drop sphEndPos).filter stmtKey = [] ∧
    Stmt.noRetList ((fn% «main_loop3»).body.take sphPP) = true ∧ sphPP ≤ sphEndPos := by
  have h := l3_shapeB
  simp only [Bool.and_eq_true, List.isEmpty_iff, Nat.ble_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem l3_split : (fn% «main_loop3»).body =
    (fn% «main_loop3»).body.take sphPP ++ (sphSeg ++ (fn% «main_loop3»).body.drop sphEndPos) := by
  have h := l3_shape.2.2.2.2
  have e : sphSeg ++ (fn% «main_loop3»).body.drop sphEndPos = (fn% «main_loop3»).body.drop sphPP := by
    rw [show (fn% «main_loop3»).body.drop sphEndPos =
        ((fn% «main_loop3»).body.drop sphPP).drop (sphEndPos - sphPP) by
      rw [List.drop_drop, Nat.add_sub_cancel' h]]
    exact List.take_append_drop _ _
  rw [e, List.take_append_drop]

/-- **`main_loop3`'s `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the
memory, whose names' words `sphMap.rho σ` satisfy `SphK` on the table of `rd`. -/
theorem main_loop3_keccakExact {rdm : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «main_loop3»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (h : SphK rd (sphMap.rho σ) P idx secs fsib Sl v0 v1) :
    KeccakExactAt coreProgram rd fn_idx% «main_loop3» σ := by
  refine keccakExactAt_of_walk find_main_loop3_k fun es' vs' hw' a ha => ?_
  rw [hw] at hw'
  cases hw'
  obtain ⟨hflat, h0, h2, hnr, -⟩ := l3_shape
  have hb := holdsList_of_ret hw hes False
  have hb2 : Stmt.HoldsList (fun _ _ _ => True) rdm σ (sphSeg ++ (fn% «main_loop3»).body.drop sphEndPos) False
      fun _ => True := by
    have := hb
    rw [l3_split, holdsList_append, holdsList_noRet _ hnr] at this
    exact this.2
  have hK0 : sphMap.Known σ 0 :=
    ⟨fun _ _ => Map.rho_owner (m := sphMap) sph_distinct σ, fun k hk => by simp at hk⟩
  obtain ⟨hK, -⟩ := Map.uses_fwd (m := sphMap) sph_pre.1 hK0
  have hb' : Stmt.HoldsList (fun _ _ _ => True) rdm σ
      ((cutAt sphCuts sphSeg).flatten ++ (fn% «main_loop3»).body.drop sphEndPos) False fun _ => True := by
    rw [flatten_cutAt]; exact hb2
  have f := segs_link sphK0 _ _ (segsLink_of sphN _ _ _ (by rw [length_cutAt]; rfl)
    (by rw [length_cutAt]; rfl) fun _ hi => sph_piece_seg hi) hK hb'
  rw [flatten_cutAt, flatten_cutAt] at f
  have hkeys := keys_mid (ss1 := sphSeg) h0 h2
  rw [← l3_split] at hkeys
  have hev : Ev.atom a ∈ outEvs (walk σ (fn% «main_loop3»).body) := by rw [hw]; exact ha
  exact keccakExact_of_walk_keys f hkeys hflat (sphincs_cmds_ok h) hev

end
end LeanVM.Guest.B1.Sig
