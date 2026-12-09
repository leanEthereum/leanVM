/-
  LeanVM.Guest.B1.KeccakGkr.VkPlace

  `verify_keccak`'s honest valuation where it is placed: its oracle, the words its loads read, and
  its body holding once every load reads a placed word.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkKids
public import LeanVM.Guest.B1.KeccakGkr.VkVal
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.B1.Exact.VkExact
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.StmtsAppend
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak`, placed

`VkPlace`: where `verify_keccak` runs: the frame sizes `fs`, its buffers from `OB` (the opening's
records, then the claims' records at `recB`, the instance's and the segment's equality tables), the
caller's words, the token `fs0` and the stream it is given, the token `tok` it returns, the frame
pointers `fps` of its callees (the twelve layers first).

On an honest run `D`:

* `orc`: the oracle: the bits of `y = τ - 3`, the buffers' bases, the segment and `γ`, the
  layers' cursors (`curRet`: layer `k` returns the cursor past its words, `lcur (k + 1)`; every
  token `0`), the plain rounds' results, the returned token at `929`, the words of the permutations
  no later statement reads (the second cells and the slices' permutations' challenges, the Spec's:
  `slSt g` the state before the slices' group `g`); every other word `0`.
* `val rd`: the valuation `vkσ` of the oracle and the arguments `args'`.
* `VL`: the words placed: the caller's (`lin`), the buffers (`bufL`), the layers' buffers
  (`layBufs`). `LdAt σ p off v`: `σ p·g^off` is word `j + off` of a placed entry `(b, ws)` at
  `σ p = ptr b·g^j`, and that word is `v`; `LdGood`: a load reads a placed word, a store the word
  it stores.
* `vk_holds_of`: on a free reader whose memory holds `VL`, the body holds once its loads are
  `LdGood`, its two checks hold, the loop's condition is in `K` and the return is the one asked.
* `vk_loadsIn_of`: every load's address is then in a placed entry.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- **Where `verify_keccak` runs.** -/
structure VkPlace where
  fs : FnId → ℕ
  OB : ℕ
  curE : ℕ
  rhoE : ℕ
  wtsE : ℕ
  zvE : ℕ
  slE : ℕ
  tbE : ℕ
  fs0 : E
  stream : E
  tok : E
  fps : List ℕ

/-- The values layer `k` returns its cursor in, `k < 12`. -/
def curRets : List ℕ := [247, 278, 308, 347, 384, 423, 452, 489, 523, 562, 599, 635]

/-- Layer `k`'s buffers' base. -/
def VkPlace.lbs (P : VkPlace) (k : ℕ) : ℕ := VkData.lb P.fs k (P.fps.getD k 0)

namespace VkData

variable (D : VkData) (P : VkPlace)

/-- The claims' records' base. -/
def recB : ℕ := P.OB + 5 * (D.τ - 3)

/-- The slices' group `g`, waiting: slices `4g .. 4g + 3`, each with the tag `DS_OBSERVE`. -/
def slGrp (g : ℕ) : List (E × ℕ) := (List.range 4).map fun j ↦ (D.slices.getD (4 * g + j) 0, dsObserve)

/-- The state before the slices' group `g`: the opening's sponge's, then each group's permutation. -/
def slSt : ℕ → KeccakState
  | 0 => D.P.2.2.state
  | g + 1 => (⟨slSt g, D.slGrp g⟩ : Fs).perm

/-- **The oracle.** -/
noncomputable def orc (i : ℕ) : E :=
  if 15 ≤ i ∧ i < 20 then Value.bitE ((D.τ - 3).testBit (i - 15))
  else if i = 54 then ptr P.OB
  else if i = 63 then D.q.1.getD 0 0
  else if i = 69 then ptr (D.recB P)
  else if i = 73 then ptr (D.recB P + 286)
  else if i = 144 then ptr (D.recB P + 316)
  else if i ∈ curRets then ptr (P.curE + D.lcur (curRets.idxOf i + 1))
  else if i = 636 then D.g.1
  else if i = 645 then ptr (P.curE + D.lcur 12 + 8)
  else if i = 646 then (plainRun (D.ms.take 4) D.v0 D.g.2).2.1
  else if i = 688 then ptr (P.curE + D.lcur 12 + 8 + 2 * (D.τ - 4)) * gen ^ 12
  else if i = 689 then D.P.2.1
  else if i = 929 then P.tok
  else if i = 64 then powCell D.q.2.state
  else if i = 637 then powCell D.g.2.state
  else if i < 930 ∧ (i - 690) % 15 = 12 then challengeOf (D.slSt ((i - 690) / 15 + 1))
  else if i < 930 ∧ (i - 690) % 15 = 13 then powCell (D.slSt ((i - 690) / 15 + 1))
  else 0

/-- The arguments. -/
noncomputable def args' : List E := D.args P.fs0 P.stream P.curE P.rhoE P.wtsE P.zvE P.slE P.tbE

/-- **The honest valuation.** -/
noncomputable def val (rd : Reader) : Val := vkσ rd (D.orc P) (D.args' P)

/-- The layers' buffers. -/
noncomputable def layBufs : Main.Layout :=
  (List.range 12).flatMap fun k ↦
    layerBufs (D.layer k) (firstOf k) (ptr (P.curE + D.lcur k)) (P.lbs k)

/-- The buffers. -/
noncomputable def bufs : Main.Layout := bufL P.OB D.sizes (D.own P.fs P.curE P.rhoE P.wtsE P.fps)

/-- **The words placed**: the caller's, the buffers, the layers' buffers. -/
noncomputable def VL : Main.Layout :=
  D.lin P.curE P.rhoE P.wtsE P.zvE P.slE P.tbE ++ D.bufs P ++ D.layBufs P

/-- **`σ p·g^off` is a placed word, `v`.** -/
def LdAt (σ : Val) (p : V) (off : ℕ) (v : E) : Prop :=
  ∃ b ws j, (b, ws) ∈ D.VL P ∧ σ p = ptr b * gen ^ j ∧ j + off < ws.length ∧
    ws.getD (j + off) 0 = v

/-- **A load reads a placed word; a store, the word it stores.** -/
def LdGood (σ : Val) : Atom → Prop
  | .load d p off => ∃ v, D.LdAt P σ p off v ∧ (Atom.load d p off ∈ vkSt → σ d = v)
  | _ => True

/-! ## The oracle's words -/

theorem orc_bit {j : ℕ} (hj : j < 5) : D.orc P (15 + j) = Value.bitE ((D.τ - 3).testBit j) := by
  simp only [orc, show 15 ≤ 15 + j ∧ 15 + j < 20 from ⟨by omega, by omega⟩, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]

theorem orc_54 : D.orc P 54 = ptr P.OB := by simp [orc]
theorem orc_63 : D.orc P 63 = D.q.1.getD 0 0 := by simp [orc]
theorem orc_69 : D.orc P 69 = ptr (D.recB P) := by simp [orc]
theorem orc_73 : D.orc P 73 = ptr (D.recB P + 286) := by simp [orc]
theorem orc_144 : D.orc P 144 = ptr (D.recB P + 316) := by simp [orc]
theorem orc_636 : D.orc P 636 = D.g.1 := by simp [orc, curRets]
theorem orc_645 : D.orc P 645 = ptr (P.curE + D.lcur 12 + 8) := by simp [orc, curRets]
theorem orc_646 : D.orc P 646 = (plainRun (D.ms.take 4) D.v0 D.g.2).2.1 := by simp [orc, curRets]
theorem orc_688 : D.orc P 688 = ptr (P.curE + D.lcur 12 + 8 + 2 * (D.τ - 4)) * gen ^ 12 := by
  simp [orc, curRets]
theorem orc_689 : D.orc P 689 = D.P.2.1 := by simp [orc, curRets]
theorem orc_929 : D.orc P 929 = P.tok := by simp [orc, curRets]

/-- Layer `k`'s returned cursor: past its words. -/
theorem orc_curRet {k : ℕ} (hk : k < 12) :
    D.orc P (curRets.getD k 0) = ptr (P.curE + D.lcur (k + 1)) := by
  interval_cases k <;> simp [orc, curRets]

/-- The values the oracle gives a word, beyond the bits and the layers' cursors. -/
def orcIdx : List ℕ :=
  [54, 63, 64, 69, 73, 144, 636, 637, 645, 646, 688, 689, 929] ++
    (List.range 16).flatMap fun g ↦ [slP 690 g, slP 690 g + 1]

/-- The oracle's other words are `0`: the tokens, the permutations' other outputs. -/
theorem orc_zero {i : ℕ} (h1 : ¬(15 ≤ i ∧ i < 20)) (h2 : i ∉ orcIdx) (h3 : i ∉ curRets) :
    D.orc P i = 0 := by
  have hs : ∀ r, r = 12 ∨ r = 13 → ¬(i < 930 ∧ (i - 690) % 15 = r) := by
    rintro r hr ⟨hi, he⟩
    refine h2 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i - 690) / 15,
      List.mem_range.mpr (by omega), ?_⟩))
    rcases hr with rfl | rfl
    · exact List.mem_cons.mpr (Or.inl (by simp only [slP]; omega))
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (by simp only [slP]; omega))
  have h2' : i ∉ [54, 63, 64, 69, 73, 144, 636, 637, 645, 646, 688, 689, 929] :=
    fun h ↦ h2 (List.mem_append_left _ h)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2'
  obtain ⟨h54, h63, h64, h69, h73, h144, h636, h637, h645, h646, h688, h689, h929⟩ := h2'
  simp [orc, h1, h54, h63, h64, h69, h73, h144, h3, h636, h637, h645, h646, h688, h689, h929,
    hs 12 (Or.inl rfl), hs 13 (Or.inr rfl)]

/-! ## The arguments -/

theorem args'_length : (D.args' P).length = vkNParams := rfl

variable {D P} {rd : Reader}

theorem val_param {i : ℕ} (hi : i < vkNParams) : D.val P rd (.n i) = (D.args' P).getD i 0 :=
  vk_param (args'_length D P) hi

theorem val_idx (v : V) : D.val P rd v = D.val P rd (.n v.idx) := vkσ_idx v

theorem val_0 : D.val P rd (.n 0) = P.fs0 := val_param (by decide)
theorem val_1 : D.val P rd (.n 1) = ptr P.curE := val_param (by decide)
theorem val_2 : D.val P rd (.n 2) = gen ^ D.τ := val_param (by decide)
theorem val_3 : D.val P rd (.n 3) = ptr P.rhoE := val_param (by decide)
theorem val_4 : D.val P rd (.n 4) = ptr P.wtsE := val_param (by decide)
theorem val_5 : D.val P rd (.n 5) = D.inv := val_param (by decide)
theorem val_6 : D.val P rd (.n 6) = D.outv := val_param (by decide)
theorem val_7 : D.val P rd (.n 7) = ptr P.zvE := val_param (by decide)
theorem val_8 : D.val P rd (.n 8) = ptr P.slE := val_param (by decide)
theorem val_9 : D.val P rd (.n 9) = ptr P.tbE := val_param (by decide)
theorem val_10 : D.val P rd (.n 10) = P.stream := val_param (by decide)

/-! ## The equations, section by section -/

/-- Every statement but the pins satisfies its equations. -/
theorem val_good {s : Stmt} (hs : s ∈ vkT) (hp : pinB s = false) :
    GoodS rd vkSt (D.orc P) (D.val P rd) s :=
  vk_good (args'_length D P) hs hp

/-- A pin squares a bit, `15 .. 19`. -/
def pinOkB : Stmt → Bool
  | .atom (.mul d _ _) => vNB d && decide (15 ≤ d.idx) && decide (d.idx < 20)
  | _ => false

/-- The pins are squares of the bits. -/
theorem vk_pins : vkT.all (fun s ↦ !pinB s || pinOkB s) = true := by decide +kernel

theorem pinB_mem {s : Stmt} (hs : s ∈ vkT) (hp : pinB s = true) :
    ∃ j < 5, s = .atom (.mul (.n (15 + j)) (.n (15 + j)) (.n (15 + j))) := by
  have h := List.all_eq_true.mp vk_pins s hs
  rw [hp] at h
  simp only [Bool.not_true, Bool.false_or] at h
  cases s with
  | atom a =>
    cases a with
    | mul d x y =>
      simp only [pinB, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [pinOkB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hn, h1⟩, h2⟩ := h
      refine ⟨d.idx - 15, by omega, ?_⟩
      rw [vNB_spec hn, show 15 + (d.idx - 15) = d.idx by omega]
    | _ => simp [pinB] at hp
  | _ => simp [pinB] at hp

/-- The sections' equations hold (the pins are in the head). -/
theorem good_of_sec {sec : List Stmt} (hsub : ∀ s ∈ sec, s ∈ vkT) (hnp : sec.all (!pinB ·) = true) :
    ∀ s ∈ sec, GoodS rd vkSt (D.orc P) (D.val P rd) s := fun s hs ↦
  val_good (hsub s hs) (by simpa using List.all_eq_true.mp hnp s hs)

theorem mem_vkT_first {s : Stmt} (h : s ∈ vkFirstT) : s ∈ vkT := by
  simp only [vkT, List.mem_append]; tauto
theorem mem_vkT_steps {s : Stmt} (h : s ∈ vkStepsT) : s ∈ vkT := by
  simp only [vkT, List.mem_append]; tauto
theorem mem_vkT_open {s : Stmt} (h : s ∈ vkOpenT) : s ∈ vkT := by
  simp only [vkT, List.mem_append]; tauto
theorem mem_vkT_slices {s : Stmt} (h : s ∈ slicesT (.n 688) (.n 8) 61 687 690) : s ∈ vkT := by
  simp only [vkT, List.mem_append]; tauto
theorem mem_vkT_fin {s : Stmt} (h : s ∈ vkFinT) : s ∈ vkT := by
  simp only [vkT, List.mem_append]; tauto
theorem mem_vkT_head {s : Stmt} (h : s ∈ vkHeadT) : s ∈ vkT := by
  simp only [vkT, List.mem_append]; tauto

/-! ## The bits -/

theorem val_bit {j : ℕ} (hj : j < 5) : D.val P rd (.n (15 + j)) = Value.bitE ((D.τ - 3).testBit j) := by
  have g : GoodS rd vkSt (D.orc P) (D.val P rd) (.atom vkBitsA) :=
    val_good (mem_vkT_head (by simp [vkHeadT, vkBitsT, vkBitsA])) rfl
  simp only [GoodS, Good, vkBitsA] at g
  have := g (.n (15 + j)) (by interval_cases j <;> simp)
  rw [this]
  exact orc_bit D P hj

theorem bitE_mul_self (b : Bool) : Value.bitE b * Value.bitE b = Value.bitE b := by
  cases b <;> simp [Value.bitE]

end VkData

/-! ## Placed words -/

namespace VkData

variable {D : VkData} {P : VkPlace} {rd : Reader} {σ : Val}

theorem recW_length (h : D.Ok) (fs : FnId → ℕ) (rhoE wtsE : ℕ) (fps : List ℕ) :
    (D.recW fs rhoE wtsE fps).length = 286 := by
  simp [recW, cw0_length D h, outRec_length]

theorem openW_length (curE : ℕ) : (D.openW curE).length = 5 * (D.τ - 3) := by
  simp [openW, openRec, mul_comm]

theorem ldAt_of {b : ℕ} {ws : List E} (hq : (b, ws) ∈ D.VL P) {p : V} {j off : ℕ}
    (hp : σ p = ptr b * gen ^ j) (h : j + off < ws.length) : D.LdAt P σ p off (ws.getD (j + off) 0) :=
  ⟨b, ws, j, hq, hp, h, rfl⟩

/-- A placed word in a memory holding the placed words. -/
theorem ldAt_load (hm : MemL rd (D.VL P)) {p : V} {off : ℕ} {v : E} (h : D.LdAt P σ p off v) :
    LoadHolds rd (σ p) off v := by
  obtain ⟨b, ws, j, hq, hp, hl, rfl⟩ := h
  rw [hp, loadHolds_mul_gen_pow, List.getD_eq_getElem _ _ hl]
  exact memL_entry hm hq _ hl

/-- A placed word's address is in a placed entry. -/
theorem ldAt_region {p : V} {off : ℕ} {v : E} (h : D.LdAt P σ p off v) :
    ∃ i, (σ p).limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex i ∧
      RegionL (D.VL P) i := by
  obtain ⟨b, ws, j, hq, hp, hl, -⟩ := h
  obtain ⟨i, hi, hr⟩ := inR_entry hq hl
  exact ⟨i, by rw [hp]; exact hi, hr⟩

theorem mem_lin {q : ℕ × List E} (h : q ∈ D.lin P.curE P.rhoE P.wtsE P.zvE P.slE P.tbE) :
    q ∈ D.VL P := by simp only [VL, List.mem_append]; tauto
theorem mem_bufs {q : ℕ × List E} (h : q ∈ D.bufs P) : q ∈ D.VL P := by
  simp only [VL, List.mem_append]; tauto
theorem mem_layBufs {q : ℕ × List E} (h : q ∈ D.layBufs P) : q ∈ D.VL P := by
  simp only [VL, List.mem_append]; tauto

theorem mem_xs : (P.curE, D.xs) ∈ D.VL P := mem_lin (by simp [lin])
theorem mem_rho : (P.rhoE, D.inst ++ D.q.1) ∈ D.VL P := mem_lin (by simp [lin])
theorem mem_wts : (P.wtsE, D.cs ++ D.es) ∈ D.VL P := mem_lin (by simp [lin])
theorem mem_point : (P.zvE, D.point) ∈ D.VL P := mem_lin (by simp [lin])
theorem mem_slices : (P.slE, D.slices) ∈ D.VL P := mem_lin (by simp [lin])
theorem mem_tabs : (P.tbE, winTabWords) ∈ D.VL P := mem_lin (by simp [lin])

theorem bufs_eq : D.bufs P = [(P.OB, D.openW P.curE),
    (D.recB P, D.recW P.fs P.rhoE P.wtsE P.fps), (D.recB P + 286, D.eqInstW),
    (D.recB P + 316, D.eqSegW)] := by
  simp only [bufs, bufL, sizes, own, bases, recB, List.zip_cons_cons, List.zip_nil_right]

theorem mem_open : (P.OB, D.openW P.curE) ∈ D.VL P := mem_bufs (by rw [bufs_eq]; simp)
theorem mem_rec : (D.recB P, D.recW P.fs P.rhoE P.wtsE P.fps) ∈ D.VL P :=
  mem_bufs (by rw [bufs_eq]; simp)
theorem mem_eqInst : (D.recB P + 286, D.eqInstW) ∈ D.VL P := mem_bufs (by rw [bufs_eq]; simp)
theorem mem_eqSeg : (D.recB P + 316, D.eqSegW) ∈ D.VL P := mem_bufs (by rw [bufs_eq]; simp)

/-- Layer `k`'s buffers are placed. -/
theorem mem_lay {k : ℕ} (hk : k < 12) {q : ℕ × List E}
    (h : q ∈ layerBufs (D.layer k) (firstOf k) (ptr (P.curE + D.lcur k)) (P.lbs k)) :
    q ∈ D.VL P :=
  mem_layBufs (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, h⟩)

/-! ## The body, holding -/

theorem e_eq_of_eq {a b : E} (h : a = b) : a + b = 0 := by rw [h]; exact e_add_self b

/-- `verify_keccak`'s atoms whose relations its equations do not give: the loads, the
permutations, the two checks, the pins. -/
def vkResidB (a : Atom) : Bool :=
  match a with
  | .load .. | .keccak .. => true
  | .assertEq x y => (x == .n 46 && y == .n 48) || (x == .n 3337 && y == .n 689)
  | .mul d x y => d == x && x == y && decide (15 ≤ d.idx) && decide (d.idx < 20)
  | _ => false

theorem vk_resid : (resid (atomsL vkPre)).all vkResidB = true := by decide +kernel

theorem vkPre_callIf : ∀ s ∈ vkPre, ∀ c f args, s = .callIf c f args → c = .n 673 := by
  intro s hs c f args he
  have h : (vkPre.all fun s ↦ match s with | .callIf c _ _ => c == .n 673 | _ => true) = true := by
    decide +kernel
  have := List.all_eq_true.mp h s hs
  subst he
  simpa using this

/-- An atom, a call or a guarded call. -/
def vkKindB : Stmt → Bool
  | .atom _ | .call .. | .callIf .. => true
  | _ => false

theorem vkPre_kinds : vkPre.all vkKindB = true := by decide +kernel

theorem mem_vkPre {s : Stmt} (h : s ∈ vkPre) : s ∈ vkT := by
  rw [vkT_pre]; exact List.mem_append_left _ h

/-- The body holds on a valuation satisfying every atom's equations, its loads reading words in
memory (a store the word it stores), its checks holding, its loop's condition in `K`. -/
theorem vk_holds_gen {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} (hf : rd.free = true)
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hgA : ∀ a ∈ atomsL vkPre, Good rd S w σ a)
    (hbit : ∀ d : V, 15 ≤ d.idx → d.idx < 20 → σ d * σ d = σ d)
    (hL : ∀ d p off, Stmt.atom (.load d p off) ∈ vkPre → ∃ v, LoadHolds rd (σ p) off v ∧
      (Atom.load d p off ∈ S → σ d = v))
    (h48 : σ (.n 46) = σ (.n 48)) (h689 : σ (.n 3337) = σ (.n 689)) (h673 : IsInK (σ (.n 673)))
    {kret : List E → Prop} (hr : kret [σ (.n 3338), σ (.n 3341)]) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkT False kret := by
  have hA : ∀ a ∈ atomsL vkPre, a.Holds rd σ := by
    intro a ha
    cases hns : needsSide a
    · refine holds_of_good (hgA a ha) ?_
      cases a with
      | mul d x y =>
        simp only [needsSide, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hns
        simp only [Side]
        rw [ite_pos' hns]
        trivial
      | load | assertEq | assertInK | assertNe | rangeCheck | frameAddr | touch | keccak =>
        simp [needsSide] at hns
      | _ => trivial
    · cases hik : inkB (inKVals (atomsL vkPre)) a
      · have hr := List.all_eq_true.mp vk_resid a (List.mem_filter.mpr ⟨ha, by simp [hns, hik]⟩)
        cases a with
        | load d p off =>
          obtain ⟨v, hl, hst⟩ := hL d p off (mem_atomsL.mp ha)
          rcases Classical.em (Atom.load d p off ∈ S) with hS | hS
          · show LoadHolds rd (σ p) off (σ d)
            rw [hst hS]; exact hl
          · exact holds_of_good (hgA _ ha) (side_load hS hl)
        | keccak msgs tok outs imm flags =>
          exact holds_of_good (hgA _ ha) (Or.inl hf)
        | assertEq x y =>
          simp only [vkResidB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
          rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact e_eq_of_eq h48
          · exact e_eq_of_eq h689
        | mul d x y =>
          simp only [vkResidB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
          obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := hr
          exact (hbit d h1 h2).symm
        | _ => simp [vkResidB] at hr
      · cases a with
        | assertInK x y =>
          simp only [inkB, Bool.and_eq_true, List.contains_iff_mem] at hik
          show IsInK (σ x) ∧ IsInK (σ y)
          rw [hσ x, hσ y]
          exact ⟨inK_of_inKVals hσ hgA hik.1, inK_of_inKVals hσ hgA hik.2⟩
        | _ => simp [inkB] at hik
  rw [vkT_pre]
  refine holdsList_straight vkPre vkVs False kret (fun s hs ↦ ?_) hr
  cases s with
  | atom a => exact hA a (mem_atomsL.mpr hs)
  | call f args rets => trivial
  | callIf c f args =>
    obtain rfl := vkPre_callIf _ hs c f args rfl
    exact ⟨h673, fun _ ↦ trivial⟩
  | _ =>
    have := List.all_eq_true.mp vkPre_kinds _ hs
    simp [vkKindB] at this

/-- **The body holds**: on a free reader whose memory holds the placed words, once every load is
`LdGood`, the two checks hold, the loop's condition is in `K` and the return words are `kret`'s. -/
theorem vk_holds_of (hm : MemL rd (D.VL P)) (hf : rd.free = true)
    (hL : ∀ a, Stmt.atom a ∈ vkPre → D.LdGood P (D.val P rd) a)
    (h48 : D.val P rd (.n 46) = D.val P rd (.n 48))
    (h689 : D.val P rd (.n 3337) = D.val P rd (.n 689))
    (h673 : IsInK (D.val P rd (.n 673))) {kret : List E → Prop}
    (hr : kret [D.val P rd (.n 3338), D.val P rd (.n 3341)]) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (D.val P rd) vkT False kret := by
  refine vk_holds_gen (S := vkSt) (w := D.orc P) hf val_idx (fun a ha ↦ ?_) (fun d h1 h2 ↦ ?_)
    (fun d p off hs ↦ ?_) h48 h689 h673 hr
  · have hs := mem_vkPre (mem_atomsL.mp ha)
    cases hp : pinB (.atom a)
    · exact val_good hs hp
    · obtain ⟨j, hj, he⟩ := pinB_mem hs hp
      cases he
      have hb := val_bit (D := D) (P := P) (rd := rd) hj
      simp only [Good, lt_irrefl, and_self, ↓reduceIte]
      rw [hb]
      cases (D.τ - 3).testBit j <;> simp [Value.bitE]
  · have hb := val_bit (D := D) (P := P) (rd := rd) (j := d.idx - 15) (by omega)
    rw [show 15 + (d.idx - 15) = d.idx by omega, ← val_idx] at hb
    rw [hb, bitE_mul_self]
  · obtain ⟨v, hv, hst⟩ := hL _ hs
    exact ⟨v, ldAt_load hm hv, hst⟩

/-- **Every load's address is placed**, once every load is `LdGood`. -/
theorem vk_loadsIn_of (hL : ∀ a, Stmt.atom a ∈ vkPre → D.LdGood P σ a) :
    ∀ q ∈ vkPre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * Parameters.addressOfIndex q.2 =
      Parameters.addressOfIndex i ∧ RegionL (D.VL P) i := by
  intro q hq
  obtain ⟨s, hs, hsq⟩ := List.mem_filterMap.mp hq
  cases s with
  | atom a =>
    cases a with
    | load d p off =>
      simp only [Stmt.loadS, Option.some.injEq] at hsq
      subst hsq
      obtain ⟨v, hv, -⟩ := hL _ hs
      exact ldAt_region hv
    | _ => simp [Stmt.loadS] at hsq
  | _ => simp [Stmt.loadS] at hsq

/-! ## The calls -/

/-- Step `s`'s parameters in `vkStepsT`: its first value, the token, cursor, claim and next claim
values it passes. -/
def stepPs (s : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  [(151, 65, 0, 0, 0), (248, 246, 247, 69, 245), (279, 277, 278, 245, 276), (309, 307, 308, 276, 306),
    (348, 346, 347, 306, 345), (385, 383, 384, 345, 382), (424, 422, 423, 382, 421),
    (453, 451, 452, 421, 450), (490, 488, 489, 450, 487), (524, 522, 523, 487, 521),
    (563, 561, 562, 521, 560), (600, 598, 599, 560, 597)].getD s default

/-- Where step `s`'s call's values start (`stepTailT`'s `b`). -/
def stepTailB (s : ℕ) : ℕ := iotaSegEnd s (flipsEnd s ((stepPs s).1 + 6))

/-- **Step `s`'s call's arguments.** -/
def stepArgs (s : ℕ) : List V :=
  let b := stepTailB s
  let (_, tok, cur, _, _) := stepPs s
  if s = 0 then
    [.n tok, .n 67, .n 68, .n (b + 1), .n (b + 3), .n 28, .n 42, .n 69, .n (b + 5), .n (b - 1), .n 9,
      .n 10]
  else
    [.n tok, .n b, .n (b + 1), .n cur, .n (b + 3), .n 28, .n 42, .n (b + 5), .n (b + 7), .n (b - 1),
      .n 9, .n 10]

/-- Step `s`'s call's returns: its token, its cursor (`curRets`). -/
def stepRets (s : ℕ) : List V := [.n (curRets.getD s 0 - 1), .n (curRets.getD s 0)]

/-- **`verify_keccak`'s calls**: the twelve layers, the plain rounds over the pack, the opening's
loop (entered when `673` is not `0`), the plain rounds over the slot. -/
def vkCalls : List (Option V × FnId × List V × List V) :=
  (List.range 12).map (fun s ↦ (none, layerName (firstOf s), stepArgs s, stepRets s)) ++
    [(none, plainName 4, [.n 638, .n 635, .n 643, .n 7, .n 9], [.n 644, .n 645, .n 646]),
      (some (.n 673), fn_idx% «verify_keccak_loop0»,
        [.n 674, .n 12, .n 54, .n 9, .n 676, .n 670, .n 678], []),
      (none, plainName 6, [.n 684, .n 685, .n 686, .n 683, .n 9], [.n 687, .n 688, .n 689])]

theorem vk_calls : vkPre.filterMap Main.Stmt.callS = vkCalls := by decide +kernel

/-! ## What each section gives

Each section's loads are `LdGood`, and it gives the values the later sections, the calls and the
return read. `σ = D.val P rd` throughout; the sections are proved on an honest run (`D.Ok`), a
free reader and a memory holding the placed words. -/

section
variable (D : VkData) (P : VkPlace) (rd : Reader)

/-- A section's loads are `LdGood`. -/
def LoadsOk (sec : List Stmt) : Prop := ∀ a, Stmt.atom a ∈ sec → D.LdGood P (D.val P rd) a

/-- **The head**: `pack_g`, `y_g`, `step_g`, `rem_g`, their check, the opening's records' size and
base, the point `rho·g^4` and the segment's place `rho·g^τ`, the segment, the token after it, the
committed word and its cells. -/
structure HeadOk : Prop where
  loads : D.LoadsOk P rd vkHeadT
  v12 : D.val P rd (.n 12) = gen ^ (D.τ - 4)
  v14 : D.val P rd (.n 14) = gen ^ (D.τ - 3)
  v28 : D.val P rd (.n 28) = gen ^ ((D.τ - 3) / 8)
  v42 : D.val P rd (.n 42) = gen ^ ((D.τ - 3) % 8)
  chk : D.val P rd (.n 46) = D.val P rd (.n 48)
  v53 : D.val P rd (.n 53) = gen ^ (5 * (D.τ - 3))
  v54 : D.val P rd (.n 54) = ptr P.OB
  v58 : D.val P rd (.n 58) = ptr (P.rhoE + 4)
  v59 : D.val P rd (.n 59) = ptr (P.rhoE + D.τ)
  v63 : D.val P rd (.n 63) = D.q.1.getD 0 0
  v65 : D.val P rd (.n 65) = 0
  v66 : D.val P rd (.n 66) = D.committed
  v67 : D.val P rd (.n 67) = D.committed
  v68 : D.val P rd (.n 68) = word 0 dsObserve

/-- **The first claim's record**: its buffers' bases. -/
structure FirstOk : Prop where
  loads : D.LoadsOk P rd vkFirstT
  v69 : D.val P rd (.n 69) = ptr (D.recB P)
  v73 : D.val P rd (.n 73) = ptr (D.recB P + 286)
  v144 : D.val P rd (.n 144) = ptr (D.recB P + 316)

/-- **The twelve steps**: each layer's arguments. -/
structure StepsOk : Prop where
  loads : D.LoadsOk P rd vkStepsT
  args : ∀ s < 12, (stepArgs s).map (D.val P rd) =
    (D.layKid P.fs (D.recB P) P.rhoE P.wtsE P.curE P.tbE P.stream s).args []

/-- **The opening**: the plain rounds' and the loop's arguments, the loop entered, the values the
check reads. -/
structure OpenOk : Prop where
  loads : D.LoadsOk P rd vkOpenT
  plain4 : [V.n 638, .n 635, .n 643, .n 7, .n 9].map (D.val P rd) =
    [0, ptr (P.curE + D.lcur 12), D.v0, ptr P.zvE, ptr P.tbE]
  loop : [V.n 674, .n 12, .n 54, .n 9, .n 676, .n 670, .n 678].map (D.val P rd) =
    [1, gen ^ (D.τ - 4), ptr P.OB, ptr P.tbE, ptr P.zvE * gen ^ 4, ptr (P.lbs 11),
      ptr P.rhoE * gen ^ 4]
  inK673 : IsInK (D.val P rd (.n 673))
  ne673 : D.val P rd (.n 673) ≠ 0
  plain6 : [V.n 684, .n 685, .n 686, .n 683, .n 9].map (D.val P rd) =
    [0, ptr (P.curE + D.lcur 12 + 8 + 2 * (D.τ - 4)),
      (plainRun (D.ms.take (4 + (D.τ - 4))) D.v0 D.g.2).2.1, ptr P.zvE * gen ^ D.τ, ptr P.tbE]
  v636 : D.val P rd (.n 636) = D.g.1
  v670 : D.val P rd (.n 670) = ptr (P.lbs 11)
  v682 : D.val P rd (.n 682) = ptr P.OB * gen ^ (5 * (D.τ - 4))
  v683 : D.val P rd (.n 683) = ptr P.zvE * gen ^ D.τ

/-- **The slices**: their loads, the token the last permutation returns. -/
structure SlicesOk : Prop where
  loads : D.LoadsOk P rd (slicesT (.n 688) (.n 8) 61 687 690)
  v929 : D.val P rd (.n 929) = P.tok

/-- **The check and the return.** -/
structure FinOk : Prop where
  loads : D.LoadsOk P rd vkFinPre
  chk : D.val P rd (.n 3337) = D.val P rd (.n 689)
  v3338 : D.val P rd (.n 3338) = P.tok
  v3341 : D.val P rd (.n 3341) = ptr P.curE * gen ^ D.xs.length

theorem loadsOk_pre (hd : D.HeadOk P rd) (fi : D.FirstOk P rd) (st : D.StepsOk P rd)
    (op : D.OpenOk P rd) (sl : D.SlicesOk P rd) (fn : D.FinOk P rd) : D.LoadsOk P rd vkPre := by
  intro a ha
  simp only [vkPre, List.mem_append] at ha
  rcases ha with ((((ha | ha) | ha) | ha) | ha) | ha
  exacts [hd.loads a ha, fi.loads a ha, st.loads a ha, op.loads a ha, sl.loads a ha, fn.loads a ha]

end

end VkData

end
end LeanVM.Guest.B1.VerifySub
