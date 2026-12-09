/-
  LeanVM.Guest.B1.KeccakGkr.VkPOpen

  `verify_keccak`'s opening on its honest valuation, placed: its loads read placed words and its
  calls get their arguments.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkPlace
import LeanVM.Guest.B1.KeccakGkr.VkOpen
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.StmtsAppend
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `verify_keccak`'s opening, placed

On an honest run `D`, a placement `P` and a memory holding the placed words (`VkData.VL`):

* `ldsOf`, `ldsOf_mem`, `loadsOk_of`: a section's loads; `ldGood_read`, `ldGood_store`: a load
  that is no store, and a store, reading a placed word.
* `readB`, `not_st`: the loads through `rho` (`3`), `z_vals` (`7`), the opening's last record
  (`682`), the slices' cursor (`688`) and a claim's record past the first are no stores.
* `val_read`: such a load reads the placed word; `val_call`: a call's returns are the oracle's.
* `open_ok`: the opening's loads read placed words, the first record stored at `54` is the
  opening's record `0` (`openRec`), and its calls get their arguments.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL)

@[expose] public section

namespace VkData

/-! ## Loads -/

/-- A section's loads: destination, pointer, offset. -/
def ldsOf (sec : List Stmt) : List (V × V × ℕ) :=
  sec.filterMap fun s ↦ match s with
    | .atom (.load d p off) => some (d, p, off)
    | _ => none

theorem ldsOf_mem {sec : List Stmt} {q : V × V × ℕ} (h : q ∈ ldsOf sec) :
    Stmt.atom (.load q.1 q.2.1 q.2.2) ∈ sec := by
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp h
  cases s with
  | atom a =>
    cases a with
    | load d p off =>
      simp only [Option.some.injEq] at he
      subst he
      exact hs
    | _ => simp at he
  | _ => simp at he

/-- A load through `rho` (`3`), `z_vals` (`7`), the opening's last record (`682`), the slices'
cursor (`688`), or a claim's record past the first (`69`, from offset `22`). -/
def readB : Atom → Bool
  | .load _ p off => Nat.beq p.idx 3 || Nat.beq p.idx 7 || Nat.beq p.idx 682 || Nat.beq p.idx 688 ||
      (Nat.beq p.idx 69 && Nat.ble 22 off)
  | _ => false

/-- **No store of the body is such a load.** -/
theorem vkSt_read : vkSt.all (fun a ↦ !readB a) = true := by decide +kernel

theorem not_st {S : List Atom} (hS : S.all (fun a ↦ !readB a) = true) {d p : V} {off : ℕ}
    (h : readB (.load d p off) = true) : Atom.load d p off ∉ S := fun hm ↦ by
  have := List.all_eq_true.mp hS _ hm
  simp only [h, Bool.not_true, Bool.false_eq_true] at this

variable {D : VkData} {P : VkPlace} {rd : Reader}

theorem loadsOk_of {sec : List Stmt}
    (h : ∀ q ∈ ldsOf sec, D.LdGood P (D.val P rd) (.load q.1 q.2.1 q.2.2)) : D.LoadsOk P rd sec := by
  intro a ha
  cases a with
  | load d p off => exact h (d, p, off) (List.mem_filterMap.mpr ⟨_, ha, rfl⟩)
  | _ => trivial

/-- A load that is no store, through a placed word. -/
theorem ldGood_read {σ : Val} {d p : V} {off b j : ℕ} {ws : List E} (hq : (b, ws) ∈ D.VL P)
    (hp : σ p = ptr b * gen ^ j) (hl : j + off < ws.length) (hS : Atom.load d p off ∉ vkSt) :
    D.LdGood P σ (.load d p off) :=
  ⟨_, ldAt_of hq hp hl, fun h ↦ absurd h hS⟩

/-- A store of the placed word. -/
theorem ldGood_store {σ : Val} {d p : V} {off b j : ℕ} {ws : List E} (hq : (b, ws) ∈ D.VL P)
    (hp : σ p = ptr b * gen ^ j) (hl : j + off < ws.length) (hv : σ d = ws.getD (j + off) 0) :
    D.LdGood P σ (.load d p off) :=
  ⟨_, ldAt_of hq hp hl, fun _ ↦ hv⟩

/-- A load that is no store reads the placed word. -/
theorem val_read (hm : MemL rd (D.VL P)) {d p : V} {off b j : ℕ} {ws : List E}
    (hg : Good rd vkSt (D.orc P) (D.val P rd) (.load d p off)) (hS : Atom.load d p off ∉ vkSt)
    (hq : (b, ws) ∈ D.VL P) (hp : D.val P rd p = ptr b * gen ^ j) (hl : j + off < ws.length) :
    D.val P rd d = ws.getD (j + off) 0 :=
  load_val hg hS (ldAt_load hm (ldAt_of hq hp hl))

/-- **A call's returns are the oracle's.** -/
theorem val_call {f : FnId} {args rets : List V} (h : (none, f, args, rets) ∈ vkCalls) {v : V}
    (hv : v ∈ rets) : D.val P rd v = D.orc P v.idx := by
  rw [← vk_calls] at h
  obtain ⟨s, hs, hsc⟩ := List.mem_filterMap.mp h
  cases s with
  | call f' a' r' =>
    simp only [Main.Stmt.callS, Option.some.injEq, Prod.mk.injEq, true_and] at hsc
    obtain ⟨-, -, rfl⟩ := hsc
    exact val_good (mem_vkPre hs) rfl v hv
  | _ => simp [Main.Stmt.callS] at hsc

/-! ## The records -/

/-- The last claim is layer `11`'s next. -/
theorem L_last (h : D.Ok) : D.L.1 = (D.layer 11).next (firstOf 11) := by
  rw [L_eq h, D.layer_succ h (by norm_num : 11 < 12)]

theorem recW_length (h : D.Ok) (fs : FnId → ℕ) (rhoE wtsE : ℕ) (fps : List ℕ) :
    (D.recW fs rhoE wtsE fps).length = 286 := by
  simp [recW, cw0_length D h, outRec_length]

/-- Word `e` of claim `k + 1`'s record. -/
theorem recW_getD (h : D.Ok) (fs : FnId → ℕ) (rhoE wtsE : ℕ) (fps : List ℕ) {k e : ℕ}
    (hk : k < 12) (he : e < 22) :
    (D.recW fs rhoE wtsE fps).getD (22 + 22 * k + e) 0 =
      (D.outRec k (lb fs k (fps.getD k 0))).getD e 0 := by
  rw [recW, List.getD_append_right _ _ _ _ (by rw [cw0_length D h]; omega), cw0_length D h,
    show 22 + 22 * k + e - 22 = 22 * k + e by omega]
  exact flatMap_range_getD (fun k ↦ D.outRec k (lb fs k (fps.getD k 0))) 22
    (fun k ↦ outRec_length D k _) 12 k e hk he

/-- The last claim's value: word `0` of record `12`. -/
theorem rec_value (h : D.Ok) (fs : FnId → ℕ) (rhoE wtsE : ℕ) (fps : List ℕ) :
    (D.recW fs rhoE wtsE fps).getD 264 0 = D.L.1.value := by
  rw [recW_getD h fs rhoE wtsE fps (k := 11) (e := 0) (by norm_num) (by norm_num), L_last h]
  simp [outRec, LayerData.outW]

/-- The last claim's point: word `2` of record `12`, layer `11`'s buffers. -/
theorem rec_point (h : D.Ok) (fs : FnId → ℕ) (rhoE wtsE : ℕ) (fps : List ℕ) :
    (D.recW fs rhoE wtsE fps).getD 266 0 = ptr (lb fs 11 (fps.getD 11 0)) := by
  rw [recW_getD h fs rhoE wtsE fps (k := 11) (e := 2) (by norm_num) (by norm_num)]
  simp [outRec, LayerData.outW]

theorem openW_length (curE : ℕ) : (D.openW curE).length = 5 * (D.τ - 3) := by
  simp [openW, openRec, mul_comm]

theorem openW_getD {curE j i : ℕ} (hj : j < D.τ - 3) (hi : i < 5) :
    (D.openW curE).getD (5 * j + i) 0 = (D.openRec curE j).getD i 0 :=
  flatMap_range_getD (D.openRec curE) 5 (fun _ ↦ by simp [openRec]) (D.τ - 3) j i hj hi

/-! ## `eq(rho, z)` on the pack -/

/-- A residual atom of `eqLowT 647`: a load through `rho` or `z_vals` below offset `4`. -/
def eqLowResB : Atom → Bool
  | .load _ p off => (Nat.beq p.idx 3 || Nat.beq p.idx 7) && Nat.blt off 4
  | _ => false

theorem eqLow_resid : (resid (atomsL (eqLowT 647))).all eqLowResB = true := by decide +kernel

theorem eqLow_atoms : (eqLowT 647).all isAtom = true := by decide +kernel

/-- **`eq(rho, z)` on the pack's four coordinates**, on a valuation satisfying the equations, its
loads no stores. -/
theorem eqLow_val {S : List Atom} {w : ℕ → E} {σ : Val} (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ eqLowT 647, GoodS rd S w σ s) (hS : S.all (fun a ↦ !readB a) = true)
    {rs zs : List E} (hrs : 4 ≤ rs.length) (hzs : zs.length = 4) (hr : ReadsAt rd (σ (.n 3)) rs)
    (hz : ReadsAt rd (σ (.n 7)) zs) : σ (.n 669) = eqEval (rs.take 4) zs := by
  have hR : ∀ a ∈ resid (atomsL (eqLowT 647)), a.Holds rd σ ∨ Side rd S σ a := by
    intro a ha
    have hc := List.all_eq_true.mp eqLow_resid a ha
    cases a with
    | load d p off =>
      simp only [eqLowResB, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
      obtain ⟨hp, ho⟩ := hc
      have hnS : Atom.load d p off ∉ S :=
        not_st hS (by rcases hp with hp | hp <;> simp [readB, hp])
      rcases hp with hp | hp
      · have e : σ p = σ (.n 3) := by rw [hσ p, hp]
        exact Or.inr (side_load hnS (by rw [e]; exact hr off (by omega)))
      · have e : σ p = σ (.n 7) := by rw [hσ p, hp]
        exact Or.inr (side_load hnS (by rw [e]; exact hz off (by omega)))
    | _ => simp [eqLowResB] at hc
  exact (eqLowT_holds (C := fun _ _ _ ↦ True) hrs hzs hr hz
    (block_holds eqLow_atoms hσ hg hR (next := True) (kret := fun _ ↦ True) trivial)).1

/-! ## The opening -/

theorem ldsOf_open : ldsOf vkOpenT =
    [(.n 639, .n 69, 264), (.n 648, .n 3, 0), (.n 650, .n 7, 0), (.n 653, .n 3, 1),
      (.n 655, .n 7, 1), (.n 659, .n 3, 2), (.n 661, .n 7, 2), (.n 665, .n 3, 3), (.n 667, .n 7, 3),
      (.n 670, .n 69, 266), (.n 644, .n 54, 0), (.n 645, .n 54, 1), (.n 646, .n 54, 2),
      (.n 671, .n 54, 3), (.n 669, .n 54, 4), (.n 684, .n 682, 0), (.n 685, .n 682, 1),
      (.n 686, .n 682, 2)] := by
  decide +kernel

theorem open_noPin : vkOpenT.all (!pinB ·) = true := by decide +kernel

theorem isInK_one_add_gen_pow' (k : ℕ) : IsInK (1 + gen ^ k) :=
  isInK_add ((isInK_iff _).mpr ⟨1, ofK_one.symm⟩) ((isInK_iff _).mpr ⟨_, gen_pow_eq_ofK k⟩)

/-- **The opening**: its loads read placed words (the first record stored at `54` is the
opening's record `0`), and its calls get their arguments. -/
theorem open_ok (h : D.Ok) (_hf : rd.free = true) (hm : MemL rd (D.VL P)) (hd : D.HeadOk P rd)
    (fi : D.FirstOk P rd) : D.OpenOk P rd := by
  have hτ1 := h.1
  have hτ2 := h.2.1
  have hil := inst_length h
  have hpl := point_length h
  have hS := vkSt_read
  have G : ∀ s ∈ vkOpenT, GoodS rd vkSt (D.orc P) (D.val P rd) s :=
    good_of_sec (fun s hs ↦ mem_vkT_open hs) open_noPin
  simp only [vkOpenT, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, and_assoc] at G
  obtain ⟨g636, g639, g640, g641, g642, g643, gc4, gE, g670, g644, g645, g646, g671c, g671, g669,
    g672, g673, g674, g675, g676, g677, g678, -, g679, g680, g681, g682, g683, g684, g685, g686,
    -⟩ := G
  have gm : ∀ {d x y : V}, x.idx < d.idx ∧ y.idx < d.idx →
      GoodS rd vkSt (D.orc P) (D.val P rd) (.atom (.mul d x y)) →
        D.val P rd d = D.val P rd x * D.val P rd y := fun h g ↦ good_mul (rd := rd) (S := vkSt) (w := D.orc P) h g
  -- `gamma` and the token `0`
  obtain ⟨-, -, k636⟩ := g636
  have e636 : D.val P rd (.n 636) = D.g.1 := (k636 (.n 636) (by simp)).trans (orc_636 D P)
  have e638 : D.val P rd (.n 638) = 0 :=
    (k636 (.n 638) (by simp)).trans (orc_zero D P (by decide) (by decide) (by decide))
  -- the batch
  have hp69 : D.val P rd (.n 69) = ptr (D.recB P) * gen ^ 0 := by rw [fi.v69, pow_zero, mul_one]
  have e639 : D.val P rd (.n 639) = D.L.1.value := by
    rw [val_read hm g639 (not_st hS rfl) mem_rec hp69 (by rw [recW_length h]; norm_num), zero_add,
      rec_value h]
  have e640 : D.val P rd (.n 640) = D.val P rd (.n 636) * D.val P rd (.n 5) :=
    gm (by decide) g640
  have e641 : D.val P rd (.n 641) = D.val P rd (.n 66) + D.val P rd (.n 640) := g641
  have e642 : D.val P rd (.n 642) = D.val P rd (.n 636) * D.val P rd (.n 641) :=
    gm (by decide) g642
  have e643 : D.val P rd (.n 643) = D.val P rd (.n 639) + D.val P rd (.n 642) := g643
  have v643 : D.val P rd (.n 643) = D.v0 := by
    rw [e643, e642, e641, e640, e639, e636, hd.v66, val_5]
    rfl
  -- layer `11`'s cursor and the plain rounds' results
  have e635 : D.val P rd (.n 635) = ptr (P.curE + D.lcur 12) := by
    rw [val_call (List.mem_append_left _ (List.mem_map.mpr ⟨11, List.mem_range.mpr (by norm_num),
      rfl⟩)) (v := .n 635) (by simp [stepRets, curRets])]
    exact orc_curRet D P (k := 11) (by norm_num)
  have e644 : D.val P rd (.n 644) = 0 :=
    (gc4 (.n 644) (by simp)).trans (orc_zero D P (by decide) (by decide) (by decide))
  have e645 : D.val P rd (.n 645) = ptr (P.curE + D.lcur 12 + 8) :=
    (gc4 (.n 645) (by simp)).trans (orc_645 D P)
  have e646 : D.val P rd (.n 646) = (plainRun (D.ms.take 4) D.v0 D.g.2).2.1 :=
    (gc4 (.n 646) (by simp)).trans (orc_646 D P)
  -- `eq(rho, z)` on the pack
  have hr3 : ReadsAt rd (D.val P rd (.n 3)) (D.inst ++ D.q.1) := by
    rw [val_3]; exact memL_entry hm mem_rho
  have hz7 : ReadsAt rd (D.val P rd (.n 7)) (D.point.take 4) := by
    rw [val_7]; exact (list_split (by omega) (memL_entry hm mem_point)).1
  have e669 : D.val P rd (.n 669) = eqEval (D.inst.take 4) (D.point.take 4) := by
    rw [eqLow_val val_idx gE hS (by simp; omega) (by simp; omega) hr3 hz7,
      List.take_append_of_le_length (by omega)]
  -- the last claim's point, the loop's condition and arguments
  have e670 : D.val P rd (.n 670) = ptr (P.lbs 11) := by
    rw [val_read hm g670 (not_st hS rfl) mem_rec hp69 (by rw [recW_length h]; norm_num), zero_add,
      rec_point h]
    rfl
  have e671 : D.val P rd (.n 671) = 1 := (show _ = word 1 0 from g671c).trans word_one
  have e673 : D.val P rd (.n 673) = 1 + gen ^ (D.τ - 4) := by
    rw [show D.val P rd (.n 673) = D.val P rd (.n 672) + D.val P rd (.n 12) from g673,
      show D.val P rd (.n 672) = word 1 0 from g672, word_one, hd.v12]
  have e674 : D.val P rd (.n 674) = 1 := (show _ = word 1 0 from g674).trans word_one
  have e676 : D.val P rd (.n 676) = ptr P.zvE * gen ^ 4 := by
    rw [gm (by decide) g676, show D.val P rd (.n 675) = word 16 0 from g675, word_g4, val_7]
  have e678 : D.val P rd (.n 678) = ptr P.rhoE * gen ^ 4 := by
    rw [gm (by decide) g678, show D.val P rd (.n 677) = word 16 0 from g677, word_g4, val_3]
  -- the last record and the slot
  have e682 : D.val P rd (.n 682) = ptr P.OB * gen ^ (5 * (D.τ - 4)) := by
    rw [gm (by decide) g682, gm (by decide) g681, gm (by decide) g680,
      gm (by decide) g679, hd.v12, hd.v54, pow_mul]
    ring
  have e683 : D.val P rd (.n 683) = ptr P.zvE * gen ^ D.τ := by
    rw [gm (by decide) g683, val_7, val_2]
  have hOL := openW_length (D := D) P.curE
  have hl682 : ∀ i < 3, 5 * (D.τ - 4) + i < (D.openW P.curE).length := fun i hi ↦ by
    rw [hOL]; omega
  have r682 : ∀ i < 5, (D.openW P.curE).getD (5 * (D.τ - 4) + i) 0 =
      (D.openRec P.curE (D.τ - 4)).getD i 0 := fun i hi ↦ openW_getD (by omega) hi
  have e684 : D.val P rd (.n 684) = 0 := by
    rw [val_read hm g684 (not_st hS rfl) mem_open e682 (hl682 0 (by norm_num)), r682 0 (by norm_num)]
    simp [openRec]
  have e685 : D.val P rd (.n 685) = ptr (P.curE + D.lcur 12 + 8 + 2 * (D.τ - 4)) := by
    rw [val_read hm g685 (not_st hS rfl) mem_open e682 (hl682 1 (by norm_num)), r682 1 (by norm_num)]
    simp [openRec]
  have e686 : D.val P rd (.n 686) = (plainRun (D.ms.take (4 + (D.τ - 4))) D.v0 D.g.2).2.1 := by
    rw [val_read hm g686 (not_st hS rfl) mem_open e682 (hl682 2 (by norm_num)), r682 2 (by norm_num)]
    simp only [openRec, List.getD_cons_succ, List.getD_cons_zero]
  -- the first record, stored
  have hp54 : D.val P rd (.n 54) = ptr P.OB * gen ^ 0 := by rw [hd.v54, pow_zero, mul_one]
  have hl54 : ∀ i < 5, 0 + i < (D.openW P.curE).length := fun i hi ↦ by rw [hOL]; omega
  have r0 : ∀ i < 5, (D.openW P.curE).getD (0 + i) 0 = (D.openRec P.curE 0).getD i 0 :=
    fun i hi ↦ by rw [show 0 + i = 5 * 0 + i by ring]; exact openW_getD (by omega) hi
  have hrun4 := run_take h (n := 4) (by omega)
  have hpt4 : (D.point.take 4).length = 4 := by simp; omega
  -- the loads
  have hp3 : D.val P rd (.n 3) = ptr P.rhoE * gen ^ 0 := by rw [val_3, pow_zero, mul_one]
  have hp7 : D.val P rd (.n 7) = ptr P.zvE * gen ^ 0 := by rw [val_7, pow_zero, mul_one]
  have hl3 : ∀ off < 4, 0 + off < (D.inst ++ D.q.1).length := fun off ho ↦ by
    rw [List.length_append, hil]; omega
  have hl7 : ∀ off < 4, 0 + off < D.point.length := fun off ho ↦ by rw [hpl]; omega
  have hlr : ∀ off < 286, 0 + off < (D.recW P.fs P.rhoE P.wtsE P.fps).length := fun off ho ↦ by
    rw [recW_length h]; omega
  refine ⟨loadsOk_of ?_, ?_, ?_, ?_, ?_, ?_, e636, e670, e682, e683⟩
  · rw [ldsOf_open]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨ldGood_read mem_rec hp69 (hlr 264 (by norm_num)) (not_st hS rfl),
      ldGood_read mem_rho hp3 (hl3 0 (by norm_num)) (not_st hS rfl),
      ldGood_read mem_point hp7 (hl7 0 (by norm_num)) (not_st hS rfl),
      ldGood_read mem_rho hp3 (hl3 1 (by norm_num)) (not_st hS rfl),
      ldGood_read mem_point hp7 (hl7 1 (by norm_num)) (not_st hS rfl),
      ldGood_read mem_rho hp3 (hl3 2 (by norm_num)) (not_st hS rfl),
      ldGood_read mem_point hp7 (hl7 2 (by norm_num)) (not_st hS rfl),
      ldGood_read mem_rho hp3 (hl3 3 (by norm_num)) (not_st hS rfl),
      ldGood_read mem_point hp7 (hl7 3 (by norm_num)) (not_st hS rfl),
      ldGood_read mem_rec hp69 (hlr 266 (by norm_num)) (not_st hS rfl),
      ldGood_store mem_open hp54 (hl54 0 (by norm_num)) ?_,
      ldGood_store mem_open hp54 (hl54 1 (by norm_num)) ?_,
      ldGood_store mem_open hp54 (hl54 2 (by norm_num)) ?_,
      ldGood_store mem_open hp54 (hl54 3 (by norm_num)) ?_,
      ldGood_store mem_open hp54 (hl54 4 (by norm_num)) ?_,
      ldGood_read mem_open e682 (hl682 0 (by norm_num)) (not_st hS rfl),
      ldGood_read mem_open e682 (hl682 1 (by norm_num)) (not_st hS rfl),
      ldGood_read mem_open e682 (hl682 2 (by norm_num)) (not_st hS rfl)⟩
    · rw [e644, r0 0 (by norm_num)]; simp [openRec]
    · rw [e645, r0 1 (by norm_num)]; simp [openRec]
    · rw [e646, r0 2 (by norm_num)]; simp [openRec]
    · rw [e671, r0 3 (by norm_num)]; simp [openRec, eqEval]
    · rw [e669, r0 4 (by norm_num)]
      simp only [openRec, List.getD_cons_succ, List.getD_cons_zero, add_zero, hrun4,
        List.take_take, min_self, List.take_zero]
      simp [eqEval]
  · simp only [List.map_cons, List.map_nil]
    rw [e638, e635, v643, val_7, val_9]
  · simp only [List.map_cons, List.map_nil]
    rw [e674, hd.v12, hd.v54, val_9, e676, e670, e678]
  · rw [e673]; exact isInK_one_add_gen_pow' _
  · rw [e673]; exact gen_pow_ne_one (by omega) (by unfold ordG; omega)
  · simp only [List.map_cons, List.map_nil]
    rw [e684, e685, e686, e683, val_9]

end VkData

end
end LeanVM.Guest.B1.VerifySub
