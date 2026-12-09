/-
  LeanVM.Guest.B1.VerifySub.C.Vals

  `verify_sub`'s honest valuation, its front: the seed's capacity, the announced and root words
  absorbed, the out-of-domain grind's permutation, the bus grind's index, the slot weights, `β`
  and the three calls' arguments.
-/

module

import LeanVM.Guest.B1.VerifySub.C.Side
public import LeanVM.Guest.B1.VerifySub.Bus
import LeanVM.Guest.B1.VerifySub.Tail
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.VerifySub.C.Hon

/-!
# The front, honestly

On the honest valuation `vsσ rd w args` (`ς`), each section's atoms satisfy their equations, so
its values follow from the oracle's (`w`: the allocations, the callees' returns and the KECCAK
outputs, a free reader's), the arguments and the words read:

* `vs_word`: the stream's words `0 .. 9` (the announced eight at `vsRB k`, the root's two);
* `vs_ood`: the out-of-domain nonce, the grind's permutation outputs, the value's pointer;
* `vs_busGrind`: `g^(d - 20)`, the bus grind's index;
* `vs_fpw`: `fp_w`'s sixteen words and `β`, the oracle's;
* `vs_callsV`, `vs_idxTab`: the calls' extra arguments and `idx_tab`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Tables
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Blocks holding by evaluation alone -/

/-- An atom whose side condition is automatic. -/
def vsNoSideB : Stmt → Bool
  | .atom a => !needsSide a
  | _ => false

/-- **A block of atoms with automatic side conditions holds** from their equations. -/
theorem vs_holdsList_good {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {C : CallRel}
    {blk : List Stmt} (hb : blk.all vsNoSideB = true) (hg : ∀ s ∈ blk, GoodS rd S w σ s)
    {next : Prop} {kret : List E → Prop} (hn : next) : Stmt.HoldsList C rd σ blk next kret := by
  refine holdsList_straightN blk (List.all_eq_true.mpr fun s hs ↦ ?_) (fun s hs ↦ ?_) hn
  · have := List.all_eq_true.mp hb s hs
    cases s <;> simp_all [vsNoSideB, straightB]
  · have h1 := List.all_eq_true.mp hb s hs
    cases s with
    | atom a =>
      simp only [vsNoSideB, Bool.not_eq_true'] at h1
      exact holds_of_good (hg _ hs) (vs_side_of_not_needs h1)
    | _ => simp [vsNoSideB] at h1

theorem vsg_const {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d : ℕ} {e : E}
    (h : GoodS rd S w σ (.atom (.const (.n d) e))) : σ (.n d) = e := h

theorem vsg_copy {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d s : ℕ}
    (h : GoodS rd S w σ (.atom (.copy (.n d) (.n s)))) : σ (.n d) = σ (.n s) := h

theorem vsg_mul {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d x y : ℕ} (hx : x < d)
    (hy : y < d) (h : GoodS rd S w σ (.atom (.mul (.n d) (.n x) (.n y)))) :
    σ (.n d) = σ (.n x) * σ (.n y) := by
  simp only [GoodS, Good] at h
  rwa [ite_pos' (show (V.n x).idx < (V.n d).idx ∧ (V.n y).idx < (V.n d).idx from ⟨hx, hy⟩)] at h

theorem vsg_quot {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d x y : ℕ} (hx : d < x)
    (h : GoodS rd S w σ (.atom (.mul (.n d) (.n x) (.n y)))) :
    σ (.n x) = σ (.n d) * (σ (.n y))⁻¹ := by
  simp only [GoodS, Good] at h
  rwa [ite_neg' (show ¬((V.n x).idx < (V.n d).idx ∧ (V.n y).idx < (V.n d).idx) from
    fun h' ↦ by simp only at h'; omega)] at h

/-- A read through a pointer, of a word the memory holds. -/
theorem vsg_read {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d p : V} {off : ℕ} {v : E}
    (hg : GoodS rd S w σ (.atom (.load d p off))) (hS : Atom.load d p off ∉ S)
    (hm : LoadHolds rd (σ p) off v) : σ d = v := by
  simp only [GoodS, Good] at hg
  rw [hg.resolve_left hS, rdAt, hm.2]
  rfl

/-- A read's value, whatever the memory holds. -/
theorem vsg_rdAt {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d p : V} {off : ℕ}
    (hg : GoodS rd S w σ (.atom (.load d p off))) (hS : Atom.load d p off ∉ S) :
    σ d = rdAt rd (σ p) off := by
  simp only [GoodS, Good] at hg
  exact hg.resolve_left hS

theorem vsg_atom {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {a : Atom}
    (h : GoodS rd S w σ (.atom a)) (hn : needsSide a = false) : a.Holds rd σ :=
  holds_of_good h (vs_side_of_not_needs hn)

theorem vsg_fsPack {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {x : V} {b t : ℕ}
    (hg : ∀ s ∈ fsPackT x b t, GoodS rd S w σ s) : FsPackOk σ x b t :=
  ⟨hg _ List.mem_cons_self, hg _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The tail but its `ret`. -/
def vsTailP : List Stmt := vsTailT.dropLast

variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

/-! ## The sections' equations -/

theorem vsHeadT_good (hl : args.length = 6) : ∀ s ∈ vsHeadT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 0) (by decide +kernel)

theorem vsReadsT_good (hl : args.length = 6) : ∀ s ∈ vsReadsT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 8) (by decide +kernel)

theorem vsSizesT_good (hl : args.length = 6) : ∀ s ∈ vsSizesT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 39) (by decide +kernel)

theorem vsPushT_good (hl : args.length = 6) : ∀ s ∈ vsPushT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 71) (by decide +kernel)

theorem vsRootsT_good (hl : args.length = 6) : ∀ s ∈ vsRootsT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 195) (by decide +kernel)

theorem vsPlaceT_good (hl : args.length = 6) : ∀ s ∈ vsPlaceT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 202) (by decide +kernel)

theorem vsOodT_good (hl : args.length = 6) : ∀ s ∈ vsOodT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 208) (by decide +kernel)

theorem vsBusGrindT_good (hl : args.length = 6) : ∀ s ∈ vsBusGrindT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 260) (by decide +kernel)

theorem vsFpwT_good (hl : args.length = 6) : ∀ s ∈ vsFpwT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 267) (by decide +kernel)

theorem vsCallsT_good (hl : args.length = 6) : ∀ s ∈ vsCallsT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 300) (by decide +kernel)

theorem vsMapsT_good (hl : args.length = 6) : ∀ s ∈ vsMapsT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 390) (by decide +kernel)

theorem vsCtabT_good (hl : args.length = 6) : ∀ s ∈ vsCtabT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 484) (by decide +kernel)

theorem vsLamT_good (hl : args.length = 6) : ∀ s ∈ vsLamT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 1062) (by decide +kernel)

theorem vsTailP_good (hl : args.length = 6) : ∀ s ∈ vsTailP, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 1554) (by decide +kernel)

/-! ## The KECCAK outputs and the stream's words -/

/-- **A KECCAK atom's outputs are the oracle's** (a free reader's honest instance). -/
theorem vsg_keccakOut {S : List Atom} {σ : Val} {msgs : List V} {tok : V} {outs : List V} {imm : ℕ}
    {flags : KeccakFlags} (h : GoodS rd S w σ (.atom (.keccak msgs tok outs imm flags))) {v : V}
    (hv : v ∈ outs) : σ v = w v.idx :=
  h.2.2 v hv

/-- The value stream word `k` is read into: the announced words at `vsRB k`, the root's two at
`197`, `200`. -/
def vsWv (k : ℕ) : ℕ := if k < 8 then vsRB k else if k = 8 then 197 else 200

theorem fsNextT_sub_reads : ∀ k < 8, ∀ s ∈ fsNextT (.n 13) k (vsWv k), s ∈ vsReadsT := by
  intro k hk s hs
  simp only [vsWv, hk, ↓reduceIte] at hs
  have hr : s ∈ vsRead k := List.mem_append_left _ hs
  simp only [vsReadsT, List.mem_append, List.mem_flatMap, List.mem_range]
  by_cases h4 : k < 4
  · exact Or.inl (Or.inl ⟨k, h4, hr⟩)
  · exact Or.inr ⟨k - 4, by omega, by rwa [show 4 + (k - 4) = k by omega]⟩

theorem fsNextT_sub_roots : ∀ k, 8 ≤ k → k < 10 → ∀ s ∈ fsNextT (.n 13) k (vsWv k), s ∈ vsRootsT := by
  intro k hk1 hk2 s hs
  obtain rfl | rfl : k = 8 ∨ k = 9 := by omega
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hs)
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ hs)

theorem vs_notS_word : ∀ k < 10, Atom.load (.n (vsWv k)) (.n 13) k ∉ vsSL := by decide +kernel

/-- **A stream word, read and packed** (`fs_next`), offsets `0 .. 9`, from the stream `w 13`. -/
theorem vs_word (hl : args.length = 6) {k : ℕ} (hk : k < 10) {v : E}
    (hv : LoadHolds rd (w 13) k v) : ς (.n (vsWv k)) = v ∧ WordAt rd ς k (vsWv k) := by
  have hg : ∀ s ∈ fsNextT (.n 13) k (vsWv k), GoodS rd vsSL w ς s := by
    intro s hs
    by_cases h8 : k < 8
    · exact vsReadsT_good hl s (fsNextT_sub_reads k h8 s hs)
    · exact vsRootsT_good hl s (fsNextT_sub_roots k (by omega) hk s hs)
  have hv' : LoadHolds rd (ς (.n 13)) k v := by rw [vs_w hl (by decide)]; exact hv
  have e := vsg_read (hg _ List.mem_cons_self) (vs_notS_word k hk) hv'
  refine ⟨e, by rw [e]; exact hv', vsg_fsPack fun s hs ↦ hg s (List.mem_cons_of_mem _ hs)⟩

/-! ## The out-of-domain sample -/

/-- The out-of-domain grind, inlined, on the honest valuation: its statements' equations. -/
theorem vsOodGrind_good (hl : args.length = 6) :
    ∀ s ∈ gcInlineOT 15 218 winTabAt (.n 216) (.n 4), GoodS rd vsSL w ς s := fun s hs ↦
  vsOodT_good hl s (by
    rw [vsOodT]; exact List.mem_append_left _ (List.mem_append_right _ hs))

/-- **The out-of-domain sample**: the nonce at stream offset `10`, the permutation's three
outputs the oracle's (the grind reads the second), and the value's pointer `stream·g^11`. -/
theorem vs_ood (hl : args.length = 6) {n : E} (hn : LoadHolds rd (w 13) 10 n) :
    ς (.n 212) = n ∧ (∀ j < 3, ς (.n (215 + j)) = w (215 + j)) ∧ ς (.n 276) = w 13 * gen ^ 11 := by
  have hG := vsOodT_good (rd := rd) (w := w) hl
  have hn' : LoadHolds rd (ς (.n 13)) 10 n := by rw [vs_w hl (by decide)]; exact hn
  have e212 : ς (.n 212) = n :=
    vsg_read (hG _ (by simp [vsOodT, fsNonceT])) (by decide +kernel) hn'
  have hk := hG _ (show permA (permIns 3 [.n 198, .n 199, .n 201, .n 202, .n 213, .n 214] 8)
    (.n 196) (vsRun 215 3) ∈ vsOodT by simp [vsOodT])
  have h275 : ς (.n 275) = word 2048 0 := vsg_const (hG _ (by simp [vsOodT, vsConst]))
  have h276 : ς (.n 276) = ς (.n 13) * ς (.n 275) :=
    vsg_mul (by norm_num) (by norm_num) (hG _ (by simp [vsOodT, vsMul]))
  refine ⟨e212, fun j hj ↦ vsg_keccakOut hk (by simp [vsRun]; omega), ?_⟩
  rw [h276, h275, word_g11, vs_w hl (by decide)]

/-! ## The bus grind -/

theorem vsg_tabs {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {c d : ℕ}
    (hb : (vsTabsT c d).all vsNoSideB = true) (hg : ∀ s ∈ vsTabsT c d, GoodS rd S w σ s) :
    σ (.n d) = σ (.n 4) * gen ^ winTabAt :=
  (vsTabsT_holds (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True)
    (vs_holdsList_good hb hg (next := True) trivial)).1

/-- **The bus grind's index**: `g^(d - 20)`, its bound `g^13`, and `tabs`. -/
theorem vs_busGrind (hl : args.length = 6) {d : ℕ} (hd : 20 ≤ d) (h192 : w 192 = gen ^ d) :
    ς (.n 282) = gen ^ (d - 20) ∧ ς (.n 283) = gen ^ 13 ∧ ς (.n 288) = ς (.n 4) * gen ^ winTabAt := by
  have hG := vsBusGrindT_good (rd := rd) (w := w) hl
  have h281 : ς (.n 281) = vsGinvBus := vsg_const (hG _ (by simp [vsBusGrindT, vsConst]))
  have h282 : ς (.n 282) = ς (.n 192) * ς (.n 281) :=
    vsg_mul (by norm_num) (by norm_num) (hG _ (by simp [vsBusGrindT, vsMul]))
  have h283 : ς (.n 283) = word 8192 0 := vsg_const (hG _ (by simp [vsBusGrindT, vsConst]))
  have h288 : ς (.n 288) = ς (.n 4) * gen ^ winTabAt := vsg_tabs (c := 287) (by decide) fun s hs ↦ hG s (by
    rw [vsBusGrindT]; exact List.mem_append_left _ (List.mem_append_right _ hs))
  refine ⟨?_, by rw [h283, word_g13], h288⟩
  rw [h282, h281, vs_w hl (by decide), h192, show d = (d - 20) + 20 by omega, pow_add,
    Nat.add_sub_cancel, mul_assoc, mul_comm (gen ^ 20), vsGinvBus_mul, mul_one]

/-! ## The slot weights and `β` -/

/-- Slot weight `i`'s value: `opening_message`'s first, then the squeezes' outputs. -/
def vsFpwV (i : ℕ) : ℕ := if i = 0 then 277 else 291 + 3 * (i - 1)

/-- **The slot weights and `β`**: the values `fp_w` stores are the oracle's words `vsFpwV i`
(`opening_message`'s first, then the fifteen squeezes' outputs), and `β` is the last squeeze's
output. -/
theorem vs_fpw (hl : args.length = 6) :
    (∀ i < 16, ς (.n (vsFpwV i)) = w (vsFpwV i)) ∧ ς (.n 336) = w 336 := by
  have hG := vsFpwT_good (rd := rd) (w := w) hl
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · by_cases h0 : i = 0
    · subst h0; exact vs_w hl (by decide)
    · have hk := hG _ (show permA vsZeroMsgs (.n (vsFpwTok (i - 1)))
          (vsRun (291 + 3 * (i - 1)) 3) ∈ vsFpwT by
        rw [vsFpwT]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨i - 1, List.mem_range.2 (by omega), List.mem_cons_self⟩)))
      simp only [vsFpwV, h0, ↓reduceIte]
      exact vsg_keccakOut hk (by simp [vsRun])
  · exact vsg_keccakOut (hG _ (show permA vsZeroMsgs (.n 335) (vsRun 336 3) ∈ vsFpwT by
      rw [vsFpwT]; exact List.mem_append_right _ List.mem_cons_self)) (by simp [vsRun])

/-! ## The calls -/

/-- **The calls' arguments**: `tabs` four times, `τ` read from `dims_g[6]`, the virtual columns'
claims at `col_eval_words·g^102`. -/
theorem vs_callsV (hl : args.length = 6) :
    ς (.n 340) = ς (.n 4) * gen ^ winTabAt ∧ ς (.n 382) = ς (.n 4) * gen ^ winTabAt ∧
      ς (.n 397) = ς (.n 4) * gen ^ winTabAt ∧ ς (.n 403) = ς (.n 4) * gen ^ winTabAt ∧
      ς (.n 389) = rdAt rd (w 49) 6 ∧ ς (.n 395) = w 388 * gen ^ 102 := by
  have hG := vsCallsT_good (rd := rd) (w := w) hl
  have h394 : ς (.n 394) = vsOutWord := vsg_const (hG _ (by simp [vsCallsT, vsConst]))
  have h395 : ς (.n 395) = ς (.n 388) * ς (.n 394) :=
    vsg_mul (by norm_num) (by norm_num) (hG _ (by simp [vsCallsT, vsMul]))
  have h389 : ς (.n 389) = rdAt rd (ς (.n 49)) 6 :=
    vsg_rdAt (hG _ (by simp [vsCallsT, vsLd])) (by decide +kernel)
  have tab : ∀ c d, (vsTabsT c d).all vsNoSideB = true → (∀ s ∈ vsTabsT c d, s ∈ vsCallsT) →
      ς (.n d) = ς (.n 4) * gen ^ winTabAt :=
    fun c d hb hm ↦ vsg_tabs hb fun s hs ↦ hG s (hm s hs)
  refine ⟨tab 339 340 (by decide) fun s hs ↦ by
      simp only [vsCallsT, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs))))))))),
    tab 381 382 (by decide) fun s hs ↦ by
      simp only [vsCallsT, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs))))),
    tab 396 397 (by decide) fun s hs ↦ by
      simp only [vsCallsT, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hs))),
    tab 402 403 (by decide) fun s hs ↦ by
      simp only [vsCallsT, List.mem_append]; exact Or.inl (Or.inr hs),
    by rw [h389, vs_w hl (by decide)], ?_⟩
  rw [h395, h394, vsOutWord_eq, vs_w hl (by decide)]

/-- **`idx_tab`'s words**: the index MLE's factors, the values its stores write. -/
theorem vs_idxTab (hl : args.length = 6) :
    ∀ t < 34, ς (.n (346 + t)) = word (vsIdxWords.getD t 0) 0 := by
  have hG := vsCallsT_good (rd := rd) (w := w) hl
  intro t ht
  refine vsg_const (hG _ ?_)
  simp only [vsCallsT, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ht, List.mem_cons_self⟩)))))))

end
end LeanVM.Guest.B1.VerifySub
