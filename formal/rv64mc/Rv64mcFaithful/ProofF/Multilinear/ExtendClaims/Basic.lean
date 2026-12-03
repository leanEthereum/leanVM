/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Basic

  **What `walk`'s claim loop needs of its values, apart from the code.** The growth chain of a `Vec` pushed one
  element at a time (`capTo`, `growsP` one step at a time), and the representations the loop reads or keeps: a
  `(StackWeight, E)` element moved with its 80 bytes and its blocks (`scEl_move`), the claims' vector kept, regrown
  (its elements copied to the new buffer) and pushed, the claims' array and the layout kept by a memory that agrees on
  their bytes and blocks (`ClaimArrH.keep`, `LayoutAtH.keep`).

  ## Main results

  * `le_capTo`, `capTo_full`, `capTo_room`, `growsP_mono`
  * `scEl_move`, `StackClaimsAtH.keep`, `StackClaimsAtH.grow`, `StackClaimsAtH.push`
  * `ClaimArrH.keep`, `LayoutAtH.keep`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.ExtendClaims
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Lay
import Rv64mcFaithful.ProofF.Shared.Lemmas.Move
import Rv64mcFaithful.ProofF.Shared.Lemmas.ColumnClaim

namespace Rv64mc.ProofF.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared LeanVM.Parameters
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (ClaimArrH capTo growsP growsP_zero)
open Rv64mc.ProofF.Multilinear.ExtendClaims.Lay (InBlocks ArrH addN inBlocks_flatten)

/-! ## The growth chain, one push at a time -/

theorem capTo_le_eq {c n : Nat} (h : n ≤ c) : capTo c n = c := by rw [capTo]; simp only [h, ↓reduceIte]

theorem capTo_gt_eq {c n : Nat} (h : ¬ n ≤ c) : capTo c n = capTo (max (2 * c) 4) n := by
  rw [capTo]; simp only [h, ↓reduceIte]

theorem growsP_gt_eq {sz c n : Nat} (h : ¬ n ≤ c) :
    growsP sz c n = alignSize (sz * max (2 * c) 4) + growsP sz (max (2 * c) 4) n := by
  rw [growsP]; simp only [h, ↓reduceIte]

/-- **`capTo` holds the length.** -/
theorem le_capTo (c n : Nat) : n ≤ capTo c n := by
  induction c using capTo.induct n with
  | case1 c hc => rw [capTo_le_eq hc]; exact hc
  | case2 c hc ih => rw [capTo_gt_eq hc]; exact ih

/-- **A push onto a full vector**: one more step of the chain, from `n` to `max (2 n) 4`. -/
theorem capTo_full (sz : Nat) {c n : Nat} (h : capTo c n = n) :
    capTo c (n + 1) = max (2 * n) 4 ∧ growsP sz c (n + 1) = growsP sz c n + alignSize (sz * max (2 * n) 4) := by
  induction c using capTo.induct n with
  | case1 c hc =>
    rw [capTo_le_eq hc] at h
    subst h
    have h1 : ¬ c + 1 ≤ c := by omega
    have h2 : c + 1 ≤ max (2 * c) 4 := by omega
    refine ⟨?_, ?_⟩
    · rw [capTo_gt_eq h1, capTo_le_eq h2]
    · rw [growsP_gt_eq h1, growsP_zero h2, growsP_zero (le_refl c), Nat.add_zero, Nat.zero_add]
  | case2 c hc ih =>
    rw [capTo_gt_eq hc] at h
    obtain ⟨ih1, ih2⟩ := ih h
    have h1 : ¬ n + 1 ≤ c := by omega
    refine ⟨?_, ?_⟩
    · rw [capTo_gt_eq h1]; exact ih1
    · rw [growsP_gt_eq h1, growsP_gt_eq hc, ih2]; omega

/-- **A push onto a vector with room**: the chain is unchanged. -/
theorem capTo_room (sz : Nat) {c n : Nat} (h : n < capTo c n) :
    capTo c (n + 1) = capTo c n ∧ growsP sz c (n + 1) = growsP sz c n := by
  induction c using capTo.induct n with
  | case1 c hc =>
    rw [capTo_le_eq hc] at h
    have h1 : n + 1 ≤ c := by omega
    exact ⟨by rw [capTo_le_eq h1, capTo_le_eq hc], by rw [growsP_zero h1, growsP_zero hc]⟩
  | case2 c hc ih =>
    rw [capTo_gt_eq hc] at h
    obtain ⟨ih1, ih2⟩ := ih h
    have h1 : ¬ n + 1 ≤ c := by omega
    exact ⟨by rw [capTo_gt_eq h1, capTo_gt_eq hc, ih1], by rw [growsP_gt_eq h1, growsP_gt_eq hc, ih2]⟩

/-- **The chain's allocations grow with the length.** -/
theorem growsP_mono (sz c : Nat) {n n' : Nat} (h : n ≤ n') : growsP sz c n ≤ growsP sz c n' := by
  induction n', h using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih =>
    rcases Nat.lt_or_ge k (capTo c k) with hk | hk
    · rw [(capTo_room sz hk).2]; exact ih
    · have := le_capTo c k
      rw [(capTo_full sz (show capTo c k = k by omega)).2]; omega

/-! ## Words and blocks kept -/

/-- **The words of `n` bytes at `p` in `M` are those at `q` in `M'`** (doubleword offsets). -/
def WK (M M' : MachineState) (p q : Word) (n : Nat) : Prop :=
  ∀ o, o < n → o % 8 = 0 → M'.getMem (q + BitVec.ofNat 64 o) = M.getMem (p + BitVec.ofNat 64 o)

/-- **Every word inside the blocks `bs` is kept.** -/
def BK (M M' : MachineState) (bs : List Hole) : Prop := ∀ y, InBlocks bs y → M'.getMem y = M.getMem y

section Keep

variable {M M' : MachineState} {p q : Word} {n : Nat}

theorem WK.sub (h : WK M M' p q n) {o m : Nat} (ho : o + m ≤ n) (h8 : o % 8 = 0) :
    WK M M' (p + BitVec.ofNat 64 o) (q + BitVec.ofNat 64 o) m :=
  fun o' h1 h2 => by rw [addN, addN]; exact h _ (by omega) (by omega)

theorem WK.of_rk (h : ∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + n → M'.getMem y = M.getMem y)
    (hp : p.toNat + n < 2 ^ 64) : WK M M' p p n :=
  fun o ho _ => h _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)

theorem BK.left {bs bs' : List Hole} (h : BK M M' (bs ++ bs')) : BK M M' bs :=
  fun y ⟨b, hb, hm⟩ => h y ⟨b, List.mem_append_left _ hb, hm⟩

theorem BK.right {bs bs' : List Hole} (h : BK M M' (bs ++ bs')) : BK M M' bs' :=
  fun y ⟨b, hb, hm⟩ => h y ⟨b, List.mem_append_right _ hb, hm⟩

theorem BK.stop {bs : List Hole} (h : BK M M' bs) :
    ∀ b ∈ bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y :=
  fun b hb y h1 h2 => h y ⟨b, hb, h1, h2⟩

/-- **A vector moved by its header's words and its blocks**, given each element kept by its bytes and blocks. -/
theorem vec_move {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}
    (hEl : ∀ M M' p x eb, El M p x eb → p.toNat + sz < 2 ^ 64 →
      (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + sz → M'.getMem y = M.getMem y) →
      (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → El M' p x eb) (hsz : 0 < sz)
    {xs : List α} {bs : List Hole} (h : VecAtH sz El M p xs bs) (hw : WK M M' p q 24) (hb : BK M M' bs) :
    VecAtH sz El M' q xs bs :=
  Lay.VecAtH.move hEl hsz h (hw 0 (by omega) (by omega)) (hw 8 (by omega) (by omega))
    (hw 16 (by omega) (by omega)) hb

theorem eAt_move {e : Word × Word} (h : EAtH M p e) (hw : WK M M' p q 16) : EAtH M' q e :=
  ⟨(hw 0 (by omega) (by omega)).trans h.1, (hw 8 (by omega) (by omega)).trans h.2⟩

theorem evec_move {es : List (Word × Word)} {bs : List Hole} (h : EVecAtH M p es bs) (hw : WK M M' p q 24)
    (hb : BK M M' bs) : EVecAtH M' q es bs := by
  refine EVecAtH.move h (fun k hk => ?_) hb.stop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> exact hw _ (by decide) (by decide)

theorem form_move {f : Form} {bs : List Hole} (h : FormAtH M p f bs) (hw : WK M M' p q 24) (hb : BK M M' bs) :
    FormAtH M' q f bs := by
  have h0 := hw 0 (by omega) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at h0
  exact Lay.formAtH_move h h0 (hw 8 (by omega) (by omega)) (hw 16 (by omega) (by omega)) hb

theorem forms_move {fs : List Form} {bs : List Hole} (h : FormsAtH M p fs bs) (hw : WK M M' p q 24)
    (hb : BK M M' bs) : FormsAtH M' q fs bs :=
  vec_move (sz := 24) (El := FormAtH) (fun _ _ _ _ _ he hp hk hb' => form_move he (WK.of_rk hk hp) hb')
    (by decide) h hw hb

theorem formVecs_move {fss : List (List Form)} {bs : List Hole} (h : FormVecsAtH M p fss bs)
    (hw : WK M M' p q 24) (hb : BK M M' bs) : FormVecsAtH M' q fss bs :=
  vec_move (sz := 24) (El := FormsAtH) (fun _ _ _ _ _ he hp hk hb' => forms_move he (WK.of_rk hk hp) hb')
    (by decide) h hw hb

theorem flushes_move {f : Flushes} {bs : List Hole} (h : FlushesAtH M p f bs) (hw : WK M M' p q 48)
    (hb : BK M M' bs) : FlushesAtH M' q f bs := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  exact ⟨b1, b2, formVecs_move h1 (hw.sub (by decide) (by decide)) hb.left,
    formVecs_move h2 (hw.sub (by decide) (by decide)) hb.right, rfl⟩

theorem table_move {t : Model.TableRust} {bs : List Hole} (h : TableAtH M p t bs) (hw : WK M M' p q 80)
    (hb : BK M M' bs) : TableAtH M' q t bs := by
  obtain ⟨h0, h1, b1, b2, h2, h3, rfl⟩ := h
  exact ⟨h0, (hw 72 (by omega) (by omega)).trans h1, b1, b2, evec_move h2 (hw.sub (by decide) (by decide)) hb.left,
    flushes_move h3 (hw.sub (by decide) (by decide)) hb.right, rfl⟩

theorem busBlock_move {b : BusBlock} {bs : List Hole} (h : BusBlockAtH M p b bs) (hw : WK M M' p q 48)
    (hb : BK M M' bs) : BusBlockAtH M' q b bs := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h0, h1, h2, (hw 24 (by omega) (by omega)).trans h3, (hw 32 (by omega) (by omega)).trans h4,
    (hw 40 (by omega) (by omega)).trans h5, forms_move h6 (hw.sub (by decide) (by decide)) hb⟩

theorem optPl_move {o : Option Model.PlacementRust} (h : OptPlacementAtH M p o) (hw : WK M M' p q 24) :
    OptPlacementAtH M' q o := by
  cases o with
  | none => exact (hw 0 (by omega) (by omega)).trans h
  | some pl =>
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact ⟨(hw 0 (by omega) (by omega)).trans h0, h1, (hw 8 (by omega) (by omega)).trans h2,
      (hw 16 (by omega) (by omega)).trans h3⟩

theorem bbs_move {bbs : List BusBlock} {bs : List Hole}
    (h : VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH M p bbs bs) (hw : WK M M' p q 24) (hb : BK M M' bs) :
    VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH M' q bbs bs :=
  vec_move (sz := 48) (El := BusBlockAtH) (fun _ _ _ _ _ he hp hk hb' => busBlock_move he (WK.of_rk hk hp) hb')
    (by decide) h hw hb

/-- **A layout moved** by its 192 bytes and its blocks. -/
theorem layout_move {l : Model.LayoutRust} {bc : Word} {bs : List Hole} (h : LayoutAtH M p l bc bs)
    (hw : WK M M' p q 192) (hb : BK M M' bs) : LayoutAtH M' q l bc bs := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, bt, bp, bl, bc', bpl, bh, ht, hpu, hpl, hco, hpls, hth, rfl⟩ :=
    h
  refine ⟨h0, h1, h2, h3, h4, (hw 152 (by omega) (by omega)).trans h5, (hw 160 (by omega) (by omega)).trans h6,
    (hw 144 (by omega) (by omega)).trans h7, (hw 168 (by omega) (by omega)).trans h8,
    (hw 176 (by omega) (by omega)).trans h9, (hw 184 (by omega) (by omega)).trans h10,
    bt, bp, bl, bc', bpl, bh, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact vec_move (sz := 80) (El := TableAtH) (fun _ _ _ _ _ he hp hk hb' => table_move he (WK.of_rk hk hp) hb')
      (by decide) ht
      (hw.sub (by decide) (by decide)) hb.left.left.left.left.left
  · exact bbs_move hpu (hw.sub (by decide) (by decide)) hb.left.left.left.left.right
  · exact bbs_move hpl (hw.sub (by decide) (by decide)) hb.left.left.left.right
  · exact bbs_move hco (hw.sub (by decide) (by decide)) hb.left.left.right
  · have hw' := hw.sub (o := 96) (m := 24) (by decide) (by decide)
    exact PVecAtH.move hpls (fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;> exact hw' _ (by decide) (by decide))
      (fun x v hx hk he => optPl_move he (WK.of_rk hk hx)) hb.left.right.stop
  · have hw' := hw.sub (o := 120) (m := 24) (by decide) (by decide)
    exact Lay.usizeVecAtH_move hth (hw' 0 (by omega) (by omega)) (hw' 8 (by omega) (by omega))
      (hw' 16 (by omega) (by omega)) hb.right

/-- **A column claim moved** by its 48 bytes and its blocks. -/
theorem columnClaim_move {c : ColumnClaim} {bs : List Hole} (h : ColumnClaimAtH M p c bs) (hw : WK M M' p q 48)
    (hb : BK M M' bs) : ColumnClaimAtH M' q c bs := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨evec_move h0 (hw.sub (by decide) (by decide)) hb, h1, (hw 24 (by omega) (by omega)).trans h2,
    eAt_move h3 (hw.sub (by decide) (by decide))⟩

/-- **The claims' array kept** by its bytes and its claims' blocks. -/
theorem ClaimArrH.keep {claims : List ColumnClaim} {cbs : List (List Hole)} (h : ClaimArrH M p claims cbs)
    (hk : ∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 48 * claims.length → M'.getMem y = M.getMem y)
    (hb : BK M M' cbs.flatten) : ClaimArrH M' p claims cbs := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, fun k hk1 hk2 => ?_⟩
  have hk48 : 48 * k + 48 ≤ 48 * claims.length := by omega
  simp only [GenF.Layouts.ColumnClaim.byteSize] at h0 h2 ⊢
  have e : (p + BitVec.ofNat 64 (48 * k)).toNat = p.toNat + 48 * k := toNat_add_ofNat (by omega)
  exact columnClaim_move (h2 k hk1 hk2) (WK.of_rk (fun y hy1 hy2 => hk y (by omega) (by omega)) (by omega))
    fun y hy => hb y (inBlocks_flatten hk2 hy)

end Keep

/-! ## A claim of the vector moved -/

/-- **A claim of `Vec<(StackWeight, E)>`**, `StackClaimsAtH`'s element. -/
abbrev ScEl : MachineState → Word → Model.StackWeightRust × E → List Hole → Prop :=
  fun M a c eb => StackWeightAtH M (a + BitVec.ofNat 64 GenF.Layouts.StackClaim.f0) c.1 eb ∧
    EAtH M (a + BitVec.ofNat 64 GenF.Layouts.StackClaim.f1) (Model.limbs c.2)

section Claim

variable {M M' : MachineState} {p q : Word}

theorem ring_move {w : Model.RingWeightRust} {bs : List Hole} (h : RingWeightOwnsH M p w bs)
    (hw : WK M M' p q 48) (hb : BK M M' bs) : RingWeightOwnsH M' q w bs := by
  obtain ⟨bp, bc, rfl, h1, h2⟩ := h
  exact ⟨bp, bc, rfl, evec_move h1 (hw.sub (by decide) (by decide)) hb.left,
    evec_move h2 (hw.sub (by decide) (by decide)) hb.right⟩

theorem stackWeight_move {sw : Model.StackWeightRust} {bs : List Hole} (h : StackWeightAtH M p sw bs)
    (hw : WK M M' p q 64) (hb : BK M M' bs) : StackWeightAtH M' q sw bs := by
  cases sw with
  | eq pt =>
    obtain ⟨ht, hv⟩ := h
    exact ⟨(hw 0 (by omega) (by omega)).trans ht, evec_move hv (hw.sub (by decide) (by decide)) hb⟩
  | ring w =>
    obtain ⟨ht, hv⟩ := h
    exact ⟨(hw 0 (by omega) (by omega)).trans ht, ring_move hv (hw.sub (by decide) (by decide)) hb⟩
  | placedRing pl w =>
    obtain ⟨ht, ⟨hp0, hp1, hp2⟩, hv⟩ := h
    have hw' := hw.sub (o := 48) (m := 16) (by decide) (by decide)
    exact ⟨by rw [hw 0 (by omega) (by omega)]; exact ht, ⟨hp0, (hw' 0 (by omega) (by omega)).trans hp1,
      (hw' 8 (by omega) (by omega)).trans hp2⟩, ring_move hv (hw.sub (by decide) (by decide)) hb⟩

/-- **A claim of the vector moved**: from `p` in `M` to `q` in `M'`, its ten words copied and its blocks kept. -/
theorem scEl_move {c : Model.StackWeightRust × E} {eb : List Hole} (h : ScEl M p c eb) (hw : WK M M' p q 80)
    (hb : BK M M' eb) : ScEl M' q c eb :=
  ⟨stackWeight_move h.1 (hw.sub (by decide) (by decide)) hb, eAt_move h.2 (hw.sub (by decide) (by decide))⟩

end Claim

/-! ## The claims' vector -/

section Claims

variable {M M' : MachineState} {a : Word} {xs : List (Model.StackWeightRust × E)} {bs : List Hole}

theorem scEl_congr : ∀ M M' p x eb, ScEl M p x eb → p.toNat + 80 < 2 ^ 64 →
    (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 80 → M'.getMem y = M.getMem y) →
    (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → ScEl M' p x eb :=
  fun _ _ _ _ _ he hp hk hb => scEl_move he (WK.of_rk hk hp) hb

/-- **The claims' vector kept** by its header's words and its blocks. -/
theorem StackClaimsAtH.keep (h : StackClaimsAtH M a xs bs) (hh : WK M M' a a 24) (hk : BK M M' bs) :
    StackClaimsAtH M' a xs bs :=
  vec_move (sz := 80) (El := ScEl) scEl_congr (by decide) h hh hk

/-- **The claims' vector regrown**: the header's new capacity `nc` and pointer `q` (its new block `nb`), the old
elements' bytes copied from the old buffer, their blocks kept. -/
theorem StackClaimsAtH.grow {cap nc : Nat} {ptr q : Word} {buf rest : List Hole} {nb : Hole}
    (h : StackClaimsAtH M a xs (buf ++ rest))
    (hc : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap) (hcap : cap < 2 ^ 64)
    (hp : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr) (hbuf : BufH ptr (80 * cap) buf)
    (hc' : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 nc)
    (hp' : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = q)
    (hl' : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 xs.length)
    (hle : xs.length ≤ nc) (hnc : nc < 2 ^ 64) (hq : q.toNat + 80 * nc < 2 ^ 64) (hnb : BufH q (80 * nc) [nb])
    (hw : ∀ k, k < xs.length → WK M M' (ptr + BitVec.ofNat 64 (80 * k)) (q + BitVec.ofNat 64 (80 * k)) 80)
    (hk : BK M M' rest) : StackClaimsAtH M' a xs ([nb] ++ rest) := by
  unfold StackClaimsAtH at h ⊢
  obtain ⟨cap', buf', ebs', hc0, -, -, hlt, -, hb', harr, hbs⟩ := Lay.VecAtH.arr h
  have hcc : cap' = cap := by
    have h1 := congrArg BitVec.toNat (hc0.symm.trans hc)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hcap] at h1
    exact h1
  subst hcc
  rw [hp] at hb' harr
  have hbb : buf' = buf := Lay.BufH.unique hb' hbuf
  subst hbb
  have hee : ebs'.flatten = rest := List.append_cancel_left hbs.symm
  rw [← hee]
  refine Lay.VecAtH.of_arr hc' hp' hl' hle hnc hq hnb ⟨harr.1, fun k hk1 hk2 => ?_⟩
  exact scEl_move (harr.2 k hk1 hk2) (hw k hk1) fun y hy => hk y (hee ▸ inBlocks_flatten hk2 hy)

/-- **A claim pushed** into a vector with room: its header's length one more, the claim's bytes at the end of the
buffer, the old elements' bytes and every block kept. -/
theorem StackClaimsAtH.push {x : Model.StackWeightRust × E} {eb : List Hole} (h : StackClaimsAtH M a xs bs)
    (hh : WK M M' a a 16)
    (hl' : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 (xs.length + 1))
    (hroom : xs.length < (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap)).toNat)
    (hw : ∀ k, k < xs.length → WK M M'
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (80 * k))
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (80 * k)) 80)
    (hx : ScEl M' (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (80 * xs.length)) x eb)
    (hk : BK M M' bs.tail) : StackClaimsAtH M' a (xs ++ [x]) (bs ++ eb) := by
  unfold StackClaimsAtH at h ⊢
  obtain ⟨cap, buf, ebs, hc0, -, -, hlt, hov, hb, harr, rfl⟩ := Lay.VecAtH.arr h
  rw [hc0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hroom
  replace hk : BK M M' ebs.flatten := by
    rcases hb with ⟨h0, -⟩ | ⟨-, b, rfl, -⟩
    · simp only [GenF.Layouts.StackClaim.byteSize] at h0; omega
    · exact hk
  have := Lay.VecAtH.of_arr (M := M') (xs := xs ++ [x]) ((hh 0 (by omega) (by omega)).trans hc0)
    (hh 8 (by omega) (by omega)) (by simpa using hl') (by simp only [List.length_append, List.length_singleton]; omega)
    hlt hov hb (Lay.ArrH.snoc ⟨harr.1, fun k h1 h2 => scEl_move (harr.2 k h1 h2) (hw k h1)
      fun y hy => hk y (inBlocks_flatten h2 hy)⟩ hx)
  simpa only [List.flatten_append, List.flatten_singleton, List.append_assoc] using this

end Claims

end Rv64mc.ProofF.Multilinear.ExtendClaims
