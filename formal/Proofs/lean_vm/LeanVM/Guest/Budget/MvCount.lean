/-
  LeanVM.Guest.Budget.MvCount

  `main`'s `da_verify` and `claim_list_digest`, their instructions per opcode by their trees'
  shapes (B1's `Da.dvNH`, `Main.clHonest`): each callee by its static count from the `V` count
  certificates (`Count/MvCountData`), each loop by its iterations.
-/

module

public import LeanVM.Guest.CoreRef
import LeanVM.Guest.Count.MvCountChkX
import LeanVM.Guest.Count.MvCountChkM
import LeanVM.Guest.Count.MvCountChkS
import LeanVM.Guest.Count.MvCountChkD
import LeanVM.Guest.Count.MvCountChkJ
import LeanVM.Guest.Count.MvCountChkK
import LeanVM.Guest.Budget.VsCount
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.Count.Static
public import LeanVM.Guest.B1.Da.DvShape
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.B1.Digest.ListShapes
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_pad
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Count.MvCountData
public import LeanVM.Guest.Count.VsCountData

/-!
# `da_verify`'s and the claim lists' instructions

`pad_weight_le`: `da_pad` at the gap `g^d` (its frame, its loop's `d` iterations).
`dvW op r L`: `da_verify`'s on `r` blobs padded to `2^L`: its frame, `da_padding`'s and
`da_vector`'s, `da_weights`', the blob loop's `r` iterations, `da_pad` at the gap `2^L - r` and the
tree over the blob roots (`dv_weight_le`, on a tree of `Da.dvNH r L`); `dvW_le`: within
`kcDvA op + kcDvR op · r + kcDvP op · 2^L`.
The list functions are compiled at each entry size, and the tables hold a size's functions at its index `i` in
`B1.Digest.listFnsAll` (`sizeAt_cases`, `clNames_at`). `chW op i n`: `claim_list_chain`'s on `n = 136a + 17b + c ≠ 0`
entries, its frame's, the loops' iterations (`a` big frames and `b` groups) and the tail (`ch_weight_le`, on a tree of
`Digest.chHonest W n`). `clW op i n`: `claim_list_digest`'s on `n` entries, its frame's and, when `n ≠ 0`,
`list_split`'s and `chW op i n` (`cl_weight_le`, on a tree of its honest shape); `clW_le`: within
`kcClA op + kcClS op · n`, at every size. `Count.mainCounts` (`Budget/DeployedBudget`) takes these two.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest
open LeanVM.Guest.Count
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest (ListFns listFnsAll listFns5 listFns3)

@[expose] public section

theorem mvTab_ok (op : Opcode) : mvTabOk op = true := by
  cases op
  · exact mvTab_ok_x
  · exact mvTab_ok_m
  · exact mvTab_ok_s
  · exact mvTab_ok_d
  · exact mvTab_ok_j
  · exact mvTab_ok_k

theorem mvTab_parts (op : Opcode) :
    (∀ i < 3, (kvOkB op (dvStJ.getD i 0) (dvStNames.getD i 0) &&
      kvSBJ op (dvStJ.getD i 0) == (kcDvStT op).getD i 0) = true) ∧
    (∀ i < 2, (kvOkK op (dvLpJ.getD i 0) (dvLpNames.getD i 0) &&
      kvSKJ op (dvLpJ.getD i 0) == (kcDvLpT op).getD i 0) = true) ∧
    (kvOkB op dlJ B1.Da.dlTop && kvSBJ op dlJ == kcDl op) = true ∧
    (∀ i < 2, (kvOkB op (clTJ.getD i 0) (clTNames.getD i 0) &&
      kvSBJ op (clTJ.getD i 0) == (kcClT op).getD i 0) = true) ∧
    (∀ i < 4, (kvOkK op (clLpJ.getD i 0) (clLpNames.getD i 0) &&
      kvSKJ op (clLpJ.getD i 0) == (kcClLpT op).getD i 0) = true) ∧
    (∀ i < 6, decide ((coreProgram[mvOmJ.getD i 0]?).map Fn.id = some (mvOmNames.getD i 0)) = true ∧
      (Deployed.pmaxOf (mvOmJ.getD i 0 + 1)).getD (LeanVM.Compiler.Complete.opIx op) 0 = (mvOmT op).getD i 0) := by
  have h := mvTab_ok op
  simp only [mvTabOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => h6 i hi⟩
  · have := h1 i hi; simp only [Bool.and_eq_true, beq_iff_eq]; exact this
  · have := h2 i hi; simp only [Bool.and_eq_true, beq_iff_eq]; exact this
  · simp only [Bool.and_eq_true, beq_iff_eq]; exact h3
  · have := h4 i hi; simp only [Bool.and_eq_true, beq_iff_eq]; exact this
  · have := h5 i hi; simp only [Bool.and_eq_true, beq_iff_eq]; exact this

variable (op : Opcode)

/-- **`da_verify`'s static callees** but the levels by `L`. -/
theorem dvSt_weightLe {i : ℕ} (hi : i < 3) :
    WeightLe coreProgram (Deployed.ωArm Deployed.xmssArmC op) (dvStNames.getD i 0)
      fun _ => (kcDvStT op).getD i 0 :=
  weightLe_tab ((mvTab_parts op).1 i hi)

/-- **`da_verify`'s blob loop and the padding loop, per iteration.** -/
theorem dvLp_loop {i : ℕ} (hi : i < 2) :
    LoopWeightLe (Deployed.ωArm Deployed.xmssArmC op) (dvLpNames.getD i 0) ((kcDvLpT op).getD i 0) :=
  loopWeightLe_tab ((mvTab_parts op).2.1 i hi)

/-- **The tree over the blob roots.** -/
theorem dl_weightLe :
    WeightLe coreProgram (Deployed.ωArm Deployed.xmssArmC op) B1.Da.dlTop fun _ => kcDl op :=
  weightLe_tab (mvTab_parts op).2.2.1

/-- **`claim_list_tail`**, at each entry size (`clTNames`). -/
theorem clT_weightLe {i : ℕ} (hi : i < 2) :
    WeightLe coreProgram (Deployed.ωArm Deployed.xmssArmC op) (clTNames.getD i 0) fun _ => (kcClT op).getD i 0 :=
  weightLe_tab ((mvTab_parts op).2.2.2.1 i hi)

/-- **`claim_list_chain`'s loops, per iteration** (`clLpNames`: at each entry size, the loop per `136` entries, then
the loop per `17`). -/
theorem clLp_loop {i : ℕ} (hi : i < 4) :
    LoopWeightLe (Deployed.ωArm Deployed.xmssArmC op) (clLpNames.getD i 0) ((kcClLpT op).getD i 0) :=
  loopWeightLe_tab ((mvTab_parts op).2.2.2.2.1 i hi)

/-- **The frame weights** of `mvOmNames`. -/
theorem mvOm_eq {i : ℕ} (hi : i < 6) :
    Deployed.ωArm Deployed.xmssArmC op (mvOmNames.getD i 0) = (mvOmT op).getD i 0 := by
  obtain ⟨hn, hv⟩ := (mvTab_parts op).2.2.2.2.2 i hi
  rw [ωArm_idx (decide_eq_true_eq.mp hn) (by interval_cases i <;> decide), hv]

/-- A loop of `r` iterations from the counter `1`, at most `r` per-iteration counts. -/
theorem loop_at {ω : FnId → ℕ} {f : FnId} {K : ℕ} (hL : LoopWeightLe ω f K) {rd : Reader}
    {t : Tree} {args rets : List E} {r : ℕ} (hn : t.name = f) (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) (h0 : args.getD 0 0 = 1) (h1 : args.getD 1 0 = gen ^ r)
    (hr : 0 < r) (hr64 : r < 2 ^ 64 - 1) : t.weight ω ≤ r * K := by
  have := hL rd t args rets 0 r hn hv hb (by rw [h0, one_eq_ofK])
    (by rw [h1, Value.gen_pow_eq_ofK]) hr hr64
  simpa using this

/-! ## The padding -/

theorem pad_calls (σ : Val) : B1.flatCalls B1.Da.dpadBody.dropLast σ =
    [Memory.mkCall σ (some (.n (val% «da_pad» "s0#1")), fn_idx% «da_pad_loop0», [.n (val% «da_pad» "s0#2"), .n (val% «da_pad» "gap_g"), .n (val% «da_pad» "roots"), .n (val% «da_pad» "n_blob_g")], [])] := rfl

/-- The padding loop's instructions per iteration. -/
def kcPad : ℕ := (kcDvLpT op).getD 1 0

/-- **`da_pad`'s instructions** at the gap `g^d`: its frame, its loop's `d` iterations. -/
theorem pad_weight_le {d : ℕ} (hd : d ≤ 2047) {rd : Reader} {t : Tree} {args rets : List E}
    (h : B1.Da.padNH d t) (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ (mvOmT op).getD 1 0 + d * kcPad op := by
  obtain ⟨σ, ks, rfl, ⟨h2, h4, h5⟩, hc, hl, hT⟩ := h
  obtain ⟨hk, hbk⟩ := node_kids hv hb hc
  have hk' := kids_weight_leL (Deployed.ωArm Deployed.xmssArmC op) _ [fun _ => True] [d * kcPad op] ks hk hbk hT
    (by simp [pad_calls])
    (by simp [pad_calls])
    (fun i hi _ _ ht t' rets' hn hv' hb' _ => by
      have hi1 : i = 0 := by
        simp [pad_calls] at hi; omega
      subst hi1
      simp only [pad_calls,
        List.map_cons, List.map_nil, Memory.mkCall, List.getElem_cons_zero] at ht hn hv' ⊢
      have hg : d ≠ 0 := by
        have := of_decide_eq_true ht
        rw [h4] at this
        exact (B1.Da.one_add_gen_ne_iff (by unfold B1.ordG; omega)).mp this
      exact loop_at (dvLp_loop op (i := 1) (by norm_num)) hn hv' hb' (by simp [h5]) (by simp [h2])
        (by omega) (by omega))
  have hom := mvOm_eq op (i := 1) (by norm_num)
  rw [Tree.weight]
  simp only [List.sum_cons, List.sum_nil] at hk'
  rw [show Deployed.ωArm Deployed.xmssArmC op fn_idx% «da_pad» = (mvOmT op).getD 1 0 from hom]
  omega

/-! ## `da_verify` -/

/-- **`da_verify`'s instructions of `op`** on `r` rows padded to `2^L`: its frame, the padding rows'
count, the dual codeword, the weights, the blobs, the padding blobs, the tree over the roots. -/
def dvW (r L : ℕ) : ℕ :=
  (mvOmT op).getD 0 0 + (kcDvStT op).getD 0 0 + (kcDvStT op).getD 1 0 +
    (kcDvStT op).getD 2 0 + r * (kcDvLpT op).getD 0 0 +
    (mvOmT op).getD 1 0 + (2 ^ L - r) * (kcDvLpT op).getD 1 0 + kcDl op

/-- **`da_verify`'s instructions of `op`** on a tree of its honest shape `Da.dvNH r L`. -/
theorem dv_weight_le {r L : ℕ} (hr : 0 < r) (hr' : r ≤ 1024) (hrL : r ≤ 2 ^ L)
    (hL : L = guest_const% DA_LOG_MAX_ROWS)
    {rd : Reader} {t : Tree} {args rets : List E} (h : B1.Da.dvNH r L t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ dvW op r L := by
  obtain ⟨σ, ks, rfl, ⟨h1, -, -, h13⟩, hc, hl, hT⟩ := h
  have h2L : 2 ^ L = 32 := by rw [hL]; rfl
  rw [B1.Da.dv_flatCalls] at hc hl hT
  obtain ⟨hk, hbk⟩ := node_kids hv hb hc
  have hk' := kids_weight_leL (Deployed.ωArm Deployed.xmssArmC op) _ (B1.Da.dvTs r L)
    [(kcDvStT op).getD 0 0, (kcDvStT op).getD 1 0,
      (kcDvStT op).getD 2 0, r * (kcDvLpT op).getD 0 0,
      (mvOmT op).getD 1 0 + (2 ^ L - r) * kcPad op, kcDl op] ks hk hbk hT
    (by simp [B1.Da.dvCallsS, B1.Da.dvTs]) (by simp [B1.Da.dvCallsS])
    (fun i hi _ _ ht t' rets' hn hv' hb' hT' => by
      have hi6 : i < 6 := by simpa [B1.Da.dvCallsS] using hi
      interval_cases i <;>
        simp only [B1.Da.dvCallsS, B1.Da.dvTs, List.map_cons, List.map_nil, Memory.mkCall,
          List.getElem_cons_zero, List.getElem_cons_succ] at ht hn hv' hT' ⊢
      · exact dvSt_weightLe op (i := 0) (by norm_num) rd t' _ rets' hn hv' hb'
      · exact dvSt_weightLe op (i := 1) (by norm_num) rd t' _ rets' hn hv' hb'
      · exact dvSt_weightLe op (i := 2) (by norm_num) rd t' _ rets' hn hv' hb'
      · exact loop_at (dvLp_loop op (i := 0) (by norm_num)) hn hv' hb' (by simp [h13])
          (by simp [h1]) hr (by omega)
      · exact pad_weight_le op (by omega) hT' hv' hb'
      · exact dl_weightLe op rd t' _ rets' hn hv' hb')
  have hom := mvOm_eq op (i := 0) (by norm_num)
  rw [Tree.weight]
  simp only [List.sum_cons, List.sum_nil] at hk'
  rw [show Deployed.ωArm Deployed.xmssArmC op fn_idx% «da_verify» = (mvOmT op).getD 0 0 from hom]
  unfold dvW
  unfold kcPad at hk'
  omega

/-- **`da_verify`'s instructions on `r` rows padded to `2^L`** within
`kcDvA op + kcDvR op · r + kcDvP op · 2^L`. -/
theorem dvW_le {r L : ℕ} (hlo : r ≤ 2 ^ L) (hL : L = guest_const% DA_LOG_MAX_ROWS) :
    dvW op r L ≤ kcDvA op + kcDvR op * r + kcDvP op * 2 ^ L := by
  subst hL
  unfold dvW
  cases op <;>
    simp only [mvOmT, kcDvStT, kcDvLpT, kcDl, kcDvA, kcDvR, kcDvP, List.getD_cons_zero,
      List.getD_cons_succ, Nat.reducePow] at hlo ⊢ <;> omega

/-! ## The claim lists -/

/-- **The count tables list the claim lists' functions by entry size**, in `listFnsAll`'s order: a fact of the index
`0` and `listFns5`, and of the index `1` and `listFns3`, holds of every size at its index. -/
theorem sizeAt_cases {p : ℕ → ListFns → Prop} (h5 : p 0 listFns5) (h3 : p 1 listFns3) {i : ℕ} {W : ListFns}
    (hW : listFnsAll[i]? = some W) : p i W := by
  match i, hW with
  | 0, hW => exact Option.some.inj hW ▸ h5
  | 1, hW => exact Option.some.inj hW ▸ h3
  | i + 2, hW => exact absurd hW (by simp [listFnsAll])

/-- A size's index is below the number of sizes. -/
theorem sizeAt_lt {i : ℕ} {W : ListFns} (hW : listFnsAll[i]? = some W) : i < 2 :=
  sizeAt_cases (p := fun i _ => i < 2) (by decide) (by decide) hW

/-- **`MvCountData`'s tables at a size's index**: `claim_list_tail` in `clTNames`, the chain's two loops in
`clLpNames`, `claim_list_digest`'s and `claim_list_chain`'s frame weights in `mvOmNames` at `clOmAt` and `chOmAt`; and
the functions the counts tell apart are distinct. -/
abbrev ClNamesAt (i : ℕ) (W : ListFns) : Prop :=
  clTNames.getD i 0 = W.tail ∧ clLpNames.getD (2 * i) 0 = W.chainLoop0 ∧
    clLpNames.getD (2 * i + 1) 0 = W.chainLoop1 ∧ mvOmNames.getD (clOmAt.getD i 0) 0 = W.digest ∧
    mvOmNames.getD (chOmAt.getD i 0) 0 = W.chain ∧ clOmAt.getD i 0 < 6 ∧ chOmAt.getD i 0 < 6 ∧
    W.chainLoop1 ≠ W.chainLoop0 ∧ W.tail ≠ W.chainLoop0 ∧ W.tail ≠ W.chainLoop1 ∧
    W.chain ≠ fn_idx% «list_split»

theorem clNames_at {i : ℕ} {W : ListFns} (hW : listFnsAll[i]? = some W) : ClNamesAt i W :=
  sizeAt_cases (p := ClNamesAt) (by decide) (by decide) hW

/-- `claim_list_chain`'s loops' instructions per iteration (`clLpNames`): at the size of index `i`, `2 i` the big
frames' loop, `2 i + 1` the groups'. -/
def kcClLp (j : ℕ) : ℕ := (kcClLpT op).getD j 0

/-- `claim_list_tail`'s instructions at the size of index `i` (`clTNames`). -/
def kcClTl (i : ℕ) : ℕ := (kcClT op).getD i 0

/-- **`claim_list_chain`'s instructions of `op` on `n = 136a + 17b + c` entries**, at the size of index `i`: its
frame's, `a` iterations of its loop over the big frames, `b` of its loop over the groups and the tail. -/
def chW (i n : ℕ) : ℕ :=
  (mvOmT op).getD (chOmAt.getD i 0) 0 + B1.Digest.bigsOf n * kcClLp op (2 * i) +
    B1.Digest.groupsOf n * kcClLp op (2 * i + 1) + kcClTl op i

/-- **`claim_list_chain`'s instructions** on a tree of honest shape. -/
theorem ch_weight_le {i : ℕ} {W : ListFns} (hW : listFnsAll[i]? = some W) {n : ℕ} (hn : n / 17 < 2 ^ 64 - 1)
    {rd : Reader} {t : Tree} {args rets : List E} (h : B1.Digest.chHonest W n t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ chW op i n := by
  obtain ⟨hnT, hn0, hn1, -, hom, -, hlt, h10, hT0, hT1, -⟩ := clNames_at hW
  have hi := sizeAt_lt hW
  have hT := clT_weightLe op (i := i) hi
  have hL0 := clLp_loop op (i := 2 * i) (by omega)
  have hL1 := clLp_loop op (i := 2 * i + 1) (by omega)
  rw [hnT] at hT
  rw [hn0] at hL0
  rw [hn1] at hL1
  have hA : B1.Digest.bigsOf n < 2 ^ 64 - 1 := by unfold B1.Digest.bigsOf; omega
  have hG7 : B1.Digest.groupsOf n ≤ 7 := by unfold B1.Digest.groupsOf; omega
  let Wt : Call → ℕ := fun c =>
    if c.f = W.chainLoop0 then B1.Digest.bigsOf n * kcClLp op (2 * i)
    else if c.f = W.chainLoop1 then B1.Digest.groupsOf n * kcClLp op (2 * i + 1)
    else kcClTl op i
  obtain ⟨σ, -, hle⟩ := NodeHonest.weight_le (Deployed.ωArm Deployed.xmssArmC op) (fun _ => Wt) h hv hb
    (by
      intro σ hQ c T hmem ht t' rets' hn' hv' hb' _
      obtain ⟨hB, hG, -, -, hS0, hS1⟩ := hQ
      simp only [B1.Digest.chCalls, B1.Digest.chTs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Wt, ↓reduceIte]
        have h1 : B1.Digest.bigsOf n ≠ 0 := by simpa using ht
        exact loop_at hL0 hn' hv' hb' (r := B1.Digest.bigsOf n) (by simp [hS0]) (by simp [hB]) (by omega) (by omega)
      · simp only [Wt, h10, ↓reduceIte]
        have h1 : B1.Digest.groupsOf n ≠ 0 := by simpa using ht
        exact loop_at hL1 hn' hv' hb' (r := B1.Digest.groupsOf n) (by simp [hS1]) (by simp [hG]) (by omega) (by omega)
      · simp only [Wt, hT0, hT1, ↓reduceIte]
        exact hT rd t' _ rets' hn' hv' hb')
  have hom' := mvOm_eq op (i := chOmAt.getD i 0) hlt
  rw [hom] at hom'
  rw [hom'] at hle
  unfold chW
  simp only [callsW, B1.Digest.chCalls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Wt,
    h10, hT0, hT1, ↓reduceIte] at hle
  generalize B1.Digest.bigsOf n * kcClLp op (2 * i) = P at hle ⊢
  generalize B1.Digest.groupsOf n * kcClLp op (2 * i + 1) = Q at hle ⊢
  split_ifs at hle <;> omega

/-- **`claim_list_digest`'s instructions of `op` on `n` entries**, at the size of index `i`: its frame's and, when
`n ≠ 0`, `list_split`'s and `claim_list_chain`'s. -/
def clW (i n : ℕ) : ℕ :=
  (mvOmT op).getD (clOmAt.getD i 0) 0 + (if n = 0 then 0 else kcLs op + chW op i n)

/-- **`claim_list_digest`'s instructions** on a tree of honest shape. -/
theorem cl_weight_le {i : ℕ} {W : ListFns} (hW : listFnsAll[i]? = some W) {n : ℕ} (hn : n / 17 < 2 ^ 64 - 1)
    {rd : Reader} {t : Tree} {args rets : List E}
    (h : NodeHonest coreProgram W.digest (B1.Digest.clQ n) (B1.Digest.clCalls W n)
      (B1.Digest.clBufs n) (B1.Digest.clTs W n) t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ clW op i n := by
  obtain ⟨-, -, -, hom, -, hlt, -, -, -, -, hls⟩ := clNames_at hW
  let Wt : Call → ℕ := fun c => if c.f = fn_idx% «list_split» then kcLs op else chW op i n
  obtain ⟨σ, -, hle⟩ := NodeHonest.weight_le (Deployed.ωArm Deployed.xmssArmC op) (fun _ => Wt) h hv hb
    (by
      intro σ hQ c T hmem _ t' rets' hn' hv' hb' hT
      by_cases h0 : n = 0
      · simp [B1.Digest.clCalls, h0] at hmem
      simp only [B1.Digest.clCalls, h0, ↓reduceIte, B1.Digest.clTs, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Wt, ↓reduceIte]
        exact ls_weightLe op rd t' _ rets' hn' hv' hb'
      · simp only [Wt, hls, ↓reduceIte]
        exact ch_weight_le op hW hn hT hv' hb')
  have hom' := mvOm_eq op (i := clOmAt.getD i 0) hlt
  rw [hom] at hom'
  rw [hom'] at hle
  unfold clW
  by_cases h0 : n = 0
  · have hc : callsW Wt (B1.Digest.clCalls W n σ) = 0 := by simp [callsW, B1.Digest.clCalls, h0]
    simp only [h0, ↓reduceIte]
    omega
  · have hc : callsW Wt (B1.Digest.clCalls W n σ) = kcLs op + chW op i n := by
      simp [callsW, B1.Digest.clCalls, h0, Wt, hls]
    simp only [h0, ↓reduceIte]
    omega

/-- The constant of `clW` at the size of index `i`: the two frames, `list_split`, at most `7` iterations of the
groups' loop (`n % 136 / 17 ≤ 7`) and the tail. -/
def clAOf (i : ℕ) : ℕ :=
  (mvOmT op).getD (clOmAt.getD i 0) 0 + kcLs op + (mvOmT op).getD (chOmAt.getD i 0) 0 +
    7 * kcClLp op (2 * i + 1) + kcClTl op i

/-- The per-entry slope of `clW` at the size of index `i`: `⌈K / 136⌉` of the big frames' loop's `K` per iteration. -/
def clSOf (i : ℕ) : ℕ := (kcClLp op (2 * i) + 135) / 136

/-- **`claim_list_digest`'s instructions at one size** within `clAOf op i + clSOf op i · n`. -/
theorem clW_leOf (i n : ℕ) : clW op i n ≤ clAOf op i + clSOf op i * n := by
  unfold clW chW clAOf clSOf
  have hq : B1.Digest.bigsOf n * kcClLp op (2 * i) ≤ (kcClLp op (2 * i) + 135) / 136 * n := by
    have h1 : kcClLp op (2 * i) ≤ 136 * ((kcClLp op (2 * i) + 135) / 136) := by omega
    have h2 : 136 * B1.Digest.bigsOf n ≤ n := Nat.mul_div_le n 136
    calc B1.Digest.bigsOf n * kcClLp op (2 * i)
        ≤ B1.Digest.bigsOf n * (136 * ((kcClLp op (2 * i) + 135) / 136)) := Nat.mul_le_mul_left _ h1
      _ = 136 * B1.Digest.bigsOf n * ((kcClLp op (2 * i) + 135) / 136) := by ring
      _ ≤ n * ((kcClLp op (2 * i) + 135) / 136) := Nat.mul_le_mul_right _ h2
      _ = (kcClLp op (2 * i) + 135) / 136 * n := Nat.mul_comm _ _
  have hG7 : B1.Digest.groupsOf n ≤ 7 := by unfold B1.Digest.groupsOf; omega
  have hg : B1.Digest.groupsOf n * kcClLp op (2 * i + 1) ≤ 7 * kcClLp op (2 * i + 1) :=
    Nat.mul_le_mul_right _ hG7
  split_ifs <;> omega

/-- `kcClA` and `kcClS`, the tables' bound at every size, are each size's at least. -/
theorem kcCl_ge {i : ℕ} (hi : i < 2) : clAOf op i ≤ kcClA op ∧ clSOf op i ≤ kcClS op := by
  interval_cases i <;> cases op <;> decide

/-- **`claim_list_digest`'s instructions** within `kcClA op + kcClS op · n`, at every size: at most `7` iterations of
the groups' loop and the tail in the constant, the big frames' loop's by the entries. -/
theorem clW_le {i : ℕ} (hi : i < 2) (n : ℕ) : clW op i n ≤ kcClA op + kcClS op * n := by
  obtain ⟨hA, hS⟩ := kcCl_ge op hi
  have := clW_leOf op i n
  have := Nat.mul_le_mul_right n hS
  omega

end
end LeanVM.Guest.Budget
