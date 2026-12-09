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
`chW op n`: `claim_list_chain`'s on `n = 136a + 17b + c ≠ 0` claims, its frame's (the first frame within it), the
loops' iterations after it (`a - 1` big and `b` groups, or `b - 1` groups) and the tail (`ch_weight_le`, on a tree
of `Digest.chHonest n`). `clW op n`: `claim_list_digest`'s on `n` claims, its frame's and, when `n ≠ 0`,
`list_split`'s and `chW op n` (`cl_weight_le`, on a tree of its honest shape); `clW_le`: within
`kcClA op + kcClS op · n`. `Count.mainCounts` (`Budget/DeployedBudget`) takes these two.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest
open LeanVM.Guest.Count
open LeanVM.Protocol.Verifier (gen)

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
    (∀ i < 3, (kvOkK op (clLpJ.getD i 0) (clLpNames.getD i 0) &&
      kvSKJ op (clLpJ.getD i 0) == (kcClLpT op).getD i 0) = true) ∧
    (∀ i < 4, decide ((coreProgram[mvOmJ.getD i 0]?).map Fn.id = some (mvOmNames.getD i 0)) = true ∧
      (B2C.plumbOf (mvOmJ.getD i 0 + 1)).pmax.getD (B2C.opIdx op) 0 = (mvOmT op).getD i 0) := by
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
    WeightLe coreProgram (B2C.ωArm B2C.xmssArmC op) (dvStNames.getD i 0)
      fun _ => (kcDvStT op).getD i 0 :=
  weightLe_tab ((mvTab_parts op).1 i hi)

/-- **`da_verify`'s blob loop and the padding loop, per iteration.** -/
theorem dvLp_loop {i : ℕ} (hi : i < 2) :
    LoopWeightLe (B2C.ωArm B2C.xmssArmC op) (dvLpNames.getD i 0) ((kcDvLpT op).getD i 0) :=
  loopWeightLe_tab ((mvTab_parts op).2.1 i hi)

/-- **The tree over the blob roots.** -/
theorem dl_weightLe :
    WeightLe coreProgram (B2C.ωArm B2C.xmssArmC op) B1.Da.dlTop fun _ => kcDl op :=
  weightLe_tab (mvTab_parts op).2.2.1

/-- **`claim_list_tail__L{f}`** (`clTNames`). -/
theorem clT_weightLe {i : ℕ} (hi : i < 2) :
    WeightLe coreProgram (B2C.ωArm B2C.xmssArmC op) (clTNames.getD i 0) fun _ => (kcClT op).getD i 0 :=
  weightLe_tab ((mvTab_parts op).2.2.2.1 i hi)

/-- **`claim_list_chain`'s loops, per iteration** (`clLpNames`: `claim_list_chain_loop1` per `136` claims,
`claim_list_chain_loop2` and `claim_list_chain_loop0` per `17`). -/
theorem clLp_loop {i : ℕ} (hi : i < 3) :
    LoopWeightLe (B2C.ωArm B2C.xmssArmC op) (clLpNames.getD i 0) ((kcClLpT op).getD i 0) :=
  loopWeightLe_tab ((mvTab_parts op).2.2.2.2.1 i hi)

/-- **The frame weights** of `mvOmNames`. -/
theorem mvOm_eq {i : ℕ} (hi : i < 4) :
    B2C.ωArm B2C.xmssArmC op (mvOmNames.getD i 0) = (mvOmT op).getD i 0 := by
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

/-- A loop from the counter `g^s` to `g^r`, at most `r - s` per-iteration counts. -/
theorem loop_from {ω : FnId → ℕ} {f : FnId} {K : ℕ} (hL : LoopWeightLe ω f K) {rd : Reader}
    {t : Tree} {args rets : List E} {s r : ℕ} (hn : t.name = f) (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) (h0 : args.getD 0 0 = gen ^ s) (h1 : args.getD 1 0 = gen ^ r)
    (hsr : s < r) (hr64 : r < 2 ^ 64 - 1) : t.weight ω ≤ (r - s) * K :=
  hL rd t args rets s r hn hv hb (by rw [h0, Value.gen_pow_eq_ofK]) (by rw [h1, Value.gen_pow_eq_ofK]) hsr hr64

/-! ## The padding -/

theorem pad_calls (σ : Val) : B1.flatCalls B1.Da.dpadBody.dropLast σ =
    [Memory.mkCall σ (some (.n (val% «da_pad» "s0#1")), fn_idx% «da_pad_loop0», [.n (val% «da_pad» "s0#2"), .n (val% «da_pad» "gap_g"), .n (val% «da_pad» "roots"), .n (val% «da_pad» "n_blob_g")], [])] := rfl

/-- The padding loop's instructions per iteration. -/
def kcPad : ℕ := (kcDvLpT op).getD 1 0

/-- **`da_pad`'s instructions** at the gap `g^d`: its frame, its loop's `d` iterations. -/
theorem pad_weight_le {d : ℕ} (hd : d ≤ 2047) {rd : Reader} {t : Tree} {args rets : List E}
    (h : B1.Da.padNH d t) (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (B2C.ωArm B2C.xmssArmC op) ≤ (mvOmT op).getD 1 0 + d * kcPad op := by
  obtain ⟨σ, ks, rfl, ⟨h2, h4, h5⟩, hc, hl, hT⟩ := h
  obtain ⟨hk, hbk⟩ := node_kids hv hb hc
  have hk' := kids_weight_leL (B2C.ωArm B2C.xmssArmC op) _ [fun _ => True] [d * kcPad op] ks hk hbk hT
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
  rw [show B2C.ωArm B2C.xmssArmC op fn_idx% «da_pad» = (mvOmT op).getD 1 0 from hom]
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
    t.weight (B2C.ωArm B2C.xmssArmC op) ≤ dvW op r L := by
  obtain ⟨σ, ks, rfl, ⟨h1, -, -, h13⟩, hc, hl, hT⟩ := h
  have h2L : 2 ^ L = 32 := by rw [hL]; rfl
  rw [B1.Da.dv_flatCalls] at hc hl hT
  obtain ⟨hk, hbk⟩ := node_kids hv hb hc
  have hk' := kids_weight_leL (B2C.ωArm B2C.xmssArmC op) _ (B1.Da.dvTs r L)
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
  rw [show B2C.ωArm B2C.xmssArmC op fn_idx% «da_verify» = (mvOmT op).getD 0 0 from hom]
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

/-- `claim_list_chain`'s loops' instructions per iteration (`clLpNames`): `0` the big frames' loop, `1` the
groups' after them, `2` the groups' after a first group. -/
def kcClLp (i : ℕ) : ℕ := (kcClLpT op).getD i 0

/-- `claim_list_tail__L{f}`'s instructions (`clTNames`). -/
def kcClTl (f : ℕ) : ℕ := (kcClT op).getD f 0

/-- **`claim_list_chain`'s instructions of `op` on `n = 136a + 17b + c` claims**: its frame's (the first frame
within it); the whole hash's tail when `a = b = 0`; after a first group `b - 1` iterations of
`claim_list_chain_loop0` and the tail; after a first big frame `a - 1` of `claim_list_chain_loop1`, `b` of
`claim_list_chain_loop2` and the tail. -/
def chW (n : ℕ) : ℕ :=
  (mvOmT op).getD 3 0 +
    if B1.Digest.bigsOf n = 0 then
      if B1.Digest.groupsOf n = 0 then kcClTl op 1
      else (B1.Digest.groupsOf n - 1) * kcClLp op 2 + kcClTl op 0
    else (B1.Digest.bigsOf n - 1) * kcClLp op 0 +
      B1.Digest.groupsOf n * kcClLp op 1 + kcClTl op 0

/-- **`claim_list_chain`'s instructions** on a tree of honest shape. -/
theorem ch_weight_le {n : ℕ} (hn : n / 17 < 2 ^ 64 - 1) {rd : Reader} {t : Tree}
    {args rets : List E} (h : B1.Digest.chHonest n t) (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) : t.weight (B2C.ωArm B2C.xmssArmC op) ≤ chW op n := by
  have hT0 := clT_weightLe op (i := 0) (by norm_num)
  have hT1 := clT_weightLe op (i := 1) (by norm_num)
  have hL0 := clLp_loop op (i := 0) (by norm_num)
  have hL1 := clLp_loop op (i := 1) (by norm_num)
  have hL2 := clLp_loop op (i := 2) (by norm_num)
  simp only [clTNames, clLpNames, List.getD_cons_zero, List.getD_cons_succ] at hT0 hT1 hL0 hL1 hL2
  have hA : B1.Digest.bigsOf n < 2 ^ 64 - 1 := by unfold B1.Digest.bigsOf; omega
  have hG7 : B1.Digest.groupsOf n ≤ 7 := by unfold B1.Digest.groupsOf; omega
  let W : Call → ℕ := fun c =>
    if c.f = fn_idx% «claim_list_chain_loop1» then (B1.Digest.bigsOf n - 1) * kcClLp op 0
    else if c.f = fn_idx% «claim_list_chain_loop2» then B1.Digest.groupsOf n * kcClLp op 1
    else if c.f = fn_idx% «claim_list_chain_loop0» then (B1.Digest.groupsOf n - 1) * kcClLp op 2
    else if c.f = fn_idx% «claim_list_tail__L0» then kcClTl op 0 else kcClTl op 1
  obtain ⟨σ, -, hle⟩ := NodeHonest.weight_le (B2C.ωArm B2C.xmssArmC op) (fun _ => W) h hv hb
    (by
      intro σ hQ c T hmem ht t' rets' hn' hv' hb' _
      obtain ⟨hB, hG, -, -, hS1, hS0⟩ := hQ
      simp only [B1.Digest.chCalls, B1.Digest.chTs] at hmem
      split_ifs at hmem with ha hb0 <;>
        simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hmem
      · obtain ⟨rfl, rfl⟩ := hmem
        simp only [W, Nat.reduceEqDiff, ↓reduceIte]
        exact hT1 rd t' _ rets' hn' hv' hb'
      · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [W, Nat.reduceEqDiff, ↓reduceIte]
          have h1 : B1.Digest.groupsOf n ≠ 1 := by simpa using ht
          exact loop_from hL2 hn' hv' hb' (s := 1) (r := B1.Digest.groupsOf n) (by simp [hS0 ha]) (by simp [hG]) (by omega) (by omega)
        · simp only [W, Nat.reduceEqDiff, ↓reduceIte]
          exact hT0 rd t' _ rets' hn' hv' hb'
      · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [W, ↓reduceIte]
          have h1 : B1.Digest.bigsOf n ≠ 1 := by simpa using ht
          exact loop_from hL0 hn' hv' hb' (s := 1) (r := B1.Digest.bigsOf n) (by simp [(hS1 ha).1]) (by simp [hB]) (by omega) (by omega)
        · simp only [W, Nat.reduceEqDiff, ↓reduceIte]
          have h1 : B1.Digest.groupsOf n ≠ 0 := by simpa using ht
          have := loop_from hL1 hn' hv' hb' (s := 0) (r := B1.Digest.groupsOf n) (by simp [(hS1 ha).2]) (by simp [hG]) (by omega) (by omega)
          rwa [Nat.sub_zero] at this
        · simp only [W, Nat.reduceEqDiff, ↓reduceIte]
          exact hT0 rd t' _ rets' hn' hv' hb')
  have hom := mvOm_eq op (i := 3) (by norm_num)
  simp only [mvOmNames, List.getD_cons_succ, List.getD_cons_zero] at hom
  rw [hom] at hle
  unfold chW
  simp only [callsW, B1.Digest.chCalls] at hle
  split_ifs at hle ⊢ <;>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, W, Nat.reduceEqDiff, ↓reduceIte] at hle <;>
    generalize (B1.Digest.bigsOf n - 1) * kcClLp op 0 = P at hle ⊢ <;>
    generalize B1.Digest.groupsOf n * kcClLp op 1 = Q at hle ⊢ <;>
    generalize (B1.Digest.groupsOf n - 1) * kcClLp op 2 = R at hle ⊢ <;>
    (try split at hle) <;> (try split at hle) <;> omega

/-- **`claim_list_digest`'s instructions of `op` on `n` claims**: its frame's and, when `n ≠ 0`, `list_split`'s and
`claim_list_chain`'s. -/
def clW (n : ℕ) : ℕ :=
  (mvOmT op).getD 2 0 + (if n = 0 then 0 else kcLs op + chW op n)

/-- **`claim_list_digest`'s instructions** on a tree of honest shape. -/
theorem cl_weight_le {n : ℕ} (hn : n / 17 < 2 ^ 64 - 1) {rd : Reader} {t : Tree}
    {args rets : List E}
    (h : NodeHonest coreProgram fn_idx% «claim_list_digest» (B1.Digest.clQ n) (B1.Digest.clCalls n)
      (B1.Digest.clBufs n) (B1.Digest.clTs n) t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (B2C.ωArm B2C.xmssArmC op) ≤ clW op n := by
  let W : Call → ℕ := fun c => if c.f = fn_idx% «list_split» then kcLs op else chW op n
  obtain ⟨σ, -, hle⟩ := NodeHonest.weight_le (B2C.ωArm B2C.xmssArmC op) (fun _ => W) h hv hb
    (by
      intro σ hQ c T hmem _ t' rets' hn' hv' hb' hT
      by_cases h0 : n = 0
      · simp [B1.Digest.clCalls, h0] at hmem
      simp only [B1.Digest.clCalls, h0, ↓reduceIte, B1.Digest.clTs, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [W, ↓reduceIte]
        exact ls_weightLe op rd t' _ rets' hn' hv' hb'
      · simp only [W, Nat.reduceEqDiff, ↓reduceIte]
        exact ch_weight_le op hn hT hv' hb')
  have hom := mvOm_eq op (i := 2) (by norm_num)
  simp only [mvOmNames, List.getD_cons_succ, List.getD_cons_zero] at hom
  rw [hom] at hle
  unfold clW
  by_cases h0 : n = 0
  · have hc : callsW W (B1.Digest.clCalls n σ) = 0 := by simp [callsW, B1.Digest.clCalls, h0]
    simp only [h0, ↓reduceIte]
    omega
  · have hc : callsW W (B1.Digest.clCalls n σ) = kcLs op + chW op n := by
      simp [callsW, B1.Digest.clCalls, h0, W]
    simp only [h0, ↓reduceIte]
    omega

theorem kcClA_eq : kcClA op = (mvOmT op).getD 2 0 + kcLs op + (mvOmT op).getD 3 0 +
    7 * max (kcClLp op 1) (kcClLp op 2) + max (kcClTl op 0) (kcClTl op 1) := by
  cases op <;> decide

theorem kcClS_eq : kcClS op = (kcClLp op 0 + 135) / 136 := by
  cases op <;> decide

/-- **`claim_list_digest`'s instructions** within `kcClA op + kcClS op · n`: at most `7` iterations of a group
loop (`n % 136 / 17 ≤ 7`) and the larger tail in the constant, the big loop's by the claims. -/
theorem clW_le (n : ℕ) : clW op n ≤ kcClA op + kcClS op * n := by
  rw [kcClA_eq, kcClS_eq]
  unfold clW chW
  have hq : (B1.Digest.bigsOf n - 1) * kcClLp op 0 ≤ (kcClLp op 0 + 135) / 136 * n := by
    have h1 : kcClLp op 0 ≤ 136 * ((kcClLp op 0 + 135) / 136) := by omega
    have h2 : 136 * B1.Digest.bigsOf n ≤ n := Nat.mul_div_le n 136
    calc (B1.Digest.bigsOf n - 1) * kcClLp op 0 ≤ B1.Digest.bigsOf n * kcClLp op 0 :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ B1.Digest.bigsOf n * (136 * ((kcClLp op 0 + 135) / 136)) := Nat.mul_le_mul_left _ h1
      _ = 136 * B1.Digest.bigsOf n * ((kcClLp op 0 + 135) / 136) := by ring
      _ ≤ n * ((kcClLp op 0 + 135) / 136) := Nat.mul_le_mul_right _ h2
      _ = (kcClLp op 0 + 135) / 136 * n := Nat.mul_comm _ _
  have hG7 : B1.Digest.groupsOf n ≤ 7 := by unfold B1.Digest.groupsOf; omega
  have hg1 : B1.Digest.groupsOf n * kcClLp op 1 ≤ 7 * max (kcClLp op 1) (kcClLp op 2) :=
    Nat.mul_le_mul hG7 (le_max_left _ _)
  have hg2 : (B1.Digest.groupsOf n - 1) * kcClLp op 2 ≤ 7 * max (kcClLp op 1) (kcClLp op 2) :=
    Nat.mul_le_mul (by omega) (le_max_right _ _)
  have := le_max_left (kcClTl op 0) (kcClTl op 1)
  have := le_max_right (kcClTl op 0) (kcClTl op 1)
  split_ifs <;> omega

end
end LeanVM.Guest.Budget
