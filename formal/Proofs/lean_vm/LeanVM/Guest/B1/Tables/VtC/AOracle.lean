/-
  LeanVM.Guest.B1.Tables.VtC.AOracle

  `verify_tables`' honest data at a frame pointer: its callees' data and its oracle (allocations,
  frame runs, callees' returns, the round count).
-/

module

public import LeanVM.Guest.B1.Tables.VtC.Lift
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# The honest callees' data and oracle

`VtHonest.bcR j`: the slot sumcheck's sponge and claim before round `j`; the three tail rounds are its
rounds `1`, `2`, `3`, from the state after round `0` and the cursor seven words on. `VtHonest.kidsIn B cert fs S₀ σS
LinP`: the callees' data on the prefix's valuation `σS` and words `LinP`: the tail rounds from round `1` on, the
rounds loop from the batching challenge's state `Sz`, the target, the round words and `n`, its records, challenges
and running products in the own buffers, `eq_prefix_chain_rev` writing `zc_peq` and `chi`.

`vtWKeys`: the values the oracle answers before the tail rounds: the `130` allocations, the padding weights',
`plus_one_run`'s, `index_mle`'s and the selectors' returns, `g^n` and the three `frameAddr`s, each at its
position (`vtWKeys_at`, by the kernel); `vtWb H cert fs fp`: a key's honest word (`vtWVals`), `0` elsewhere.
`vtWo H B cert fs fp fps`: the oracle at frame pointer `fp`, the callees at `fps`: the tail rounds' returns at
`bfs0@1 ..< x@9` (round `k` framed at `fps[123 + k]`), `vtWb` elsewhere.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (blockSel)
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr loopOut)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

namespace VtHonest

variable (H : VtHonest) (B : VtBases)

/-- The slot sumcheck's sponge and claim before round `j`. -/
def bcR (j : ℕ) : Fs × E := bcRec (bcS0 H.s1 H.bcW) H.share (bcWs H.bcW) j

/-- The own buffers' first words, `verify_tables` framed at `fp`. -/
def ownAt (fs : FnId → ℕ) (fp : ℕ) : List ℕ := bases (fp + fs fn_idx% «verify_tables») H.sizes

/-- The own buffer `j`'s first word, `verify_tables` framed at `fp`. -/
def ownJ (fs : FnId → ℕ) (fp j : ℕ) : ℕ := (H.ownAt fs fp).getD j 0

/-- `eq_prefix_chain_rev`'s words: `zc_peq`, `chi`, `zc_rk`, `zeta1`. -/
noncomputable def epcL (fs : FnId → ℕ) (fp : ℕ) : Main.Layout :=
  [(H.ownJ fs fp 129, (H.ownW B (fun _ ↦ 0)).getD 129 []), (B.chi, H.chiW),
    (H.ownJ fs fp 128, (H.ownW B (fun _ ↦ 0)).getD 128 []), (H.ownJ fs fp 16, H.point.map (1 + ·))]

/-- **The callees' data**, the prefix's valuation `σS` and words `LinP` given. -/
noncomputable def kidsIn (fs : FnId → ℕ) (σS : ℕ → Val) (LinP : ℕ → Main.Layout) : VtKidsIn where
  σS := σS
  LinP := LinP
  S1 := (H.bcR 1).1.state
  cl1 := (H.bcR 1).2
  cur1 := B.cur + 8
  ws := (bcWs H.bcW).drop 2
  S0 := H.Sz
  cl0 := H.target
  xs := H.xsR
  n := H.n
  bcur := B.cur + 15
  rb fp := H.ownJ fs fp 126
  bk fp := H.ownJ fs fp 128
  bp fp := H.ownJ fs fp 127
  peq fp := H.ownJ fs fp 129
  chi := ptr B.chi
  z1 fp := H.ownJ fs fp 16
  LE fp := H.epcL B fs fp

/-- The callees' data with no prefix valuation: what the oracle reads. -/
noncomputable def kidsIn0 (fs : FnId → ℕ) : VtKidsIn := H.kidsIn B fs (fun _ _ ↦ 0) (fun _ ↦ [])

/-- Tail round `k`'s returns, framed at `p`. -/
noncomputable def otrRets (fs : FnId → ℕ) (cert : FnId → V → ℕ) (p k : ℕ) : List E :=
  let T := H.kidsIn0 B fs
  [ptr (p + cert fn_idx% «plain_round» (.n 31)), ptr (T.cur1 + 2 * k) * gen ^ 2,
    T.c0 k + (T.tailSq k).1 * ((T.tailSC k).2 + (1 + (T.tailSq k).1) * T.c2 k), (T.tailSq k).1]

end VtHonest

/-- The round records' sponge pointers: the table sumcheck's first state's run, then the rounds loop's frames'
runs from `fpL`. -/
noncomputable def vtTr (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp fpL : ℕ) : ℕ → E :=
  l10Ptr fs cert 0 (vtRunAt cert (val% «verify_tables» "nxt[0]@3") fp) fpL

/-! ## The keys -/

/-- `l.idxOf x` by the recursor, comparing by `Nat.beq`: what the kernel evaluates fast. -/
noncomputable def idxOfR (l : List ℕ) (x : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ) 0 (fun y _ r ↦ Bool.rec (Nat.succ r) 0 (Nat.beq y x)) l

/-- The push side's selector return values. -/
def vtSelKP (i : ℕ) : ℕ := vtSelE (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).2.2.2.1

/-- The count side's selector return values. -/
def vtSelKC (i : ℕ) : ℕ :=
  vtSelE (vtCountSel.getD i default).2.2.1 (vtCountSel.getD i default).2.2.2.1

/-- **The values the oracle answers**: the allocations, the padding weights' returns, `plus_one_run`'s (`zeta1_done`),
`g^n` (`g_zc_n`), the framework's index MLEs (`coord_val@1`, `coord_val@2`), the framework, push and count
selectors' returns, the `frameAddr`s. -/
def vtWKeys : List ℕ :=
  vtAllocVars ++ ((List.range 6).flatMap fun t ↦ [vtPadV t, vtPadV t + 1, vtPadV t + 2]) ++
    [(val% «verify_tables» "zeta1_done"), (val% «verify_tables» "g_zc_n"), (val% «verify_tables» "coord_val@1"),
    (val% «verify_tables» "coord_val@2")] ++ ((List.range 3).flatMap fun b ↦ [vtFwW b + 10, vtFwW b + 11]) ++
    ((List.range 56).flatMap fun i ↦ [vtSelKP i, vtSelKP i + 1]) ++
    ((List.range 49).flatMap fun i ↦ [vtSelKC i, vtSelKC i + 1]) ++
    [(val% «verify_tables» "bfs0@1~4"), (val% «verify_tables» "s61.i0:fs_store.s1#0"), vtPtr]

/-- **Their honest words**, `verify_tables` framed at `fp`. -/
noncomputable def vtWVals (H : VtHonest) (cert : FnId → V → ℕ) (fs : FnId → ℕ) (fp : ℕ) : List E :=
  (H.ownAt fs fp).map ptr ++
    ((List.range 6).flatMap fun t ↦ [paddingWeight (H.point.take (H.τ t)) (vtRw H.rows t),
      PadLead (H.τ t) (vtRw H.rows t), PadRest (H.τ t) (vtRw H.rows t)]) ++
    [0, gen ^ H.n, indexMle (H.point.take H.lm), indexMle (H.point.take 19)] ++
    ((List.range 3).flatMap fun b ↦ [blockSel (vtSizesP H.lm H.τ) H.μ b H.point, gen ^ H.offP.getD b 0]) ++
    ((List.range 56).flatMap fun i ↦ [blockSel (vtSizesP H.lm H.τ) H.μ (3 + i) H.point,
      gen ^ H.offP.getD (3 + i) 0]) ++
    ((List.range 49).flatMap fun i ↦ [blockSel (vtSizesC H.τ) H.μ i H.point, gen ^ H.offC.getD i 0]) ++
    [ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp), ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@3") fp),
    ptr (vtRunAt cert vtLastOut fp)]

/-- The oracle before the tail rounds, `verify_tables` framed at `fp`: a key's honest word, `0` elsewhere. -/
noncomputable def vtWb (H : VtHonest) (cert : FnId → V → ℕ) (fs : FnId → ℕ) (fp i : ℕ) : E :=
  (vtWVals H cert fs fp).getD (idxOfR vtWKeys i) 0

/-- **The honest oracle**, `verify_tables` framed at `fp`, its callees at `fps`: the tail rounds' returns
(`bfs0@1 ..< x@9`, round `k`'s framed at `fps[123 + k]`), `vtWb` elsewhere. -/
noncomputable def vtWo (H : VtHonest) (B : VtBases) (cert : FnId → V → ℕ) (fs : FnId → ℕ) (fp : ℕ)
    (fps : List ℕ) (i : ℕ) : E :=
  if (val% «verify_tables» "bfs0@1") ≤ i ∧ i < (val% «verify_tables» "x@9") then
    ((List.range 3).flatMap fun k ↦ H.otrRets B fs cert (fps.getD (123 + k) 0) k).getD (i -
    (val% «verify_tables» "bfs0@1")) 0
  else vtWb H cert fs fp i

/-- **Where the keys sit**, by one kernel evaluation of `vtWKeys`. -/
theorem vtWKeys_at :
    (∀ j < 130, idxOfR vtWKeys (vtAllocVars.getD j 0) = j) ∧
    (∀ t < 6, ∀ c < 3, idxOfR vtWKeys (vtPadV t + c) = 130 + (3 * t + c)) ∧
    (∀ c < 4, idxOfR vtWKeys ([(val% «verify_tables» "zeta1_done"), (val% «verify_tables» "g_zc_n"),
    (val% «verify_tables» "coord_val@1"), (val% «verify_tables» "coord_val@2")].getD c 0) = 130 + (18 + c)) ∧
    (∀ b < 3, ∀ c < 2, idxOfR vtWKeys (vtFwW b + 10 + c) = 130 + (18 + (4 + (2 * b + c)))) ∧
    (∀ i < 56, ∀ c < 2, idxOfR vtWKeys (vtSelKP i + c) = 130 + (18 + (4 + (6 + (2 * i + c))))) ∧
    (∀ i < 49, ∀ c < 2, idxOfR vtWKeys (vtSelKC i + c) =
      130 + (18 + (4 + (6 + (112 + (2 * i + c)))))) ∧
    (∀ c < 3, idxOfR vtWKeys ([(val% «verify_tables» "bfs0@1~4"), (val% «verify_tables» "s61.i0:fs_store.s1#0"),
    vtPtr].getD c 0) = 130 + (18 + (4 + (6 + (112 + (98 + c)))))) := by
  decide +kernel

/-! ## The oracle's words -/

theorem getD_flatMap_const {α : Type} {S : ℕ} (d : α) (f : ℕ → List α) (hf : ∀ i, (f i).length = S) :
    ∀ (m i k : ℕ), i < m → k < S → ((List.range m).flatMap f).getD (S * i + k) d = (f i).getD k d
  | 0, _, _, hi, _ => absurd hi (by omega)
  | m + 1, i, k, hi, hk => by
    rw [List.range_succ, List.flatMap_append]
    have hlen : ((List.range m).flatMap f).length = S * m := by
      rw [List.length_flatMap]
      simp [hf, List.sum_replicate, Nat.mul_comm]
    rcases Nat.lt_or_ge i m with h | h
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith)]
      exact getD_flatMap_const d f hf m i k h hk
    · obtain rfl : i = m := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
      simp

theorem flatMap_len {α : Type} {S : ℕ} (m : ℕ) (f : ℕ → List α) (hf : ∀ i, (f i).length = S) :
    ((List.range m).flatMap f).length = S * m := by
  rw [List.length_flatMap]; simp [hf, List.sum_replicate, Nat.mul_comm]

theorem getD_append_len {α : Type} {A rest : List α} {n k : ℕ} {d : α} (h : A.length = n) :
    (A ++ rest).getD (n + k) d = rest.getD k d := by
  rw [List.getD_append_right _ _ _ _ (by omega), h, Nat.add_sub_cancel_left]

section
variable (H : VtHonest) (B : VtBases) (cert : FnId → V → ℕ) (fs : FnId → ℕ) (fp : ℕ) (fps : List ℕ)

theorem VtHonest.sizes_length : H.sizes.length = 130 := by
  simp [VtHonest.sizes, VtHonest.shSizes]

theorem VtHonest.ownAt_length : (H.ownAt fs fp).length = 130 := by
  rw [VtHonest.ownAt, length_bases, H.sizes_length]

/-- The words after the allocations, in blocks. -/
theorem vtWVals_split : vtWVals H cert fs fp = (H.ownAt fs fp).map ptr ++
    (((List.range 6).flatMap fun t ↦ [paddingWeight (H.point.take (H.τ t)) (vtRw H.rows t),
      PadLead (H.τ t) (vtRw H.rows t), PadRest (H.τ t) (vtRw H.rows t)]) ++
    ([0, gen ^ H.n, indexMle (H.point.take H.lm), indexMle (H.point.take 19)] ++
    (((List.range 3).flatMap fun b ↦ [blockSel (vtSizesP H.lm H.τ) H.μ b H.point, gen ^ H.offP.getD b 0]) ++
    (((List.range 56).flatMap fun i ↦ [blockSel (vtSizesP H.lm H.τ) H.μ (3 + i) H.point,
      gen ^ H.offP.getD (3 + i) 0]) ++
    (((List.range 49).flatMap fun i ↦ [blockSel (vtSizesC H.τ) H.μ i H.point, gen ^ H.offC.getD i 0]) ++
    [ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp), ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@3") fp),
    ptr (vtRunAt cert vtLastOut fp)]))))) := by
  simp only [vtWVals, List.append_assoc]

private theorem len_ptrs : ((H.ownAt fs fp).map ptr).length = 130 := by
  rw [List.length_map, H.ownAt_length]

/-- The oracle at a key at position `N`. -/
theorem vtWb_key {i N : ℕ} (hi : idxOfR vtWKeys i = N) :
    vtWb H cert fs fp i = (vtWVals H cert fs fp).getD N 0 := by
  rw [vtWb, hi]

/-- **The oracle at an allocation**: the allocator's pointer. -/
theorem vtWo_alloc {j : ℕ} (hj : j < 130) :
    vtWb H cert fs fp (vtAllocVars.getD j 0) = ptr (H.ownJ fs fp j) := by
  rw [vtWb_key H cert fs fp (vtWKeys_at.1 j hj), vtWVals_split,
    List.getD_append _ _ _ _ (by rw [len_ptrs]; exact hj),
    List.getD_eq_getElem _ _ (by rw [len_ptrs]; exact hj), List.getElem_map, VtHonest.ownJ,
    List.getD_eq_getElem _ _ (by rw [H.ownAt_length]; exact hj)]

/-- The oracle at a padding weight's returns. -/
theorem vtWo_pad {t : ℕ} (ht : t < 6) :
    vtWb H cert fs fp (vtPadV t) = paddingWeight (H.point.take (H.τ t)) (vtRw H.rows t) ∧
      vtWb H cert fs fp (vtPadV t + 1) = PadLead (H.τ t) (vtRw H.rows t) ∧
      vtWb H cert fs fp (vtPadV t + 2) = PadRest (H.τ t) (vtRw H.rows t) := by
  have e : ∀ c < 3, vtWb H cert fs fp (vtPadV t + c) =
      [paddingWeight (H.point.take (H.τ t)) (vtRw H.rows t), PadLead (H.τ t) (vtRw H.rows t),
        PadRest (H.τ t) (vtRw H.rows t)].getD c 0 := fun c hc ↦ by
    rw [vtWb_key H cert fs fp (vtWKeys_at.2.1 t ht c hc), vtWVals_split, getD_append_len (len_ptrs H fs fp),
      List.getD_append _ _ _ _ (by rw [flatMap_len (S := 3) _ _ (fun _ ↦ rfl)]; omega)]
    exact getD_flatMap_const (S := 3) 0 _ (fun _ ↦ rfl) 6 t c ht hc
  exact ⟨by simpa using e 0 (by norm_num), by simpa using e 1 (by norm_num), by simpa using e 2 (by norm_num)⟩

private theorem len_pads : ((List.range 6).flatMap fun t ↦ [paddingWeight (H.point.take (H.τ t)) (vtRw H.rows t),
    PadLead (H.τ t) (vtRw H.rows t), PadRest (H.τ t) (vtRw H.rows t)]).length = 18 :=
  flatMap_len (S := 3) _ _ (fun _ ↦ rfl)

/-- The oracle at `plus_one_run`'s return, `g^n` and the framework's index MLEs. -/
theorem vtWo_misc :
    vtWb H cert fs fp (val% «verify_tables» "zeta1_done") = 0 ∧ vtWb H cert fs fp
    (val% «verify_tables» "g_zc_n") = gen ^ H.n ∧
      vtWb H cert fs fp (val% «verify_tables» "coord_val@1") = indexMle (H.point.take H.lm) ∧
      vtWb H cert fs fp (val% «verify_tables» "coord_val@2") = indexMle (H.point.take 19) := by
  have e : ∀ c < 4, vtWb H cert fs fp ([(val% «verify_tables» "zeta1_done"), (val% «verify_tables» "g_zc_n"),
      (val% «verify_tables» "coord_val@1"), (val% «verify_tables» "coord_val@2")].getD c 0) =
      [0, gen ^ H.n, indexMle (H.point.take H.lm), indexMle (H.point.take 19)].getD c 0 := fun c hc ↦ by
    rw [vtWb_key H cert fs fp (vtWKeys_at.2.2.1 c hc), vtWVals_split, getD_append_len (len_ptrs H fs fp),
      getD_append_len (len_pads H), List.getD_append _ _ _ _ (by simp; omega)]
  exact ⟨by simpa using e 0 (by norm_num), by simpa using e 1 (by norm_num), by simpa using e 2 (by norm_num),
    by simpa using e 3 (by norm_num)⟩

/-- The oracle at a framework selector's returns. -/
theorem vtWo_fw {b : ℕ} (hb : b < 3) :
    vtWb H cert fs fp (vtFwW b + 10) = blockSel (vtSizesP H.lm H.τ) H.μ b H.point ∧
      vtWb H cert fs fp (vtFwW b + 11) = gen ^ H.offP.getD b 0 := by
  have e : ∀ c < 2, vtWb H cert fs fp (vtFwW b + 10 + c) =
      [blockSel (vtSizesP H.lm H.τ) H.μ b H.point, gen ^ H.offP.getD b 0].getD c 0 := fun c hc ↦ by
    rw [vtWb_key H cert fs fp (vtWKeys_at.2.2.2.1 b hb c hc), vtWVals_split,
      getD_append_len (len_ptrs H fs fp), getD_append_len (len_pads H), getD_append_len (by rfl),
      List.getD_append _ _ _ _ (by rw [flatMap_len (S := 2) _ _ (fun _ ↦ rfl)]; omega)]
    exact getD_flatMap_const (S := 2) 0 _ (fun _ ↦ rfl) 3 b c hb hc
  exact ⟨by simpa using e 0 (by norm_num), by simpa using e 1 (by norm_num)⟩

/-- The oracle at a push selector's returns. -/
theorem vtWo_push {i : ℕ} (hi : i < 56) :
    vtWb H cert fs fp (vtSelKP i) = blockSel (vtSizesP H.lm H.τ) H.μ (3 + i) H.point ∧
      vtWb H cert fs fp (vtSelKP i + 1) = gen ^ H.offP.getD (3 + i) 0 := by
  have e : ∀ c < 2, vtWb H cert fs fp (vtSelKP i + c) =
      [blockSel (vtSizesP H.lm H.τ) H.μ (3 + i) H.point, gen ^ H.offP.getD (3 + i) 0].getD c 0 := fun c hc ↦ by
    rw [vtWb_key H cert fs fp (vtWKeys_at.2.2.2.2.1 i hi c hc), vtWVals_split,
      getD_append_len (len_ptrs H fs fp), getD_append_len (len_pads H), getD_append_len (by rfl),
      getD_append_len (flatMap_len (S := 2) _ _ (fun _ ↦ rfl)),
      List.getD_append _ _ _ _ (by rw [flatMap_len (S := 2) _ _ (fun _ ↦ rfl)]; omega)]
    exact getD_flatMap_const (S := 2) 0 _ (fun _ ↦ rfl) 56 i c hi hc
  exact ⟨by simpa using e 0 (by norm_num), by simpa using e 1 (by norm_num)⟩

/-- The oracle at a count selector's returns. -/
theorem vtWo_count {i : ℕ} (hi : i < 49) :
    vtWb H cert fs fp (vtSelKC i) = blockSel (vtSizesC H.τ) H.μ i H.point ∧
      vtWb H cert fs fp (vtSelKC i + 1) = gen ^ H.offC.getD i 0 := by
  have e : ∀ c < 2, vtWb H cert fs fp (vtSelKC i + c) =
      [blockSel (vtSizesC H.τ) H.μ i H.point, gen ^ H.offC.getD i 0].getD c 0 := fun c hc ↦ by
    rw [vtWb_key H cert fs fp (vtWKeys_at.2.2.2.2.2.1 i hi c hc), vtWVals_split,
      getD_append_len (len_ptrs H fs fp), getD_append_len (len_pads H), getD_append_len (by rfl),
      getD_append_len (flatMap_len (S := 2) _ _ (fun _ ↦ rfl)),
      getD_append_len (flatMap_len (S := 2) _ _ (fun _ ↦ rfl)),
      List.getD_append _ _ _ _ (by rw [flatMap_len (S := 2) _ _ (fun _ ↦ rfl)]; omega)]
    exact getD_flatMap_const (S := 2) 0 _ (fun _ ↦ rfl) 49 i c hi hc
  exact ⟨by simpa using e 0 (by norm_num), by simpa using e 1 (by norm_num)⟩

private theorem vtWb_tail (c : ℕ) {N : ℕ} (hN : idxOfR vtWKeys N = 130 + (18 + (4 + (6 + (112 + (98 + c)))))) :
    vtWb H cert fs fp N =
      [ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp), ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@3") fp),
      ptr (vtRunAt cert vtLastOut fp)].getD c 0 := by
  rw [vtWb_key H cert fs fp hN, vtWVals_split, getD_append_len (len_ptrs H fs fp),
    getD_append_len (len_pads H), getD_append_len (by rfl),
    getD_append_len (flatMap_len (S := 2) _ _ (fun _ ↦ rfl)),
    getD_append_len (flatMap_len (S := 2) _ _ (fun _ ↦ rfl)),
    getD_append_len (flatMap_len (S := 2) _ _ (fun _ ↦ rfl))]

/-- **The oracle at the `frameAddr`s**: the certificate's cells of their runs. -/
theorem vtWb_frames :
    vtWb H cert fs fp (val% «verify_tables» "bfs0@1~4") = ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp) ∧
      vtWb H cert fs fp (val% «verify_tables» "s61.i0:fs_store.s1#0") = ptr (vtRunAt cert
      (val% «verify_tables» "nxt[0]@3") fp) ∧
      vtWb H cert fs fp vtPtr = ptr (vtRunAt cert vtLastOut fp) := by
  have e := fun c (hc : c < 3) ↦ vtWb_tail H cert fs fp c (vtWKeys_at.2.2.2.2.2.2 c hc)
  exact ⟨by simpa using e 0 (by norm_num), by simpa using e 1 (by norm_num), by simpa using e 2 (by norm_num)⟩

/-- The oracle before `bfs0@1` is `vtWb`. -/
theorem vtWo_lt {i : ℕ} (hi : i <
    (val% «verify_tables» "bfs0@1")) : vtWo H B cert fs fp fps i = vtWb H cert fs fp i := by
  simp only [vtWo, show ¬((val% «verify_tables» "bfs0@1") ≤ i ∧ i < (val% «verify_tables» "x@9")) by omega, ↓reduceIte]

/-- The oracle past `x@9` is `vtWb`. -/
theorem vtWo_ge {i : ℕ} (hi : (val% «verify_tables» "x@9") ≤ i) : vtWo H B cert fs fp fps i = vtWb H cert fs fp i := by
  simp only [vtWo, show ¬((val% «verify_tables» "bfs0@1") ≤ i ∧ i < (val% «verify_tables» "x@9")) by omega, ↓reduceIte]

/-- **The oracle at tail round `k`'s returns**: the round's, framed at `fps[123 + k]`. -/
theorem vtWo_otr {k : ℕ} (hk : k < 3) :
    ((List.range 4).map fun c ↦ vtWo H B cert fs fp fps ((val% «verify_tables» "bfs0@1") + 4 * k + c)) =
      H.otrRets B fs cert (fps.getD (123 + k) 0) k := by
  apply List.ext_getElem (by simp [VtHonest.otrRets])
  intro c h1 _
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range]
  simp only [vtWo, show (val% «verify_tables» "bfs0@1") ≤ (val% «verify_tables» "bfs0@1") + 4 * k + c by omega,
      show (val% «verify_tables» "bfs0@1") + 4 * k + c < (val% «verify_tables» "x@9") by omega, and_self, ↓reduceIte]
  rw [show (val% «verify_tables» "bfs0@1") + 4 * k + c - (val% «verify_tables» "bfs0@1") = 4 * k + c by omega,
    getD_flatMap_const (S := 4) 0 _ (fun _ ↦ rfl) 3 k c hk h1,
    List.getD_eq_getElem _ _ (by simp [VtHonest.otrRets]; omega)]

end

end
end LeanVM.Guest.B1.Tables
