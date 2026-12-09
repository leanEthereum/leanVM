/-
  LeanVM.Guest.B1.Digest.MonoPlaced

  `child_claim_list_mono` complete, placed, by a tree of honest shape (`monoHonest`) popping its claims' gaps,
  within `monoB`, on a free reader holding a child's claims.
-/

module

public import LeanVM.Guest.B1.Digest.MonoSel
public import LeanVM.Guest.B1.Digest.MonoHonest
public import LeanVM.Guest.B1.Digest.MonoLastPlaced
public import LeanVM.Guest.B1.Digest.ListWords
public import LeanVM.Guest.B1.Digest.KidsEvery
import LeanVM.Guest.B1.Digest.ChainKids
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.KernelRfl
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono
import Mathlib.Tactic.Ring

/-!
# `child_claim_list_mono`, placed

On a memory holding a child's `n` claims at increasing slots `o j` (`ChildMem`, marks `base`) and the honest chain
buffer (`monoBuf`), the reference function's meaning holds with the first frame's gaps `gapsW o 0 (gOf n)`
(`MonoHon.bodyAt`); the map's valuation of it (`mbRho`) runs the branch the split selects (`mbSelOf`), its callees
the loops (`MonoLoopPlaced`) and the last claims (`MonoLastPlaced`), each popping its claims' gaps, so the tree
pops `gapPops o 0 n` (`child_claim_list_mono_completeAtTB`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs LowDef Kid KidsDTBR kidsBoundL CompleteAtDTBR Returns flatCalls bufL OutsOk CallsMatch)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append spliceS)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## The calls -/

theorem mb_callsOk (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd mbRef.body := by
  have hD : ∀ br f, f < 2 → Cmd.CallsOk (coreProgram.Rel rd) rd (mbDisp br f) := by
    intro br f hf
    have harms : ∀ l : List ℕ, (∀ k ∈ l, k < 17) →
        Cmd.CallsOkArms (coreProgram.Rel rd) rd (l.map (mbArm br f)) := by
      intro l
      induction l with
      | nil => intro _; trivial
      | cons k l ih =>
        intro hl
        exact ⟨⟨fun args rets => ml_iff rd k f (hl k List.mem_cons_self) hf args rets, trivial⟩,
          ih fun k' hk' => hl k' (List.mem_cons_of_mem _ hk')⟩
    exact ⟨harms _ fun k hk => List.mem_range.mp hk, trivial, trivial, trivial⟩
  have hL : ∀ br, Cmd.CallsOk (coreProgram.Rel rd) rd (mbLasts br) := fun _ => ⟨trivial, trivial, trivial⟩
  have hI : ∀ (c : Tm MbName) (f : FnId) (args : List (Tm MbName)),
      Cmd.CallsOk (coreProgram.Rel rd) rd
        [.ifNz c [] [.call f (fun rd => coreProgram.Rel rd f) args []]] :=
    fun _ _ _ => ⟨⟨trivial, ⟨fun _ _ => Iff.rfl, trivial⟩⟩, trivial⟩
  show Cmd.CallsOk _ rd [_, _, _]
  refine ⟨⟨⟨⟨hD 0 1 (by decide), ?_⟩, trivial⟩, ?_⟩, trivial, trivial, trivial⟩
  · rw [Cmd.callsOk_append, Cmd.callsOk_append, Cmd.callsOk_append]
    exact ⟨⟨⟨mbFrame_callsOk .., hI _ _ _⟩, hL 1⟩, hD 1 0 (by decide)⟩
  · rw [Cmd.callsOk_append, Cmd.callsOk_append, Cmd.callsOk_append]
    exact ⟨⟨⟨mbFrame_callsOk .., (hI _ _ _).1, (hI _ _ _)⟩, hL 2⟩, hD 2 0 (by decide)⟩

/-! ## The run, the callees, their pops and bounds -/

/-- The run on `n` claims. -/
noncomputable def mbSelOf (n : ℕ) : List Stmt :=
  if bigsOf n = 0 then (if groupsOf n = 0 then mbSel0 else mbSel1) else mbSel2

/-- The last claims' callee on `n` claims. -/
noncomputable def mbLastF (n : ℕ) : FnId := mlNames.getD (lastIdx n) 0

/-- `child_claim_list_mono`'s callees on `n` claims, its chain buffer at `g^c0` (the honest records), its digest
`[d0, d1]`: each reads the caller's words and the buffer. -/
noncomputable def monoKids (Lin : Layout) (eP rg L n c0 : ℕ) (o : ℕ → ℕ) (base d0 d1 : E) : List Kid :=
  let L' := Lin ++ [(c0, monoBuf n o rg eP)]
  let tl : Kid := ⟨mbLastF n, true, [gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)),
    gen ^ (rg + mStart o (n - n % claimGroup)), gen ^ (eP + claimCells * mStart o (n - n % claimGroup)), gen ^ rg,
    base, gen ^ L], L', Returns [d0, d1]⟩
  if bigsOf n = 0 then
    if groupsOf n = 0 then [tl]
    else [⟨fn_idx% «child_claim_list_mono_loop0», decide (groupsOf n ≠ 1), [gen ^ 1, gen ^ groupsOf n, gen ^ c0,
        base], L', Returns []⟩, tl]
  else [⟨fn_idx% «child_claim_list_mono_loop1», decide (bigsOf n ≠ 1), [gen ^ 1, gen ^ bigsOf n, gen ^ c0, base], L',
      Returns []⟩,
    ⟨fn_idx% «child_claim_list_mono_loop2», decide (groupsOf n ≠ 0), [gen ^ 0, gen ^ groupsOf n,
      gen ^ (c0 + monoRec * bigsOf n), base], L', Returns []⟩, tl]

/-- The callees' pops: their claims' gaps. -/
noncomputable def monoPss (o : ℕ → ℕ) (n : ℕ) : List (List Pop) :=
  if bigsOf n = 0 then
    if groupsOf n = 0 then [gapPops o (n - n % claimGroup) (n % claimGroup)]
    else [gapPops o (0 + claimGroup * 1) (claimGroup * (groupsOf n - 1)),
      gapPops o (n - n % claimGroup) (n % claimGroup)]
  else [gapPops o (0 + claimBig * 1) (claimBig * (bigsOf n - 1)),
    gapPops o (claimBig * bigsOf n + claimGroup * 0) (claimGroup * (groupsOf n - 0)),
    gapPops o (n - n % claimGroup) (n % claimGroup)]

/-- The callees' bounds. -/
noncomputable def monoBs (fs : FnId → ℕ) (n : ℕ) : List ℕ :=
  if bigsOf n = 0 then
    if groupsOf n = 0 then [fs (mbLastF n)]
    else [walkLoopB fs fn_idx% «child_claim_list_mono_loop0» 1 (groupsOf n), fs (mbLastF n)]
  else [walkLoopB fs fn_idx% «child_claim_list_mono_loop1» 1 (bigsOf n),
    walkLoopB fs fn_idx% «child_claim_list_mono_loop2» 0 (groupsOf n), fs (mbLastF n)]

theorem mono_kidsBound (fs : FnId → ℕ) (Lin : Layout) (eP rg L n c0 : ℕ) (o : ℕ → ℕ) (base d0 d1 : E) :
    fs fn_idx% «child_claim_list_mono» + [monoRec * frames n].sum +
      kidsBoundL fs (monoKids Lin eP rg L n c0 o base d0 d1) (monoBs fs n) = monoB fs n := by
  unfold monoKids monoBs monoB walkB mbLastF walkLoopB
  split_ifs <;> simp [kidsBoundL] <;> (try split_ifs) <;> simp_all

theorem monoKids_lin {Lin : Layout} {eP rg L n c0 : ℕ} {o : ℕ → ℕ} {base d0 d1 : E} :
    ∀ k ∈ monoKids Lin eP rg L n c0 o base d0 d1, k.Lin = Lin ++ [(c0, monoBuf n o rg eP)] := by
  unfold monoKids; split_ifs <;> simp

private theorem kidsT_all : ∀ {cs : List Call} {Ts : List (Tree → Prop)} {ks : List Tree}, (∀ T ∈ Ts, ∀ t, T t) →
    KidsT cs Ts ks
  | _ :: _, T :: _, _ :: _, h => ⟨fun _ => h T List.mem_cons_self _,
      kidsT_all fun T' hT' => h T' (List.mem_cons_of_mem _ hT')⟩
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | _ :: _, _ :: _, [], _ => trivial

theorem mlNames_getElem! : ∀ i < 34, mlNames[i]! = mlNames.getD i 0 := by decide +kernel

theorem mlSlice_getD {f c : ℕ} (hc : c < claimGroup) : (mlSlice f).getD c 0 = mlNames.getD (17 * f + c) 0 := by
  simp [mlSlice, List.getD_eq_getElem?_getD, hc]

theorem lastIdx_eq (n : ℕ) : lastIdx n =
    17 * (if bigsOf n = 0 ∧ groupsOf n = 0 then 1 else 0) + n % claimGroup := by
  unfold lastIdx; split_ifs <;> simp [claimGroup]

/-! ## The first frame's words -/

theorem mbCov_eval (ρ : MbName → E) (br : ℕ) (gaps : List E) (hg : ∀ j, ρ (.gap br j) = gaps.getD j 0) :
    ∀ j, (mbCov br j).eval ρ = covW (ρ .reg) gaps j
  | 0 => rfl
  | j + 1 => by simp only [mbCov, Tm.eval, covW, mbCov_eval ρ br gaps hg j, hg]

theorem mbEnt_eval (ρ : MbName → E) (br : ℕ) (gaps : List E) (hg : ∀ j, ρ (.gap br j) = gaps.getD j 0) :
    ∀ j, (mbEnt br j).eval ρ = entW (ρ .e) gaps j
  | 0 => rfl
  | j + 1 => by simp only [mbEnt, Tm.eval, entW, mbEnt_eval ρ br gaps hg j, hg]


/-! ## The callees -/

section Kids

variable {Lin : Layout} {eP rg L n c0 : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}

theorem buf_region {i : ℕ} (hi : i < monoRec * frames n) :
    RegionL (Lin ++ [(c0, monoBuf n o rg eP)]) (c0 + i) :=
  ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp, by rw [monoBuf_length]; omega⟩

theorem lin_region {i : ℕ} (h : RegionL Lin i) : RegionL (Lin ++ [(c0, monoBuf n o rg eP)]) i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  exact ⟨q, List.mem_append_left _ hq, h1, h2⟩

/-- **The callees are complete, placed, within their bounds, by trees popping their claims' gaps.** -/
theorem monoKids_complete (fs : FnId → ℕ) (cert : FnId → V → ℕ) (hL : L < 2 ^ 23) (hn : n < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun _ => base)) (hinc : ∀ j < n, mStart o j ≤ o j)
    (hend : mStart o n ≤ L) (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) (d0 d1 : E) :
    KidsDTBR fs cert 23 (monoKids Lin eP rg L n c0 o base d0 d1)
      (fun rd => (monoPss o n).map fun p t => t.pops coreProgram rd = p) (monoBs fs n) := by
  have hn' := split_eq n
  have hc17 : n % claimGroup < claimGroup := Nat.mod_lt _ (by decide)
  have ha23 : bigsOf n < 2 ^ 23 := by simp only [bigsOf]; omega
  have hb23 : groupsOf n < 2 ^ 23 := by simp only [groupsOf]; omega
  have hfr : frames n = bigsOf n + groupsOf n + 1 := rfl
  have hmemK : ∀ rd, MemL rd (Lin ++ [(c0, monoBuf n o rg eP)]) →
      ChildMem rd rg eP L n o cells (fun _ => base) ∧ MonoRecs rd c0 rg eP o (startOf n) (frames n - 1) :=
    fun rd h => ⟨hmem rd (memL_append.mp h).1,
      monoBuf_recs (Da.reads_of_memL (memL_append.mp h).2 (List.mem_singleton_self _))⟩
  have hR2' : ∀ j < n, RegionL (Lin ++ [(c0, monoBuf n o rg eP)]) (rg + o j) := fun j hj => lin_region (hR2 j hj)
  have hR3' : ∀ j < n, ∀ c < claimCells, RegionL (Lin ++ [(c0, monoBuf n o rg eP)]) (eP + claimCells * o j + c) :=
    fun j hj c hc => lin_region (hR3 j hj c hc)
  have hR1 : ∀ c, ∀ M, c0 ≤ c → c + monoRec * M + monoRec ≤ c0 + monoRec * frames n →
      ∀ q ≤ M, ∀ i < monoRec, RegionL (Lin ++ [(c0, monoBuf n o rg eP)]) (c + monoRec * q + i) := by
    intro c M hc hM q hq i hi
    have : monoRec * q ≤ monoRec * M := Nat.mul_le_mul_left _ hq
    rw [show c + monoRec * q + i = c0 + (c - c0 + monoRec * q + i) by omega]
    exact buf_region (by omega)
  -- the last claims
  have htl : ∀ (P : Prop), (P → CompleteAtDTBR fs cert 23 (mbLastF n) (Lin ++ [(c0, monoBuf n o rg eP)])
      [gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)), gen ^ (rg + mStart o (n - n % claimGroup)),
        gen ^ (eP + claimCells * mStart o (n - n % claimGroup)), gen ^ rg, base, gen ^ L] (Returns [d0, d1])
      (fun rd t => t.pops coreProgram rd = gapPops o (n - n % claimGroup) (n % claimGroup)) (fs (mbLastF n))) := by
    intro _ _
    have hf : (if bigsOf n = 0 ∧ groupsOf n = 0 then 1 else 0) < 2 := by split_ifs <;> decide
    rw [mbLastF, lastIdx_eq]
    refine mlast_completeAtBP fs cert (k := n % claimGroup) hc17 hf le_rfl hL (fun rd h => (hmemK rd h).1)
      (fun i hi => hinc _ (by omega)) (by omega) (by rw [show n - n % claimGroup + n % claimGroup = n by omega]; exact hend)
      hR2' hR3' (fun h1 => ⟨_, rfl, ?_⟩) d0 d1
    rw [Nat.add_assoc]
    exact buf_region (by rw [hfr]; simp only [monoRec, fsToken]; omega)
  unfold monoKids monoPss monoBs
  split_ifs with ha hb
  · exact ⟨fun _ => htl True trivial, trivial⟩
  · refine ⟨fun ht => ?_, fun _ => htl True trivial, trivial⟩
    simp only [decide_eq_true_eq] at ht
    exact monoLoop_completeAtBP fs cert mlp_find0 mlp_linked0 mlp_oks.1 cGroup_eq eGroup_eq
      child_claim_list_mono_loop0_iff le_rfl (c := c0) (s0 := 0) (k := 1) (M := groupsOf n) hL (by omega) hb23
      (fun rd h => ⟨(hmemK rd h).1, MonoHon.recs0 (hmemK rd h).2 ha⟩) hinc (by omega)
      (hR1 c0 (groupsOf n) le_rfl (by rw [hfr, ha]; ring_nf; omega)) hR2' hR3'
  · refine ⟨fun ht => ?_, fun ht => ?_, fun _ => htl True trivial, trivial⟩
    · simp only [decide_eq_true_eq] at ht
      exact monoLoop_completeAtBP fs cert mlp_find1 mlp_linked1 mlp_oks.2.1 cBig_eq eBig_eq
        child_claim_list_mono_loop1_iff le_rfl (c := c0) (s0 := 0) (k := 1) (M := bigsOf n) hL (by omega) ha23
        (fun rd h => ⟨(hmemK rd h).1, MonoHon.recs1 (hmemK rd h).2⟩) hinc (by omega)
        (hR1 c0 (bigsOf n) le_rfl (by rw [hfr]; ring_nf; omega)) hR2' hR3'
    · simp only [decide_eq_true_eq] at ht
      exact monoLoop_completeAtBP fs cert mlp_find2 mlp_linked2 mlp_oks.2.2 cGroup_eq eGroup_eq
        child_claim_list_mono_loop2_iff le_rfl (c := c0 + monoRec * bigsOf n) (s0 := claimBig * bigsOf n) (k := 0)
        (M := groupsOf n) hL (by omega) hb23
        (fun rd h => ⟨(hmemK rd h).1, MonoHon.recs2 (hmemK rd h).2⟩) hinc (by omega)
        (hR1 _ (groupsOf n) (by omega) (by rw [hfr]; ring_nf; omega)) hR2' hR3'

end Kids


/-! ## Placed -/

section Placed

theorem mbSelOf_parts (n : ℕ) : (mbSelOf n).all Core.Stmt.flat = true ∧
    (mbSelOf n).filterMap Main.Stmt.addrS = [] ∧ (mbSelOf n).filterMap Main.Stmt.allocSz = mbAlloc ∧
    (mbSelOf n).all B1.noLoadIte = true ∧ (mbSelOf n).all flatND = true ∧ lastDispOk (mbSelOf n) = true := by
  obtain ⟨f0, f1, f2⟩ := mbSel_flat
  obtain ⟨a0, a1, a2⟩ := mbSel_addrs
  obtain ⟨b0, b1, b2⟩ := mbSel_allocs
  obtain ⟨l0, l1, l2⟩ := mbSel_noLoadIte
  obtain ⟨n0, n1, n2⟩ := mbSel_flatND
  obtain ⟨d0, d1, d2⟩ := mbSel_lastDisp
  unfold mbSelOf; split_ifs
  exacts [⟨f0, a0, b0, l0, n0, d0⟩, ⟨f1, a1, b1, l1, n1, d1⟩, ⟨f2, a2, b2, l2, n2, d2⟩]

/-- What the tree's valuation satisfies: the honest words, its calls, its walk, a valuation of `mbRef`'s names
whose first frame's gaps are `gapsW o 0 (gOf n)`. -/
def monoQR (n : ℕ) (o : ℕ → ℕ) (σ : Val) : Prop :=
  monoQ n σ ∧ flatCalls (mbSelOf n) σ = monoCalls n σ ∧
    walk σ (fn% «child_claim_list_mono»).body = .ret ((mbSelOf n).flatMap (flEvs σ))
      [.n (val% «child_claim_list_mono» "s7#0"), .n (val% «child_claim_list_mono» "s7#0[1]")] ∧
    ∃ ρ : MbName → E, σ = mbMap.sig ρ ∧ ∀ br j, ρ (.gap br j) = (gapsW o 0 (gOf n)).getD j 0

theorem gapPops_gaps {o : ℕ → ℕ} {G : ℕ} {ρ : MbName → E} {br : ℕ}
    (hg : ∀ j, ρ (.gap br j) = (gapsW o 0 G).getD j 0) :
    (List.range G).map (fun j => ("child_claim_gap", [ρ (.gap br j)])) = gapPops o 0 G := by
  unfold gapPops
  refine List.map_congr_left fun j hj => ?_
  rw [hg, gapsW_getD (List.mem_range.mp hj)]

theorem range_flat2 (ks : List (List Pop)) :
    ((List.range 2).map fun i => ks.getD i []).flatten = ks.getD 0 [] ++ ks.getD 1 [] := by
  simp [List.range_succ]

theorem range_flat3 (ks : List (List Pop)) :
    ((List.range 3).map fun i => ks.getD i []).flatten = ks.getD 0 [] ++ ks.getD 1 [] ++ ks.getD 2 [] := by
  simp [List.range_succ]

theorem gapPops_cat {o : ℕ → ℕ} {s s' A B : ℕ} (h : s' = s + A) :
    gapPops o s A ++ gapPops o s' B = gapPops o s (A + B) := by
  subst h; exact gapPops_append o s A B

theorem loadHolds_eq {rd : Reader} {p : E} {off : ℕ} {v w : E} (h1 : LoadHolds rd p off v)
    (h2 : LoadHolds rd p off w) : v = w :=
  Option.some.inj (h1.2.symm.trans h2.2)

/-- **`child_claim_list_mono_completeAtTB` by a tree satisfying `Every Q`**, `Q` holding at the node and its callees'
trees satisfying it (`hK`). -/
theorem child_claim_list_mono_completeAtTBQ (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout}
    {eP rg L n : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn0 : 0 < n) (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun _ => base))
    (hinc : ∀ j < n, mStart o j ≤ o j) (hend : mStart o n ≤ L) (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) (d0 d1 : E)
    {Q : Reader → FnId → Val → Prop} (hQf : ∀ rd σ, Q rd fn_idx% «child_claim_list_mono» σ)
    (hK : ∀ c0, KidsDTBR fs cert 23 (monoKids Lin eP rg L n c0 o base d0 d1)
      (fun rd => (monoPss o n).map fun p t => t.pops coreProgram rd = p ∧ t.Every (Q rd)) (monoBs fs n)) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_mono» Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1])
      (fun rd t => (monoHonest n t ∧ t.pops coreProgram rd = gapPops o 0 n) ∧ t.Every (Q rd)) (monoB fs n) := by
  have hn' := split_eq n
  have hc17 : n % claimGroup < claimGroup := Nat.mod_lt _ (by decide)
  have ha23 : bigsOf n < 2 ^ 23 := by simp only [bigsOf]; omega
  have hb23 : groupsOf n < 2 ^ 23 := by simp only [groupsOf]; omega
  have hfr : frames n = bigsOf n + groupsOf n + 1 := rfl
  obtain ⟨hst, haddrs, hall, hnl, hND, hLD⟩ := mbSelOf_parts n
  have hbufL : ∀ c0, bufL c0 [monoRec * frames n] [monoBuf n o rg eP] = [(c0, monoBuf n o rg eP)] := fun _ => rfl
  have hKB : ∀ c0, kidsBoundL fs (monoKids Lin eP rg L n c0 o base d0 d1) (monoBs fs n) =
      kidsBoundL fs (monoKids Lin eP rg L n 0 o base d0 d1) (monoBs fs n) := by
    intro c0; unfold monoKids; split_ifs <;> rfl
  have key := completeAt_selDTBRR (fs := fs) (cert := cert) mb_find mb_not_loop 23 Lin
    [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] [d0, d1]
    (pre := mbSelOf n)
    (vs := [.n (val% «child_claim_list_mono» "s7#0"), .n (val% «child_claim_list_mono» "s7#0[1]")]) hst haddrs
    [monoRec * frames n] (fun _ => [monoBuf n o rg eP]) (fun _ => by simp [monoBuf_length])
    (fun fp => monoKids Lin eP rg L n (fp + fs fn_idx% «child_claim_list_mono») o base d0 d1)
    (fun _ σ => monoQR n o σ)
    (fun rd => (monoPss o n).map fun p t => t.pops coreProgram rd = p ∧ t.Every (Q rd)) (monoBs fs n)
    (kidsBoundL fs (monoKids Lin eP rg L n 0 o base d0 d1) (monoBs fs n))
    (fun fp => hK _) (fun fp => (hKB _).le)
    (fun fp rd => by unfold monoKids monoPss; split_ifs <;> simp)
    (fun fp k hk _ i hi => by
      rw [monoKids_lin k hk] at hi
      obtain ⟨q, hq, h⟩ := hi
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl ⟨q, hq, h⟩
      · exact Or.inr ⟨q, by rw [hbufL]; exact hq, h⟩)
    (fun fp rd hB hLin k hk => by
      rw [monoKids_lin k hk]; exact memL_append.mpr ⟨hLin, by rwa [hbufL] at hB⟩)
    ?_
  · refine key.monoV (by rw [mono_kidsBound]) fun rd t rets hv hT => ?_
    obtain ⟨σ, ks, rfl, ⟨hQ, hcalls, hwalk, ρ, hσ, hg⟩, hcs, hlen, hkT⟩ := hT
    have hpl : (monoPss o n).length ≤ 3 := by unfold monoPss; split_ifs <;> simp
    have hk0 : Tree.KidsValid coreProgram rd σ (monoCalls n σ) ks := by
      obtain ⟨fn0, hf0, -, es0, vs0, hw0, -, -, hk0⟩ := hv
      rw [mb_find, Option.some.injEq] at hf0
      subst hf0
      rwa [hcs _ es0 vs0 mb_find hw0, hcalls] at hk0
    refine ⟨⟨⟨σ, ks, rfl, hQ, fun fn es vs hf hw => (hcs fn es vs hf hw).trans hcalls,
      by rw [← hcalls]; exact hlen.trans (by simp only [List.length_map]; exact hpl), kidsT_all fun T hT t => ?_⟩, ?_⟩,
      Tree.every_node.mpr ⟨hQf rd σ, everyKids_of_kidsT_and _ _ ks hk0 (by rw [hcalls] at hkT; exact hkT)
        (by rw [← hcalls]; exact hlen.trans (by simp))⟩⟩
    · simp only [monoTs, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl <;> trivial
    obtain ⟨fn', hf', -, es, vs, hw, -, -, hkv⟩ := hv
    rw [mb_find, Option.some.injEq] at hf'
    subst hf'
    rw [hwalk, Out.ret.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    rw [Tree.pops_node mb_find hwalk, splice_flatND _ hND]
    have hc : calls ((mbSelOf n).flatMap (flEvs σ)) = monoCalls n σ := by
      rw [(B1.flat_parts σ _ hst).2.2.2.1]; exact hcalls
    rw [hc] at hkv
    rw [hcalls] at hkT
    have hok : KidsPopsOk (monoCalls n σ) (monoPss o n) := by
      unfold monoCalls monoPss monoLast
      split_ifs with ha hb
      · exact ⟨fun h => absurd h (by simp), trivial⟩
      · refine ⟨fun h => ?_, fun h => absurd h (by simp), trivial⟩
        simp only [decide_eq_false_iff_not, not_not] at h
        rw [h]; rfl
      · refine ⟨fun h => ?_, fun h => ?_, fun h => absurd h (by simp), trivial⟩
        · simp only [decide_eq_false_iff_not, not_not] at h
          rw [h]; rfl
        · simp only [decide_eq_false_iff_not, not_not] at h
          rw [h]; rfl
    rw [popsKids_of_kidsT hkv (kidsT_map_left hkT) hok]
    subst hσ
    obtain ⟨p0, p1, p2⟩ := mbSel_pops
    unfold mbSelOf monoPss
    split_ifs with ha hb
    · rw [p0]
      simp only [spliceS, List.headD_cons, List.append_nil]
      have e : n % claimGroup = n := by rw [ha, hb] at hn'; simp only [claimGroup, claimBig] at hn' ⊢; omega
      rw [e, Nat.sub_self]
    · have hg' : ∀ j, ρ (.gap 0 j) = (gapsW o 0 claimGroup).getD j 0 := fun j => by
        rw [hg, gOf, ite_eq_left ha]
      rw [hintSkelB_spliceS p1, gapPops_gaps hg', range_flat2]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have e1 := gapPops_cat (o := o) (s := 0) (A := claimGroup) (s' := 0 + claimGroup * 1)
        (B := claimGroup * (groupsOf n - 1)) (by omega)
      have e2 := gapPops_cat (o := o) (s := 0) (A := claimGroup + claimGroup * (groupsOf n - 1))
        (s' := n - n % claimGroup) (B := n % claimGroup) (by rw [ha] at hn'; simp only [claimGroup] at hn' ⊢; omega)
      rw [← List.append_assoc, e1, e2, show claimGroup + claimGroup * (groupsOf n - 1) + n % claimGroup = n by
        rw [ha] at hn'; simp only [claimGroup, claimBig] at hn' ⊢; omega]
    · have hg' : ∀ j, ρ (.gap 1 j) = (gapsW o 0 claimBig).getD j 0 := fun j => by
        rw [hg, gOf, ite_eq_right ha]
      rw [hintSkelB_spliceS p2, gapPops_gaps hg', range_flat3]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have e1 := gapPops_cat (o := o) (s := 0) (A := claimBig) (s' := 0 + claimBig * 1)
        (B := claimBig * (bigsOf n - 1)) (by omega)
      have e2 := gapPops_cat (o := o) (s := 0) (A := claimBig + claimBig * (bigsOf n - 1))
        (s' := claimBig * bigsOf n + claimGroup * 0) (B := claimGroup * (groupsOf n - 0))
        (by simp only [claimBig, claimGroup]; omega)
      have e3 := gapPops_cat (o := o) (s := 0) (A := claimBig + claimBig * (bigsOf n - 1) + claimGroup * (groupsOf n - 0))
        (s' := n - n % claimGroup) (B := n % claimGroup) (by simp only [claimBig, claimGroup] at hn' ⊢; omega)
      simp only [List.append_assoc]
      rw [← List.append_assoc, e1, ← List.append_assoc, e2, e3, show claimBig + claimBig * (bigsOf n - 1) +
        claimGroup * (groupsOf n - 0) + n % claimGroup = n by simp only [claimBig, claimGroup] at hn' ⊢; omega]
  · intro fp outs ho rd hlow hB hLin
    set c0 := fp + fs fn_idx% «child_claim_list_mono» with hc0
    rw [hbufL] at hB ⊢
    have hz := Da.reads_of_memL hB (List.mem_singleton_self _)
    have hH : MonoHon rd rg eP L n c0 o cells base := ⟨hlow, hmem rd hLin, monoBuf_recs hz, hn0, hn, hL, hinc, hend⟩
    obtain ⟨tb, tg, lc, le, cs, gt, run, out, hsatC, hlcle⟩ := mbRef_bwdAt (hH.bodyAt d0 d1) hH.walkAt
    set ρ := mbRho (gen ^ eP) (gen ^ rg) base (gen ^ L) (gen ^ bigsOf n) (gen ^ groupsOf n) (gen ^ (n % claimGroup))
      (gen ^ c0) tb tg lc le d0 d1 (gapsW o 0 (gOf n)) cs gt run out with hρ
    have hsat := (Cmd.satListC_iff _ (mb_callsOk rd)).mp hsatC
    obtain ⟨hp, hpos, hh⟩ := Map.checkC_bwd_at (kret := fun r => r = [d0, d1]) mb_linked mb_owners hsat rfl
      (mb_callsOk rd)
    obtain ⟨m5, mmid, mlast, mC, mC2, m162, m163, m1161, m1162, m1164, m1165⟩ := mbσ ρ
    set σ := mbMap.sig ρ with hσ
    -- the arguments
    have hp' := hp
    simp only [mb_params, mbRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp'
    obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hp'
    have v0 : σ (.n (val% «child_claim_list_mono» "entries_ptr")) = gen ^ eP := s0
    have v1 : σ (.n (val% «child_claim_list_mono» "region")) = gen ^ rg := s1
    have v2 : σ (.n (val% «child_claim_list_mono» "base")) = base := s2
    have v3 : σ (.n (val% «child_claim_list_mono» "limit_g")) = gen ^ L := s3
    have v4 : σ (.n (val% «child_claim_list_mono» "bigs")) = gen ^ bigsOf n := s4
    have v5' : σ (.n (val% «child_claim_list_mono» "groups")) = gen ^ groupsOf n := s5
    have v6 : σ mbR = gen ^ (n % claimGroup) := s6
    -- the names the calls return into
    have own : ∀ k x, (k, x) ∈ mbOwners → σ (.n k) = ρ x := fun k x h => hpos (k, x) h
    have o_chain : σ (.n (val% «child_claim_list_mono» "chain")) = gen ^ c0 := own _ .chain List.mem_cons_self
    have hlast : gen ^ c0 * (gen ^ bigsOf n) ^ monoRec * (gen ^ groupsOf n) ^ monoRec =
        gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    have vlast : σ (.n (val% «child_claim_list_mono» "last")) = gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)) := by
      rw [mlast, mbLast_eval]; exact hlast
    have vmid : σ (.n (val% «child_claim_list_mono» "mid")) = gen ^ (c0 + monoRec * bigsOf n) := by
      rw [mmid, mbMid_eval]; show gen ^ c0 * (gen ^ bigsOf n) ^ monoRec = _
      rw [← pow_mul, ← pow_add, Nat.mul_comm (bigsOf n)]
    have hx : ρ .b * ρ .g * word 2 0 = gen ^ frames n := by
      show gen ^ bigsOf n * gen ^ groupsOf n * word 2 0 = _
      rw [word_gen, ← pow_add, ← pow_succ]; rfl
    have v5 : σ (.n (val% «child_claim_list_mono» "chain~5")) = gen ^ (monoRec * frames n) := by
      rw [m5, hx]; simp only [← pow_add]; congr 1; simp only [monoRec]; ring
    have hL64 : monoRec * frames n < 2 ^ 64 - 1 := by rw [hfr]; simp only [monoRec]; omega
    have hC : σ mbC = 0 ↔ bigsOf n = 0 := by
      rw [mC]; show gen ^ bigsOf n + word 1 0 = 0 ↔ _; rw [word_one]; exact gen_add_one_eq_zero (by omega)
    have hC2 : σ mbC2 = 0 ↔ groupsOf n = 0 := by
      rw [mC2]; show gen ^ groupsOf n + word 1 0 = 0 ↔ _; rw [word_one]; exact gen_add_one_eq_zero (by omega)
    have g1 : ∀ b, b < 2 ^ 64 - 1 → (word 2 0 + gen ^ b = 0 ↔ b = 1) := fun b hb => by
      have := MonoHon.gen_add_eq_zero (a := 1) (b := b) (by norm_num) hb
      rw [pow_one] at this; rw [word_gen, this]; exact eq_comm
    have g0 : ∀ b, b < 2 ^ 64 - 1 → (word 1 0 + gen ^ b = 0 ↔ b = 0) := fun b hb => by
      have := MonoHon.gen_add_eq_zero (a := 0) (b := b) (by norm_num) hb
      rw [pow_zero] at this; rw [word_one, this]; exact eq_comm
    have t162 : decide (σ (.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#1")) ≠ 0) = decide (groupsOf n ≠ 1) := by
      rw [m162]; show decide (word 2 0 + gen ^ groupsOf n ≠ 0) = _; simp only [Ne, g1 (groupsOf n) (by omega)]
    have t1161 : decide (σ (.n (val% «child_claim_list_mono» "s4.t.s2#1")) ≠ 0) = decide (bigsOf n ≠ 1) := by
      rw [m1161]; show decide (word 2 0 + gen ^ bigsOf n ≠ 0) = _; simp only [Ne, g1 (bigsOf n) (by omega)]
    have t1164 : decide (σ (.n (val% «child_claim_list_mono» "s4.t.s3#1")) ≠ 0) = decide (groupsOf n ≠ 0) := by
      rw [m1164]; show decide (word 1 0 + gen ^ groupsOf n ≠ 0) = _; simp only [Ne, g0 (groupsOf n) (by omega)]
    -- the last record's slot and entry
    have hlc : ¬(bigsOf n = 0 ∧ groupsOf n = 0) → lc = gen ^ (rg + mStart o (n - n % claimGroup)) ∧
        le = gen ^ (eP + claimCells * mStart o (n - n % claimGroup)) := by
      intro hne
      obtain ⟨l1, l2⟩ := hlcle fun e => hne ⟨(gen_add_one_eq_zero (by omega)).mp e.1,
        (gen_add_one_eq_zero (by omega)).mp e.2⟩
      obtain ⟨r1, r2, -⟩ := hH.lastRec
      rw [hlast] at l1 l2
      exact ⟨loadHolds_eq l1 r1, loadHolds_eq l2 r2⟩
    -- the calls
    have hdisp : ∀ f, f < 2 → (mlSlice f).getD (logG (σ mbR)) 0 = mlNames.getD (17 * f + n % claimGroup) 0 :=
      fun f _ => by rw [v6, logG_gen_pow (by simp only [claimGroup] at hc17; omega), mlSlice_getD hc17]
    have hlastF : mlNames[lastIdx n]! = mbLastF n := by
      rw [mbLastF, mlNames_getElem! _ (by rw [lastIdx_eq]; split_ifs <;> simp only [claimGroup] at hc17 ⊢ <;> omega)]
    have hfc : flatCalls (mbSelOf n) σ = monoCalls n σ := by
      unfold flatCalls
      rw [callSF_lastDisp _ hLD]
      unfold mbSelOf monoCalls monoLast
      split_ifs with ha hb
      · rw [mbSel_calls0, mbSel_disp0, hlastF, mbLastF, lastIdx_eq, ite_eq_left ⟨ha, hb⟩]
        simp only [List.nil_append, List.map_cons, List.map_nil, Main.mkCall, hdisp 1 (by decide)]
      · rw [mbSel_calls1, mbSel_disp1, hlastF, mbLastF, lastIdx_eq, ite_eq_right fun e => hb e.2]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Main.mkCall, t162,
          hdisp 0 (by decide)]
      · rw [mbSel_calls2, mbSel_disp2, hlastF, mbLastF, lastIdx_eq, ite_eq_right fun e => ha e.1]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Main.mkCall, t1161, t1164,
          hdisp 0 (by decide)]
    have hw : walk σ (fn% «child_claim_list_mono»).body = .ret ((mbSelOf n).flatMap (flEvs σ))
        [.n (val% «child_claim_list_mono» "s7#0"), .n (val% «child_claim_list_mono» "s7#0[1]")] := by
      rw [mb_walk hc17 v6]; unfold mbSelOf; simp only [hC, hC2]
    have hm0 : mStart o 0 = 0 := by simp [mStart]
    have hbuf : ∀ i < monoRec * frames n, RegionL [(c0, monoBuf n o rg eP)] (c0 + i) := fun i hi =>
      ⟨_, List.mem_singleton_self _, by simp, by rw [monoBuf_length]; omega⟩
    -- the loads of a first frame of `G` claims in branch `br`
    have hplace : ∀ br G, (∀ j, ρ (.gap br j) = (gapsW o 0 G).getD j 0) → G ≤ n → bigsOf n + groupsOf n ≠ 0 →
        ∀ e ∈ mbLoads br G, ∃ i, (e.1.eval ρ).limb 0 * addressOfIndex e.2 = addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL [(c0, monoBuf n o rg eP)] i) := by
      intro br G hg hG hab e he
      have hinc' : ∀ i < G, mStart o (0 + i) ≤ o (0 + i) := fun i hi => hinc _ (by omega)
      have h2 : monoRec * 2 ≤ monoRec * frames n := Nat.mul_le_mul_left _ (by rw [hfr]; omega)
      simp only [mbLoads, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map,
        List.not_mem_nil, or_false] at he
      rcases he with ⟨j, hj, rfl | ⟨cc, hcc, rfl⟩⟩ | (rfl | rfl | rfl | rfl | rfl)
      · obtain ⟨x, hx, hxe⟩ := covW_gapsW hinc' rg (j + 1) hj
        rw [hm0, Nat.add_zero] at hx
        rw [Nat.zero_add, mStart_succ] at hxe
        refine ⟨x + j, ?_, Or.inl ?_⟩
        · rw [mbCov_eval ρ br _ hg]
          show (covW (gen ^ rg) _ (j + 1)).limb 0 * _ = _
          rw [hx, Da.limb0_gen_pow_mul]
        · rw [show x + j = rg + o j by omega]; exact hR2 j (by omega)
      · obtain ⟨y, hy, hye⟩ := entW_gapsW hinc' eP (j + 1) hj
        rw [hm0, Nat.mul_zero, Nat.add_zero] at hy
        rw [Nat.zero_add, mStart_succ] at hye
        refine ⟨y + (claimCells * j + cc), ?_, Or.inl ?_⟩
        · rw [mbEnt_eval ρ br _ hg]
          show (entW (gen ^ eP) _ (j + 1)).limb 0 * _ = _
          rw [hy, Da.limb0_gen_pow_mul]
        · rw [show y + (claimCells * j + cc) = eP + claimCells * o j + cc by
            simp only [claimCells] at hye hcc ⊢; omega]
          exact hR3 j (by omega) cc hcc
      · refine ⟨c0 + (monoRec + keccakState), by show (gen ^ c0).limb 0 * _ = _; rw [Da.limb0_gen_pow_mul],
          Or.inr (hbuf _ (by simp only [monoRec, keccakState] at h2 ⊢; omega))⟩
      · refine ⟨c0 + (monoRec + keccakState + 1), by show (gen ^ c0).limb 0 * _ = _; rw [Da.limb0_gen_pow_mul],
          Or.inr (hbuf _ (by simp only [monoRec, keccakState] at h2 ⊢; omega))⟩
      · refine ⟨c0 + (monoRec + fsToken), by show (gen ^ c0).limb 0 * _ = _; rw [Da.limb0_gen_pow_mul],
          Or.inr (hbuf _ (by simp only [monoRec, fsToken] at h2 ⊢; omega))⟩
      · refine ⟨c0 + (monoRec * (bigsOf n + groupsOf n) + keccakState), ?_, Or.inr (hbuf _ ?_)⟩
        · rw [mbLast_eval]
          show (gen ^ c0 * (gen ^ bigsOf n) ^ monoRec * (gen ^ groupsOf n) ^ monoRec).limb 0 * _ = _
          rw [hlast, Da.limb0_gen_pow_mul, Nat.add_assoc]
        · rw [hfr]; simp only [monoRec, keccakState]; omega
      · refine ⟨c0 + (monoRec * (bigsOf n + groupsOf n) + (keccakState + 1)), ?_, Or.inr (hbuf _ ?_)⟩
        · rw [mbLast_eval]
          show (gen ^ c0 * (gen ^ bigsOf n) ^ monoRec * (gen ^ groupsOf n) ^ monoRec).limb 0 * _ = _
          rw [hlast, Da.limb0_gen_pow_mul, Nat.add_assoc]
        · rw [hfr]; simp only [monoRec, keccakState]; omega
    have o164 : σ (.n (val% «child_claim_list_mono» "s4.e.s0.t.s3#0")) = lc := own _ (.lc 1) (by decide)
    have o165 : σ (.n (val% «child_claim_list_mono» "s4.e.s0.t.s4#0")) = le := own _ (.le 1) (by decide)
    have o1166 : σ (.n (val% «child_claim_list_mono» "s4.t.s4#0")) = lc := own _ (.lc 2) (by decide)
    have o1167 : σ (.n (val% «child_claim_list_mono» "s4.t.s5#0")) = le := own _ (.le 2) (by decide)
    have r0 : σ (.n (val% «child_claim_list_mono» "d0@1")) = d0 := own _ (.res 0 0) (by decide)
    have r0' : σ (.n (val% «child_claim_list_mono» "d1@1")) = d1 := own _ (.res 0 1) (by decide)
    have r1 : σ (.n (val% «child_claim_list_mono» "d0@2")) = d0 := own _ (.res 1 0) (by decide)
    have r1' : σ (.n (val% «child_claim_list_mono» "d1@2")) = d1 := own _ (.res 1 1) (by decide)
    have r2 : σ (.n (val% «child_claim_list_mono» "d0@3")) = d0 := own _ (.res 2 0) (by decide)
    have r2' : σ (.n (val% «child_claim_list_mono» "d1@3")) = d1 := own _ (.res 2 1) (by decide)
    refine ⟨σ, hp.trans rfl, hw, hh, ?_, ?_, ?_, ?_, ⟨v4, v5', v6, v5, fun _ => ⟨by rw [m1162, word_gen],
      by rw [m1165, word_one]⟩, fun _ => by rw [m163, word_gen]⟩, hfc, hw, ρ, rfl, fun _ _ => rfl⟩
    · rw [hall]; simp only [mbAlloc, List.map_cons, List.map_nil, Sum.elim_inr, v5, logG_gen_pow hL64]
    · rw [hall]; simp [mbAlloc, o_chain, gen_pow_eq_ofK, bases]
    · rw [hfc]
      dsimp only [monoKids] at ho ⊢
      unfold monoCalls monoLast
      split_ifs at ho ⊢ with ha hb
      · match outs, ho with
        | [o1], ⟨h1, _⟩ =>
          obtain ⟨h1, -⟩ := h1 rfl
          have hnc : n - n % claimGroup = 0 := by
            rw [ha, hb] at hn'; simp only [claimGroup, claimBig] at hn' ⊢; omega
          refine ⟨hlastF, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
          · simp only [List.map_cons, List.map_nil, vlast, v1, v0, v2, v3, hnc, hm0, Nat.add_zero, Nat.mul_zero]
          · rw [h1, List.map_cons, List.map_singleton, r0, r0']
      · match outs, ho with
        | [o1, o2], ⟨h1, h2, _⟩ =>
          obtain ⟨h2, -⟩ := h2 rfl
          obtain ⟨lcv, lev⟩ := hlc fun e => hb e.2
          refine ⟨rfl, rfl, fun ht => ⟨?_, by rw [(h1 ht).1]; rfl⟩, hlastF, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
          · simp only [List.map_cons, List.map_nil, m163, v5', o_chain, v2, word_gen, pow_one]
          · simp only [List.map_cons, List.map_nil, vlast, o164, o165, v1, v2, v3, lcv, lev]
          · rw [h2, List.map_cons, List.map_singleton, r1, r1']
      · match outs, ho with
        | [o1, o2, o3], ⟨h1, h2, h3, _⟩ =>
          obtain ⟨h3, -⟩ := h3 rfl
          obtain ⟨lcv, lev⟩ := hlc fun e => ha e.1
          refine ⟨rfl, rfl, fun ht => ⟨?_, by rw [(h1 ht).1]; rfl⟩, rfl, rfl, fun ht => ⟨?_, by rw [(h2 ht).1]; rfl⟩,
            hlastF, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
          · simp only [List.map_cons, List.map_nil, m1162, v4, o_chain, v2, word_gen, pow_one]
          · simp only [List.map_cons, List.map_nil, m1165, v5', vmid, v2, word_one, pow_zero]
          · simp only [List.map_cons, List.map_nil, vlast, o1166, o1167, v1, v2, v3, lcv, lev]
          · rw [h3, List.map_cons, List.map_singleton, r2, r2']
    · rw [B1.flatMap_loadsEv σ _ hnl]
      intro q hq
      obtain ⟨l0, l1, l2⟩ := mbSel_loads
      unfold mbSelOf at hq
      split_ifs at hq with ha hb
      · rw [l0] at hq; simp at hq
      · obtain ⟨e, he, h1, h2⟩ := mapLoadsOk_mem l1 ρ q hq
        have h1' : σ q.1 = e.1.eval ρ := h1
        rw [h1', h2]
        exact hplace 0 claimGroup (fun j => by show (gapsW o 0 (gOf n)).getD j 0 = _; rw [gOf, ite_eq_left ha])
          (by rw [ha] at hn'; simp only [claimGroup, claimBig] at hn' ⊢; omega) (by omega) e he
      · obtain ⟨e, he, h1, h2⟩ := mapLoadsOk_mem l2 ρ q hq
        have h1' : σ q.1 = e.1.eval ρ := h1
        rw [h1', h2]
        exact hplace 1 claimBig (fun j => by show (gapsW o 0 (gOf n)).getD j 0 = _; rw [gOf, ite_eq_right ha])
          (by simp only [claimGroup, claimBig] at hn' ⊢; omega) (by omega) e he

/-- **`child_claim_list_mono` is complete, placed, by a tree of honest shape popping its claims' gaps, within
`monoB`**: `0 < n < 2^23` claims of a child's list held by the caller's words at increasing slots `o j` below `L`
(`ChildMem`, marks `base`), their slots and cells among the caller's words, any digest `[d0, d1]` (a free
reader). -/
theorem child_claim_list_mono_completeAtTB (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout}
    {eP rg L n : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn0 : 0 < n) (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun _ => base))
    (hinc : ∀ j < n, mStart o j ≤ o j) (hend : mStart o n ≤ L) (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) (d0 d1 : E) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_mono» Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1]) (fun rd t => monoHonest n t ∧ t.pops coreProgram rd = gapPops o 0 n) (monoB fs n) :=
  (child_claim_list_mono_completeAtTBQ fs cert hn0 hn hL hmem hinc hend hR2 hR3 d0 d1 (Q := fun _ _ _ => True)
    (fun _ _ => trivial) fun _ => kidsDTBR_monoV _ _ _ _ (monoKids_complete fs cert hL hn hmem hinc hend hR2 hR3 d0 d1)
      fun i _ _ _ _ t _ _ _ _ _ _ _ h => getD_map_imp (fun _ hp => ⟨hp, Tree.every_true t⟩) i h).mono le_rfl
    fun _ _ h => h.1

end Placed

end
end LeanVM.Guest.B1.Digest
