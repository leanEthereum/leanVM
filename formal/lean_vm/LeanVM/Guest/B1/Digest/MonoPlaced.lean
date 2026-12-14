/-
  LeanVM.Guest.B1.Digest.MonoPlaced

  `child_claim_list_mono` complete, placed, by a tree of honest shape (`monoHonest`) popping its claims' gaps,
  within `monoB`, on a memory holding a child's claims.
-/

module

public import LeanVM.Guest.B1.Digest.MonoSel
public import LeanVM.Guest.B1.Digest.MonoHonest
public import LeanVM.Guest.B1.Digest.MonoLastPlaced
public import LeanVM.Guest.B1.Digest.ListWords
public import LeanVM.Guest.B1.Digest.AnyPlaced
public import LeanVM.Guest.B1.Digest.MonoLoopPlaced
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
buffer (`monoBuf`), the reference function's meaning holds with the list's digest (`MonoHon.bodyAt`); the map's
valuation of it runs the straight body, its callees the loops (`MonoLoopPlaced`) and the last claims
(`MonoLastPlaced`), each popping its claims' gaps, so the tree pops `gapPops o 0 n`
(`child_claim_list_mono_completeAtTB`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Ref LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs LowDef Kid KidsDTBR kidsBoundL CompleteAtDTBR Returns flatCalls bufL OutsOk CallsMatch)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append spliceS)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## The callees, their pops and bounds -/

/-- The last claims' callee on `n` claims. -/
noncomputable def mbLastF (n : ℕ) : FnId := mlNames.getD (lastIdx n) 0

theorem mlNames_getElem! : ∀ i < 17, mlNames[i]! = mlNames.getD i 0 := by decide +kernel

/-- `child_claim_list_mono`'s callees on `n` claims, its honest chain buffer at `g^c0`, its digest `[d0, d1]`: each
reads the caller's words and the buffer. -/
noncomputable def monoKids (Lin : Layout) (eP rg L n c0 : ℕ) (o : ℕ → ℕ) (cells : List E) (base d0 d1 : E) :
    List Kid :=
  let L' := Lin ++ [(c0, monoBuf n o rg eP cells)]
  [⟨fn_idx% «child_claim_list_mono_loop0», decide (bigsOf n ≠ 0), [gen ^ 0, gen ^ bigsOf n, gen ^ c0, base], L',
      Returns []⟩,
    ⟨fn_idx% «child_claim_list_mono_loop1», decide (groupsOf n ≠ 0),
      [gen ^ 0, gen ^ groupsOf n, gen ^ (c0 + monoRec * bigsOf n), base], L', Returns []⟩,
    ⟨mbLastF n, true, [gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)), gen ^ rg, base, gen ^ L], L',
      Returns [d0, d1]⟩]

/-- The callees' pops: their claims' gaps. -/
noncomputable def monoPss (o : ℕ → ℕ) (n : ℕ) : List (List Pop) :=
  [gapPops o 0 (claimBig * bigsOf n), gapPops o (claimBig * bigsOf n) (claimGroup * groupsOf n),
    gapPops o (claimBig * bigsOf n + claimGroup * groupsOf n) (n % claimGroup)]

/-- The callees' bounds. -/
noncomputable def monoBs (fs : FnId → ℕ) (n : ℕ) : List ℕ :=
  [walkLoopB fs fn_idx% «child_claim_list_mono_loop0» (bigsOf n),
    walkLoopB fs fn_idx% «child_claim_list_mono_loop1» (groupsOf n), fs (mbLastF n)]

theorem mono_kidsBound (fs : FnId → ℕ) (Lin : Layout) (eP rg L n c0 : ℕ) (o : ℕ → ℕ) (cells : List E)
    (base d0 d1 : E) :
    fs fn_idx% «child_claim_list_mono» + [monoRec * frames n].sum +
      kidsBoundL fs (monoKids Lin eP rg L n c0 o cells base d0 d1) (monoBs fs n) = monoB fs n := by
  unfold monoKids monoBs monoB walkB mbLastF walkLoopB
  by_cases ha : bigsOf n = 0 <;> by_cases hb : groupsOf n = 0 <;> simp [kidsBoundL, ha, hb]

theorem monoKids_lin {Lin : Layout} {eP rg L n c0 : ℕ} {o : ℕ → ℕ} {cells : List E} {base d0 d1 : E} :
    ∀ k ∈ monoKids Lin eP rg L n c0 o cells base d0 d1, k.Lin = Lin ++ [(c0, monoBuf n o rg eP cells)] := by
  simp [monoKids]

section Kids

variable {Lin : Layout} {eP rg L n c0 : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}

theorem buf_region {i : ℕ} (hi : i < monoRec * frames n) :
    RegionL (Lin ++ [(c0, monoBuf n o rg eP cells)]) (c0 + i) :=
  ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Nat.le_add_right _ _, by rw [monoBuf_length]; omega⟩

theorem lin_region {i : ℕ} (h : RegionL Lin i) : RegionL (Lin ++ [(c0, monoBuf n o rg eP cells)]) i := by
  obtain ⟨q, hq, h⟩ := h
  exact ⟨q, List.mem_append_left _ hq, h⟩

/-- **The callees are complete** within their bounds, by trees popping their claims' gaps. -/
theorem monoKids_complete (fs : FnId → ℕ) (cert : FnId → V → ℕ) (hL : L < 2 ^ 23) (hn : n < 2 ^ 23)
    (hl : cells.length = claimCells * n) (hcan : CellsCanonical cells n)
    (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun _ => base))
    (hinc : ∀ j < n, mStart o j ≤ o j) (hend : mStart o n ≤ L) (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    KidsDTBR fs cert 23 (monoKids Lin eP rg L n c0 o cells base d0 d1)
      (fun rd => (monoPss o n).map fun p t => t.pops coreProgram rd = p) (monoBs fs n) := by
  set a := bigsOf n with ha
  set b := groupsOf n with hb
  set r := n % claimGroup with hr
  have hn' : n = claimBig * a + claimGroup * b + r := split_eq n
  have hr17 : r < claimGroup := by simp only [hr, claimGroup]; omega
  have hb8 : b < 8 := by simp only [hb, groupsOf]; omega
  have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
  have hfr : frames n = a + b + 1 := rfl
  have hrecs : ∀ rd, MemL rd (Lin ++ [(c0, monoBuf n o rg eP cells)]) →
      MonoRecs rd c0 rg eP o cells (startOf n) (recBlocks (bigsOf n)) (frames n - 1) := fun rd h =>
    monoBuf_recs (Da.reads_of_memL (memL_append.mp h).2 (List.mem_singleton_self _))
  have hcm : ∀ rd, MemL rd (Lin ++ [(c0, monoBuf n o rg eP cells)]) →
      ChildMem rd rg eP L n o cells (fun _ => base) := fun rd h => hmem rd (memL_append.mp h).1
  refine ⟨fun ht => ?_, fun ht => ?_, fun _ => ?_, trivial⟩
  · simp only [decide_eq_true_eq] at ht
    have := monoLoop_completeAtBP (fs := fs) (cert := cert) (κ := 23) mlp_find0 mlp_linked0 mlp_oks.1 cBig_eq eBig_eq
      child_claim_list_mono_loop0_iff (by decide) (by decide) le_rfl (Lin := Lin ++ [(c0, monoBuf n o rg eP cells)])
      (base := base) (c := c0) (rg := rg) (eP := eP) (L := L) (n := n) (s0 := 0) (b0 := 0) (M := a) (o := o)
      (cells := cells) hL (by omega) (by omega) (by decide)
      (fun rd h => ⟨hcm rd h, MonoHon.recs0 (hrecs rd h)⟩) hinc (by omega)
      (by rw [hl]; exact Nat.mul_le_mul_left _ (by omega)) hcan hcs
      (fun q hq i hi => by
        have := buf_region (Lin := Lin) (c0 := c0) (o := o) (rg := rg) (eP := eP) (cells := cells) (n := n)
          (i := monoRec * q + i) (by
            have := Nat.mul_le_mul_left monoRec hq; rw [hfr]; simp only [monoRec] at hi this ⊢; omega)
        rwa [← Nat.add_assoc] at this)
      (fun j hj => lin_region (hR2 j hj)) (fun j hj c hc => lin_region (hR3 j hj c hc))
    exact this
  · simp only [decide_eq_true_eq] at ht
    have := monoLoop_completeAtBP (fs := fs) (cert := cert) (κ := 23) mlp_find1 mlp_linked1 mlp_oks.2 cGroup_eq
      eGroup_eq child_claim_list_mono_loop1_iff (by decide) (by decide) le_rfl
      (Lin := Lin ++ [(c0, monoBuf n o rg eP cells)]) (base := base) (c := c0 + monoRec * a) (rg := rg) (eP := eP)
      (L := L) (n := n) (s0 := claimBig * a) (b0 := bigBlocks * a) (M := b) (o := o) (cells := cells) hL (by omega)
      (by omega) (by simp only [claimCells, claimBig, rate, bigBlocks]; ring)
      (fun rd h => ⟨hcm rd h, MonoHon.recs1 (hrecs rd h)⟩) hinc (by omega)
      (by rw [hl]; exact Nat.mul_le_mul_left _ (by omega)) hcan hcs
      (fun q hq i hi => by
        have := buf_region (Lin := Lin) (c0 := c0) (o := o) (rg := rg) (eP := eP) (cells := cells) (n := n)
          (i := monoRec * a + monoRec * q + i) (by
            have := Nat.mul_le_mul_left monoRec hq; rw [hfr]; simp only [monoRec] at hi this ⊢; omega)
        rwa [← Nat.add_assoc, ← Nat.add_assoc] at this)
      (fun j hj => lin_region (hR2 j hj)) (fun j hj c hc => lin_region (hR3 j hj c hc))
    exact this
  · have hs : startOf n (a + b) = claimBig * a + claimGroup * b := recClaims_add _ _
    have := mlast_completeAtBP (fs := fs) (cert := cert) (k := r) (κ := 23) (by simp only [claimGroup] at hr17; omega)
      le_rfl (Lin := Lin ++ [(c0, monoBuf n o rg eP cells)]) (base := base) (rg := rg) (eP := eP) (L := L) (n := n)
      (s := startOf n (a + b)) (B := recBlocks a (a + b)) (rP := c0 + monoRec * (a + b)) (o := o) (cells := cells) hL
      (fun i hi => hinc _ (by omega)) (by omega) hl (by rw [hs, show claimBig * a + claimGroup * b + r = n by omega]; exact hend)
      hcan hcs
      (by rw [hs, recBlocks_add]; simp only [claimCells, claimBig, claimGroup, rate, bigBlocks, groupBlocks]; ring)
      (fun rd h => by
        obtain ⟨h1, h2, h3⟩ := hrecs rd h (a + b) (by rw [MonoHon.frames_eq])
        exact ⟨hcm rd h, h3, h1, h2⟩)
      (fun i hi => by
        have := buf_region (Lin := Lin) (c0 := c0) (o := o) (rg := rg) (eP := eP) (cells := cells) (n := n)
          (i := monoRec * (a + b) + i) (by rw [hfr]; simp only [monoRec] at hi ⊢; omega)
        rwa [← Nat.add_assoc] at this)
      (fun j hj => lin_region (hR2 j hj)) (fun j hj c hc => lin_region (hR3 j hj c hc)) hd
    rw [hs] at this
    exact this

end Kids

/-! ## The calls -/

theorem mb_flatCalls {σ : Val} {n : ℕ}
    (hr : σ (.n (val% «child_claim_list_mono» "rest")) = gen ^ (n % claimGroup))
    (h0 : decide (σ (.n (val% «child_claim_list_mono» "s4#1")) ≠ 0) = decide (bigsOf n ≠ 0))
    (h1 : decide (σ (.n (val% «child_claim_list_mono» "s6#1")) ≠ 0) = decide (groupsOf n ≠ 0)) :
    flatCalls mbPre σ = monoCalls n σ := by
  have hr17 : n % claimGroup < 17 := Nat.mod_lt _ (by decide)
  have hlog : logG (σ (.n (val% «child_claim_list_mono» "rest"))) = n % claimGroup := by
    rw [hr, logG_gen_pow (by omega)]
  obtain ⟨n0, n0'⟩ := mbPre_noDisp
  obtain ⟨c0, c0'⟩ := mbPre_calls
  have key : mbPre.filterMap (Stmt.callSF σ) = (dPre mbPre).filterMap Main.Stmt.callS ++
      ((Stmt.callSF σ (dStmt mbPre)).toList ++ (dPost mbPre).filterMap Main.Stmt.callS) := by
    conv_lhs => rw [mbPre_split]
    rw [List.filterMap_append, List.filterMap_cons, filterMap_callSF _ n0, filterMap_callSF _ n0']
    cases Stmt.callSF σ (dStmt mbPre) <;> simp
  unfold flatCalls monoCalls monoLast
  rw [key, c0, c0', mbPre_disp, show lastIdx n = n % claimGroup from rfl,
    mlNames_getElem! (n % claimGroup) (by simp only [claimGroup] at hr17 ⊢; omega)]
  simp only [Stmt.callSF, hlog, Option.toList, List.nil_append, List.append_nil, List.cons_append, List.map_cons,
    List.map_nil, Main.mkCall, h0, h1]

/-- What the tree's valuation exposes: the honest words (`monoQ`), `rest`, its calls, and its skeleton's entries, the
callees'. -/
def MbQ (n : ℕ) (rd : Reader) (σ : Val) : Prop :=
  monoQ n σ ∧ σ (.n (val% «child_claim_list_mono» "rest")) = gen ^ (n % claimGroup) ∧
    flatCalls mbPre σ = monoCalls n σ ∧ ∀ ks : List (List Pop),
      spliceS rd σ (mbPre.filterMap popSD) ks = ((List.range 3).map fun i => ks.getD i []).flatten

/-- **The valuation of the honest memory**: the map's of `mbRef`'s names. -/
theorem mb_sigma {Lin : Layout} {eP rg L n c0 : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}
    (hn : n < 2 ^ 23) (hL : L < 2 ^ 23) (hl : cells.length = claimCells * n) (hcan : CellsCanonical cells n)
    (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hinc : ∀ j < n, mStart o j ≤ o j) (hend : mStart o n ≤ L) {d0 d1 : E} (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) {rd : Reader}
    (hlow : LowDef 23 rd) (hcm : ChildMem rd rg eP L n o cells (fun _ => base))
    (hz : ReadsAt rd (gen ^ c0) (monoBuf n o rg eP cells)) (outs : List (List E × Layout))
    (ho : OutsOk (monoKids Lin eP rg L n c0 o cells base d0 d1) outs) :
    ∃ σ : Val, (fn% «child_claim_list_mono»).params.map σ =
        [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] ∧
      walk σ (fn% «child_claim_list_mono»).body = .ret (mbPre.flatMap (flEvs σ))
        [.n (val% «child_claim_list_mono» "s11#0"), .n (val% «child_claim_list_mono» "s11#0[1]")] ∧
      Stmt.HoldsList (coreProgram.Rel rd) rd σ (fn% «child_claim_list_mono»).body False (fun r => r = [d0, d1]) ∧
      (mbPre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = [monoRec * frames n] ∧
      ((mbPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases c0 [monoRec * frames n]).map (fun b => ofK (addressOfIndex b)) ∧
      CallsMatch σ (flatCalls mbPre σ) (monoKids Lin eP rg L n c0 o cells base d0 d1) outs ∧
      (∀ q ∈ mbPre.flatMap (B1.loadsEv σ), ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL Lin i ∨ RegionL (bufL c0 [monoRec * frames n] [monoBuf n o rg eP cells]) i)) ∧
      MbQ n rd σ := by
  set a := bigsOf n with ha
  set b := groupsOf n with hb
  set r := n % claimGroup with hr
  have hr17 : r < claimGroup := by simp only [hr, claimGroup]; omega
  have hb8 : b < 8 := by simp only [hb, groupsOf]; omega
  have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
  have hfr : frames n = a + b + 1 := rfl
  obtain ⟨hst, haddrs, hall, hnl, hnd⟩ := mbPre_parts
  have hH : MonoHon rd rg eP L n c0 o cells base := ⟨hlow, hcm, monoBuf_recs hz, hn, hL, hl, hinc, hend, hcan, hcs⟩
  obtain ⟨ρ, hpρ, hch, hsatC, hret⟩ := mbRef_bwd (hH.bodyAt hd)
  have hsat : Cmd.SatList rd ρ mbRef.body := (Cmd.satListC_iff _ (mb_callsOk rd)).mp hsatC
  obtain ⟨hp, -, hh⟩ := Map.checkC_bwd_at (pos := []) (kret := fun r => r = [d0, d1]) mb_linked rfl hsat hret
    (mb_callsOk rd)
  have hpp := hpρ
  simp only [mbRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpp
  obtain ⟨he, hreg, hbase, hlim, hbb, hgg, hrr⟩ := hpp
  obtain ⟨s_e, s_reg, s_base, s_lim, s_b, s_g, s_r, s_ch, s_c8, s_mid, s_last, c1, c2, c3, c4, r0, r1⟩ := mbσ ρ
  have e1 := mbMid_eval ρ
  have e3 := mbLast_eval ρ
  set σ := mbMap.sig ρ with hσ
  have v8 : σ (.n (val% «child_claim_list_mono» "chain~8")) = gen ^ (monoRec * frames n) := by
    rw [s_c8, hbb, hgg]
    have hx : ∀ x : E, x * x * x * (x * x * x) * x * (x * x * x * (x * x * x) * x) * x = x ^ 15 := fun x => by ring
    simp only [monoSize, hx, word_gen]
    rw [show gen ^ a * gen ^ b * gen = gen ^ (a + b + 1) by rw [pow_succ, pow_add], ← pow_mul, hfr, Nat.mul_comm]
  have hL64 : monoRec * frames n < 2 ^ 64 - 1 := by rw [hfr]; simp only [monoRec]; omega
  have hrest : σ (.n (val% «child_claim_list_mono» "rest")) = gen ^ r := s_r.trans hrr
  have t1 : decide (σ (.n (val% «child_claim_list_mono» "s4#1")) ≠ 0) = decide (bigsOf n ≠ 0) := by
    rw [c1, hbb]; simp only [Ne, word1_add_eq_zero (show bigsOf n < 2 ^ 64 - 1 by omega)]
  have t2 : decide (σ (.n (val% «child_claim_list_mono» "s6#1")) ≠ 0) = decide (groupsOf n ≠ 0) := by
    rw [c3, hgg]; simp only [Ne, word1_add_eq_zero (show groupsOf n < 2 ^ 64 - 1 by omega)]
  have hfc : flatCalls mbPre σ = monoCalls n σ := mb_flatCalls hrest t1 t2
  refine ⟨σ, hp.trans hpρ, mb_walk σ hrest hr17, hh, ?_, ?_, ?_, ?_,
    ⟨⟨s_b.trans hbb, s_g.trans hgg, hrest, v8, ?_, ?_⟩, hrest, hfc, ?_⟩⟩
  · rw [hall]; simp [v8, logG_gen_pow hL64]
  · rw [hall]; simp [s_ch, hch, gen_pow_eq_ofK, bases]
  · rw [hfc]
    simp only [monoCalls, monoLast, monoKids] at ho ⊢
    have hlf : mlNames[lastIdx n]! = mbLastF n :=
      mlNames_getElem! _ (by show n % claimGroup < 17; simp only [claimGroup] at hr17 ⊢; omega)
    match outs, ho with
    | [o1, o2, o3], ⟨h1, h2, h3, _⟩ =>
      obtain ⟨h3, -⟩ := h3 rfl
      refine ⟨rfl, rfl, fun ht => ⟨?_, by rw [(h1 ht).1]; rfl⟩, rfl, rfl, fun ht => ⟨?_, by rw [(h2 ht).1]; rfl⟩,
        hlf, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
      · rw [List.map_cons, List.map_cons, List.map_cons, List.map_singleton, c2, s_b, s_ch, s_base, hbb, hch, hbase,
          word_one, pow_zero]
      · have hl2 : gen ^ c0 * (gen ^ bigsOf n) ^ monoRec = gen ^ (c0 + monoRec * bigsOf n) := by
          rw [← pow_mul, ← pow_add, Nat.mul_comm (bigsOf n)]
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_singleton, c4, s_g, s_mid, s_base, e1, hgg, hch,
          hbb, hbase, word_one, pow_zero, hl2]
      · have hl3 : gen ^ c0 * (gen ^ bigsOf n) ^ monoRec * (gen ^ groupsOf n) ^ monoRec =
            gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_singleton, s_last, s_reg, s_base, s_lim, e3, hch,
          hbb, hgg, hreg, hbase, hlim, hl3]
      · rw [h3, List.map_cons, List.map_singleton, r0, r1]
        simp only [mbRef, List.map_cons, List.map_nil, Tm.eval, List.cons.injEq] at hret
        rw [hret.1, hret.2.1]
  · rw [B1.flatMap_loadsEv σ _ hnl, mbPre_loads]
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hi
    refine ⟨c0 + i, by rw [s_ch, hch]; exact Da.limb0_gen_pow_mul c0 i, Or.inr ⟨_, List.mem_singleton_self _,
      Nat.le_add_right _ _, ?_⟩⟩
    rw [monoBuf_length, hfr]; simp only [monoRec] at hi ⊢; omega
  · rw [c2, word_one]
  · rw [c4, word_one]
  · intro ks
    rw [mbPre_pops]
    rcases ks with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, ks⟩⟩⟩ <;> simp [spliceS, List.range_succ]

theorem gapPops_cat (o : ℕ → ℕ) {s A t B : ℕ} (h : t = s + A) :
    gapPops o s A ++ gapPops o t B = gapPops o s (A + B) := by
  subst h; exact gapPops_append o s A B

/-- **The tree's pops**: the callees', claims `0 ..< n`. -/
theorem mono_pops (o : ℕ → ℕ) {n : ℕ} :
    ((List.range (monoPss o n).length).map fun i => (monoPss o n).getD i []).flatten = gapPops o 0 n := by
  have hn' := split_eq n
  simp only [monoPss, List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.nil_append, List.map_append, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
  rw [gapPops_cat o (by omega), gapPops_cat o (by omega)]
  congr 1; omega

theorem mono_kidsPopsOk (o : ℕ → ℕ) (n : ℕ) (σ : Val) : KidsPopsOk (monoCalls n σ) (monoPss o n) := by
  unfold monoCalls monoPss
  refine ⟨fun h => ?_, fun h => ?_, fun h => by simp [monoLast] at h, trivial⟩
  · simp only [decide_eq_false_iff_not, not_not] at h
    simp [h, gapPops]
  · simp only [decide_eq_false_iff_not, not_not] at h
    simp [h, gapPops]

/-! ## Placed -/

/-- **`child_claim_list_mono_completeAtTB` by a tree satisfying `Every Q`**, `Q` holding at the node and its callees'
trees satisfying it (`hK`). -/
theorem child_claim_list_mono_completeAtTBQ (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout}
    {eP rg L n : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hl : cells.length = claimCells * n) (hcan : CellsCanonical cells n) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun _ => base))
    (hinc : ∀ j < n, mStart o j ≤ o j) (hend : mStart o n ≤ L) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells)))
    {Q : Reader → FnId → Val → Prop} (hQf : ∀ rd σ, Q rd fn_idx% «child_claim_list_mono» σ)
    (hK : ∀ c0, KidsDTBR fs cert 23 (monoKids Lin eP rg L n c0 o cells base d0 d1)
      (fun rd => (monoPss o n).map fun p t => t.pops coreProgram rd = p ∧ t.Every (Q rd)) (monoBs fs n)) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_mono» Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1])
      (fun rd t => (monoHonest n t ∧ t.pops coreProgram rd = gapPops o 0 n) ∧ t.Every (Q rd)) (monoB fs n) := by
  obtain ⟨hst, haddrs, hall, hnl, hnd⟩ := mbPre_parts
  have hbufL : ∀ c0, bufL c0 [monoRec * frames n] [monoBuf n o rg eP cells] = [(c0, monoBuf n o rg eP cells)] :=
    fun _ => rfl
  have hKB : ∀ c0, kidsBoundL fs (monoKids Lin eP rg L n c0 o cells base d0 d1) (monoBs fs n) =
      kidsBoundL fs (monoKids Lin eP rg L n 0 o cells base d0 d1) (monoBs fs n) := fun _ => rfl
  have key := completeAt_selDTBRR (fs := fs) (cert := cert) mb_find mb_not_loop 23 Lin
    [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] [d0, d1]
    (vs := [.n (val% «child_claim_list_mono» "s11#0"), .n (val% «child_claim_list_mono» "s11#0[1]")]) hst haddrs
    [monoRec * frames n] (fun _ => [monoBuf n o rg eP cells]) (fun _ => by simp [monoBuf_length])
    (fun fp => monoKids Lin eP rg L n (fp + fs fn_idx% «child_claim_list_mono») o cells base d0 d1) (MbQ n)
    (fun rd => (monoPss o n).map fun p t => t.pops coreProgram rd = p ∧ t.Every (Q rd)) (monoBs fs n)
    (kidsBoundL fs (monoKids Lin eP rg L n 0 o cells base d0 d1) (monoBs fs n))
    (fun fp => hK _) (fun fp => (hKB _).le)
    (fun fp rd => by simp [monoKids, monoPss])
    (fun fp k hk _ i hi => by
      rw [monoKids_lin k hk] at hi
      obtain ⟨q, hq, h⟩ := hi
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl ⟨q, hq, h⟩
      · exact Or.inr ⟨q, by rw [hbufL]; exact hq, h⟩)
    (fun fp rd hB hLin k hk => by
      rw [monoKids_lin k hk]; exact memL_append.mpr ⟨hLin, by rwa [hbufL] at hB⟩)
    (fun fp outs ho rd hlow hB hLin => by
      have hz : ReadsAt rd (gen ^ (fp + fs fn_idx% «child_claim_list_mono»)) (monoBuf n o rg eP cells) := by
        rw [hbufL] at hB; exact Da.reads_of_memL hB (List.mem_singleton_self _)
      exact mb_sigma hn hL hl hcan hcs hinc hend hd hlow (hmem rd hLin) hz outs ho)
  refine (key.monoV (by rw [← mono_kidsBound fs Lin eP rg L n 0 o cells base d0 d1]) fun rd t rets hv hH => ?_)
  obtain ⟨σ, ks, rfl, hQ, hcs, hlen, hkT⟩ := hH
  obtain ⟨hQa, hrest, hfc, hsk⟩ := hQ
  have hr17 : n % claimGroup < 17 := Nat.mod_lt _ (by decide)
  have hkv := hv
  obtain ⟨fn0, hf0, -, es0, vs0, hw0, -, -, hk0⟩ := hkv
  rw [mb_find] at hf0
  obtain rfl := Option.some.inj hf0
  rw [hcs _ es0 vs0 mb_find hw0, hfc] at hk0
  refine ⟨⟨⟨σ, ks, rfl, hQa, fun fn es vs hf hw => (hcs fn es vs hf hw).trans hfc,
    by rw [← hfc]; exact hlen.trans (by simp [monoPss, monoTs]), ?_⟩, ?_⟩,
    Tree.every_node.mpr ⟨hQf rd σ, everyKids_of_kidsT_and _ _ ks hk0 (by rw [hfc] at hkT; exact hkT)
      (by rw [← hfc]; exact hlen.trans (by simp))⟩⟩
  · refine kidsT_true fun T hT t => ?_
    simp only [monoTs, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl <;> trivial
  · obtain ⟨fn', hf', hp, es, vs, hw, -, -, hk⟩ := hv
    rw [mb_find] at hf'
    obtain rfl := Option.some.inj hf'
    rw [Tree.pops_node mb_find hw]
    have hcs' := hcs _ es vs mb_find hw
    rw [hcs', hfc] at hk
    rw [hfc] at hkT
    have hw' := hw
    rw [mb_walk σ hrest hr17] at hw'
    obtain ⟨rfl, -⟩ := Out.ret.inj hw'
    rw [splice_flatND _ hnd, hsk, popsKids_of_kidsT hk (kidsT_map_left hkT) (mono_kidsPopsOk o n σ)]
    exact mono_pops o

/-- **`child_claim_list_mono` is complete, placed, by a tree of honest shape popping its claims' gaps, within
`monoB`**: `n < 2^23` claims of a child's list held by the caller's words at increasing slots `o j` below `L`
(`ChildMem`, marks `base`), their slots and cells among the caller's words; the digest `[d0, d1]` the list's. -/
theorem child_claim_list_mono_completeAtTB (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout}
    {eP rg L n : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hl : cells.length = claimCells * n) (hcan : CellsCanonical cells n) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun _ => base))
    (hinc : ∀ j < n, mStart o j ≤ o j) (hend : mStart o n ≤ L) (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_mono» Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1]) (fun rd t => monoHonest n t ∧ t.pops coreProgram rd = gapPops o 0 n) (monoB fs n) :=
  (child_claim_list_mono_completeAtTBQ fs cert hn hL hl hcan hcs hmem hinc hend hd (Q := fun _ _ _ => True)
    (fun _ _ => trivial) fun _ => kidsDTBR_monoV _ _ _ _
      (monoKids_complete fs cert hL hn hl hcan hcs hmem hinc hend hR2 hR3 hd)
      fun i _ _ _ _ t _ _ _ _ _ _ _ h => getD_map_imp (fun _ hp => ⟨hp, Tree.every_true t⟩) i h).mono le_rfl
    fun _ _ h => h.1

end
end LeanVM.Guest.B1.Digest
