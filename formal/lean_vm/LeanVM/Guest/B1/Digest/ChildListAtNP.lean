/-
  LeanVM.Guest.B1.Digest.ChildListAtNP

  `child_claim_list_any` placed with its pops: its claims' indices, in order (its body pops nothing of its own).
-/

module

public import LeanVM.Guest.B1.Digest.ChildListAtP
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_any
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Digest.ChildListAt
import LeanVM.Guest.B1.Digest.MonoAtNP
import LeanVM.Guest.B1.Digest.ChildListAt0
import LeanVM.Guest.B1.Digest.ChildListComplete
import LeanVM.Guest.B1.Digest.ChildListCLast
import LeanVM.Guest.B1.Digest.ChildListCChk1
import LeanVM.Guest.B1.Digest.ClaimListAt
import LeanVM.Guest.B1.Main.NodeHonestAt
import LeanVM.Guest.B1.Digest.ClaimListCLast
import LeanVM.Guest.B1.Digest.PlacedLib
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring

/-!
# The walk by hinted indices, placed with its pops

`child_claim_list_any_completeAtTBP`: for `n = 136a + 17b + c < 136 · 2^20` honest records
(`RecMem`: slots `o j` below `L`, marks `base · g^j` at `region · g^(o j)`, cells at
`entries · g^(6 o j)`) among the caller's words, with `L ≤ 2^κ` (the range checks read below
`2^κ`), `child_claim_list_any` on `[g^eP, g^rg, base, g^L, g^a, g^b, g^c]` is complete returning
the cells' digest: its chain buffer (`chainCells`, `13 (a + b + 1)` words) after its frame, then
`child_claim_list_any_loop0` over the `a` big frames, `child_claim_list_any_loop1` over the `b`
groups (`anyLoop_completeAtBP`), `child_claim_list_last__L{c}` (`ccl_completeAtBP`); by a tree of
honest shape `anyHonest n` (`anyQ`, `anyCalls`, `anyBufs`), within `anyB fs n` words, popping its claims'
indices (`anyPss`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1 (CompleteAtD CompleteAtDT CompleteAtDTB CompleteAtDTBR KidsDTB KidsDTBR kidsFromInT_of_kidsDTB
  kidsFromInT_of_kidsDTBR kidsBoundL Returns Kid DisjL Within disj_append regionsOk_of within_append LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds exists_of_length_succ limb0_gen_pow_mul reads_of_memL
  regionL_of_mem)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

theorem any_noWit : Stmt.noWitList (Fn.body fn% «child_claim_list_any») = true := by decide +kernel

/-- `child_claim_list_any`'s callees' entries: the big frames' indices, the groups', the last claims'. -/
noncomputable def anyPss (o : ℕ → ℕ) (a b r : ℕ) : List (List Pop) :=
  [idxPops o 0 (136 * a), idxPops (fun i => o (136 * a + i)) 0 (17 * b),
    idxPops (fun j => o (136 * a + 17 * b + j)) 0 r]

/-- **`child_claim_list_any` is complete, placed, by a tree of honest shape, within its bound**:
`n < 136 · 2^20` honest records among the caller's words, its chain buffer after its frame
holding the states after each frame; it returns their cells' digest. -/
theorem child_claim_list_any_completeAtTBP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} (hκ : 20 ≤ κ)
    {Lin : Main.Layout} {eP rg L n : ℕ} {base : E} {o : ℕ → ℕ} {cells : List E}
    (hn : n < claimBig * bigFramesCap) (hl : cells.length = 6 * n)
    (hL33 : L < 2 ^ 33) (hLκ : L ≤ 2 ^ κ)
    (hrec : ∀ rd, MemL rd Lin → RecMem rd (gen ^ rg) (gen ^ L) (gen ^ eP) base n o cells)
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < 6, RegionL Lin (eP + 6 * o j + c)) :
    CompleteAtDTBR fs cert κ fn_idx% «child_claim_list_any» Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17)]
      (Returns (digestCells (keccak256 (cellsBytes cells))))
      (fun rd t => anyHonest n t ∧ t.pops coreProgram rd = idxPops o 0 n) (anyB fs n) := by
  intro fp
  simp only [claimBig, bigFramesCap] at hn
  set a := n / 136 with hadef
  set b := n % 136 / 17 with hbdef
  set r := n % 17 with hrdef
  have hnm : n = 136 * a + 17 * b + r := by omega
  have ha20 : a < 1048576 := by omega
  have hb8 : b < 8 := by omega
  have hr17 : r < 17 := Nat.mod_lt _ (by norm_num)
  set b0 := fp + fs fn_idx% «child_claim_list_any» with hb0
  set chain : E := gen ^ b0 with hchain
  set Own : Main.Layout := [(b0, chainCells cells a b)] with hOwn
  set D := keccak256 (cellsBytes cells) with hD
  set last : E := gen ^ L * gen⁻¹ with hlastdef
  have hlast : last * gen = gen ^ L := by
    rw [hlastdef, mul_assoc, inv_mul_cancel₀ gen_ne_zero, mul_one]
  have hWo : Within Own b0 (13 * (a + b + 1)) := by
    intro q hq; simp only [hOwn, List.mem_singleton] at hq; subst hq
    simp [length_chainCells]
  have hDo : DisjL Own := List.pairwise_singleton _ _
  have hmOwn : ∀ rd, MemL rd Own → ReadsAt rd chain (chainCells cells a b) := fun rd hm =>
    reads_of_memL hm List.mem_cons_self
  have hOR : ∀ k < 13 * (a + b + 1), RegionL (Lin ++ Own) (b0 + k) := fun k hk =>
    regionL_append_right (regionL_of_mem (L := Own) List.mem_cons_self
      (by rw [length_chainCells]; exact hk))
  -- the callees
  let ks : List Kid :=
    [⟨fn_idx% «child_claim_list_any_loop0», decide (a ≠ 0), [1, gen ^ a, chain, gen ^ eP, gen ^ rg,
        base, last], Lin ++ Own,
        Returns []⟩,
      ⟨fn_idx% «child_claim_list_any_loop1», decide (b ≠ 0), [1, gen ^ b, chain * gen ^ (13 * a),
          gen ^ eP, gen ^ rg,
        base * gen ^ (136 * a), last], Lin ++ Own, Returns []⟩,
      ⟨cclNames[r]!, true, [chain * gen ^ (13 * (a + b)), gen ^ eP, gen ^ rg,
        base * gen ^ (136 * a + 17 * b), last], Lin ++ Own, Returns (digestCells D)⟩]
  have hokB : KidsDTBR fs cert κ ks (fun rd => gapTs rd (anyPss o a b r))
      [a * fs fn_idx% «child_claim_list_any_loop0» + fs (tailKey fn_idx% «child_claim_list_any_loop0»), b * fs
          fn_idx% «child_claim_list_any_loop1» + fs (tailKey fn_idx% «child_claim_list_any_loop1»), fs (cclNames.getD r 0)] := by
    refine ⟨fun ht => ?_, fun ht => ?_, fun _ => ?_, trivial⟩
    · simp only [decide_eq_true_eq] at ht
      refine anyLoop_completeAtBP (hwit := any136_wits) fs cert (j := idx% «child_claim_list_any_loop0»)
        (any136_idx) any136_ok any136c_head
        any136c_edge any136c_recs any136_nb any136_unplaced (by norm_num)
        (chP := b0) (n0 := 0) (pre0 := []) (o := o) (cells := cells) rfl rfl rfl (by simp)
        (by rw [hl]; omega) hlast hL33 hLκ (by omega) (by omega)
        (fun rd hm => ⟨fun q hq => ?_, fun j hj => hrec rd (memL_append.mp hm).1 j (by omega)⟩)
        (fun q hq c hc => ?_) (fun i hi => regionL_append_left (hR2 i (by omega)))
        (fun i hi c hc => regionL_append_left (hR3 i (by omega) c hc))
      · have := state_of_reads (hmOwn rd (memL_append.mp hm).2) (t := q) (by omega)
        rw [clU_big hq] at this
        rw [List.nil_append, show 0 + 96 * q = 12 * (8 * q) by ring,
          show 6 * 136 * q = 102 * (8 * q) by ring]
        exact this
      · rw [Nat.add_assoc]; exact hOR _ (by omega)
    · simp only [decide_eq_true_eq] at ht
      refine anyLoop_completeAtBP (hwit := any17_wits) fs cert (j := idx% «child_claim_list_any_loop1»)
        (any17_idx) any17_ok any17c_parts.1
        any17c_parts.2.1 any17c_parts.2.2 any17_nb any17_unplaced
        (by norm_num) (chP := b0 + 13 * a) (n0 := 96 * a)
        (pre0 := cellsBytes (cells.take (816 * a))) (o := fun i => o (136 * a + i))
        (cells := cells.drop (816 * a)) (by rw [hchain, ← pow_add]) rfl rfl
        (by
          rw [length_cellsBytes, List.length_take, Nat.min_eq_left (by omega)]
          show 16 * (816 * a) = 136 * (96 * a); ring)
        (by rw [List.length_drop, hl]; omega) hlast hL33 hLκ (by omega)
        (by omega)
        (fun rd hm => ⟨fun q hq => ?_, ?_⟩) (fun q hq c hc => ?_)
        (fun i hi => regionL_append_left (hR2 _ (by omega)))
        (fun i hi c hc => regionL_append_left (hR3 _ (by omega) c hc))
      · have := state_of_reads (hmOwn rd (memL_append.mp hm).2) (t := a + q) (by omega)
        rw [clU_grp] at this
        rw [mul_assoc, ← pow_add, ← Nat.mul_add, show 96 * a + 12 * q = 12 * (8 * a + q) by ring,
          ← cellsBytes_append, ← List.take_add, show 816 * a + 6 * 17 * q = 102 * (8 * a + q) by ring]
        exact this
      · have := recMem_drop (hrec rd (memL_append.mp hm).1) (s := 136 * a) (k := 17 * b) (by omega)
        rwa [show 6 * (136 * a) = 816 * a by ring] at this
      · rw [show b0 + 13 * a + 13 * q + c = b0 + (13 * a + 13 * q + c) by ring]
        exact hOR _ (by omega)
    · show CompleteAtDTBR fs cert κ cclNames[r]! (Lin ++ Own) _ _ _ _
      rw [cclNames_get hr17]
      have hpre : (cellsBytes (cells.take (102 * (8 * a + b)))).length = rate * (12 * (8 * a + b)) := by
        rw [length_cellsBytes, List.length_take, Nat.min_eq_left (by omega)]
        show 16 * (102 * (8 * a + b)) = 136 * (12 * (8 * a + b)); ring
      have := ccl_completeAtBP fs cert hr17 (Lin := Lin ++ Own) (sP := b0 + 13 * (a + b))
        (sp := chain * gen ^ (13 * (a + b)))
        (os := fun j => o (136 * a + 17 * b + j)) (cells := cells.drop (102 * (8 * a + b)))
        (n := 12 * (8 * a + b)) (pre := cellsBytes (cells.take (102 * (8 * a + b))))
        (marks := base * gen ^ (136 * a + 17 * b)) (by rw [hchain, ← pow_add]) rfl rfl hpre
        (by rw [List.length_drop, hl]; omega) hlast hL33 hLκ
        (fun rd hm => ⟨by
            have := state_of_reads (hmOwn rd (memL_append.mp hm).2) (le_refl (a + b))
            rwa [clU_last] at this, by
            have := recMem_drop (hrec rd (memL_append.mp hm).1) (s := 136 * a + 17 * b) (k := r)
              (by omega)
            rwa [show 6 * (136 * a + 17 * b) = 102 * (8 * a + b) by ring] at this⟩)
        (fun c hc => by rw [Nat.add_assoc]; exact hOR _ (by omega))
        (fun j hj => regionL_append_left (hR2 _ (by omega)))
        (fun j hj c hc => regionL_append_left (hR3 _ (by omega) c hc))
      rwa [← cellsBytes_append, List.take_append_drop] at this
  obtain ⟨Nk, Lk, outs, hNk, hoo, hW, hD, -, hKids⟩ :=
    kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) κ ks (fun rd => gapTs rd (anyPss o a b r))
      [a * fs fn_idx% «child_claim_list_any_loop0» + fs (tailKey fn_idx% «child_claim_list_any_loop0»), b * fs
          fn_idx% «child_claim_list_any_loop1» + fs (tailKey fn_idx% «child_claim_list_any_loop1»), fs (cclNames.getD r 0)] hokB
      (b0 + 13 * (a + b + 1))
  have hl0 : outs.length = 3 := hoo.length
  obtain ⟨o1, t1, rfl, hl1⟩ := exists_of_length_succ hl0
  obtain ⟨o2, t2, rfl, hl2⟩ := exists_of_length_succ hl1
  obtain ⟨o3, t3, rfl, hl3⟩ := exists_of_length_succ hl2
  obtain rfl := List.eq_nil_of_length_eq_zero hl3
  obtain ⟨h1, h2, h3, -⟩ := hoo
  refine ⟨fs fn_idx% «child_claim_list_any» + 13 * (a + b + 1) + Nk, Own ++ Lk, _, [], ?_, ⟨rfl, rfl⟩, ?_,
    by rw [List.nil_append]; exact disj_append hDo hD hWo hW le_rfl, fun rd hlow hm => ?_⟩
  · have hb := hNk
    simp only [kidsBoundL, ks, List.headD_cons, List.tail_cons, ↓reduceIte, decide_eq_true_eq] at hb
    simp only [anyB, ← hadef, ← hbdef, ← hrdef]
    exact Nat.add_le_add_left hb _
  · rw [List.nil_append, within_append]
    exact ⟨hWo.mono (by omega) (by omega), hW.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hm
  obtain ⟨hm1, hLin'⟩ := memL_append.mp hm
  obtain ⟨hmO, hLk⟩ := memL_append.mp hm1
  have hch := hmOwn rd hmO
  have hz0 : StateAt rd chain 0 zeroState := by
    have := state_of_reads hch (Nat.zero_le (a + b))
    rw [Nat.mul_zero, pow_zero, mul_one, show clU a 0 = 0 by simp [clU]] at this
    exact this
  have hV := anyBody_core (rd := rd) (entries := gen ^ eP) (region := gen ^ rg) (base := base)
    (limit := gen ^ L) (a := a) (b := b) (c := r) D hz0 (hlow.mono hκ) (by omega) (by omega)
  set σ := anyσ rd [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ a, gen ^ b, gen ^ r] chain D with hσ
  have hpar := hV.par
  simp only [List.cons.injEq, and_true] at hpar
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := hpar
  have v8 : σ (.n (val% «child_claim_list_any» "last_g")) = last := by
    calc σ (.n (val% «child_claim_list_any» "last_g")) = σ (.n (val% «child_claim_list_any» "last_g")) * gen * gen⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ gen_ne_zero, mul_one]
      _ = last := by rw [hV.v8, e3]
  -- the path
  have hx : σ (.n (val% «child_claim_list_any» "rest")) = ofK (addressOfIndex r) := by rw [e6, gen_pow_eq_ofK]
  have hw : walk σ (Fn.body fn% «child_claim_list_any») =
      .ret (anyP1.flatMap (Main.slEvs σ) ++ .call cclNames[r]! [.n (val% «child_claim_list_any» "last"), .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"), .n (val% «child_claim_list_any» "d0~6"), .n (val% «child_claim_list_any» "last_g")]
        [.n (val% «child_claim_list_any» "d0"), .n (val% «child_claim_list_any» "d1")] :: anyPost.flatMap (Main.slEvs σ)) [.n (val% «child_claim_list_any» "s11#0"), .n (val% «child_claim_list_any» "s11#0[1]")] := by
    rw [any_body]
    exact walk_dispatch σ anyP1 anyPost anyP1_straight anyPost_straight (.n (val% «child_claim_list_any» "rest")) cclNames
      [.n (val% «child_claim_list_any» "last"), .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"), .n (val% «child_claim_list_any» "d0~6"), .n (val% «child_claim_list_any» "last_g")] [.n (val% «child_claim_list_any» "d0"), .n (val% «child_claim_list_any» "d1")] [.n (val% «child_claim_list_any» "s11#0"), .n (val% «child_claim_list_any» "s11#0[1]")] (i := r)
      (by simp [cclNames]; omega) (by simp [cclNames]) hx
  set es := anyP1.flatMap (Main.slEvs σ) ++ .call cclNames[r]! [.n (val% «child_claim_list_any» "last"), .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"), .n (val% «child_claim_list_any» "d0~6"), .n (val% «child_claim_list_any» "last_g")]
    [.n (val% «child_claim_list_any» "d0"), .n (val% «child_claim_list_any» "d1")] :: anyPost.flatMap (Main.slEvs σ) with hes
  have hmE : ∀ s ∈ anyP1 ++ anyPost, ∀ x, s = .atom x → x.Holds rd σ := by
    intro s hs x rfl
    refine hV.atoms x (cl_mem_atoms ?_)
    rw [anyFlat_split]
    simp only [List.mem_append, List.mem_cons] at hs ⊢
    rcases hs with hs | hs <;> simp [hs]
  have hev : ∀ e ∈ es, e.Holds rd σ := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · refine slEvs_holds (fun s hs => ?_) e he
      have hk := List.all_eq_true.mp anyP1_kinds s hs
      simp only [Bool.or_eq_true] at hk
      rcases hk with (hk | hk) | hk
      · exact slOk_atomS hk (hmE s (by simp [hs]))
      · rw [stmtEqb_sound hk]
        show IsInK (σ (.n (val% «child_claim_list_any» "s3#1"))); rw [hV.v32, ← pow_zero gen]; exact gen_pow_add_isInK _ _
      · rw [stmtEqb_sound hk]
        show IsInK (σ (.n (val% «child_claim_list_any» "s6#1"))); rw [hV.v50, ← pow_zero gen]; exact gen_pow_add_isInK _ _
    rcases List.mem_cons.mp he with rfl | he
    · trivial
    · refine slEvs_holds (fun s hs => ?_) e he
      have hs' := hs
      rw [anyPost_eq] at hs'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      exact slOk_atomS (by rcases hs' with rfl | rfl | rfl | rfl <;> rfl) (hmE s (by simp [hs]))
  obtain ⟨hpd, hpa, hpad, hpc⟩ := Main.straight_parts σ _ anyP1_straight
  obtain ⟨hqd, hqa, hqad, hqc⟩ := Main.straight_parts σ _ anyPost_straight
  have hpostA : anyPost.filterMap Main.Stmt.allocSz = [] ∧ anyPost.filterMap Main.Stmt.addrS = [] ∧
      anyPost.filterMap Main.Stmt.callS = [] ∧ anyPost.filterMap B1.Stmt.loadS = [] := by
    rw [anyPost_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hal : allocs σ es = [13 * (a + b + 1)] := by
    rw [hes, es3_allocs, hpa, hqa, anyP1_allocs, hpostA.1]
    simp only [List.map_cons, List.map_nil, Sum.elim_inr, hV.v16, List.append_nil]
    rw [logG_gen_pow (show 13 * (a + b + 1) < 2 ^ 64 - 1 by omega)]
  have h32 : decide (σ (.n (val% «child_claim_list_any» "s3#1")) ≠ 0) = decide (a ≠ 0) := by
    rw [hV.v32]; exact decide_eq_decide.mpr (one_add_gen_ne (by omega))
  have h50 : decide (σ (.n (val% «child_claim_list_any» "s6#1")) ≠ 0) = decide (b ≠ 0) := by
    rw [hV.v50]; exact decide_eq_decide.mpr (one_add_gen_ne (by omega))
  have hcalls : calls es = [⟨fn_idx% «child_claim_list_any_loop0», [.n (val% «child_claim_list_any» "s3#2"), .n (val% «child_claim_list_any» "bigs"), .n (val% «child_claim_list_any» "chain"), .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"),
      .n (val% «child_claim_list_any» "base"), .n (val% «child_claim_list_any» "last_g")], [],
        decide (a ≠ 0)⟩,
      ⟨fn_idx% «child_claim_list_any_loop1», [.n (val% «child_claim_list_any» "s6#2"), .n (val% «child_claim_list_any» "groups"), .n (val% «child_claim_list_any» "mid"), .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"), .n (val% «child_claim_list_any» "mid_base"), .n (val% «child_claim_list_any» "last_g")], [],
          decide (b ≠ 0)⟩,
      ⟨cclNames[r]!, [.n (val% «child_claim_list_any» "last"), .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"), .n (val% «child_claim_list_any» "d0~6"), .n (val% «child_claim_list_any» "last_g")], [.n (val% «child_claim_list_any» "d0"), .n (val% «child_claim_list_any» "d1")], true⟩] := by
    rw [hes, es3_calls, hpc, hqc, anyP1_calls, hpostA.2.2.1]
    simp only [List.map_cons, List.map_nil, Main.mkCall, h32, h50, List.cons_append,
      List.nil_append]
  have hown : ∀ i, b0 ≤ i → i < b0 + 13 * (a + b + 1) →
      ownData cert fp (fp + fs fn_idx% «child_claim_list_any») fn_idx% «child_claim_list_any»
        [13 * (a + b + 1)] es i :=
    fun i h1 h2 => Or.inl ⟨(13 * (a + b + 1), b0), List.Mem.head _, h1, h2⟩
  have h := relAtInWT_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (R := RegionL Lin) (D := RegionL []) (fp := fp) (N := Nk)
    (args := [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ a, gen ^ b, gen ^ r]) (rets := digestCells D)
    (Dk := fun i => (fun _ => False) i ∨ outRegion ks [o1, o2, o3] i)
    coreProgram_wf find_child_claim_list_any (Or.inl any_loop)
    (by rw [any_param, e0, e1, e2, e3, e4, e5, e6]) hw
    (by show [σ (.n (val% «child_claim_list_any» "s11#0")), σ (.n (val% «child_claim_list_any» "s11#0[1]"))] = _; rw [hV.v68, hV.v69]; rfl) hev
    (by
      rw [hal, hes, es3_allocDsts, hpd, hqd, anyP1_allocs, hpostA.1]
      simp only [List.map_cons, List.map_nil, List.append_nil, bases, hV.v17]
      rw [hchain, gen_pow_eq_ofK])
    (fun q hq => by
      rw [hes, es3_addrs, hpad, hqad, anyP1_addrs, hpostA.2.1] at hq
      simp at hq)
    (gapTs rd (anyPss o a b r)) ?_ ?_ (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq)
  · have h' := relAtInT_nodeHonest (Q := anyQ n) (cs := anyCalls n) (bs := anyBufs n) h
      find_child_claim_list_any hw ⟨e4, e5, e6, hV.v16, hV.v33, hV.v51⟩
      (by rw [hcalls]; rfl) (by rw [hal]; rfl) (by simp [anyCalls, gapTs, anyPss])
    rw [hal] at h'
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at h'
    obtain ⟨t, ht, hH⟩ := h'
    refine ⟨t, ht, nodeHonest_true hH (by simp [gapTs, anyPss, anyTs]) (by simp [anyTs]), ?_⟩
    rw [nodeHonest_pops_noWit find_child_claim_list_any any_noWit ht.2.1 hH fun σ' _ => ?_]
    · simp only [anyPss, List.flatten_cons, List.flatten_nil, List.append_nil, idxPops_shift, Nat.add_zero]
      have e1 := idxPops_append o 0 (136 * a) (17 * b)
      have e2 := idxPops_append o 0 (136 * a + 17 * b) r
      rw [Nat.zero_add] at e1 e2
      rw [← List.append_assoc, e1, e2, hnm]
    · refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => absurd h0 (by simp), trivial⟩
      · simp only [decide_eq_false_iff_not, not_not] at h0
        rw [← hadef] at h0
        simp [idxPops, h0]
      · simp only [decide_eq_false_iff_not, not_not] at h0
        rw [← hbdef] at h0
        simp [idxPops, h0]
  · rw [hcalls, hal]
    rw [List.sum_cons, List.sum_nil, Nat.add_zero]
    refine hKids rd σ _ _ _ ?_ hlow hLk ?_ (regionsOk_of fun k hk _ i hi => ?_)
    · refine ⟨rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, rfl,
        fun _ => ⟨?_, ?_⟩, trivial⟩
      · show [σ (.n (val% «child_claim_list_any» "s3#2")), σ (.n (val% «child_claim_list_any» "bigs")), σ (.n (val% «child_claim_list_any» "chain")), σ (.n (val% «child_claim_list_any» "entries_ptr")), σ (.n (val% «child_claim_list_any» "region")), σ (.n (val% «child_claim_list_any» "base")), σ (.n (val% «child_claim_list_any» "last_g"))] = _
        rw [hV.v33, e4, hV.v17, e0, e1, e2, v8]
      · rename_i ht; rw [(h1 ht).1]; rfl
      · show [σ (.n (val% «child_claim_list_any» "s6#2")), σ (.n (val% «child_claim_list_any» "groups")), σ (.n (val% «child_claim_list_any» "mid")), σ (.n (val% «child_claim_list_any» "entries_ptr")), σ (.n (val% «child_claim_list_any» "region")), σ (.n (val% «child_claim_list_any» "mid_base")), σ (.n (val% «child_claim_list_any» "last_g"))] = _
        rw [hV.v51, e5, hV.v39, e0, e1, hV.v48, e2, v8]
      · rename_i ht; rw [(h2 ht).1]; rfl
      · show [σ (.n (val% «child_claim_list_any» "last")), σ (.n (val% «child_claim_list_any» "entries_ptr")), σ (.n (val% «child_claim_list_any» "region")), σ (.n (val% «child_claim_list_any» "d0~6")), σ (.n (val% «child_claim_list_any» "last_g"))] = _
        rw [hV.v57, e0, e1, hV.v63, e2, v8]
      · rw [(h3 rfl).1]; show [σ (.n (val% «child_claim_list_any» "d0")), σ (.n (val% «child_claim_list_any» "d1"))] = _; rw [hV.v64, hV.v65]; rfl
    · intro q hq
      simp only [B1.Kid.lins, ks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, or_assoc] at hq
      rcases hq with hq | hq | hq | hq | hq | hq <;> first | exact hLin' q hq | exact hmO q hq
    · simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      all_goals
        obtain ⟨q, hq, h1', h2'⟩ := hi
        rcases List.mem_append.mp hq with hq | hq
        · exact Or.inl (Or.inl ⟨q, hq, h1', h2'⟩)
        · simp only [hOwn, List.mem_singleton] at hq
          subst hq
          simp only [length_chainCells] at h2'
          exact Or.inl (Or.inr (hown i h1' h2'))
  · intro A hA
    rw [hes, es3_loads, B1.loadAddrs_straight σ _ anyP1_straight,
      B1.loadAddrs_straight σ _ anyPost_straight, anyP1_loads, hpostA.2.2.2] at hA
    simp only [List.map_nil, List.append_nil, List.map_map, List.mem_map, List.mem_range,
      Function.comp] at hA
    obtain ⟨c, hc13, rfl⟩ := hA
    refine ⟨b0 + c, by rw [hV.v17, hchain, limb0_gen_pow_mul], Or.inl ?_⟩
    rw [hal]
    exact hown _ (by omega) (by omega)

end
end LeanVM.Guest.B1.Digest
