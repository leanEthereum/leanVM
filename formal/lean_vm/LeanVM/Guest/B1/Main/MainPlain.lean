/-
  LeanVM.Guest.B1.Main.MainPlain

  `main`'s tree reads its header or its own data off its token cells (`Tree.PlainIn` on its two header words), its
  callees reading in `main`'s words.
-/

module

public import LeanVM.Guest.B1.Main.PlainKids
public import LeanVM.Guest.B1.Main.MainHonestE
public import LeanVM.Guest.CoreMode.Fam.RefPlain
import LeanVM.Guest.B1.Main.MainCoreThm
import LeanVM.Guest.B1.Main.Interface
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.LitRef
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.CoreIds
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# `main`'s plain reads

`main_loads`: `main`'s own loads read its header (words `0`, `1`) or its `HeapBuf`s. `main_plainIn`: a valid node of
`main` placed at `(0, block)`, its callees after `exponent_tables` covered and reading in `main`'s words
(`hLmain`), reads its header or its own data off its token cells: `exponent_tables` reads its own table
(`et_plainIn`), `main`'s words are its `HeapBuf`s and `exponent_tables`' table, which holds no token cell
(`dataAddrs_kid_off`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Guest.EndExec (guestTk)
open LeanVM.Guest.B1.Da (limb0_gen_pow_mul)
open LeanVM.Guest.B1.Digest (gen_pow_inj')

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

-- `main`'s path unfolds as in `main_relAtInT_core`, under its recursion depth.
set_option maxRecDepth 40000 in
/-- **`main`'s own loads read its header or its `HeapBuf`s**, at its honest values. -/
theorem main_loads {fp : ℕ} {d : MainData} {rd : Reader} {σ : Val} (hb : MainBounds (2 ^ 23) (d.toIn fs fp))
    (hv : MVals rd σ (d.toIn fs fp)) :
    ∀ A ∈ loadAddrs σ (mEvs σ), ∃ i, A = addressOfIndex i ∧
      (i < 2 ∨ ∃ q ∈ (mSizes d).zip (Memory.bases (fp + fs fn_idx% «main») (mSizes d)), q.2 ≤ i ∧ i < q.2 + q.1) := by
  set m := d.toIn fs fp with hmd
  set b0 := fp + fs fn_idx% «main» with hb0
  have hO : ∀ {j : ℕ}, j ∈ mOrcIdx → σ (.n j) = mOrc m j := fun hj => hv.orc _ hj
  have hnc : m.nc ≤ 16 := hb.nc
  have hnd : m.nd ≤ 1 := hb.nd
  have h338 : σ (.n (val% «main» "s48#1")) = 0 ↔ m.nd = 1 := by
    rw [hv.v389, e_add_eq_zero_iff]
    constructor
    · intro h
      exact gen_pow_inj' (a := m.nd) (b := 1) (by omega) (by norm_num) (by rw [h, pow_one])
    · intro h; rw [h, pow_one]
  have h404 : σ (.n (val% «main» "s61#1")) = 0 ↔ m.nc = 0 := by
    rw [hv.v451, add_comm, e_add_eq_zero_iff, eq_comm, gen_pow_eq_one_iff (by omega)]
  have hes : mEvs σ = (mPre.flatMap (Main.slEvs σ) ++ (.inK (.n (val% «main» "s48#1")) ::
      (if m.nd = 1 then mDa else mDaZ).flatMap (Main.slEvs σ) ++ (mMid.flatMap (Main.slEvs σ) ++
        (.inK (.n (val% «main» "s61#1")) :: (if m.nc = 0 then mLeaf else mAgg).flatMap (Main.slEvs σ) ++
          mPost.flatMap (Main.slEvs σ))))) := by
    unfold mEvs
    by_cases a : m.nd = 1 <;> by_cases b : m.nc = 0
    · rw [ite_pos' (h338.mpr a), ite_pos' (h404.mpr b), ite_pos' a, ite_pos' b]
    · rw [ite_pos' (h338.mpr a), ite_neg' (fun h => b (h404.mp h)), ite_pos' a, ite_neg' b]
    · rw [ite_neg' (fun h => a (h338.mp h)), ite_pos' (h404.mpr b), ite_neg' a, ite_pos' b]
    · rw [ite_neg' (fun h => a (h338.mp h)), ite_neg' (fun h => b (h404.mp h)), ite_neg' a, ite_neg' b]
  obtain ⟨s1, s2, s2', s3, s4, s5, s6⟩ := mBlocks_straight
  have sDa : (if m.nd = 1 then mDa else mDaZ).all Main.Stmt.straight = true := by split <;> assumption
  have sBr : (if m.nc = 0 then mLeaf else mAgg).all Main.Stmt.straight = true := by split <;> assumption
  have hzip : ∀ j < 10, ((mSizes d).getD j 0, (Memory.bases b0 (mSizes d)).getD j 0) ∈
      (mSizes d).zip (Memory.bases b0 (mSizes d)) := by
    intro j hj
    interval_cases j <;> simp [mSizes, Memory.bases]
  have hown : ∀ j < 10, ∀ k < (mSizes d).getD j 0,
      ∃ q ∈ (mSizes d).zip (Memory.bases b0 (mSizes d)), q.2 ≤ (Memory.bases b0 (mSizes d)).getD j 0 + k ∧
        (Memory.bases b0 (mSizes d)).getD j 0 + k < q.2 + q.1 :=
    fun j hj k hk => ⟨_, hzip j hj, by simp only; omega, by simp only; omega⟩
  have o68 : σ (.n (val% «main» "byte_bits")) = gen ^ (Memory.bases b0 (mSizes d)).getD 3 0 := by
    rw [hO (by decide)]; rfl
  have o380 : σ (.n (val% «main» "written")) = gen ^ (Memory.bases b0 (mSizes d)).getD 8 0 := by
    rw [hO (by decide)]; rfl
  have o402 : σ (.n (val% «main» "defer_stmt")) = gen ^ (Memory.bases b0 (mSizes d)).getD 9 0 := by
    rw [hO (by decide)]; rfl
  intro A hA
  rw [hes, loadAddrs_append, loadAddrs_append, loadAddrs_inK, loadAddrs_append, loadAddrs_append,
    loadAddrs_inK, B1.loadAddrs_straight σ _ s1, B1.loadAddrs_straight σ _ sDa,
    B1.loadAddrs_straight σ _ s3, B1.loadAddrs_straight σ _ sBr, B1.loadAddrs_straight σ _ s6] at hA
  obtain ⟨l1, l2, l2', l3, l4, l5, l6⟩ := mBlocks_loads
  have lDa : (if m.nd = 1 then mDa else mDaZ).filterMap B1.Stmt.loadS =
      [(.n (val% «main» "own_da"), 0), (.n (val% «main» "own_da"), 1)] := by
    split
    · exact l2
    · exact l2'
  have hpk : d.pick ≤ d.nc := hb.pick
  have hmn : m.nc = d.nc := rfl
  have hmp : m.pick = d.pick := rfl
  have h336 : σ (.n (val% «main» "own_da")) = gen ^ ((Memory.bases b0 (mSizes d)).getD 4 0 + 2 * m.nc) := by
    rw [hv.v387, pow_add]; rfl
  have h401 : σ (.n (val% «main» "da")) = gen ^ ((Memory.bases b0 (mSizes d)).getD 4 0 + 2 * m.pick) := by
    rw [hv.v448, pow_add]; rfl
  simp only [List.mem_append] at hA
  rcases hA with h | h | h | h | h
  · rw [l1] at h
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at h
    obtain ⟨v, hv', rfl⟩ := h
    exact ⟨_, by rw [o68, limb0_gen_pow_mul], Or.inr (hown 3 (by norm_num) v (by simp [mSizes]; omega))⟩
  · rw [lDa] at h
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_, by rw [h336, limb0_gen_pow_mul, Nat.add_assoc],
        Or.inr (hown 4 (by norm_num) (2 * m.nc + 0) (by simp [mSizes]; omega))⟩
    · exact ⟨_, by rw [h336, limb0_gen_pow_mul, Nat.add_assoc],
        Or.inr (hown 4 (by norm_num) (2 * m.nc + 1) (by simp [mSizes]; omega))⟩
  · rw [l3] at h
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_, by rw [o380, limb0_gen_pow_mul], Or.inr (hown 8 (by norm_num) 0 (by simp [mSizes]))⟩
    · have h385 : σ (.n (val% «main» "s55#0")) = gen ^ ((Memory.bases b0 (mSizes d)).getD 8 0 + m.nc) := by
        rw [hv.v436, pow_add]; rfl
      refine ⟨_, by rw [h385, limb0_gen_pow_mul]; rfl,
        Or.inr (hown 8 (by norm_num) m.nc (by simp [mSizes]; rfl))⟩
  · split at h
    · rw [l4] at h
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at h
      obtain ⟨k, hk, rfl⟩ := h
      exact ⟨_, by rw [o402, limb0_gen_pow_mul], Or.inr (hown 9 (by norm_num) k (by simp [mSizes]; omega))⟩
    · rw [l5] at h; simp at h
  · rw [l6] at h
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨_, by rw [h401, limb0_gen_pow_mul, Nat.add_assoc],
        Or.inr (hown 4 (by norm_num) (2 * m.pick + 0) (by simp [mSizes]; omega))⟩
    · exact ⟨_, by rw [h401, limb0_gen_pow_mul, Nat.add_assoc],
        Or.inr (hown 4 (by norm_num) (2 * m.pick + 1) (by simp [mSizes]; omega))⟩
    · refine ⟨0, ?_, Or.inl (by norm_num)⟩
      rw [hv.v480, ← pow_zero gen, limb0_gen_pow_mul]
    · refine ⟨1, ?_, Or.inl (by norm_num)⟩
      rw [hv.v484, ← pow_one gen, limb0_gen_pow_mul]

theorem et_loop : coreProgram.loop fn_idx% «exponent_tables» = false := by
  rw [Program.loop_of_find? find_exponent_tables]; decide +kernel

/-- **`main`'s tree reads its header or its own data off its token cells**: placed at `(0, block)` within the first
`2^64 - 1` words, its runs fitting their frames, its callees after `exponent_tables` covered and reading in `main`'s
words. -/
theorem main_plainIn (hrf : Lift.RunsFit fs cert) {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hb : MainBounds (2 ^ 23) (hm fs 0 iv s w))
    (hfit : List.Forall₂ (fun c s => c.length ≤ s) (hOwn iv s w) (mSizes (hData iv s w)))
    {rd : Reader} {σ : Val} {bufs : List ℕ} {ks : List Tree}
    (hval : (Memory.Tree.node fn_idx% «main» σ bufs ks).Valid coreProgram rd [] [])
    (hbo : (Memory.Tree.node fn_idx% «main» σ bufs ks).BufsOk coreProgram)
    (hp : (Memory.Tree.node fn_idx% «main» σ bufs ks).Placed coreProgram fs cert
      (0, (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop))
    (hbd : (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop +
      (Memory.Tree.node fn_idx% «main» σ bufs ks).total fs ≤ 2 ^ 64 - 1)
    (hv : MVals rd σ (hm fs 0 iv s w)) (hbufs : bufs = mSizes (hData iv s w))
    (hc : calls (mEvs σ) = mCalls σ (hm fs 0 iv s w)) {Ts : List (Tree → Prop)}
    (hT : KidsT (mCalls σ (hm fs 0 iv s w)) ((fun _ => True) :: Ts) ks)
    (hl : (mCalls σ (hm fs 0 iv s w)).tail.length ≤ Ts.length)
    (hX : ∀ T ∈ Ts, ∀ t, T t → t.TokCover coreProgram guestTk ∧
      t.PlainIn coreProgram guestTk (RegionL (hLmain fs 0 iv s w))) :
    (Memory.Tree.node fn_idx% «main» σ bufs ks).PlainIn coreProgram guestTk (· < 2) := by
  subst hbufs
  have hval' := hval
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hval'
  rw [find_main] at hf
  cases hf
  rw [walk_main σ] at hw
  cases hw
  rw [hc] at hkv
  have hev0 : (Memory.Tree.node fn_idx% «main» σ [] []).events coreProgram = mEvs σ :=
    Memory.events_node find_main (walk_main σ)
  have hev : (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks).events coreProgram = mEvs σ :=
    Memory.events_node find_main (walk_main σ)
  have hblk : (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks).block fs coreProgram.loop =
      fs fn_idx% «main» := by
    rw [block_node, nodeBlock, main_loop]; simp
  have hbd' : (0, (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks).block fs coreProgram.loop).2 +
      (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks).total fs ≤
        2 ^ 64 - 1 + (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks).block fs coreProgram.loop := by
    simp only; generalize (2 : ℕ) ^ 64 - 1 = B at hbd ⊢; omega
  have hpb : (0, (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks).block fs coreProgram.loop).1 +
      (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks).block fs coreProgram.loop ≤
        (0, (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks).block fs coreProgram.loop).2 := by simp
  have hn : ∀ e ∈ (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks).events coreProgram,
      NoTokLoad (guestTk fn_idx% «main») e := fun e _ => by
    cases e with
    | atom a => cases a <;> simp [NoTokLoad, main_noTok]
    | _ => simp [NoTokLoad]
  have hfitR := every_runsFitAt hrf (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks)
  have hshape := (Tree.every_node.mp (every_plainShaped (tk := guestTk)
    (every_noRead (fun _ _ hf => ⟨_, chkH_calleesR (chkH_find hf).2⟩) hval))).1
  have hhint := nodeHints_of_check (Q := fun _ => False) hval hbo hp fun fn hf => main_hintsOk hf
  have hp' := hp
  rw [placed_node] at hp'
  have hbo' := hbo
  rw [Tree.BufsOk] at hbo'
  -- `main`'s own data: its `HeapBuf`s from its frame's end
  have hOwnD : ∀ i, (∃ q ∈ (mSizes (hData iv s w)).zip (Memory.bases (0 + fs fn_idx% «main») (mSizes (hData iv s w))),
      q.2 ≤ i ∧ i < q.2 + q.1) →
        ownData cert (0, (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks).block fs coreProgram.loop).1
          (0, (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks).block fs coreProgram.loop).2
          fn_idx% «main» (mSizes (hData iv s w))
          ((Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) ks).events coreProgram) i := by
    intro i hi
    left
    rw [hblk]
    simpa using hi
  set C : ℕ → Prop := RegionL (etL (hData iv s w) fs 0) with hC
  have hl' := hl
  unfold mCalls at hkv hT hl'
  match ks, hkv, hT, hval, hbo, hp, hbd, hev, hblk, hbd', hpb, hn, hfitR, hp', hbo', hOwnD with
  | k0 :: ks', ⟨hn0, hv0, hkv'⟩, ⟨_, hT'⟩, hval, hbo, hp, hbd, hev, hblk, hbd', hpb, hn, hfitR, hp', hbo',
      hOwnD =>
  rw [ite_eq_left rfl] at hv0
  rw [Tree.BufsOkKids] at hbo'
  have hb0 := hbo'.2.1
  have hX' := kidsT_all (X := fun t => t.TokCover coreProgram guestTk ∧
      t.PlainIn coreProgram guestTk (RegionL (hLmain fs 0 iv s w)))
    (fun g σ' => ⟨by rw [Tree.TokCover]; trivial, fun A hA => by rw [plainAddrs_phantom] at hA; simp at hA⟩)
    hkv' hl' hT' hX
  have hkc : ∀ k ∈ k0 :: ks', k.TokCover coreProgram guestTk := fun k hk => by
    rcases List.mem_cons.mp hk with rfl | hk
    · exact (ko_static hv0 (Or.inl hn0)).2
    · exact (hX' k hk).1
  -- `exponent_tables`' table: its own `HeapBuf`
  have hCd : ∀ i, C i → (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) (k0 :: ks')).DataAddrs coreProgram
      (addressOfIndex i) ∧
        (true, addressOfIndex i) ∉ (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) (k0 :: ks')).accs
        coreProgram guestTk := by
    intro i ⟨q, hq, h1, h2⟩
    simp only [etL, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    simp only [length_expTabAllWords] at h2
    cases k0 with
    | phantom => exact hv0.elim
    | node g σ0 bufs0 kids0 =>
    have hg : g = fn_idx% «exponent_tables» := hn0
    subst hg
    have hp0 := placed_kid0 main_loop hp
    have hblk0 : (Memory.Tree.node fn_idx% «exponent_tables» σ0 bufs0 kids0).block fs coreProgram.loop =
        fs fn_idx% «exponent_tables» := by
      rw [block_node, nodeBlock, et_loop]; simp
    have hj : i - etB fs (mK0 (hData iv s w) fs 0) < lit% B1.expTabN := by omega
    have hA := et_bufAddrs hv0 hb0 hp0 hj
    simp only [hblk0, hblk] at hA
    have he : fs fn_idx% «main» + (mSizes (hData iv s w)).sum + fs fn_idx% «exponent_tables» +
        (i - etB fs (mK0 (hData iv s w) fs 0)) = i := by
      simp only [etB, mK0] at h1 ⊢; omega
    rw [he] at hA
    exact dataAddrs_kid_off hval hbo hp hpb hbd' hfitR hn hkc List.mem_cons_self
      (static_accs hv0 (Or.inl hn0)) (Or.inl hA)
  refine plainIn_node hval hbo hp hpb hbd' hfitR hn hkc hCd ?_ ?_
  · -- `main`'s own reads
    rw [hev0] at hshape
    rw [hev] at hhint ⊢
    have hown := own_plain_loc (X := fun i => i < 2 ∨ C i ∨ ownData cert
        (0, (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) (k0 :: ks')).block fs coreProgram.loop).1
        (0, (Memory.Tree.node fn_idx% «main» σ (mSizes (hData iv s w)) (k0 :: ks')).block fs coreProgram.loop).2
          fn_idx% «main» (mSizes (hData iv s w)) (mEvs σ) i)
      (by rw [hev] at hp'; exact hp'.1) hshape
      (fun A hA => by
        obtain ⟨i, rfl, hi⟩ := main_loads hb hv A hA
        refine ⟨i, rfl, hi.imp id fun hi => Or.inr ?_⟩
        rw [← hev]
        exact hOwnD i hi)
      (fun A hA => by
        rcases hhint A hA with h | ⟨i, rfl, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, rfl, Or.inr (Or.inr h)⟩
        · exact h.elim)
      fun i h => Or.inr (Or.inr h)
    exact hown
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨fun _ => False, et_plainIn hn0 hv0 hb0, fun _ h => h.elim⟩
    · refine ⟨_, (hX' k hk).2, fun i ⟨q, hq, h1, h2⟩ => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inr (Or.inr (hOwnD i (bufL_region _ _ _ hfit i ⟨q, hq, h1, h2⟩)))
      · exact Or.inr (Or.inl ⟨q, hq, h1, h2⟩)

end
end LeanVM.Guest.B1.Main
