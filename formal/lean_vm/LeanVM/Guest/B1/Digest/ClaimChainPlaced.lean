/-
  LeanVM.Guest.B1.Digest.ClaimChainPlaced

  `claim_list_chain` complete, placed, by a tree of honest shape (`chHonest`), within `chB`, on a
  free reader holding the claims.
-/

module

public import LeanVM.Guest.B1.Digest.BrFlat
public import LeanVM.Guest.B1.Digest.ChainKids
public import LeanVM.Guest.B1.Digest.ClaimChain
public import LeanVM.Guest.B1.Digest.ListWords
public import LeanVM.Guest.B1.Digest.ListShapes
import LeanVM.Guest.B1.Digest.CompleteSmall
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.claim_list_chain
import LeanVM.KernelRfl

/-!
# `claim_list_chain`, placed

The body is a straight run, a branch on `bigs + 1` (the fresh tail or a first group frame on
`groups + 1`, else a first big frame) and a straight run (`ch_body`). Under a valuation it runs one
of three flat lists, `chSel0` (fresh), `chSel1` (a first group), `chSel2` (a first big frame)
(`ch_walk0`, ...), whose placed parts the kernel evaluates (`chSel*_*`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs DispOk LowDef)

@[expose] public section

/-! ## The body -/

/-- A branch's condition and arms. -/
def iteParts : Stmt → V × List Stmt × List Stmt
  | .ite c z n => (c, z, n)
  | _ => (.n 0, [], [])

/-- A statement other than a `dispatch`. -/
def notDisp : Stmt → Bool
  | .dispatch .. => false
  | _ => true

theorem dispOk_of {σ : Val} {l : List Stmt} (h : l.all notDisp = true) : ∀ t ∈ l, DispOk σ t := by
  intro t ht
  have := List.all_eq_true.mp h t ht
  cases t <;> trivial

/-- `claim_list_chain`'s statements before its branch. -/
noncomputable def chPre : List Stmt := (fn% «claim_list_chain»).body.takeWhile notIte
/-- Its branch. -/
noncomputable def chIt : Stmt := ((fn% «claim_list_chain»).body.dropWhile notIte).headD (.ret [])
/-- Its statements after the branch, before the `ret`. -/
noncomputable def chPost : List Stmt := (((fn% «claim_list_chain»).body.dropWhile notIte).drop 1).dropLast
/-- The arm at `bigs = 1`: before the inner branch. -/
noncomputable def chZpre : List Stmt := (iteParts chIt).2.1.takeWhile notIte
/-- The inner branch's arms: the fresh tail, a first group frame. -/
noncomputable def chZ1 : List Stmt := (iteParts ((iteParts chIt).2.1.getLastD (.ret []))).2.1
/-- See `chZ1`. -/
noncomputable def chZ2 : List Stmt := (iteParts ((iteParts chIt).2.1.getLastD (.ret []))).2.2
/-- The arm at `bigs ≠ 1`: a first big frame. -/
noncomputable def chN : List Stmt := (iteParts chIt).2.2

/-- The branch's condition, `bigs + 1`. -/
abbrev chC : V := .n (val% «claim_list_chain» "s6#1")
/-- The inner branch's condition, `groups + 1`. -/
abbrev chC2 : V := .n (val% «claim_list_chain» "s6.e.s0#1")

theorem ch_find : coreProgram.find? fn_idx% «claim_list_chain» = some fn% «claim_list_chain» :=
  coreProgram_find?_nth (j := idx% «claim_list_chain») (f := fn% «claim_list_chain») (by kernel_rfl)

theorem ch_body : (fn% «claim_list_chain»).body =
    (chPre ++ .ite chC (chZpre ++ [.ite chC2 chZ1 chZ2]) chN :: chPost) ++
      [.ret [.n (val% «claim_list_chain» "s12#0"), .n (val% «claim_list_chain» "s12#0[1]")]] := by
  kernel_rfl

theorem ch_params : (fn% «claim_list_chain»).params =
    [.n (val% «claim_list_chain» "entries_ptr"), .n (val% «claim_list_chain» "n_g"),
      .n (val% «claim_list_chain» "bigs"), .n (val% «claim_list_chain» "groups"),
      .n (val% «claim_list_chain» "rest")] := by
  kernel_rfl

theorem ch_not_loop : coreProgram.loop fn_idx% «claim_list_chain» = false := by decide +kernel

/-- The fresh tail's run. -/
noncomputable def chSel0 : List Stmt :=
  chPre ++ .ite chC [] [] :: (chZpre ++ .ite chC2 [] [] :: chZ1 ++ chPost)
/-- A first group frame's run. -/
noncomputable def chSel1 : List Stmt :=
  chPre ++ .ite chC [] [] :: (chZpre ++ .ite chC2 [] [] :: chZ2 ++ chPost)
/-- A first big frame's run. -/
noncomputable def chSel2 : List Stmt := chPre ++ .ite chC [] [] :: (chN ++ chPost)

theorem ch_brFlat : brFlatL (chPre ++ .ite chC (chZpre ++ [.ite chC2 chZ1 chZ2]) chN :: chPost) = true := by
  decide +kernel

private theorem ch_notIte : chPre.all notIte = true ∧ chPost.all notIte = true ∧ chZpre.all notIte = true ∧
    chZ1.all notIte = true ∧ chZ2.all notIte = true ∧ chN.all notIte = true := by
  decide +kernel

/-- **The run under `σ`**: the branches `σ` takes. -/
theorem ch_selL (σ : Val) :
    selL σ (chPre ++ .ite chC (chZpre ++ [.ite chC2 chZ1 chZ2]) chN :: chPost) =
      if σ chC = 0 then (if σ chC2 = 0 then chSel0 else chSel1) else chSel2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ch_notIte
  rw [selL_append, selL_of_notIte σ _ h1, selL, selS, selL_of_notIte σ _ h2, selL_of_notIte σ _ h6,
    selL_append, selL_of_notIte σ _ h3, selL_ite, selL_of_notIte σ _ h4, selL_of_notIte σ _ h5]
  unfold chSel0 chSel1 chSel2
  split_ifs <;> simp

private theorem ch_disp : chSel0.all notDisp = true ∧ chSel1.all notDisp = true ∧ chSel2.all notDisp = true := by
  decide +kernel

/-- **The walk under `σ`**: the run `σ`'s branches select. -/
theorem ch_walk (σ : Val) : walk σ (fn% «claim_list_chain»).body =
    .ret ((if σ chC = 0 then (if σ chC2 = 0 then chSel0 else chSel1) else chSel2).flatMap (flEvs σ))
      [.n (val% «claim_list_chain» "s12#0"), .n (val% «claim_list_chain» "s12#0[1]")] := by
  rw [ch_body, walk_selL_ret σ _ _ ch_brFlat, ch_selL]
  rw [ch_selL]
  obtain ⟨d0, d1, d2⟩ := ch_disp
  split_ifs
  · exact dispOk_of d0
  · exact dispOk_of d1
  · exact dispOk_of d2

/-! ## What each run places, calls and loads -/

theorem chSel_flat : chSel0.all Stmt.flat = true ∧ chSel1.all Stmt.flat = true ∧ chSel2.all Stmt.flat = true := by
  decide +kernel

theorem chSel_addrs : chSel0.filterMap Main.Stmt.addrS = [] ∧ chSel1.filterMap Main.Stmt.addrS = [] ∧
    chSel2.filterMap Main.Stmt.addrS = [] := by
  decide +kernel

theorem chSel_allocs :
    chSel0.filterMap Main.Stmt.allocSz = [(.n (val% «claim_list_chain» "chain"), .inr (.n (val% «claim_list_chain» "chain~4")))] ∧
    chSel1.filterMap Main.Stmt.allocSz = [(.n (val% «claim_list_chain» "chain"), .inr (.n (val% «claim_list_chain» "chain~4")))] ∧
    chSel2.filterMap Main.Stmt.allocSz = [(.n (val% «claim_list_chain» "chain"), .inr (.n (val% «claim_list_chain» "chain~4")))] := by
  decide +kernel

theorem chSel_noLoadIte : chSel0.all B1.noLoadIte = true ∧ chSel1.all B1.noLoadIte = true ∧
    chSel2.all B1.noLoadIte = true := by
  decide +kernel

theorem chSel_loads : chSel0.filterMap B1.Stmt.loadS = [] ∧
    chSel1.filterMap B1.Stmt.loadS =
      (List.range (claimCells * claimGroup)).map (fun i => (.n (val% «claim_list_chain» "entries_ptr"), i)) ++
        [(.n (val% «claim_list_chain» "chain"), keccakState + fsToken)] ∧
    chSel2.filterMap B1.Stmt.loadS =
      (List.range (claimCells * claimBig)).map (fun i => (.n (val% «claim_list_chain» "entries_ptr"), i)) ++
        [(.n (val% «claim_list_chain» "chain"), keccakState + fsToken)] := by
  decide +kernel

theorem chSel_calls :
    chSel0.filterMap Main.Stmt.callS = [(none, fn_idx% «claim_list_tail__L1»,
      [.n (val% «claim_list_chain» "last"), .n (val% «claim_list_chain» "tail"), .n (val% «claim_list_chain» "rest")],
      [.n (val% «claim_list_chain» "d0@1"), .n (val% «claim_list_chain» "d1@1")])] ∧
    chSel1.filterMap Main.Stmt.callS = [(some (.n (val% «claim_list_chain» "s6.e.s0.t.s1#1")),
        fn_idx% «claim_list_chain_loop0»,
        [.n (val% «claim_list_chain» "s6.e.s0.t.s1#2"), .n (val% «claim_list_chain» "groups"),
          .n (val% «claim_list_chain» "chain"), .n (val% «claim_list_chain» "entries_ptr")], []),
      (none, fn_idx% «claim_list_tail__L0»,
        [.n (val% «claim_list_chain» "last"), .n (val% «claim_list_chain» "tail"), .n (val% «claim_list_chain» "rest")],
        [.n (val% «claim_list_chain» "d0@2"), .n (val% «claim_list_chain» "d1@2")])] ∧
    chSel2.filterMap Main.Stmt.callS = [(some (.n (val% «claim_list_chain» "s6.t.s1#1")),
        fn_idx% «claim_list_chain_loop1»,
        [.n (val% «claim_list_chain» "s6.t.s1#2"), .n (val% «claim_list_chain» "bigs"),
          .n (val% «claim_list_chain» "chain"), .n (val% «claim_list_chain» "entries_ptr")], []),
      (some (.n (val% «claim_list_chain» "s6.t.s2#1")), fn_idx% «claim_list_chain_loop2»,
        [.n (val% «claim_list_chain» "s6.t.s2#2"), .n (val% «claim_list_chain» "groups"),
          .n (val% «claim_list_chain» "mid"), .n (val% «claim_list_chain» "mid_entries")], []),
      (none, fn_idx% «claim_list_tail__L0»,
        [.n (val% «claim_list_chain» "last"), .n (val% «claim_list_chain» "tail"), .n (val% «claim_list_chain» "rest")],
        [.n (val% «claim_list_chain» "d0@3"), .n (val% «claim_list_chain» "d1@3")])] := by
  decide +kernel

/-! ## The valuation of the names -/

/-- **The core values at a valuation of `chRef`'s names**: their terms' words. -/
theorem chσ (ρ : ChName → E) :
    chMap.sig ρ (.n (val% «claim_list_chain» "entries_ptr")) = ρ .e ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "bigs")) = ρ .b ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "groups")) = ρ .g ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "rest")) = ρ .r ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "chain")) = ρ .chain ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "chain~4")) =
      ρ .b * ρ .g * word 2 0 * (ρ .b * ρ .g * word 2 0) * (ρ .b * ρ .g * word 2 0) ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "mid")) = chMid.eval ρ ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "mid_entries")) = chMidE.eval ρ ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "last")) = chLast.eval ρ ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "tail")) = chLastE.eval ρ ∧
    chMap.sig ρ chC = ρ .b + word 1 0 ∧ chMap.sig ρ chC2 = ρ .g + word 1 0 ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "s6.e.s0.t.s1#1")) = word 2 0 + ρ .g ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "s6.e.s0.t.s1#2")) = word 2 0 ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "s6.t.s1#1")) = word 2 0 + ρ .b ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "s6.t.s1#2")) = word 2 0 ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "s6.t.s2#1")) = word 1 0 + ρ .g ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "s6.t.s2#2")) = word 1 0 ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "d0@1")) = ρ (.res 0 0) ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "d1@1")) = ρ (.res 0 1) ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "d0@2")) = ρ (.res 1 0) ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "d1@2")) = ρ (.res 1 1) ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "d0@3")) = ρ (.res 2 0) ∧
    chMap.sig ρ (.n (val% «claim_list_chain» "d1@3")) = ρ (.res 2 1) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-! ## The memory's relation -/

section Mem

variable {rd : Reader}

theorem readsAt_dropG {p : ℕ} {xs : List E} (h : ReadsAt rd (gen ^ p) xs) (s : ℕ) :
    ReadsAt rd (gen ^ (p + s)) (xs.drop s) := fun i hi => by
  simp only [List.length_drop] at hi
  rw [pow_add, loadHolds_mul_gen_pow, List.getElem_drop]
  exact h (s + i) (by omega)

theorem readsAt_takeG {p : E} {xs : List E} (h : ReadsAt rd p xs) (k : ℕ) : ReadsAt rd p (xs.take k) :=
  fun i hi => by
    simp only [List.length_take] at hi
    rw [List.getElem_take]; exact h i (by omega)

theorem readsAt_zero_drop {p L s : ℕ} (h : ReadsAt rd (gen ^ p) (List.replicate L (0 : E))) :
    ReadsAt rd (gen ^ (p + s)) (List.replicate (L - s) (0 : E)) := by
  have := readsAt_dropG h s
  rwa [List.drop_replicate] at this

private theorem gen_isInK_one (a : ℕ) : IsInK (gen ^ a + 1) := by
  have := isInK_gen_add a 0; rwa [pow_zero] at this

private theorem gen_add_one_eq_zero {a : ℕ} (ha : a < 2 ^ 64 - 1) : gen ^ a + 1 = 0 ↔ a = 0 := by
  rw [e_add_eq_zero_iff, gen_pow_eq_one_iff ha]

private theorem gen_add_gen_eq_zero {a b : ℕ} (ha : a < 2 ^ 64 - 1) (hb : b < 2 ^ 64 - 1) :
    gen ^ a + gen ^ b = 0 ↔ a = b := by
  rw [e_add_eq_zero_iff]; exact ⟨gen_pow_inj ha hb, fun h => h ▸ rfl⟩

private theorem word2_add_eq_zero {b : ℕ} (hb : b < 2 ^ 64 - 1) : word 2 0 + gen ^ b = 0 ↔ b = 1 := by
  rw [e_add_eq_zero_iff, word_gen]
  constructor
  · intro h; exact (gen_pow_inj (by norm_num) hb (by rw [pow_one]; exact h)).symm
  · intro h; rw [h, pow_one]

private theorem word1_add_eq_zero {b : ℕ} (hb : b < 2 ^ 64 - 1) : word 1 0 + gen ^ b = 0 ↔ b = 0 := by
  rw [e_add_eq_zero_iff, word_one]
  constructor
  · intro h; exact (gen_pow_eq_one_iff hb).mp h.symm
  · intro h; rw [h, pow_zero]

private theorem load_gpow (hlow : LowDef 23 rd) {a : ℕ} (ha : a < 2 ^ 23) : ∃ t, LoadHolds rd (gen ^ a) 0 t := by
  rw [gen_pow_eq_ofK]; exact memOK_load hlow.low ha

/-- **The chain's relation on its honest memory** (free reader): the claims at `g^eP`, the zero
chain buffer at `g^c0`, the digest any words. -/
theorem chainAt_of {c0 eP n : ℕ} {cells : List E} (hlow : LowDef 23 rd) (hn0 : 0 < n) (hn : n < 2 ^ 23)
    (hl : cells.length = claimCells * n) (hz : BufDef rd c0 (keccakState * frames n))
    (hr : ReadsAt rd (gen ^ eP) cells)
    (d0 d1 : E) :
    ClaimChainAt rd (gen ^ c0)
      [gen ^ eP, gen ^ n, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] [d0, d1] := by
  have hf := hlow.free_eq
  set a := bigsOf n with ha
  set b := groupsOf n with hb
  set c := n % claimGroup with hc
  have hn' : n = claimBig * a + claimGroup * b + c := by
    simp only [ha, hb, hc, bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hc17 : c < claimGroup := by simp only [hc, claimGroup]; omega
  have hb8 : b < 8 := by simp only [hb, groupsOf]; omega
  have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
  have hfr : frames n = a + b + 1 := rfl
  have e1 : gen ^ c0 * (gen ^ a) ^ keccakState * (gen ^ b) ^ keccakState = gen ^ (c0 + keccakState * (a + b)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have e2 : gen ^ eP * (gen ^ a) ^ (claimCells * claimBig) * (gen ^ b) ^ (claimCells * claimGroup) =
      gen ^ (eP + claimCells * (claimBig * a + claimGroup * b)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have htail : ∀ f, ClaimTailM f rd [gen ^ c0 * (gen ^ a) ^ keccakState * (gen ^ b) ^ keccakState,
      gen ^ eP * (gen ^ a) ^ (claimCells * claimBig) * (gen ^ b) ^ (claimCells * claimGroup), gen ^ c] [d0, d1] := by
    intro f
    rw [e1, e2]
    refine tailM_of hf hc17 hz ?_ (readsAt_dropG hr _) ?_ d0 d1
    · rw [hfr]; simp only [keccakState, fsToken]; omega
    · simp only [List.length_drop, hl, claimCells, claimBig, claimGroup] at hn' ⊢; omega
  have hframe : ∀ G nb, claimCells * G ≤ cells.length → 2 ≤ frames n →
      FrameChainM G nb rd (gen ^ c0) (gen ^ eP) none := by
    intro G nb hG h2
    have : keccakState * 2 ≤ keccakState * frames n := Nat.mul_le_mul_left _ h2
    obtain ⟨t, ht⟩ := hz (keccakState + fsToken) (by simp only [keccakState, fsToken] at this ⊢; omega)
    exact ⟨cells.take (claimCells * G), by simp; omega, readsAt_takeG hr _, 0, 0, t,
      ChainR.free hf _ _ _ _ _, ht⟩
  obtain ⟨tb, htb⟩ := load_gpow hlow ha'
  obtain ⟨tg, htg⟩ := load_gpow hlow (show b < 2 ^ 23 by omega)
  obtain ⟨tr, htr⟩ := load_gpow hlow (show c < 2 ^ 23 by simp only [claimGroup] at hc17; omega)
  obtain ⟨tn, htn⟩ := load_gpow hlow hn
  refine ⟨gen_isInK_one a, fun h0 => ⟨gen_isInK_one b, fun _ => htail 1, fun hb0 => ⟨?_, ?_, htail 0⟩⟩,
    fun h0 => ⟨?_, ?_, ?_, htail 0⟩, ⟨tb, htb⟩, ⟨tg, htg⟩, ⟨tr, htr⟩, ?_, ⟨tn, htn⟩⟩
  · have ha0 : a = 0 := (gen_add_one_eq_zero (by omega)).mp h0
    have hb0' : b ≠ 0 := fun h => hb0 ((gen_add_one_eq_zero (by omega)).mpr h)
    exact hframe _ _ (by simp only [hl, claimCells, claimGroup, claimBig] at hn' ⊢; omega) (by omega)
  · have ha0 : a = 0 := (gen_add_one_eq_zero (by omega)).mp h0
    refine ⟨by rw [← pow_one gen]; exact isInK_gen_add 1 b, fun h => ?_⟩
    rw [← pow_one gen] at h ⊢
    have hb1 : b ≠ 1 := fun e => h ((gen_add_gen_eq_zero (by norm_num) (by omega)).mpr e.symm)
    have hb0' : b ≠ 0 := fun h' => hb0 ((gen_add_one_eq_zero (by omega)).mpr h')
    refine loop_rel claim_list_chain_loop0_iff (by omega) (by omega) (L := keccakState * frames n) ?_ ?_ hf hz hr
    · rw [hfr]; simp only [keccakState, fsToken]; omega
    · simp only [hl, claimCells, claimGroup, claimBig] at hn' ⊢; omega
  · have ha0 : a ≠ 0 := fun h => h0 ((gen_add_one_eq_zero (by omega)).mpr h)
    exact hframe _ _ (by simp only [hl, claimCells, claimGroup, claimBig] at hn' ⊢; omega) (by omega)
  · have ha0 : a ≠ 0 := fun h => h0 ((gen_add_one_eq_zero (by omega)).mpr h)
    refine ⟨by rw [← pow_one gen]; exact isInK_gen_add 1 a, fun h => ?_⟩
    rw [← pow_one gen] at h ⊢
    have ha1 : a ≠ 1 := fun e => h ((gen_add_gen_eq_zero (by norm_num) (by omega)).mpr e.symm)
    refine loop_rel claim_list_chain_loop1_iff (by omega) (by omega) (L := keccakState * frames n) ?_ ?_ hf hz hr
    · rw [hfr]; simp only [keccakState, fsToken]; omega
    · simp only [hl, claimCells, claimGroup, claimBig] at hn' ⊢; omega
  · have ha0 : a ≠ 0 := fun h => h0 ((gen_add_one_eq_zero (by omega)).mpr h)
    have em : gen ^ c0 * (gen ^ a) ^ keccakState = gen ^ (c0 + keccakState * a) := by
      rw [← pow_mul, ← pow_add, Nat.mul_comm a]
    have ee : gen ^ eP * (gen ^ a) ^ (claimCells * claimBig) = gen ^ (eP + claimCells * claimBig * a) := by
      rw [← pow_mul, ← pow_add, Nat.mul_comm a]
    rw [em, ee]
    refine ⟨by rw [← pow_zero gen]; exact isInK_gen_add 0 b, fun h => ?_⟩
    rw [← pow_zero gen] at h ⊢
    have hb0 : b ≠ 0 := fun e => h ((gen_add_gen_eq_zero (by norm_num) (by omega)).mpr e.symm)
    refine loop_rel claim_list_chain_loop2_iff (by omega) (by omega)
      (L := keccakState * frames n - keccakState * a) ?_ ?_ hf (hz.drop _) (readsAt_dropG hr _)
    · rw [hfr]; simp only [keccakState, fsToken]; omega
    · simp only [List.length_drop, hl, claimCells, claimGroup, claimBig] at hn' ⊢; omega
  · rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1
    simp only [claimBig, claimGroup] at hn' ⊢; omega

end Mem

/-! ## Placed -/

section Placed

open LeanVM.Guest.B1 (Kid KidsDTB kidsBoundL CompleteAtDTB CompleteAtDTBR Returns flatCalls bufL)
open LeanVM.Guest.B1.Main (Layout MemL RegionL iterK memL_append)

/-- The run on `n` claims. -/
noncomputable def chSelOf (n : ℕ) : List Stmt :=
  if bigsOf n = 0 then (if groupsOf n = 0 then chSel0 else chSel1) else chSel2

/-- `claim_list_chain`'s callees on `n` claims at `g^eP`, its chain buffer at `g^c0`, its digest
`[d0, d1]`: each reads the caller's words and the buffer. -/
noncomputable def chKids (Lin : Layout) (eP n c0 : ℕ) (d0 d1 : E) : List Kid :=
  let L := Lin ++ [(c0, List.replicate (keccakState * frames n) (0 : E))]
  let tl := [gen ^ (c0 + keccakState * (bigsOf n + groupsOf n)),
    gen ^ (eP + claimCells * (claimBig * bigsOf n + claimGroup * groupsOf n)), gen ^ (n % claimGroup)]
  if bigsOf n = 0 then
    if groupsOf n = 0 then [⟨fn_idx% «claim_list_tail__L1», true, tl, L, Returns [d0, d1]⟩]
    else [⟨fn_idx% «claim_list_chain_loop0», decide (groupsOf n ≠ 1),
        [gen ^ 1, gen ^ groupsOf n, gen ^ c0, gen ^ eP], L, Returns []⟩,
      ⟨fn_idx% «claim_list_tail__L0», true, tl, L, Returns [d0, d1]⟩]
  else [⟨fn_idx% «claim_list_chain_loop1», decide (bigsOf n ≠ 1),
      [gen ^ 1, gen ^ bigsOf n, gen ^ c0, gen ^ eP], L, Returns []⟩,
    ⟨fn_idx% «claim_list_chain_loop2», decide (groupsOf n ≠ 0),
      [gen ^ 0, gen ^ groupsOf n, gen ^ (c0 + keccakState * bigsOf n),
        gen ^ (eP + claimCells * claimBig * bigsOf n)], L, Returns []⟩,
    ⟨fn_idx% «claim_list_tail__L0», true, tl, L, Returns [d0, d1]⟩]

/-- The callees' bounds. -/
def chBs (fs SB SK : FnId → ℕ) (n : ℕ) : List ℕ :=
  if bigsOf n = 0 then
    if groupsOf n = 0 then [SB fn_idx% «claim_list_tail__L1»]
    else [groupsOf n * iterK fs SK fn_idx% «claim_list_chain_loop0» + fs fn_idx% «claim_list_chain_loop0»,
      SB fn_idx% «claim_list_tail__L0»]
  else [bigsOf n * iterK fs SK fn_idx% «claim_list_chain_loop1» + fs fn_idx% «claim_list_chain_loop1»,
    groupsOf n * iterK fs SK fn_idx% «claim_list_chain_loop2» + fs fn_idx% «claim_list_chain_loop2»,
    SB fn_idx% «claim_list_tail__L0»]

theorem ch_kidsBound (fs SB SK : FnId → ℕ) (Lin : Layout) (eP n c0 : ℕ) (d0 d1 : E) :
    fs fn_idx% «claim_list_chain» + [keccakState * frames n].sum +
      kidsBoundL fs (chKids Lin eP n c0 d0 d1) (chBs fs SB SK n) = chB fs SB SK n := by
  unfold chKids chBs chB chLoopB
  split_ifs <;> simp [kidsBoundL] <;> (try split_ifs) <;> simp_all

theorem chKids_lin {Lin : Layout} {eP n c0 : ℕ} {d0 d1 : E} :
    ∀ k ∈ chKids Lin eP n c0 d0 d1, k.Lin = Lin ++ [(c0, List.replicate (keccakState * frames n) (0 : E))] := by
  unfold chKids; split_ifs <;> simp

theorem chKids_length {Lin : Layout} {eP n c0 : ℕ} {d0 d1 : E} : (chKids Lin eP n c0 d0 d1).length ≤ 3 := by
  unfold chKids; split_ifs <;> simp

theorem filterMap_callSF {σ : Val} : ∀ l : List Stmt, l.all notDisp = true →
    l.filterMap (Stmt.callSF σ) = l.filterMap Main.Stmt.callS
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.filterMap_cons, List.filterMap_cons, filterMap_callSF l h.2]
    cases s <;> first | rfl | simp [notDisp] at h

theorem chSelOf_parts (n : ℕ) : (chSelOf n).all Stmt.flat = true ∧
    (chSelOf n).filterMap Main.Stmt.addrS = [] ∧
    (chSelOf n).filterMap Main.Stmt.allocSz =
      [(.n (val% «claim_list_chain» "chain"), .inr (.n (val% «claim_list_chain» "chain~4")))] ∧
    (chSelOf n).all B1.noLoadIte = true ∧ (chSelOf n).all notDisp = true := by
  obtain ⟨f0, f1, f2⟩ := chSel_flat
  obtain ⟨a0, a1, a2⟩ := chSel_addrs
  obtain ⟨b0, b1, b2⟩ := chSel_allocs
  obtain ⟨l0, l1, l2⟩ := chSel_noLoadIte
  obtain ⟨d0, d1, d2⟩ := ch_disp
  unfold chSelOf; split_ifs
  exacts [⟨f0, a0, b0, l0, d0⟩, ⟨f1, a1, b1, l1, d1⟩, ⟨f2, a2, b2, l2, d2⟩]

private theorem pow3 (x a b : ℕ) : gen ^ x * (gen ^ a) ^ keccakState * (gen ^ b) ^ keccakState =
    gen ^ (x + keccakState * (a + b)) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

private theorem powE (x a b : ℕ) : gen ^ x * (gen ^ a) ^ (claimCells * claimBig) *
    (gen ^ b) ^ (claimCells * claimGroup) = gen ^ (x + claimCells * (claimBig * a + claimGroup * b)) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

/-- **`claim_list_chain` is complete, placed, by a tree of honest shape, within `chB`**: `0 < n <
2^23` claims' cells at `g^eP` among the caller's words, the chain buffer after its frame all zeros,
any digest `[d0, d1]` (a free reader). -/
theorem claim_list_chain_completeAtTB (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout} {eP n : ℕ}
    {cells : List E} (hn0 : 0 < n) (hn : n < 2 ^ 23) (hl : cells.length = claimCells * n)
    (hLe : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ eP) cells) (hRe : ∀ i < cells.length, RegionL Lin (eP + i))
    {SB SK : FnId → ℕ}
    (hL0 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre (fun a => logG (a.getD 1 0) *
      iterK fs SK fn_idx% «claim_list_chain_loop0» + fs fn_idx% «claim_list_chain_loop0»))
    (hL1 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre (fun a => logG (a.getD 1 0) *
      iterK fs SK fn_idx% «claim_list_chain_loop1» + fs fn_idx% «claim_list_chain_loop1»))
    (hL2 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop2» LoopPre (fun a => logG (a.getD 1 0) *
      iterK fs SK fn_idx% «claim_list_chain_loop2» + fs fn_idx% «claim_list_chain_loop2»))
    (hT0 : TotalLe coreProgram fs fn_idx% «claim_list_tail__L0» (fun _ => SB fn_idx% «claim_list_tail__L0»))
    (hT1 : TotalLe coreProgram fs fn_idx% «claim_list_tail__L1» (fun _ => SB fn_idx% «claim_list_tail__L1»))
    (d0 d1 : E) :
    CompleteAtDTB fs cert 23 fn_idx% «claim_list_chain» Lin
      [gen ^ eP, gen ^ n, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] (Returns [d0, d1])
      (chHonest n) (chB fs SB SK n) := by
  have hn' : n = claimBig * bigsOf n + claimGroup * groupsOf n + n % claimGroup := by
    simp only [bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hc17 : n % claimGroup < claimGroup := by simp only [claimGroup]; omega
  have hb8 : groupsOf n < 8 := by simp only [groupsOf]; omega
  have ha' : bigsOf n < 2 ^ 23 := by simp only [bigsOf]; omega
  have hfr : frames n = bigsOf n + groupsOf n + 1 := rfl
  obtain ⟨hst, haddrs, hall, hnl, hnd⟩ := chSelOf_parts n
  have hB0 := ch_kidsBound fs SB SK Lin eP n 0 d0 d1
  have hKB : ∀ c0, kidsBoundL fs (chKids Lin eP n c0 d0 d1) (chBs fs SB SK n) =
      kidsBoundL fs (chKids Lin eP n 0 d0 d1) (chBs fs SB SK n) := by
    intro c0; unfold chKids; split_ifs <;> rfl
  have hmemK : ∀ c0 rd, MemL rd (Lin ++ [(c0, List.replicate (keccakState * frames n) (0 : E))]) →
      BufDef rd c0 (keccakState * frames n) ∧ ReadsAt rd (gen ^ eP) cells :=
    fun c0 rd h => ⟨bufDef_zero (Da.reads_of_memL (memL_append.mp h).2 (List.mem_singleton_self _)),
      hLe rd (memL_append.mp h).1⟩
  have hbufL : ∀ c0, bufL c0 [keccakState * frames n] [List.replicate (keccakState * frames n) (0 : E)] =
      [(c0, List.replicate (keccakState * frames n) 0)] := fun _ => rfl
  -- the callees
  have hkc : ∀ fp, KidsDTB fs cert 23 (chKids Lin eP n (fp + fs fn_idx% «claim_list_chain») d0 d1) chTs
      (chBs fs SB SK n) := by
    intro fp
    set c0 := fp + fs fn_idx% «claim_list_chain»
    have htl : ∀ (P : Prop), (P → CompleteAtDTB fs cert 23 fn_idx% «claim_list_tail__L0»
        (Lin ++ [(c0, List.replicate (keccakState * frames n) (0 : E))])
        [gen ^ (c0 + keccakState * (bigsOf n + groupsOf n)),
          gen ^ (eP + claimCells * (claimBig * bigsOf n + claimGroup * groupsOf n)), gen ^ (n % claimGroup)]
        (Returns [d0, d1]) (fun _ => True) (SB fn_idx% «claim_list_tail__L0»)) := fun _ _ =>
      tail0_completeAt hc17 (by rw [hfr]; simp only [keccakState, fsToken]; omega)
        (by simp only [List.length_drop, hl, claimCells, claimBig, claimGroup] at hn' ⊢; omega)
        (fun rd h => ⟨(hmemK c0 rd h).1, readsAt_dropG (hmemK c0 rd h).2 _⟩) hT0 23 d0 d1
    dsimp only [chKids, chBs]
    split_ifs with ha hb
    · exact ⟨fun _ => tail1_completeAt hc17 (by rw [hfr]; simp only [keccakState, fsToken]; omega)
        (by simp only [List.length_drop, hl, claimCells, claimBig, claimGroup] at hn' ⊢; omega)
        (fun rd h => ⟨(hmemK c0 rd h).1, readsAt_dropG (hmemK c0 rd h).2 _⟩) hT1 23 d0 d1, trivial⟩
    · refine ⟨fun ht => ?_, fun _ => htl True trivial, trivial⟩
      simp only [decide_eq_true_eq] at ht
      exact loop_completeAt loop0_pure claim_list_chain_loop0_iff (by omega) (by omega)
        (by rw [hfr]; simp only [keccakState, fsToken]; omega)
        (by simp only [hl, claimCells, claimBig, claimGroup] at hn' ⊢; omega) (hmemK c0) hL0 23
    · refine ⟨fun ht => ?_, fun ht => ?_, fun _ => htl True trivial, trivial⟩
      · simp only [decide_eq_true_eq] at ht
        exact loop_completeAt loop1_pure claim_list_chain_loop1_iff (by omega) (by omega)
          (by rw [hfr]; simp only [keccakState, fsToken]; omega)
          (by simp only [hl, claimCells, claimBig, claimGroup] at hn' ⊢; omega) (hmemK c0) hL1 23
      · simp only [decide_eq_true_eq] at ht
        exact loop_completeAt loop2_pure claim_list_chain_loop2_iff (L := keccakState * frames n - keccakState * bigsOf n)
          (xs := cells.drop (claimCells * claimBig * bigsOf n)) (by omega) (by omega)
          (by rw [hfr]; simp only [keccakState, fsToken]; omega)
          (by simp only [List.length_drop, hl, claimCells, claimBig, claimGroup] at hn' ⊢; omega)
          (fun rd h => ⟨(hmemK c0 rd h).1.drop _, readsAt_dropG (hmemK c0 rd h).2 _⟩) hL2 23
  have key := completeAt_selDTBR (fs := fs) (cert := cert) ch_find ch_not_loop 23 Lin
    [gen ^ eP, gen ^ n, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] [d0, d1]
    (vs := [.n (val% «claim_list_chain» "s12#0"), .n (val% «claim_list_chain» "s12#0[1]")]) hst haddrs
    [keccakState * frames n] (fun _ => [List.replicate (keccakState * frames n) 0]) (fun _ => by simp)
    (fun fp => chKids Lin eP n (fp + fs fn_idx% «claim_list_chain») d0 d1)
    (fun _ σ => chQ n σ ∧ flatCalls (chSelOf n) σ = chCalls n σ) chTs (chBs fs SB SK n)
    (kidsBoundL fs (chKids Lin eP n 0 d0 d1) (chBs fs SB SK n)) hkc (fun fp => (hKB _).le)
    (fun _ => chKids_length)
    (fun fp k hk _ i hi => by
      rw [chKids_lin k hk] at hi
      obtain ⟨q, hq, h⟩ := hi
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl ⟨q, hq, h⟩
      · exact Or.inr ⟨q, by rw [hbufL]; exact hq, h⟩)
    (fun fp rd hB hLin k hk => by
      rw [chKids_lin k hk]; exact memL_append.mpr ⟨hLin, by rwa [hbufL] at hB⟩)
    ?_
  · refine CompleteAtDTB.mono (key.toDTB fun rd t h => ?_) (by omega) (fun _ h => h)
    obtain ⟨σ, ks, rfl, ⟨hQ, hc⟩, hw, hlen, hk⟩ := h
    exact ⟨σ, ks, rfl, hQ, fun fn es vs hf hw' => (hw fn es vs hf hw').trans hc, hc ▸ hlen, hc ▸ hk⟩
  intro fp outs ho rd hlow hB hLin
  set c0 := fp + fs fn_idx% «claim_list_chain» with hc0
  have hz : ReadsAt rd (gen ^ c0) (List.replicate (keccakState * frames n) 0) := by
    rw [hbufL] at hB; exact Da.reads_of_memL hB (List.mem_singleton_self _)
  obtain ⟨tb, tg, tr, tn, cs, run, out, hsat⟩ := chRef_bwdAt (chainAt_of hlow hn0 hn hl (bufDef_zero hz) (hLe rd hLin) d0 d1)
  obtain ⟨hp, -, hh⟩ := Map.checkC_bwd_at (pos := []) (kret := fun r => r = [d0, d1]) ch_linked rfl hsat rfl
    (ch_callsOk rd)
  obtain ⟨s0, s2, s3, s4, s10, s9, s13, s23, s26, s33, s35, s37, s85, s86, s398, s399, s401, s402, r1, r1', r2,
    r2', r3, r3'⟩ := chσ (chRho (gen ^ eP) (gen ^ n) (gen ^ bigsOf n) (gen ^ groupsOf n) (gen ^ (n % claimGroup))
      (gen ^ c0) tb tg tr tn d0 d1 cs run out)
  obtain ⟨e1, e2, e3, e4, -, -⟩ := ch_evals (chRho (gen ^ eP) (gen ^ n) (gen ^ bigsOf n) (gen ^ groupsOf n)
    (gen ^ (n % claimGroup)) (gen ^ c0) tb tg tr tn d0 d1 cs run out)
  simp only [chRho, List.getD_cons_zero, List.getD_cons_succ] at s0 s2 s3 s4 s10 s9 s13 s23 s26 s33 s35 s37 s85 s398 s401 r1 r1' r2 r2' r3 r3' e1 e2 e3 e4
  set σ := chMap.sig (chRho (gen ^ eP) (gen ^ n) (gen ^ bigsOf n) (gen ^ groupsOf n) (gen ^ (n % claimGroup))
    (gen ^ c0) tb tg tr tn d0 d1 cs run out)
  have v9 : σ (.n (val% «claim_list_chain» "chain~4")) = gen ^ (keccakState * frames n) := by
    rw [s9, word_gen, show gen ^ bigsOf n * gen ^ groupsOf n * gen = gen ^ (bigsOf n + groupsOf n + 1) by
      rw [pow_succ, pow_add], ← pow_add, ← pow_add, hfr]
    congr 1; simp only [keccakState]; ring
  have hL64 : keccakState * frames n < 2 ^ 64 - 1 := by rw [hfr]; simp only [keccakState]; omega
  have hC1 : σ chC = 0 ↔ bigsOf n = 0 := by rw [s35, word_one]; exact gen_add_one_eq_zero (by omega)
  have hC2 : σ chC2 = 0 ↔ groupsOf n = 0 := by rw [s37, word_one]; exact gen_add_one_eq_zero (by omega)
  have vl : σ (.n (val% «claim_list_chain» "last")) = gen ^ (c0 + keccakState * (bigsOf n + groupsOf n)) := by
    rw [s26, e3, pow3]
  have vt : σ (.n (val% «claim_list_chain» "tail")) =
      gen ^ (eP + claimCells * (claimBig * bigsOf n + claimGroup * groupsOf n)) := by
    rw [s33, e4, powE]
  -- the calls
  have t85 : decide (σ (.n (val% «claim_list_chain» "s6.e.s0.t.s1#1")) ≠ 0) = decide (groupsOf n ≠ 1) := by
    rw [s85]; simp only [Ne, word2_add_eq_zero (show groupsOf n < 2 ^ 64 - 1 by omega)]
  have t398 : decide (σ (.n (val% «claim_list_chain» "s6.t.s1#1")) ≠ 0) = decide (bigsOf n ≠ 1) := by
    rw [s398]; simp only [Ne, word2_add_eq_zero (show bigsOf n < 2 ^ 64 - 1 by omega)]
  have t401 : decide (σ (.n (val% «claim_list_chain» "s6.t.s2#1")) ≠ 0) = decide (groupsOf n ≠ 0) := by
    rw [s401]; simp only [Ne, word1_add_eq_zero (show groupsOf n < 2 ^ 64 - 1 by omega)]
  have hfc : flatCalls (chSelOf n) σ = chCalls n σ := by
    unfold flatCalls
    rw [filterMap_callSF _ hnd]
    obtain ⟨c0', c1', c2'⟩ := chSel_calls
    unfold chSelOf chCalls
    split_ifs with ha hb
    · rw [c0']; rfl
    · rw [c1']; simp only [List.map_cons, List.map_nil, Main.mkCall, t85]
    · rw [c2']; simp only [List.map_cons, List.map_nil, Main.mkCall, t398, t401]
  refine ⟨σ, ?_, ?_, hh, ?_, ?_, ?_, ?_, ?_⟩
  · exact hp
  · rw [ch_walk σ]
    unfold chSelOf
    simp only [hC1, hC2]
  · rw [hall]; simp [v9, logG_gen_pow hL64]
  · rw [hall]; simp [s10, gen_pow_eq_ofK, bases]
  · rw [hfc]
    dsimp only [chKids] at ho ⊢
    unfold chCalls
    split_ifs at ho ⊢ with ha hb
    · match outs, ho with
      | [o1], ⟨h1, _⟩ =>
        obtain ⟨h1, -⟩ := h1 rfl
        exact ⟨rfl, rfl, fun _ => ⟨by rw [List.map_cons, List.map_cons, List.map_singleton, vl, vt, s4], by
          rw [h1, List.map_cons, List.map_singleton, r1, r1']⟩, trivial⟩
    · match outs, ho with
      | [o1, o2], ⟨h1, h2, _⟩ =>
        obtain ⟨h2, -⟩ := h2 rfl
        refine ⟨rfl, rfl, fun ht => ⟨?_, by rw [(h1 ht).1]; rfl⟩, rfl, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
        · simp only [List.map_cons, List.map_nil, s86, s3, s10, s0, word_gen, pow_one]
        · rw [List.map_cons, List.map_cons, List.map_singleton, vl, vt, s4]
        · rw [h2, List.map_cons, List.map_singleton, r2, r2']
    · match outs, ho with
      | [o1, o2, o3], ⟨h1, h2, h3, _⟩ =>
        obtain ⟨h3, -⟩ := h3 rfl
        refine ⟨rfl, rfl, fun ht => ⟨?_, by rw [(h1 ht).1]; rfl⟩, rfl, rfl, fun ht => ⟨?_, by rw [(h2 ht).1]; rfl⟩,
          rfl, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
        · simp only [List.map_cons, List.map_nil, s399, s2, s10, s0, word_gen, pow_one]
        · simp only [List.map_cons, List.map_nil, s402, s3, s13, s23, e1, e2, word_one, pow_zero]
          rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add, Nat.mul_comm (bigsOf n) keccakState,
            Nat.mul_comm (bigsOf n) (claimCells * claimBig)]
        · rw [List.map_cons, List.map_cons, List.map_singleton, vl, vt, s4]
        · rw [h3, List.map_cons, List.map_singleton, r3, r3']
  · rw [B1.flatMap_loadsEv σ _ hnl]
    obtain ⟨l0, l1, l2⟩ := chSel_loads
    have hcl : ∀ G, claimCells * G ≤ cells.length → ∀ q ∈ (List.range (claimCells * G)).map
        (fun i => ((.n (val% «claim_list_chain» "entries_ptr") : V), i)) ++
          [(.n (val% «claim_list_chain» "chain"), keccakState + fsToken)], 2 ≤ frames n →
        ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (bufL c0 [keccakState * frames n]
            [List.replicate (keccakState * frames n) 0]) i) := by
      intro G hG q hq h2
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
        rw [List.mem_range] at hi
        exact ⟨eP + i, by rw [s0, Da.limb0_gen_pow_mul], Or.inl (hRe i (by omega))⟩
      · rw [List.mem_singleton] at hq
        subst hq
        have hmem : (c0, List.replicate (keccakState * frames n) (0 : E)) ∈
            bufL c0 [keccakState * frames n] [List.replicate (keccakState * frames n) 0] := by
          rw [hbufL]; exact List.mem_singleton_self _
        refine ⟨c0 + (keccakState + fsToken), by rw [s10, Da.limb0_gen_pow_mul],
          Or.inr ⟨_, hmem, Nat.le_add_right _ _, ?_⟩⟩
        have : keccakState * 2 ≤ keccakState * frames n := Nat.mul_le_mul_left _ h2
        simp only [List.length_replicate, keccakState, fsToken] at this ⊢; omega
    intro q hq
    unfold chSelOf at hq
    split_ifs at hq with ha hb
    · rw [l0] at hq; simp at hq
    · rw [l1] at hq
      exact hcl _ (by simp only [hl, claimCells, claimGroup, claimBig] at hn' ⊢; omega) q hq (by omega)
    · rw [l2] at hq
      exact hcl _ (by simp only [hl, claimCells, claimGroup, claimBig] at hn' ⊢; omega) q hq (by omega)
  · exact ⟨⟨s2, s3, s4, v9, fun _ => ⟨by rw [s399, word_gen], by rw [s402, word_one]⟩, fun _ => by rw [s86, word_gen]⟩,
      hfc⟩

end Placed

end
end LeanVM.Guest.B1.Digest
