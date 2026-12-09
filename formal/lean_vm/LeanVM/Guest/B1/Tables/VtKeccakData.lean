/-
  LeanVM.Guest.B1.Tables.VtKeccakData

  `verify_tables`' honest valuation writes its Fiat-Shamir permutations' data words.
-/

module

public import LeanVM.Guest.B1.Fs.ChainData
public import LeanVM.Guest.B1.Tables.VtC.AWeight
import LeanVM.Guest.B1.Tables.VtC.AMain
import LeanVM.Guest.B1.Tables.VtC.FComplete
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# The chains' data words

`chainData_msg`: a chain whose permutations take four scalars each but the last (`Blocks4`) writes its data
words from `S` when each writes the cells of the sponge `msgSponges` gives it, of the scalars the chain takes.

`vt_chainsData`: on the honest valuation, `verify_tables`' chains (`vtChains`) write their data words from the
states `VtHonest.vtS`: the oracle (`vtW`) answers each permutation's cells with the sponges of `VtHonest.vtMsg`
(`vtPermW`), and the scalars the chains take are those words, read off the stream (the framework words, the
share's first three, the bytecode's value and the grind's nonce) and the sent evaluations. Kernel tables name the
chains' cells: their scalars' values, their keys in the oracle's tables, their atoms in the body.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-! ## Chains absorbing a message -/

/-- Each permutation takes four scalars but the last, which takes one to four. -/
def Blocks4 : List PermSpec → Bool
  | [] => true
  | [p] => Nat.ble 1 p.cells.length && Nat.ble p.cells.length 4
  | p :: q :: ps => p.cells.length == 4 && Blocks4 (q :: ps)

theorem blocks4_head {q : PermSpec} {ps : List PermSpec} (h : Blocks4 (q :: ps) = true) :
    1 ≤ q.cells.length := by
  cases ps with
  | nil => simp only [Blocks4, Bool.and_eq_true, Nat.ble_eq] at h; exact h.1
  | cons r rs => simp only [Blocks4, Bool.and_eq_true, beq_iff_eq] at h; omega

/-- The scalars a chain takes are its cells' values with their tags. -/
theorem flatMap_pend (σ : Val) (ps : List PermSpec) :
    ps.flatMap (·.pend σ) =
      (ps.flatMap fun p ↦ p.cells.map fun q ↦ (q.1, q.2.2)).map fun q ↦ (σ q.1, q.2) := by
  simp [PermSpec.pend, List.map_flatMap, Function.comp_def]

theorem msgSponges_short (S : KeccakState) :
    ∀ (ps : List (E × ℕ)), ps.length ≤ 4 → msgSponges S ps = [⟨S, ps⟩]
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

/-- The last sponge of a message is `msgLast`. -/
theorem msgSponges_getD_last (d : Fs) : ∀ (S : KeccakState) (ps : List (E × ℕ)),
    (msgSponges S ps).getD ((ps.length - 1) / 4) d = msgLast S ps
  | S, a :: b :: e :: f :: g :: rest => by
    rw [msgSponges, msgLast_block, show ((a :: b :: e :: f :: g :: rest).length - 1) / 4 =
      ((g :: rest).length - 1) / 4 + 1 by simp only [List.length_cons]; omega, List.getD_cons_succ]
    exact msgSponges_getD_last d _ (g :: rest)
  | S, [] | S, [_] | S, [_, _] | S, [_, _, _] | S, [_, _, _, _] => by
    rw [msgSponges_short S _ (by simp), msgLast_short S _ (by simp)]
    simp

/-- **A chain absorbing a message in blocks of four writes its data words**: from `S`, when each permutation
writes the cells of the sponge `msgSponges` gives it, of the scalars the chain takes. -/
theorem chainData_msg {σ : Val} {d : Fs} : ∀ {S : KeccakState} {ps : List PermSpec}, Blocks4 ps = true →
    (∀ j (hj : j < ps.length),
      σ ps[j].c = challengeOf ((msgSponges S (ps.flatMap (·.pend σ))).getD j d).perm ∧
      σ ps[j].d = powCell ((msgSponges S (ps.flatMap (·.pend σ))).getD j d).perm) →
    ChainData σ S ps
  | _, [], _, _ => trivial
  | S, [p], hb, h => by
    simp only [Blocks4, Bool.and_eq_true, Nat.ble_eq] at hb
    have e : msgSponges S ([p].flatMap (·.pend σ)) = [⟨S, p.pend σ⟩] := by
      rw [List.flatMap_singleton]
      exact msgSponges_short S _ (by simp [PermSpec.pend]; omega)
    obtain ⟨h1, h2⟩ := h 0 (by simp)
    rw [e] at h1 h2
    exact ⟨h1, h2, trivial⟩
  | S, p :: q :: ps, hb, h => by
    have hq := blocks4_head (by simp only [Blocks4, Bool.and_eq_true] at hb; exact hb.2)
    simp only [Blocks4, Bool.and_eq_true, beq_iff_eq] at hb
    have hl4 : (p.pend σ).length = 4 := by simpa [PermSpec.pend] using hb.1
    obtain ⟨a, b, e, f, hp⟩ : ∃ a b e f, p.pend σ = [a, b, e, f] := by
      match p.pend σ, hl4 with
      | [a, b, e, f], _ => exact ⟨a, b, e, f, rfl⟩
    obtain ⟨g, r, hg⟩ : ∃ g r, q.pend σ = g :: r := by
      cases hc : q.pend σ with
      | nil =>
        have := congrArg List.length hc
        simp only [PermSpec.pend, List.length_map, List.length_nil] at this
        omega
      | cons g r => exact ⟨g, r, rfl⟩
    have hm : msgSponges S ((p :: q :: ps).flatMap (·.pend σ)) =
        ⟨S, p.pend σ⟩ :: msgSponges (p.out σ S) ((q :: ps).flatMap (·.pend σ)) := by
      simp only [List.flatMap_cons, hp, hg, List.cons_append, List.nil_append, PermSpec.out]
      rw [msgSponges]
    obtain ⟨h1, h2⟩ := h 0 (by simp)
    rw [hm] at h1 h2
    refine ⟨h1, h2, chainData_msg (d := d) hb.2 fun j hj ↦ ?_⟩
    have := h (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
    rw [hm] at this
    simpa using this

/-! ## The chains, by the kernel -/

/-- The first permutation of chain `k`, in the order of all of them. -/
noncomputable def vtBase (k : ℕ) : ℕ := ((vtChains.take k).map List.length).sum

theorem vtChains_length : vtChains.length = 3 := by decide +kernel

theorem vtChains_blocks : ∀ k < 3, Blocks4 (vtChains.getD k []) = true := by decide +kernel

/-- Permutation `j` of chain `k`: its place in the order, its cells' keys. -/
theorem vtChains_at : ∀ k < 3, ∀ j < (vtChains.getD k []).length,
    vtBase k + j < vtChains.flatten.length ∧ chainIdx (vtChains.map List.length) (vtBase k + j) = (k, j) ∧
    ((vtChains.getD k [])[j]?).map (fun p ↦ (idxOfR vtPermKeys p.c.idx, idxOfR vtPermKeys p.d.idx)) =
      some (2 * (vtBase k + j), 2 * (vtBase k + j) + 1) := by
  decide +kernel

/-- A `KECCAK` atom. -/
def keccakB : Stmt → Bool
  | .atom (.keccak ..) => true
  | _ => false

/-- The permutations' atoms are the body's `KECCAK`s, in order. -/
theorem vtChains_atoms :
    stmtsEqb (vtChains.flatten.map fun p ↦ .atom p.atom) (vtPre.filter keccakB) = true := by
  decide +kernel

/-- The permutations' cells the oracle's table answers: the share's first challenge, `ξ`'s cells, `rm`. -/
theorem vtPermKeys_keyed :
    vtPermKeys.filter (fun i ↦ decide (idxOfR vtWKeys i < 268 + gcW vtXiBits + 10)) =
      [val% «verify_tables» "nxt[0]@2", val% «verify_tables» "nxt[0]@3", val% «verify_tables» "nxt[1]@3",
        val% «verify_tables» "nxt[0]@58"] := by
  decide +kernel

theorem vtPermKeys_keyedAt :
    idxOfR vtPermKeys (val% «verify_tables» "nxt[0]@2") = 2 * 1 ∧
    idxOfR vtPermKeys (val% «verify_tables» "nxt[0]@3") = 2 * 2 ∧
    idxOfR vtPermKeys (val% «verify_tables» "nxt[1]@3") = 2 * 2 + 1 ∧
    idxOfR vtPermKeys (val% «verify_tables» "nxt[0]@58") = 2 * 57 ∧
    chainIdx (vtChains.map List.length) 1 = (0, 1) ∧ chainIdx (vtChains.map List.length) 2 = (1, 0) ∧
    chainIdx (vtChains.map List.length) 57 = (2, 54) ∧ 57 < vtChains.flatten.length := by
  decide +kernel

/-- The scalars of the framework and share chain: the framework words and the share's first three. -/
theorem vtChain0_cells : (vtChains.getD 0 []).flatMap (fun p ↦ p.cells.map fun q ↦ (q.1, q.2.2)) =
    [(.n (val% «verify_tables» "rate[0]@1"), 1), (.n (val% «verify_tables» "rate[2]@1"), 1),
      (.n (val% «verify_tables» "rate[4]@1"), 1), (.n (val% «verify_tables» "rate[6]@1"), 1),
      (.n (val% «verify_tables» "rate[0]@2"), 1), (.n (val% «verify_tables» "rate[2]@2"), 1),
      (.n (val% «verify_tables» "rate[4]@2"), 1)] := by
  decide +kernel

/-- The scalars of the grind's chain: the bytecode's value and the nonce. -/
theorem vtChain1_cells : (vtChains.getD 1 []).flatMap (fun p ↦ p.cells.map fun q ↦ (q.1, q.2.2)) =
    [(.n (val% «verify_tables» "rate[0]@3"), 1), (.n (val% «verify_tables» "rate[2]@3"), 4)] := by
  decide +kernel

/-- The scalars of the evaluations' chain: each evaluation's rate cell. -/
theorem vtChain2_cells : (vtChains.getD 2 []).flatMap (fun p ↦ p.cells.map fun q ↦ (q.1, q.2.2)) =
    (List.range vtNEv).map fun k ↦ (.n (vtEvB k + 1), 1) := by
  decide +kernel

/-! ## The oracle at the permutations' cells -/

section
variable (H : VtHonest)

theorem vtPermW_c {i m : ℕ} (hi : vtPermKeys.idxOf i = 2 * m) (hm : m < vtChains.flatten.length) :
    vtPermW H i = challengeOf (H.vtSp m).perm := by
  have := getD_flatMap_const' (S := 2) (0 : E)
    (fun m ↦ [challengeOf (H.vtSp m).perm, powCell (H.vtSp m).perm]) (fun _ ↦ rfl) _ m 0 hm (by norm_num)
  rw [vtPermW, hi, vtPermVals]
  simpa using this

theorem vtPermW_d {i m : ℕ} (hi : vtPermKeys.idxOf i = 2 * m + 1) (hm : m < vtChains.flatten.length) :
    vtPermW H i = powCell (H.vtSp m).perm := by
  have := getD_flatMap_const' (S := 2) (0 : E)
    (fun m ↦ [challengeOf (H.vtSp m).perm, powCell (H.vtSp m).perm]) (fun _ ↦ rfl) _ m 1 hm (by norm_num)
  rw [vtPermW, hi, vtPermVals]
  simpa using this

theorem vtSp_at {m k j : ℕ} (hc : chainIdx (vtChains.map List.length) m = (k, j)) :
    H.vtSp m = (msgSponges (H.vtS k) (H.vtMsg k)).getD j ⟨H.vtS k, []⟩ := by
  simp only [VtHonest.vtSp, hc]

theorem absorbAll_pairs (s : Fs) (xs : List E) (t : ℕ) : s.absorbAll xs t = s.absorbPairs (xs.map (·, t)) := by
  simp [Fs.absorbAll, Fs.absorbPairs, List.foldl_map]

/-- The slot sumcheck's sponge after its last round: nothing waits. -/
theorem vt_bcLast : (bcRec (bcS0 H.s1 H.bcW) H.share (bcWs H.bcW) busBits).1 = ⟨H.vtS 1, []⟩ := rfl

/-- The sponge `ξ`'s nonce's permutation permutes: the bytecode's value and the nonce wait. -/
theorem vt_nonceFs : H.sB.absorb H.nc dsPowNonce = ⟨H.vtS 1, [(H.bv, dsObserve), (H.nc, dsPowNonce)]⟩ := by
  have e : H.sB = ⟨H.vtS 1, [(H.bv, dsObserve)]⟩ := by
    rw [VtHonest.sB, bcEnd, show H.bcW.getD 0 0 = H.share from rfl, vt_bcLast]
    simp [Fs.absorb, rateScalars, VtHonest.bv]
  rw [e]
  simp [Fs.absorb, rateScalars]

/-- **The oracle answers the permutations' cells with their words.** -/
theorem vtW_permKey (h : H.Ok) (hs : VtShape H) (B : VtBases) {i : ℕ} (hi : i ∈ vtPermKeys) :
    vtW H B i = vtPermW H i := by
  by_cases hk : vtWKeys.idxOf i < 268 + gcW vtXiBits + 10
  swap
  · exact vtW_perm H B (Nat.le_of_not_lt hk)
  have hm : i ∈ vtPermKeys.filter (fun i ↦ decide (idxOfR vtWKeys i < 268 + gcW vtXiBits + 10)) :=
    List.mem_filter.mpr ⟨hi, by simpa [idxOfR_eq] using hk⟩
  rw [vtPermKeys_keyed] at hm
  obtain ⟨k0, k1, k2, k3, c1, c2, c57, h57⟩ := vtPermKeys_keyedAt
  simp only [idxOfR_eq] at k0 k1 k2 k3
  obtain ⟨a0, a1, a2, a3, hxa⟩ : ∃ a0 a1 a2 a3, H.xs4 = [a0, a1, a2, a3] := by
    match H.xs4, h.hx4 with
    | [a0, a1, a2, a3], _ => exact ⟨a0, a1, a2, a3, rfl⟩
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, hb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, H.bcW = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
    match H.bcW, h.hbcW with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩
  have hξ : H.sB.grindSqueeze vtXiBits H.nc = (challengeOf (H.sB.nonceState H.nc), ⟨H.sB.nonceState H.nc, []⟩) :=
    Fs.grindSqueeze_pos _ vtXiBits_ne _
  have hns : H.sB.nonceState H.nc = (H.vtSp 2).perm := by
    rw [vtSp_at H c2, Fs.nonceState, vt_nonceFs,
      show H.vtMsg 1 = [(H.bv, dsObserve), (H.nc, dsPowNonce)] from rfl, msgSponges_short _ _ (by simp)]
    rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · rw [(vtW_bc H B).1, vtPermW_c H k0 (by omega), vtSp_at H c1]
    have e1 : H.s1 = ⟨H.S, H.xs4.map (·, dsObserve)⟩ := by
      rw [VtHonest.s1, absorbAll_short _ _ _ (by simp [VtHonest.s0, h.hx4])]
      rfl
    have hm0 : H.vtMsg 0 = [(a0, dsObserve), (a1, dsObserve), (a2, dsObserve), (a3, dsObserve),
        (b0, dsObserve), (b1, dsObserve), (b2, dsObserve)] := by
      simp [VtHonest.vtMsg, hxa, hb]
    have hsp : (msgSponges (H.vtS 0) (H.vtMsg 0)).getD 1 ⟨H.vtS 0, []⟩ =
        ⟨(⟨H.S, [(a0, dsObserve), (a1, dsObserve), (a2, dsObserve), (a3, dsObserve)]⟩ : Fs).perm,
          [(b0, dsObserve), (b1, dsObserve), (b2, dsObserve)]⟩ := by
      rw [hm0, msgSponges, msgSponges_short _ _ (by simp)]
      rfl
    rw [hsp]
    show bcCh (bcS0 H.s1 H.bcW) (H.bcW.getD 0 0) (bcWs H.bcW) 0 = _
    simp only [bcCh, bcRec, bcS0, Fs.squeeze, e1, hxa, hb]
    simp [Fs.absorbAll, Fs.absorb, rateScalars, bcWs]
  · rw [(vtW_chal H B).1, vtPermW_c H k1 (by omega), ← hns, VtHonest.ξ, hξ]
  · rw [(vtW_grind H B).1, vtPermW_d H k2 (by omega), ← hns]
    rfl
  · rw [(vtW_chal H B).2, vtPermW_c H k3 h57, vtSp_at H c57]
    have hsl : H.sentW.length = vtNEv :=
      vt_sent_length (vt_rowsT_fst hs.hr) (vt_evsT_shape h hs.hr).1 (vt_evsT_shape h hs.hr).2
    have e54 : 54 = ((H.sentW.map (·, dsObserve)).length - 1) / 4 := by
      rw [List.length_map, hsl]; decide
    rw [show H.vtMsg 2 = H.sentW.map (·, dsObserve) from rfl, show H.vtS 2 = H.s2.state from rfl, e54,
      msgSponges_getD_last, msgLast_perm, VtHonest.rm, VtHonest.s3, absorbAll_pairs]
    rfl

end

/-! ## The honest valuation's data words -/

section
variable {H : VtHonest} {rd : Reader} {o : ℕ} {B : VtBases}

local notation "σh" => vtσ rd (vtW H (B.at o)) (H.args B)

/-- A permutation's challenge and second cells hold the oracle's words. -/
theorem vt_permOut {p : PermSpec} (hp : p ∈ vtChains.flatten) :
    σh p.c = vtW H (B.at o) p.c.idx ∧ σh p.d = vtW H (B.at o) p.d.idx := by
  have hs : Stmt.atom p.atom ∈ vtPre := by
    have h1 : Stmt.atom p.atom ∈ vtPre.filter keccakB := by
      rw [← stmtsEqb_sound vtChains_atoms]; exact List.mem_map_of_mem hp
    exact List.mem_of_mem_filter h1
  have g := vt_goodS (rd := rd) (w := vtW H (B.at o)) (args := H.args B) rfl hs
  simp only [PermSpec.atom, GoodS, fixNe, Good] at g
  exact ⟨g.2.2 _ (by simp), g.2.2 _ (by simp)⟩

/-- **Permutation `j` of chain `k` writes its sponge's cells.** -/
theorem vt_permCD (h : H.Ok) (hs : VtShape H) {k : ℕ} (hk : k < 3) {j : ℕ}
    (hj : j < (vtChains.getD k []).length) :
    σh (vtChains.getD k [])[j].c =
        challengeOf ((msgSponges (H.vtS k) (H.vtMsg k)).getD j ⟨H.vtS k, []⟩).perm ∧
      σh (vtChains.getD k [])[j].d =
        powCell ((msgSponges (H.vtS k) (H.vtMsg k)).getD j ⟨H.vtS k, []⟩).perm := by
  obtain ⟨hlt, hci, hix⟩ := vtChains_at k hk j hj
  rw [List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq, Prod.mk.injEq, idxOfR_eq,
    idxOfR_eq] at hix
  have hk' : k < vtChains.length := by rw [vtChains_length]; exact hk
  have hp : (vtChains.getD k [])[j] ∈ vtChains.flatten :=
    List.mem_flatten.mpr ⟨_, by rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk',
      List.getElem_mem hj⟩
  have hkey : ∀ v ∈ [(vtChains.getD k [])[j].c, (vtChains.getD k [])[j].d], v.idx ∈ vtPermKeys := fun v hv ↦
    List.mem_flatMap.mpr ⟨_, hp, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; rcases hv with
      rfl | rfl <;> simp⟩
  obtain ⟨oc, od⟩ := vt_permOut (rd := rd) (o := o) (B := B) (H := H) hp
  rw [oc, od, vtW_permKey H h hs _ (hkey _ (by simp)), vtW_permKey H h hs _ (hkey _ (by simp)),
    vtPermW_c H hix.1 hlt, vtPermW_d H hix.2 hlt, vtSp_at H hci]
  exact ⟨rfl, rfl⟩

/-- **Chain `k` writes its data words**, when the scalars it takes are `vtMsg k`. -/
theorem vt_chainData (h : H.Ok) (hs : VtShape H) {k : ℕ} (hk : k < 3)
    (hm : (vtChains.getD k []).flatMap (·.pend σh) = H.vtMsg k) :
    ChainData σh (H.vtS k) (vtChains.getD k []) :=
  chainData_msg (d := ⟨H.vtS k, []⟩) (vtChains_blocks k hk) fun j hj ↦ by
    rw [hm]; exact vt_permCD h hs hk hj

/-- **What the honest valuation gives `verify_tables`' decoration**: each chain's scalars are its message
(`vtMsg`), its round records at `zc_rounds` hold the table sumcheck's honest records, its last round record is at
`zc_rounds·g^(3n)`, the stream holds the framework words, the share's words and `ξ`'s nonce. -/
theorem vt_kvals (h : H.Ok) (hs : VtShape H) (hB : MemL rd (bufL o H.sizes (H.ownW B)))
    (hL : MemL rd (H.linL B)) :
    (∀ k < 3, (vtChains.getD k []).flatMap (·.pend σh) = H.vtMsg k) ∧
      σh (.n (val% «verify_tables» "zc_rounds")) = vtW H (B.at o) (val% «verify_tables» "zc_rounds") ∧
      σh (.n (val% «verify_tables» "zc_last")) =
        vtW H (B.at o) (val% «verify_tables» "zc_rounds") * gen ^ (3 * H.n) ∧
      ReadsAt rd (vtW H (B.at o) (val% «verify_tables» "zc_rounds"))
        (zcRoundsW (fun _ ↦ 0) H.Sz H.target (vtCurZ B) H.xsR H.n) ∧
      ReadsAt rd (ofK (addressOfIndex B.cur)) (H.xs4 ++ H.bcW ++ [H.nc]) := by
  have hl : (H.args B).length = 18 := rfl
  have hm : MemLay rd (H.linL (B.at o) ++ H.ownL (B.at o)) := fun q hq ↦
    (List.mem_append.mp hq).elim (hL q) (hB q)
  set c := ofK (addressOfIndex B.cur) with hc
  have pc : σh (.n (val% «verify_tables» "cursor@1")) = c := vt_param hl (by norm_num)
  obtain ⟨a0, a1, a2, a3, hxa⟩ : ∃ a0 a1 a2 a3, H.xs4 = [a0, a1, a2, a3] := by
    match H.xs4, h.hx4 with
    | [a0, a1, a2, a3], _ => exact ⟨a0, a1, a2, a3, rfl⟩
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, hb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, H.bcW = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
    match H.bcW, h.hbcW with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩
  -- the stream
  have mCur : ReadsAt rd c H.curW := vt_lin_reads (q := ((B.at o).cur, H.curW)) hm (by simp [VtHonest.linL])
  have mW := mCur
  rw [VtHonest.curW, VtHonest.words, tbReadsAt_append, tbReadsAt_append, tbReadsAt_append,
    tbReadsAt_append] at mW
  obtain ⟨⟨⟨⟨mX4, mBc⟩, mNc⟩, -⟩, mSent⟩ := mW
  simp only [List.length_append, h.hx4, h.hbcW, h.hxR, List.length_cons, List.length_nil] at mBc mNc mSent
  have mPre : ReadsAt rd c (H.xs4 ++ H.bcW ++ [H.nc]) :=
    tbReadsAt_append.mpr ⟨tbReadsAt_append.mpr ⟨mX4, by rw [h.hx4]; exact mBc⟩, by
      simpa [h.hx4, h.hbcW] using mNc⟩
  rw [hxa, hb] at mPre
  simp only [List.cons_append, List.nil_append] at mPre
  have rdc : ∀ (d : V) (n off : ℕ) (x : E),
      stmtsEqb [.atom (.load d (.n (val% «verify_tables» "cursor@1")) off)] ((vtAt n).take 1) = true →
      Atom.load d (.n (val% «verify_tables» "cursor@1")) off ∉ vtSL → LoadHolds rd c off x → σh d = x :=
    fun d n off x heq hS hx ↦ (vt_readAt (rd := rd) (w := vtW H (B.at o)) hl n heq hS (by rw [pc]; exact hx)).1
  -- the framework words and the share's first three
  have x1 := rdc (.n (val% «verify_tables» "x@1")) 741 0 a0
    (by decide +kernel) (by decide +kernel) (mPre 0 (by norm_num))
  have x2 := rdc (.n (val% «verify_tables» "x@2")) 746 1 a1
    (by decide +kernel) (by decide +kernel) (mPre 1 (by norm_num))
  have x3 := rdc (.n (val% «verify_tables» "x@3")) 1022 2 a2
    (by decide +kernel) (by decide +kernel) (mPre 2 (by norm_num))
  have x4 := rdc (.n (val% «verify_tables» "x@4")) 1037 3 a3
    (by decide +kernel) (by decide +kernel) (mPre 3 (by norm_num))
  have x5 := rdc (.n (val% «verify_tables» "x@5")) 1330 4 b0
    (by decide +kernel) (by decide +kernel) (mPre 4 (by norm_num))
  have x6 := rdc (.n (val% «verify_tables» "x@6")) 1334 5 b1
    (by decide +kernel) (by decide +kernel) (mPre 5 (by norm_num))
  have x7 := rdc (.n (val% «verify_tables» "x@7")) 1338 6 b2
    (by decide +kernel) (by decide +kernel) (mPre 6 (by norm_num))
  have r1 := vt_copyAt (rd := rd) (w := vtW H (B.at o)) hl 742 (d := .n (val% «verify_tables» "rate[0]@1"))
    (x := .n (val% «verify_tables» "x@1")) (by decide +kernel)
  have r2 := vt_copyAt (rd := rd) (w := vtW H (B.at o)) hl 747 (d := .n (val% «verify_tables» "rate[2]@1"))
    (x := .n (val% «verify_tables» "x@2")) (by decide +kernel)
  have r3 := vt_copyAt (rd := rd) (w := vtW H (B.at o)) hl 1023 (d := .n (val% «verify_tables» "rate[4]@1"))
    (x := .n (val% «verify_tables» "x@3")) (by decide +kernel)
  have r4 := vt_copyAt (rd := rd) (w := vtW H (B.at o)) hl 1038 (d := .n (val% «verify_tables» "rate[6]@1"))
    (x := .n (val% «verify_tables» "x@4")) (by decide +kernel)
  have r5 := vt_copyAt (rd := rd) (w := vtW H (B.at o)) hl 1331 (d := .n (val% «verify_tables» "rate[0]@2"))
    (x := .n (val% «verify_tables» "x@5")) (by decide +kernel)
  have r6 := vt_copyAt (rd := rd) (w := vtW H (B.at o)) hl 1335 (d := .n (val% «verify_tables» "rate[2]@2"))
    (x := .n (val% «verify_tables» "x@6")) (by decide +kernel)
  have r7 := vt_copyAt (rd := rd) (w := vtW H (B.at o)) hl 1339 (d := .n (val% «verify_tables» "rate[4]@2"))
    (x := .n (val% «verify_tables» "x@7")) (by decide +kernel)
  -- the bytecode's value and the nonce, past the cursor the last tail round returns
  have g3 := vt_goodAt (rd := rd) (w := vtW H (B.at o)) hl 1356
    (.call 9 [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"),
      .n (val% «verify_tables» "bc_claim@3"), .n (val% «verify_tables» "tabs")]
      [.n (val% «verify_tables» "bfs0@3"), .n (val% «verify_tables» "cursor@4"),
        .n (val% «verify_tables» "bc_claim@4"), .n (val% «verify_tables» "bc_r@3")]) (by decide +kernel)
  simp only [GoodS, fixNe] at g3
  have vc4 : σh (.n (val% «verify_tables» "cursor@4")) = c * gen ^ 13 :=
    (g3 _ (by simp)).trans (vtW_bc H (B.at o)).2.2.2.2.2.2.2.1
  have x8 := (vt_readAt (rd := rd) (w := vtW H (B.at o)) hl 1358 (d := .n (val% «verify_tables» "x@8"))
    (p := .n (val% «verify_tables» "cursor@4")) (off := 0) (by decide +kernel) (by decide +kernel)
    (by rw [vc4, loadHolds_mul_gen_pow]; exact (mPre 13 (by norm_num) : LoadHolds rd c 13 b9))).1
  have xn := (vt_readAt (rd := rd) (w := vtW H (B.at o)) hl 1858
    (d := .n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))
    (p := .n (val% «verify_tables» "cursor@4")) (off := 1) (by decide +kernel) (by decide +kernel)
    (by rw [vc4, loadHolds_mul_gen_pow]; exact (mPre 14 (by norm_num) : LoadHolds rd c 14 H.nc))).1
  have r8 := vt_copyAt (rd := rd) (w := vtW H (B.at o)) hl 1359 (d := .n (val% «verify_tables» "rate[0]@3"))
    (x := .n (val% «verify_tables» "x@8")) (by decide +kernel)
  have r9 := vt_copyAt (rd := rd) (w := vtW H (B.at o)) hl 1859 (d := .n (val% «verify_tables» "rate[2]@3"))
    (x := .n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")) (by decide +kernel)
  -- the evaluations, past the cursor the last round record holds
  have hn31 : H.n < 31 := by
    obtain ⟨t, ht, e⟩ := vt_n_ex hs.hr
    have := hs.hτ31 t ht
    rw [← e]; exact this
  have gn := (vt_loopVals H B (B.at o) rd).1
  have zR : σh (.n (val% «verify_tables» "zc_rounds")) = vtW H (B.at o) (val% «verify_tables» "zc_rounds") :=
    vt_allocAt (rd := rd) (w := vtW H (B.at o)) hl 1930 (k := 105) (by decide +kernel)
  have oR : ReadsAt rd (vtW H (B.at o) (val% «verify_tables» "zc_rounds"))
      (zcRoundsW (fun _ ↦ 0) H.Sz H.target (vtCurZ B) H.xsR H.n) := by
    have := vt_own_reads' hm (j := 91) (by norm_num) vtAllocVars_Z.1 (ownW_getD_Z H (B.at o) (k := 0) (by norm_num))
    simp only [List.getD_cons_zero] at this
    exact tbReads_unpad this (by rw [zcRoundsW_len]; omega)
  have m0 := vt_mulAt (rd := rd) (w := vtW H (B.at o)) hl 1944 (d := val% «verify_tables» "zc_last~0")
    (x := val% «verify_tables» "g_zc_n") (y := val% «verify_tables» "g_zc_n") (by norm_num) (by norm_num)
    (by decide +kernel)
  have m1 := vt_mulAt (rd := rd) (w := vtW H (B.at o)) hl 1945 (d := val% «verify_tables» "zc_last~1")
    (x := val% «verify_tables» "zc_last~0") (y := val% «verify_tables» "g_zc_n") (by norm_num) (by norm_num)
    (by decide +kernel)
  have m2 := vt_mulAt (rd := rd) (w := vtW H (B.at o)) hl 1946 (d := val% «verify_tables» "zc_last")
    (x := val% «verify_tables» "zc_rounds") (y := val% «verify_tables» "zc_last~1") (by norm_num) (by norm_num)
    (by decide +kernel)
  have hlast : σh (.n (val% «verify_tables» "zc_last")) =
      vtW H (B.at o) (val% «verify_tables» "zc_rounds") * gen ^ (3 * H.n) := by
    rw [m2, m1, m0, gn, zR]; ring
  have c5 := (vt_readAt (rd := rd) (w := vtW H (B.at o)) hl 1948 (d := .n (val% «verify_tables» "cursor@5"))
    (p := .n (val% «verify_tables» "zc_last")) (off := 1) (by decide +kernel) (by decide +kernel)
    (by rw [hlast]; exact (zc_rec_parts (zcRoundsW_reads oR H.n le_rfl)).2.1)).1
  have hsl : H.sentW.length = vtNEv :=
    vt_sent_length (vt_rowsT_fst hs.hr) (vt_evsT_shape h hs.hr).1 (vt_evsT_shape h hs.hr).2
  have hevC : ReadsAt rd (σh (.n (val% «verify_tables» "cursor@5"))) H.sentW := by
    rw [c5, vtCurZ, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
      show 13 + (2 + 3 * H.n) = 4 + 10 + (0 + 1) + 3 * H.n by omega]
    exact mSent
  have ev : ∀ k < vtNEv, σh (.n (vtEvB k + 1)) = H.sentW.getD k 0 := fun k hk ↦ by
    have heq := vtEval_check k hk
    have hs' : Stmt.atom (.copy (.n (vtEvB k + 1)) (.n (vtEvB k))) ∈ vtPre :=
      vt_mem_slice (vtPre_drop _ ▸ heq) (by simp [vtEvalT, fsNextT, fsPackT, vtEvB_eq])
    have g := vt_goodS (rd := rd) (w := vtW H (B.at o)) hl hs'
    simp only [GoodS, fixNe, Good] at g
    rw [g]
    exact (vtF_evRead (rd := rd) (w := vtW H (B.at o)) hl hevC (by rw [hsl]) hk).2
  -- the chains' messages
  have mPre' : ReadsAt rd c (H.xs4 ++ H.bcW ++ [H.nc]) :=
    tbReadsAt_append.mpr ⟨tbReadsAt_append.mpr ⟨mX4, by rw [h.hx4]; exact mBc⟩, by
      simpa [h.hx4, h.hbcW] using mNc⟩
  refine ⟨fun k hk => ?_, zR, hlast, oR, mPre'⟩
  rw [flatMap_pend]
  interval_cases k
  · rw [vtChain0_cells]
    simp only [List.map_cons, List.map_nil, VtHonest.vtMsg, hxa, hb, r1, r2, r3, r4, r5, r6, r7, x1, x2, x3, x4,
      x5, x6, x7]
    rfl
  · rw [vtChain1_cells]
    simp only [List.map_cons, List.map_nil, VtHonest.vtMsg, VtHonest.bv, hb, r8, r9, x8, xn]
    rfl
  · rw [vtChain2_cells, List.map_map, show H.vtMsg 2 = H.sentW.map (·, dsObserve) from rfl]
    apply List.ext_getElem (by simp [hsl])
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, ev i h1,
      List.getD_eq_getElem _ _ (by rw [hsl]; exact h1)]
    rfl


/-- **`verify_tables`' chains write their data words** on its honest valuation, from the states `H.vtS`: the
one its token parameter names, the one the last `opening_tail_round` returns, the one the table sumcheck's last
round record holds. -/
theorem vt_chainsData (h : H.Ok) (hs : VtShape H) (hB : MemL rd (bufL o H.sizes (H.ownW B)))
    (hL : MemL rd (H.linL B)) : ChainsData σh H.vtS vtChains := by
  intro k hk
  rw [vtChains_length] at hk
  rw [← List.getD_eq_getElem _ [] (by rw [vtChains_length]; exact hk)]
  exact vt_chainData h hs hk ((vt_kvals h hs hB hL).1 k hk)
end

end
end LeanVM.Guest.B1.Tables
