/-
  LeanVM.Guest.B1.Digest.ClaimListAtTB

  `claim_list_digest` in the uniform placed form by trees of honest shape popping its claims' entries, within a
  bound of its words before the memory (`clB`).
-/

module

public import LeanVM.Guest.B1.Digest.ClaimListAt
public import LeanVM.Guest.B1.Digest.ClaimListPops
public import LeanVM.Guest.B1.Digest.LoopAtP
public import LeanVM.Guest.B1.Digest.MonoAtP
public import LeanVM.Guest.B1.Digest.MonoAtNP
import LeanVM.Guest.B1.Digest.PlacedLib
import LeanVM.Guest.B1.Digest.LoopComplete
public import LeanVM.Guest.B1.Digest.ClaimListCChk
import LeanVM.Guest.B1.Main.KidsT
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.claim_list_digest
import LeanVM.Guest.Data.ValNames.claim_list_chain
import LeanVM.Guest.Data.ValNames.claim_list_tail
import LeanVM.Guest.B1.Main.NodeHonestAt
import LeanVM.Guest.B1.Main.RelAtInP
import LeanVM.Guest.B1.Digest.ClaimListCLast
import LeanVM.Guest.B1.Digest.ChildListAt
import LeanVM.Guest.B1.Digest.ChildListAt0
import LeanVM.Guest.B1.Digest.CompleteSmall
import LeanVM.Guest.B1.Sig.CwComplete
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# `claim_list_digest`, within bounds, with its pops

`chB fs n`: `claim_list_chain`'s words on `n = 136a + 17b + c` claims: its frame, its chain buffer `13 (a + b + 1)`,
`claim_list_chain_loop0`'s `a` frames and `claim_list_chain_loop1`'s `b` (each loop's tail call, entered or not),
`claim_list_tail`'s frame and `claim_list_last__L{c}`'s. `clB fs SB n`: `claim_list_digest`'s, its frame and, when
`n ≠ 0`, `list_split`'s static bound `SB fn_idx% «list_split»` and `chB`.

The claims' cells sit at `g^eP` and the byte table at `g^eB` among the caller's words; each claim's tail cells are
words below `2^16` (`TailWords`), as `claim_tails` stores them. A frame loop's block (`grp_blocksP`, from `grp_core`)
and `claim_list_last__L{k}` (`clLast_completeAtBP`, from `clLast_core`) are evaluated on the honest marks, the bytes
of the tail cells (`tailOrc`); their loads read the chain buffer, the cells and the byte table, their range checks
the memory below `2^κ`. Each pops its claims' entries (`claimsPops`): the cells, then the marks.

* `grpLoop_completeAtBP`: a frame loop over `M` frames; `tail_completeAtBP`: `claim_list_tail`'s dispatch;
* `claim_list_chain_completeAtTBP`, `claim_list_digest_completeAtTBP`: the list, by trees of honest shape popping
  `claimsPops`, `clPops`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Guest.Memory (atomUnplaced)
open LeanVM.Guest.B1 (CompleteAtD CompleteAtDT CompleteAtDTB CompleteAtDTBR KidsDTB KidsDTBR kidsFromInT_of_kidsDTB
  kidsFromInT_of_kidsDTBR kidsBoundL Returns Kid DisjL Within disj_append completeAtDTB_of_relIn regionsOk_of
  within_append LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds exists_of_length_succ limb0_gen_pow_mul reads_of_memL regionL_of_mem)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## Bounds, `list_split` -/

/-- **`claim_list_chain`'s words** on `n = 136a + 17b + c` claims: its frame, its chain buffer `13 (a + b + 1)`,
`claim_list_chain_loop0`'s `a` frames and `claim_list_chain_loop1`'s `b` with each loop's tail call,
`claim_list_tail`'s frame and `claim_list_last__L{c}`'s. -/
def chB (fs : FnId → ℕ) (n : ℕ) : ℕ :=
  fs fn_idx% «claim_list_chain» + 13 * (n / 136 + n % 136 / 17 + 1) +
    ((if n / 136 ≠ 0 then n / 136 * fs fn_idx% «claim_list_chain_loop0» + fs (tailKey fn_idx% «claim_list_chain_loop0»)
        else fs (tailKey fn_idx% «claim_list_chain_loop0»)) +
      ((if n % 136 / 17 ≠ 0 then n % 136 / 17 * fs fn_idx% «claim_list_chain_loop1» +
          fs (tailKey fn_idx% «claim_list_chain_loop1»)
        else fs (tailKey fn_idx% «claim_list_chain_loop1»)) +
        ((fs fn_idx% «claim_list_tail» + (fs (clNames.getD (n % 17) 0) + 0)) + 0)))

/-- **`claim_list_digest`'s words** on `n` claims: its frame; when `n ≠ 0`, `list_split`'s bound and `chB`. -/
def clB (fs : FnId → ℕ) (SB : FnId → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then fs fn_idx% «claim_list_digest» else
    fs fn_idx% «claim_list_digest» + (SB fn_idx% «list_split» + (chB fs n + 0))

/-- `list_split` within its static bound. -/
theorem list_split_completeAtDTB (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} {a b c : ℕ}
    (hκ : 20 ≤ κ) (ha : a < bigFramesCap) (hb : b < bigGroups) (hc : c < claimGroup) {Bls : ℕ}
    (hT : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => Bls)) :
    CompleteAtDTB fs cert κ fn_idx% «list_split» [] [gen ^ (claimBig * a + claimGroup * b + c)]
      (Returns [gen ^ a, gen ^ b, gen ^ c]) (fun _ => True) Bls :=
  completeAtDTB_of_relIn list_split_pure (List.mem_singleton_self _)
    (fun rd t rets' hn hv hb => hT rd t _ rets' hn hv hb) fun rd hl _ =>
    Lift.relIn_of_leaf find_list_split list_split_leafOk
      (fun σ es vs _ hw A hA => by
        have hall : (Out.ret es vs).All (Lift.EvLeafOk noLoad) := by
          have := Lift.walk_leafOk (σ := σ) (fn% «list_split»).body list_split_leafOk
          exact (show walk σ (fn% «list_split»).body = .ret es vs from hw) ▸ this
        rw [loads_none hall] at hA
        exact absurd hA List.not_mem_nil)
      (list_split_complete' rd (hl.mono hκ) _ _ ⟨a, ha, b, hb, c, hc, rfl, rfl⟩)

/-- `list_split` on `g^n`, within its static bound. -/
theorem list_split_nB (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ n : ℕ} (hκ : 20 ≤ κ)
    (hn : n < claimBig * bigFramesCap) {Bls : ℕ}
    (hT : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => Bls)) :
    CompleteAtDTB fs cert κ fn_idx% «list_split» [] [gen ^ n]
      (Returns [gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17)]) (fun _ => True) Bls := by
  simp only [claimBig, bigFramesCap] at hn
  have := list_split_completeAtDTB fs cert (a := n / 136) (b := n % 136 / 17) (c := n % 17) hκ
    (by simp [bigFramesCap]; omega) (by simp [bigGroups]; omega) (by simp [claimGroup]; omega) hT
  rwa [show claimBig * (n / 136) + claimGroup * (n % 136 / 17) + n % 17 = n by
    simp [claimBig, claimGroup]; omega] at this

/-- `list_split`'s entries on `g^n`. -/
noncomputable def lsPops (n : ℕ) : List Pop :=
  [("signers_split", [gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17)])]

theorem _root_.LeanVM.Guest.B1.CompleteAtDTBR.monoRet {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ}
    {f : FnId} {Lin : Main.Layout} {args R : List E} {B : ℕ} {T T' : Reader → Tree → Prop}
    (h : CompleteAtDTBR fs cert k f Lin args (Returns R) T B)
    (hT : ∀ rd t, t.name = f → t.Valid coreProgram rd args R → T rd t → T' rd t) :
    CompleteAtDTBR fs cert k f Lin args (Returns R) T' B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hTt⟩ := hr rd hl hm
    ⟨t, ht, hT rd t ht.1 (ho.1 ▸ ht.2.1) hTt⟩⟩

/-- **`list_split` on `g^n` within its static bound, by a tree popping its split.** -/
theorem list_split_nBP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ n : ℕ} (hκ : 20 ≤ κ)
    (hn : n < claimBig * bigFramesCap) {Bls : ℕ}
    (hT : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => Bls)) :
    CompleteAtDTBR fs cert κ fn_idx% «list_split» [] [gen ^ n]
      (Returns [gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17)])
      (fun rd t => t.pops coreProgram rd = lsPops n) Bls :=
  (list_split_nB fs cert hκ hn hT).toR.monoRet fun _ _ hn hv _ => list_split_pops hn hv

/-! ## A claim's hints -/

/-- **The hints of `m` claim slots** at `.n ep`, their marks from `.n c`: each slot's cells (`claims`), then its two
values' marks (`claim_tail`). -/
def claimWits (ep c m : ℕ) : List (String × Dest) :=
  (List.range m).flatMap fun i => [("claims", .heap (.n ep) (6 * i) 6),
    ("claim_tail", .stack [.n (c + 34 * i + 17 * 0), .n (c + 34 * i + 17 * 0 + 1)]),
    ("claim_tail", .stack [.n (c + 34 * i + 17 * 1), .n (c + 34 * i + 17 * 1 + 1)])]

variable {rd : Reader}

/-- **The hints' words** on a valuation holding the cells at `.n ep` and the honest marks: the claims' entries. -/
theorem claimWits_words {σ : Val} {ep c m a : ℕ} {cs : List E} (hp : σ (.n ep) = gen ^ a)
    (hr : ReadsAt rd (gen ^ a) cs) (hl : 6 * m ≤ cs.length)
    (hmk : ∀ i < m, ∀ v < 2,
      σ (.n (c + 34 * i + 17 * v)) = gen ^ (Sig.cellNat (cs.getD (6 * i + 2 * v + 1) 0) % 256) ∧
      σ (.n (c + 34 * i + 17 * v + 1)) = gen ^ (Sig.cellNat (cs.getD (6 * i + 2 * v + 1) 0) / 256)) :
    (claimWits ep c m).map (fun p => (p.1, p.2.words rd σ)) = claimsPops cs 0 m := by
  rw [claimWits, claimsPops, List.map_flatMap, List.range_eq_range']
  refine List.flatMap_congr fun i hi => ?_
  have hi' : i < m := by simpa using hi
  obtain ⟨h00, h01⟩ := hmk i hi' 0 (by norm_num)
  obtain ⟨h10, h11⟩ := hmk i hi' 1 (by norm_num)
  have hh : (List.range 6).map (fun k => (rd ((σ (.n ep)).limb 0 * addressOfIndex (6 * i + k))).getD 0) =
      (List.range 6).map (fun k => cs.getD (6 * i + k) 0) := by
    refine List.map_congr_left fun k hk => ?_
    have hk6 : k < 6 := List.mem_range.mp hk
    obtain ⟨-, hl'⟩ := hr (6 * i + k) (by omega)
    rw [hp, hl', Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  simp only [List.map_cons, List.map_nil, Dest.words]
  rw [h00, h01, h10, h11, hh]
  rfl

/-- **A block's entries** when its hints are `L`: their words. -/
theorem blockPops_wits {σ : Val} {ss : List Stmt} {L : List (String × Dest)}
    (h : ss.filterMap Main.Stmt.popS = L.map some) :
    blockPops rd σ ss = L.map fun p => (p.1, p.2.words rd σ) := by
  unfold blockPops
  rw [h]
  clear h
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, Main.spliceS, ih]

/-- **A slice of the cells**: claims `s ..< s + m`. -/
theorem claimsPops_slice (cells : List E) (s m : ℕ) :
    claimsPops ((cells.drop (6 * s)).take (6 * m)) 0 m = claimsPops cells s m := by
  have hg : ∀ j < m, ∀ c < 6, ((cells.drop (6 * s)).take (6 * m)).getD (6 * j + c) 0 =
      cells.getD (6 * (s + j) + c) 0 := by
    intro j hj c hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      ← List.getD_eq_getElem?_getD]
    congr 1; ring
  simp only [claimsPops, List.range'_eq_map_range, List.flatMap_map]
  refine List.flatMap_congr fun j hj => ?_
  have hj' : j < m := List.mem_range.mp hj
  simp only [claimPops, Nat.zero_add, hg j hj' 1 (by norm_num), hg j hj' 3 (by norm_num)]
  congr 2
  exact List.map_congr_left fun c hc => hg j hj' c (List.mem_range.mp hc)

theorem tailWords_slice {cells : List E} {n s m : ℕ} (h : TailWords cells n) (hs : s + m ≤ n) :
    TailWords ((cells.drop (6 * s)).take (6 * m)) m := by
  intro i hi v hv
  obtain ⟨t, ht, he⟩ := h (s + i) (by omega) v hv
  refine ⟨t, ht, ?_⟩
  rw [← he, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
    List.getElem?_drop]
  congr 2; ring

theorem memOK_of_low {κ : ℕ} (hκ : 8 ≤ κ) (hl : LowDef κ rd) : Sig.MemOK rd 256 := fun i hi =>
  hl i (lt_of_lt_of_le hi (by
    calc (256 : ℕ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ))

/-- The marks of a canonical tail cell are bytes in the exponent. -/
theorem marks_bytes {σ : Val} {c m : ℕ} {cs : List E} (hcan : TailWords cs m)
    (hmk : ∀ i < m, ∀ v < 2,
      σ (.n (c + 34 * i + 17 * v)) = gen ^ (Sig.cellNat (cs.getD (6 * i + 2 * v + 1) 0) % 256) ∧
      σ (.n (c + 34 * i + 17 * v + 1)) = gen ^ (Sig.cellNat (cs.getD (6 * i + 2 * v + 1) 0) / 256)) :
    ∀ i < m, ∀ v < 2, (∃ e < 256, σ (.n (c + 34 * i + 17 * v)) = gen ^ e) ∧
      ∃ e < 256, σ (.n (c + 34 * i + 17 * v + 1)) = gen ^ e := by
  intro i hi v hv
  obtain ⟨t, ht, he⟩ := hcan i hi v hv
  obtain ⟨h0, h1⟩ := hmk i hi v hv
  rw [he, cellNat_word ht] at h0 h1
  exact ⟨⟨_, Nat.mod_lt _ (by norm_num), h0⟩, ⟨_, Nat.div_lt_of_lt_mul (by omega), h1⟩⟩

/-! ## The frame loops -/

/-- **A frame loop's blocks, with their pops**: at every frame `q < M` (`d` units of `102` cells a frame, from unit
`u0`), the state at the chain buffer `g^chP · g^(13q)`, the frame's cells at `g^eP · g^(102 (u0 + dq))`, their tail
cells canonical, the byte table at `g^eB`; the block pops the frame's claims' entries. -/
theorem grp_blocksP {j : ℕ} {f : FnId} {m c0 st0 ep nb d : ℕ}
    (hok : grpOk (coreProgram.getD j default) f m c0 st0 ep = true)
    (hcok : grpcOk (coreProgram.getD j default) f m c0 st0 ep = true)
    (hnb : (grpSpec m c0 st0 (loopAtoms (coreProgram.getD j default))).nb = nb) (hep : 10 < ep)
    (hc0 : ep + 1 + 34 * m ≤ c0) (hm : 6 * m = 102 * d) (hnbd : nb = 12 * d)
    (hwit : (loopPre (coreProgram.getD j default)).filterMap Main.Stmt.popS = (claimWits ep (ep + 1) m).map some)
    {κ : ℕ} (hκ : 8 ≤ κ) {Lin : Main.Layout} {chP eP eB u0 M : ℕ} {cells : List E}
    (hl : 102 * (u0 + d * M) ≤ cells.length) (hcan : TailWords cells (cells.length / 6))
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd (gen ^ eP) cells ∧ Sig.ByteBits rd (gen ^ eB) ∧
      ∀ q ≤ M, StateAt rd (gen ^ chP * gen ^ (13 * q)) 0
        (absorbChunks (12 * (u0 + d * q)) zeroState (cellsBytes (cells.take (102 * (u0 + d * q))))))
    (hR1 : ∀ q < M, ∀ c < 26, RegionL Lin (chP + 13 * q + c))
    (hR2 : ∀ i < 102 * (u0 + d * M), RegionL Lin (eP + i))
    (hR3 : ∀ v < 256, RegionL Lin (eB + v)) :
    ∀ q < M, LoopBlockInP κ (coreProgram.getD j default) Lin q (gen ^ M)
      [gen ^ chP, gen ^ (eP + 102 * u0), gen ^ eB] (claimsPops cells (17 * u0 + m * q) m) := by
  intro q hq rd hlow hLin
  obtain ⟨hr, hbb, hS⟩ := hmem rd hlow hLin
  have hm17 : m = 17 * d := by omega
  have hdq : d * (q + 1) ≤ d * M := Nat.mul_le_mul_left _ hq
  have hu : 102 * (u0 + d * q) + 6 * m ≤ cells.length := by nlinarith
  set u := u0 + d * q with hudef
  set cs := (cells.drop (6 * (17 * u))).take (6 * m) with hcs
  have hcsl : cs.length = 6 * m := by simp only [hcs, List.length_take, List.length_drop]; omega
  have hrc : ReadsAt rd (gen ^ (eP + 102 * u)) cs := by
    rw [hcs, show 6 * (17 * u) = 102 * u by ring, pow_add]
    exact readsAt_take' (readsAt_drop' hr _) _
  have hcanF : TailWords cs m := tailWords_slice hcan (by rw [Nat.le_div_iff_mul_le (by norm_num)]; omega)
  have hpre : (cellsBytes (cells.take (102 * u))).length = rate * (12 * u) := by
    rw [length_cellsBytes, List.length_take, Nat.min_eq_left (by omega)]
    show 16 * (102 * u) = 136 * (12 * u); ring
  have hS0 := hS q (by omega)
  have hS1 := hS (q + 1) (by omega)
  rw [show u0 + d * (q + 1) = u + d by rw [hudef]; ring] at hS1
  obtain ⟨σ, hp, hat, v10, vE, v4, hmk⟩ := grp_core hok hcok hnb hep hc0 (x := gen ^ q) (N := gen ^ M)
    (chain := gen ^ chP) (entries := gen ^ (eP + 102 * u0)) (bb := gen ^ eB) hpre
    (by rw [gen_pow_pow]; exact hS0) hcsl
    (by rw [gen_pow_pow, ← pow_add, show eP + 102 * u0 + 6 * m * q = eP + 102 * u by rw [hudef]; nlinarith]; exact hrc)
    hbb (memOK_of_low hκ hlow) hcanF (fun c => by
      have := hS1 c
      rw [show 102 * (u + d) = 102 * u + 6 * m by omega, List.take_add, cellsBytes_append,
        show 12 * (u + d) = 12 * u + nb by omega] at this
      rw [gen_pow_pow, loadHolds_mul_gen_pow]
      rw [loadHolds_mul_gen_pow, show 13 * (q + 1) + (0 + c.val) = 13 * q + (13 + c.val) by ring] at this
      rw [show List.take (6 * m) (List.drop (102 * u) cells) = cs by rw [hcs, show 6 * (17 * u) = 102 * u by ring]]
        at this
      exact this)
  simp only [grpcOk, grpcHead, grpcStores, grpcTails, grpcSides, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcok
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, heqA⟩, hSt⟩, hT⟩, hSd⟩, -⟩ := hcok
  have hA : atomsIn (loopPre (coreProgram.getD j default)) = loopAtoms (coreProgram.getD j default) :=
    atomsEqbL_sound heqA
  have hmb := marks_bytes hcanF hmk
  have hatT : ∀ a ∈ tailsAll (.n 4) (.n ep) (ep + 1) m, a.Holds rd σ := fun a ha => hat a (hT a ha)
  refine ⟨σ, hp, by rw [hA]; exact hat, fun q' hq' => ?_, ?_⟩
  · obtain ⟨s, hs, hsq⟩ := List.mem_filterMap.mp hq'
    cases s with
    | atom a =>
      cases a with
      | load dd p o =>
        simp only [Stmt.loadS, Option.some.injEq] at hsq
        subst hsq
        have ha : Atom.load dd p o ∈ loopAtoms (coreProgram.getD j default) := by
          rw [← hA]; exact cl_mem_atoms hs
        -- a tail's load: a cell's store, or a byte table read
        have tail : Atom.load dd p o ∈ tailsAll (.n 4) (.n ep) (ep + 1) m →
            ∃ i, (σ p).limb 0 * addressOfIndex o = addressOfIndex i ∧ RegionL Lin i := by
          intro ht
          rcases tailsAll_load hatT hmb ht with ⟨rfl, ho⟩ | ⟨rfl, e, he, hpe⟩
          · refine ⟨eP + (102 * u0 + 6 * m * q + o), ?_, hR2 _ ?_⟩
            · rw [vE, gen_pow_pow, ← pow_add, limb0_gen_pow_mul]; congr 1; ring
            · nlinarith
          · refine ⟨eB + e, by rw [hpe, v4, ← pow_add, limb0_gen_pow_mul, Nat.add_zero], hR3 _ he⟩
        have state : p = .n 10 → o < 26 → ∃ i, (σ p).limb 0 * addressOfIndex o = addressOfIndex i ∧ RegionL Lin i := by
          rintro rfl ho
          exact ⟨chP + 13 * q + o, by rw [v10, gen_pow_pow, ← pow_add, limb0_gen_pow_mul], hR1 q hq o ho⟩
        rcases hSd _ ha with (((h | h) | h) | h) | h
        · simp [needsSide] at h
        · exact tail h
        · rcases hSt _ h with h | h
          · exact tail (tailStores_sub h)
          · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
            have he' := atomEqb_sound he
            simp only [Atom.load.injEq] at he'
            exact state he'.2.1 (by have := List.mem_range.mp hc; omega)
        · simp only [isLoadBelow, Bool.and_eq_true, decide_eq_true_eq] at h
          exact state h.1 (by omega)
        · simp only [isLoadBelow, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, ho⟩, -⟩ := h
          refine ⟨eP + (102 * u0 + 6 * m * q + o), ?_, hR2 _ ?_⟩
          · rw [vE, gen_pow_pow, ← pow_add, limb0_gen_pow_mul]; congr 1; ring
          · nlinarith
      | _ => simp [Stmt.loadS] at hsq
    | _ => simp [Stmt.loadS] at hsq
  · rw [blockPops_wits hwit, claimWits_words (a := eP + 102 * u) (by
        rw [vE, gen_pow_pow, ← pow_add]; congr 1; rw [hudef]; nlinarith) hrc (by omega) hmk, hcs,
      claimsPops_slice]
    congr 1; rw [hudef]; nlinarith

/-- **A frame loop of claims is complete, placed, within its frames, popping its claims' entries**: over `M` frames
from the counter `1`. -/
theorem grpLoop_completeAtBP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {j : ℕ} {f : FnId} {m c0 st0 ep nb d : ℕ}
    (hf : coreProgram.find? f = some (coreProgram.getD j default))
    (hok : grpOk (coreProgram.getD j default) f m c0 st0 ep = true)
    (hcok : grpcOk (coreProgram.getD j default) f m c0 st0 ep = true)
    (hnb : (grpSpec m c0 st0 (loopAtoms (coreProgram.getD j default))).nb = nb) (hep : 10 < ep)
    (hc0 : ep + 1 + 34 * m ≤ c0) (hm : 6 * m = 102 * d) (hnbd : nb = 12 * d)
    (hwit : (loopPre (coreProgram.getD j default)).filterMap Main.Stmt.popS = (claimWits ep (ep + 1) m).map some)
    (hun : (atomsIn (loopPre (coreProgram.getD j default))).all atomUnplaced = true)
    {κ : ℕ} (hκ : 8 ≤ κ) {Lin : Main.Layout} {chP eP eB u0 M : ℕ} {cells : List E}
    (hl : 102 * (u0 + d * M) ≤ cells.length) (hcan : TailWords cells (cells.length / 6))
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd (gen ^ eP) cells ∧ Sig.ByteBits rd (gen ^ eB) ∧
      ∀ q ≤ M, StateAt rd (gen ^ chP * gen ^ (13 * q)) 0
        (absorbChunks (12 * (u0 + d * q)) zeroState (cellsBytes (cells.take (102 * (u0 + d * q))))))
    (hR1 : ∀ q < M, ∀ c < 26, RegionL Lin (chP + 13 * q + c))
    (hR2 : ∀ i < 102 * (u0 + d * M), RegionL Lin (eP + i))
    (hR3 : ∀ v < 256, RegionL Lin (eB + v)) (hM : M < 2 ^ 34) (hM0 : 0 < M) :
    CompleteAtDTBR fs cert κ f Lin [1, gen ^ M, gen ^ chP, gen ^ (eP + 102 * u0), gen ^ eB] (Returns [])
      (fun rd t => t.pops coreProgram rd = claimsPops cells (17 * u0) (m * M)) (M * fs f + fs (tailKey f)) := by
  have hshape := grpc_shapeF hcok
  have hAS : (loopPre (coreProgram.getD j default)).all isAtomS = true := by
    simp only [grpcOk, grpcHead, Bool.and_eq_true] at hcok; exact hcok.1.1.1.1.1.2
  have h := loopA_completeAtBP fs cert hf hshape hAS hun (Lin := Lin) (κ := κ) (N := gen ^ M)
    (rest := [gen ^ chP, gen ^ (eP + 102 * u0), gen ^ eB]) (m := M) rfl hM
    (grp_blocksP hok hcok hnb hep hc0 hm hnbd hwit hκ hl hcan hmem hR1 hR2 hR3)
  have := h 0 hM0
  rw [pow_zero, Nat.sub_zero, claimsPops_frames] at this
  exact this

/-- A loop helper split into atoms and its call: its block is its atoms. -/
theorem loopPre_eq_atoms {fn : Fn} (h : (splitLoop fn.body).isSome = true) :
    loopPre fn = (loopAtoms fn).map Stmt.atom := by
  obtain ⟨⟨as, x, g, args⟩, hs⟩ := Option.isSome_iff_exists.mp h
  have hF : splitLoopF fn.body = some (as.map Stmt.atom, x, g, args) := by
    rw [splitLoop_eq hs, splitLoopF_atoms]
  rw [loopPre, hF, loopAtoms, hs]
  rfl

/-- A block of atoms' entries are its witness hints. -/
theorem popS_atoms_wit : ∀ as : List Atom, (as.map Stmt.atom).filterMap Main.Stmt.popS = (as.flatMap atomWit).map some
  | [] => rfl
  | a :: as => by
    rw [List.map_cons, List.filterMap_cons, List.flatMap_cons, List.map_append, popS_atoms_wit as]
    cases a with
    | hint h => cases h <;> rfl
    | _ => rfl

theorem grp_split : (splitLoop (coreProgram.getD idx% «claim_list_chain_loop1» default).body).isSome = true := by
  have h : (splitLoopR (coreProgram.getD idx% «claim_list_chain_loop1» default).body []).isSome = true := by
    decide +kernel
  rwa [splitLoopR_eq, Option.isSome_map] at h

theorem big_witsA : (loopAtoms (coreProgram.getD idx% «claim_list_chain_loop0» default)).flatMap atomWit =
    claimWits 23 24 136 := by
  rw [← loopAtomsR_eq, bigAtoms_eq]; decide +kernel

theorem grp_witsA : (loopAtoms (coreProgram.getD idx% «claim_list_chain_loop1» default)).flatMap atomWit =
    claimWits 20 21 17 := by
  rw [← loopAtomsR_eq]; decide +kernel

theorem big_witsP : (loopPre (coreProgram.getD idx% «claim_list_chain_loop0» default)).filterMap Main.Stmt.popS =
    (claimWits 23 24 136).map some := by
  rw [loopPre_eq_atoms (fn := coreProgram.getD idx% «claim_list_chain_loop0» default) big_split, popS_atoms_wit,
    big_witsA]

theorem grp_witsP : (loopPre (coreProgram.getD idx% «claim_list_chain_loop1» default)).filterMap Main.Stmt.popS =
    (claimWits 20 21 17).map some := by
  rw [loopPre_eq_atoms grp_split, popS_atoms_wit, grp_witsA]

theorem big_unplaced :
    (atomsIn (loopPre (coreProgram.getD idx% «claim_list_chain_loop0» default))).all atomUnplaced = true := by
  rw [loopPre_eq_atoms (fn := coreProgram.getD idx% «claim_list_chain_loop0» default) big_split, atomsIn_map_atom,
    ← loopAtomsR_eq, bigAtoms_eq]
  decide +kernel

theorem grp_unplaced :
    (atomsIn (loopPre (coreProgram.getD idx% «claim_list_chain_loop1» default))).all atomUnplaced = true := by
  rw [loopPre_eq_atoms grp_split, atomsIn_map_atom, ← loopAtomsR_eq]
  decide +kernel

/-! ## The last claims -/

/-- `claim_list_last__L{k}`'s atoms. -/
noncomputable def clAtoms (k : ℕ) : List Atom :=
  (((splitBody (coreProgram.getD (idx% «claim_list_last__L0» + k) default).body).map Prod.fst).getD [])

/-- `claim_list_last__L{k}` is no loop, its atoms allocate nothing, take no frame address and hint the claims'
cells and marks. -/
noncomputable def clLeafOk (k : ℕ) : Bool :=
  coreProgram.loop (clNames.getD k 0) == false && (clAtoms k).all (fun a => !atomAllocB a) &&
    ((clAtoms k).filterMap atomAddr?).isEmpty && decide ((clAtoms k).flatMap atomWit = claimWits 1 3 k)

theorem clLeaf_all : ∀ k < 17, clLeafOk k = true := by decide +kernel

/-- **`claim_list_last__L{k}` is complete, placed, a leaf within its frame, popping its claims' entries**: the state
at `g^sP`, the `6k` cells at `g^bP`, their tail cells canonical, the byte table at `g^eB`, among the caller's
words. -/
theorem clLast_completeAtBP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {k : ℕ} (hk : k < 17) {κ : ℕ} (hκ : 8 ≤ κ)
    {Lin : Main.Layout} {sP bP eB n : ℕ} {pre : List UInt8} {cells : List E}
    (hpre : pre.length = rate * n) (hl : cells.length = 6 * k) (hcan : TailWords cells k)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → StateAt rd (gen ^ sP) 0 (absorbChunks n zeroState pre) ∧
      ReadsAt rd (gen ^ bP) cells ∧ Sig.ByteBits rd (gen ^ eB))
    (hR1 : ∀ o < 13, RegionL Lin (sP + o)) (hR2 : ∀ i < 6 * k, RegionL Lin (bP + i))
    (hR3 : ∀ v < 256, RegionL Lin (eB + v)) :
    CompleteAtDTBR fs cert κ (clNames.getD k 0) Lin [gen ^ sP, gen ^ bP, gen ^ eB]
      (Returns (digestCells (keccak256 (pre ++ cellsBytes cells))))
      (fun rd t => t.pops coreProgram rd = claimsPops cells 0 k) (fs (clNames.getD k 0)) := by
  intro fp
  refine ⟨fs (clNames.getD k 0), [], _, [], le_rfl, ⟨rfl, rfl⟩, fun q hq => by simp at hq,
    B1.disj_nil, fun rd hlow hm => ?_⟩
  simp only [List.append_nil, List.nil_append] at hm
  obtain ⟨hS, hr, hbb⟩ := hmem rd hlow hm
  obtain ⟨atoms, vs, σ, hsb, hb, hp, hat, hv, e0, e1, e2, hmk, hside⟩ :=
    clLast_core hk hpre hS hl hr hbb (memOK_of_low hκ hlow) hcan
  have hleaf := clLeaf_all k hk
  simp only [clLeafOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hleaf
  obtain ⟨⟨⟨hloop, hna⟩, haddr⟩, hwit⟩ := hleaf
  have hca : clAtoms k = atoms := by
    rw [clAtoms, hsb]; rfl
  rw [hca] at hna haddr hwit
  have hmb := marks_bytes hcan hmk
  have hatT : ∀ a ∈ tailsAll (.n 2) (.n 1) 3 k, a.Holds rd σ := fun a ha => hat a (by
    have hcok := clc_all hk
    simp only [clcOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcok
    obtain ⟨-, hcok⟩ := hcok
    rw [hsb] at hcok
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcok
    exact hcok.1 a ha)
  refine relAtInP_atoms (cl_idx k hk) (by rw [hb]) hloop hna hp hat hv
    (fun q hq => by rw [haddr] at hq; exact absurd hq List.not_mem_nil) (fun q hq => ?_)
    (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq) ?_
  · obtain ⟨a, ha, haq⟩ := List.mem_filterMap.mp hq
    cases a with
    | load dd p o =>
      simp only [atomLoad?, Option.some.injEq] at haq
      subst haq
      rcases hside _ ha rfl with h | h | h
      · rcases tailsAll_load hatT hmb h with ⟨rfl, ho⟩ | ⟨rfl, e, he, hpe⟩
        · exact ⟨bP + o, by rw [e1, limb0_gen_pow_mul], Or.inl (hR2 o ho)⟩
        · exact ⟨eB + e, by rw [hpe, e2, ← pow_add, limb0_gen_pow_mul, Nat.add_zero], Or.inl (hR3 e he)⟩
      · simp only [isLoadBelow, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, ho⟩ := h
        exact ⟨sP + o, by rw [e0, limb0_gen_pow_mul], Or.inl (hR1 o ho)⟩
      · simp only [isLoadBelow, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, ho⟩ := h
        exact ⟨bP + o, by rw [e1, limb0_gen_pow_mul], Or.inl (hR2 o ho)⟩
    | _ => simp [atomLoad?] at haq
  · rw [flatMap_atom_pops, hwit, claimWits_words e1 hr (by omega) hmk]

/-! ## `claim_list_tail` -/

theorem tail_noWit : Stmt.noWitList (Fn.body fn% «claim_list_tail») = true := by decide +kernel

theorem tail_loop : coreProgram.loop fn_idx% «claim_list_tail» = false := by
  rw [Program.loop_of_find? find_claim_list_tail]; decide +kernel

/-- `claim_list_tail`'s valuation: its arguments, the digest's halves `d0`, `d1`, copied. -/
noncomputable def tailσ (sp blk r bb d0 d1 : E) : Val := B1.Val.ofArgs [sp, blk, r, bb, d0, d1, d0, d1]

/-- **`claim_list_tail` is complete, placed, popping its claims' entries**: its dispatch on `g^r`, `r < 17`, to
`claim_list_last__L{r}` (`clLast_completeAtBP`). -/
theorem tail_completeAtBP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {r : ℕ} (hr17 : r < 17) {κ : ℕ} (hκ : 8 ≤ κ)
    {Lin : Main.Layout} {sP bP eB n : ℕ} {pre : List UInt8} {cells : List E}
    (hpre : pre.length = rate * n) (hl : cells.length = 6 * r) (hcan : TailWords cells r)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → StateAt rd (gen ^ sP) 0 (absorbChunks n zeroState pre) ∧
      ReadsAt rd (gen ^ bP) cells ∧ Sig.ByteBits rd (gen ^ eB))
    (hR1 : ∀ o < 13, RegionL Lin (sP + o)) (hR2 : ∀ i < 6 * r, RegionL Lin (bP + i))
    (hR3 : ∀ v < 256, RegionL Lin (eB + v)) :
    CompleteAtDTBR fs cert κ fn_idx% «claim_list_tail» Lin [gen ^ sP, gen ^ bP, gen ^ r, gen ^ eB]
      (Returns (digestCells (keccak256 (pre ++ cellsBytes cells))))
      (fun rd t => t.pops coreProgram rd = claimsPops cells 0 r)
      (fs fn_idx% «claim_list_tail» + (fs (clNames.getD r 0) + 0)) := by
  intro fp
  set D := keccak256 (pre ++ cellsBytes cells) with hD
  let ks : List Kid := [⟨clNames[r]!, true, [gen ^ sP, gen ^ bP, gen ^ eB], Lin, Returns (digestCells D)⟩]
  have hokB : KidsDTBR fs cert κ ks (fun rd => gapTs rd [claimsPops cells 0 r]) [fs (clNames.getD r 0)] := by
    refine ⟨fun _ => ?_, trivial⟩
    show CompleteAtDTBR fs cert κ clNames[r]! Lin _ _ _ _
    rw [clNames_get hr17]
    exact clLast_completeAtBP fs cert hr17 hκ hpre hl hcan hmem hR1 hR2 hR3
  obtain ⟨Nk, Lk, outs, hNk, hoo, hW, hDj, -, hKids⟩ :=
    kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) κ ks (fun rd => gapTs rd [claimsPops cells 0 r])
      [fs (clNames.getD r 0)] hokB (fp + fs fn_idx% «claim_list_tail»)
  have hl0 : outs.length = 1 := hoo.length
  obtain ⟨o1, t1, rfl, hl1⟩ := exists_of_length_succ hl0
  obtain rfl := List.eq_nil_of_length_eq_zero hl1
  obtain ⟨h1, -⟩ := hoo
  refine ⟨fs fn_idx% «claim_list_tail» + Nk, Lk, _, [], ?_, ⟨rfl, rfl⟩, ?_, by rw [List.nil_append]; exact hDj,
    fun rd hlow hm => ?_⟩
  · have hb := hNk
    simp only [kidsBoundL, ks, List.headD_cons, ↓reduceIte] at hb
    omega
  · rw [List.nil_append]; exact hW.mono (by omega) (by omega)
  simp only [List.nil_append] at hm
  obtain ⟨hLk, hLin'⟩ := memL_append.mp hm
  set σ := tailσ (gen ^ sP) (gen ^ bP) (gen ^ r) (gen ^ eB) (digestHalves D).1 (digestHalves D).2 with hσ
  have hx : σ (.n (val% «claim_list_tail» "rest")) = ofK (addressOfIndex r) := by
    show gen ^ r = _; rw [gen_pow_eq_ofK]
  have hw : walk σ (Fn.body fn% «claim_list_tail») =
      .ret ([] ++ .call clNames[r]! [.n (val% «claim_list_tail» "state"), .n (val% «claim_list_tail» "blk"),
          .n (val% «claim_list_tail» "byte_bits")] [.n (val% «claim_list_tail» "d0"), .n (val% «claim_list_tail» "d1")] ::
        [Stmt.atom (.copy (.n (val% «claim_list_tail» "s1#0")) (.n (val% «claim_list_tail» "d0"))),
          .atom (.copy (.n (val% «claim_list_tail» "s1#0[1]")) (.n (val% «claim_list_tail» "d1")))].flatMap (Main.slEvs σ))
        [.n (val% «claim_list_tail» "s1#0"), .n (val% «claim_list_tail» "s1#0[1]")] := by
    rw [claim_list_tail_shape]
    exact walk_dispatch σ [] [.atom (.copy (.n (val% «claim_list_tail» "s1#0")) (.n (val% «claim_list_tail» "d0"))),
      .atom (.copy (.n (val% «claim_list_tail» "s1#0[1]")) (.n (val% «claim_list_tail» "d1")))] rfl rfl
      (.n (val% «claim_list_tail» "rest")) clNames _ _ [.n (val% «claim_list_tail» "s1#0"), .n (val% «claim_list_tail» "s1#0[1]")]
      (i := r) (by simp [clNames]; omega) (by simp [clNames]) hx
  set es := [] ++ Ev.call clNames[r]! [.n (val% «claim_list_tail» "state"), .n (val% «claim_list_tail» "blk"),
      .n (val% «claim_list_tail» "byte_bits")] [.n (val% «claim_list_tail» "d0"), .n (val% «claim_list_tail» "d1")] ::
    [Stmt.atom (.copy (.n (val% «claim_list_tail» "s1#0")) (.n (val% «claim_list_tail» "d0"))),
      .atom (.copy (.n (val% «claim_list_tail» "s1#0[1]")) (.n (val% «claim_list_tail» "d1")))].flatMap (Main.slEvs σ)
    with hes
  have hev : ∀ e ∈ es, e.Holds rd σ := by
    intro e he
    simp only [hes, List.flatMap_cons, List.flatMap_nil, Main.slEvs, List.nil_append, List.cons_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · trivial
    · rfl
    · rfl
  have hal : allocs σ es = [] := by simp [hes, allocs, Main.slEvs, Ev.alloc?]
  have hcalls : calls es = [⟨clNames[r]!, [.n (val% «claim_list_tail» "state"), .n (val% «claim_list_tail» "blk"),
      .n (val% «claim_list_tail» "byte_bits")], [.n (val% «claim_list_tail» "d0"), .n (val% «claim_list_tail» "d1")], true⟩] := by
    simp [hes, calls, Main.slEvs, Ev.call?]
  have h := relAtInWT_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (R := RegionL Lin) (D := RegionL []) (fp := fp) (N := Nk)
    (args := [gen ^ sP, gen ^ bP, gen ^ r, gen ^ eB]) (rets := digestCells D)
    (Dk := fun i => (fun _ => False) i ∨ outRegion ks [o1] i)
    coreProgram_wf find_claim_list_tail (Or.inl tail_loop) (by rw [claim_list_tail_params]; rfl) hw rfl hev
    (by rw [hal]; simp only [hes, List.flatMap_cons, List.flatMap_nil, Main.slEvs, List.nil_append,
      List.cons_append, List.append_nil]; rfl)
    (fun q hq => by simp [hes, addrs, Main.slEvs, Ev.addr?] at hq)
    (gapTs rd [claimsPops cells 0 r]) ?_ ?_ (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq)
  · obtain ⟨t, ht, ks', rfl, hKt⟩ := h
    refine ⟨_, ht, ?_⟩
    obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := ht.2.1
    rw [find_claim_list_tail] at hf'
    cases hf'
    rw [hw] at hw'
    cases hw'
    rw [Tree.pops_node find_claim_list_tail hw, popsKids_of_kidsT (pss := [claimsPops cells 0 r]) hkv hKt
      (by rw [hcalls]; simp [KidsPopsOk])]
    simp [hes, Main.slEvs, splice, Atom.pops]
  · rw [hcalls, hal]
    simp only [List.sum_nil, Nat.add_zero]
    refine hKids rd σ _ _ _ ?_ hlow hLk ?_ (regionsOk_of fun k hk _ i hi => ?_)
    · refine ⟨rfl, rfl, fun _ => ⟨rfl, ?_⟩, trivial⟩
      rw [(h1 rfl).1]; rfl
    · intro q hq
      simp only [Kid.lins, ks, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      exact hLin' q hq
    · simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      exact Or.inl (Or.inl hi)
  · intro A hA
    simp [hes, loadAddrs, Main.slEvs, Ev.loadAddr?] at hA

/-! ## `claim_list_chain` -/

theorem claimsPops_drop (cells : List E) (s k : ℕ) : claimsPops (cells.drop (6 * s)) 0 k = claimsPops cells s k := by
  have hg : ∀ j c, (cells.drop (6 * s)).getD (6 * j + c) 0 = cells.getD (6 * (s + j) + c) 0 := by
    intro j c
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    congr 1; ring
  simp only [claimsPops, List.range'_eq_map_range, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  simp only [claimPops, Nat.zero_add, hg]

theorem tailWords_drop {cells : List E} {n s : ℕ} (h : TailWords cells n) (hs : s ≤ n) :
    TailWords (cells.drop (6 * s)) (n - s) := by
  intro i hi v hv
  obtain ⟨t, ht, he⟩ := h (s + i) (by omega) v hv
  refine ⟨t, ht, ?_⟩
  rw [← he, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2; ring

theorem ch_noWit : Stmt.noWitList (Fn.body fn% «claim_list_chain») = true := by decide +kernel

/-- `claim_list_chain`'s callees' entries: the big frames' claims, the groups', the last ones'. -/
noncomputable def chPss (cells : List E) (a b r : ℕ) : List (List Pop) :=
  [claimsPops cells 0 (136 * a), claimsPops cells (136 * a) (17 * b), claimsPops cells (136 * a + 17 * b) r]

/-- **`claim_list_chain` is complete, placed, by a tree of honest shape popping its claims' entries, within `chB`**:
`n < 2^23` claims' cells at `g^eP`, their tail cells canonical, and the byte table at `g^eB` among the caller's
words, its chain buffer after its frame holding the states after each frame; it returns their digest's cells. -/
theorem claim_list_chain_completeAtTBP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Main.Layout}
    {eP eB n : ℕ} {cells : List E} (hn : n < 2 ^ 23) (hl : cells.length = 6 * n) (hcan : TailWords cells n)
    (hLe : ∀ rd, LowDef 23 rd → MemL rd Lin → ReadsAt rd (gen ^ eP) cells ∧ Sig.ByteBits rd (gen ^ eB))
    (hRc : ∀ i < 6 * n, RegionL Lin (eP + i)) (hRb : ∀ v < 256, RegionL Lin (eB + v)) :
    CompleteAtDTBR fs cert 23 fn_idx% «claim_list_chain» Lin
      [gen ^ eP, gen ^ n, gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17), gen ^ eB]
      (Returns (digestCells (keccak256 (cellsBytes cells))))
      (fun rd t => chHonest n t ∧ t.pops coreProgram rd = claimsPops cells 0 n) (chB fs n) := by
  intro fp
  set a := n / 136 with hadef
  set b := n % 136 / 17 with hbdef
  set r := n % 17 with hrdef
  have hnm : n = 136 * a + 17 * b + r := by omega
  have ha20 : a < 1048576 := by omega
  have hb8 : b < 8 := by omega
  have hr17 : r < 17 := Nat.mod_lt _ (by norm_num)
  set b0 := fp + fs fn_idx% «claim_list_chain» with hb0
  set chain : E := gen ^ b0 with hchain
  set Own : Main.Layout := [(b0, chainCells cells a b)] with hOwn
  set D := keccak256 (cellsBytes cells) with hD
  have hWo : Within Own b0 (13 * (a + b + 1)) := by
    intro q hq; simp only [hOwn, List.mem_singleton] at hq; subst hq
    simp [length_chainCells]
  have hDo : DisjL Own := List.pairwise_singleton _ _
  have hmOwn : ∀ rd, MemL rd Own → ReadsAt rd chain (chainCells cells a b) := fun rd hm =>
    reads_of_memL hm List.mem_cons_self
  have hOR : ∀ k < 13 * (a + b + 1), RegionL (Lin ++ Own) (b0 + k) := fun k hk =>
    regionL_append_right (regionL_of_mem (L := Own) List.mem_cons_self
      (by rw [length_chainCells]; exact hk))
  have hcanL : TailWords cells (cells.length / 6) := by rw [hl, show 6 * n / 6 = n by omega]; exact hcan
  have hLe' : ∀ rd, LowDef 23 rd → MemL rd (Lin ++ Own) → ReadsAt rd (gen ^ eP) cells ∧ Sig.ByteBits rd (gen ^ eB) :=
    fun rd hlow hm => hLe rd hlow (memL_append.mp hm).1
  -- the callees
  let ks : List Kid :=
    [⟨fn_idx% «claim_list_chain_loop0», decide (a ≠ 0), [1, gen ^ a, gen ^ b0, gen ^ (eP + 102 * 0), gen ^ eB],
        Lin ++ Own, Returns []⟩,
      ⟨fn_idx% «claim_list_chain_loop1», decide (b ≠ 0), [1, gen ^ b, gen ^ (b0 + 13 * a),
          gen ^ (eP + 102 * (8 * a)), gen ^ eB], Lin ++ Own, Returns []⟩,
      ⟨fn_idx% «claim_list_tail», true, [gen ^ (b0 + 13 * (a + b)), gen ^ (eP + 102 * (8 * a + b)), gen ^ r, gen ^ eB],
        Lin ++ Own, Returns (digestCells D)⟩]
  set Bs : List ℕ := [a * fs fn_idx% «claim_list_chain_loop0» + fs (tailKey fn_idx% «claim_list_chain_loop0»),
    b * fs fn_idx% «claim_list_chain_loop1» + fs (tailKey fn_idx% «claim_list_chain_loop1»),
    fs fn_idx% «claim_list_tail» + (fs (clNames.getD r 0) + 0)] with hBs
  have hokB : KidsDTBR fs cert 23 ks (fun rd => gapTs rd (chPss cells a b r)) Bs := by
    refine ⟨fun ht => ?_, fun ht => ?_, fun _ => ?_, trivial⟩
    · simp only [decide_eq_true_eq] at ht
      have := grpLoop_completeAtBP fs cert (j := idx% «claim_list_chain_loop0») big_idx big_ok grpc_big big_nb
        (by norm_num) (by norm_num) (d := 8) (by norm_num) rfl big_witsP big_unplaced (κ := 23) (by norm_num)
        (Lin := Lin ++ Own) (chP := b0) (eP := eP) (eB := eB) (u0 := 0) (M := a) (cells := cells)
        (by rw [hl]; omega) hcanL (fun rd hlow hm => ⟨(hLe' rd hlow hm).1, (hLe' rd hlow hm).2, fun q hq => by
          have := state_of_reads (hmOwn rd (memL_append.mp hm).2) (t := q) (by omega)
          rw [Nat.zero_add]; rwa [clU_big hq] at this⟩)
        (fun q hq c hc => by rw [Nat.add_assoc]; exact hOR _ (by omega))
        (fun i hi => regionL_append_left (hRc i (by omega))) (fun v hv => regionL_append_left (hRb v hv))
        (by omega) (Nat.pos_of_ne_zero ht)
      rw [Nat.mul_zero] at this
      exact this
    · simp only [decide_eq_true_eq] at ht
      have := grpLoop_completeAtBP fs cert (j := idx% «claim_list_chain_loop1») grp_idx grp_ok grpc_ok grp_nb
        (by norm_num) (by norm_num) (d := 1) (by norm_num) rfl grp_witsP grp_unplaced (κ := 23) (by norm_num)
        (Lin := Lin ++ Own) (chP := b0 + 13 * a) (eP := eP) (eB := eB) (u0 := 8 * a) (M := b) (cells := cells)
        (by rw [hl]; omega) hcanL (fun rd hlow hm => ⟨(hLe' rd hlow hm).1, (hLe' rd hlow hm).2, fun q hq => by
          have := state_of_reads (hmOwn rd (memL_append.mp hm).2) (t := a + q) (by omega)
          rw [clU_grp, hchain, ← pow_add, show b0 + 13 * (a + q) = b0 + 13 * a + 13 * q by ring] at this
          rw [Nat.one_mul, ← pow_add]; exact this⟩)
        (fun q hq c hc => by
          rw [show b0 + 13 * a + 13 * q + c = b0 + (13 * a + 13 * q + c) by ring]; exact hOR _ (by omega))
        (fun i hi => regionL_append_left (hRc i (by omega))) (fun v hv => regionL_append_left (hRb v hv))
        (by omega) (Nat.pos_of_ne_zero ht)
      rwa [show 17 * (8 * a) = 136 * a by ring] at this
    · have hpre : (cellsBytes (cells.take (102 * (8 * a + b)))).length = rate * (12 * (8 * a + b)) := by
        rw [length_cellsBytes, List.length_take, Nat.min_eq_left (by omega)]
        show 16 * (102 * (8 * a + b)) = 136 * (12 * (8 * a + b)); ring
      have hdrop : cells.drop (102 * (8 * a + b)) = cells.drop (6 * (136 * a + 17 * b)) := by
        congr 1; ring
      have := tail_completeAtBP fs cert hr17 (κ := 23) (by norm_num) (Lin := Lin ++ Own)
        (sP := b0 + 13 * (a + b)) (bP := eP + 102 * (8 * a + b)) (eB := eB) hpre
        (cells := cells.drop (102 * (8 * a + b))) (by rw [List.length_drop, hl]; omega)
        (by rw [hdrop, show r = n - (136 * a + 17 * b) by omega]; exact tailWords_drop hcan (by omega))
        (fun rd hlow hm => ⟨by
            have := state_of_reads (hmOwn rd (memL_append.mp hm).2) (le_refl (a + b))
            rwa [clU_last, hchain, ← pow_add] at this,
          by rw [pow_add]; exact readsAt_drop' (hLe' rd hlow hm).1 _, (hLe' rd hlow hm).2⟩)
        (fun o ho => by rw [Nat.add_assoc]; exact hOR _ (by omega))
        (fun i hi => by rw [Nat.add_assoc]; exact regionL_append_left (hRc _ (by omega)))
        (fun v hv => regionL_append_left (hRb v hv))
      rw [← cellsBytes_append, List.take_append_drop, hdrop, claimsPops_drop] at this
      exact this
  obtain ⟨Nk, Lk, outs, hNk, hoo, hW, hDj, -, hKids⟩ :=
    kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) 23 ks (fun rd => gapTs rd (chPss cells a b r)) Bs hokB
      (b0 + 13 * (a + b + 1))
  have hl0 : outs.length = 3 := hoo.length
  obtain ⟨o1, t1, rfl, hl1⟩ := exists_of_length_succ hl0
  obtain ⟨o2, t2, rfl, hl2⟩ := exists_of_length_succ hl1
  obtain ⟨o3, t3, rfl, hl3⟩ := exists_of_length_succ hl2
  obtain rfl := List.eq_nil_of_length_eq_zero hl3
  obtain ⟨h1, h2, h3, -⟩ := hoo
  refine ⟨fs fn_idx% «claim_list_chain» + 13 * (a + b + 1) + Nk, Own ++ Lk, _, [], ?_, ⟨rfl, rfl⟩, ?_,
    by rw [List.nil_append]; exact disj_append hDo hDj hWo hW le_rfl, fun rd hlow hm => ?_⟩
  · have hb := hNk
    simp only [kidsBoundL, ks, hBs, List.headD_cons, List.tail_cons, ↓reduceIte, decide_eq_true_eq] at hb
    simp only [chB, ← hadef, ← hbdef, ← hrdef]
    split_ifs at hb ⊢ <;> omega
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
  have hV := chain_core (rd := rd) (entries := gen ^ eP) (bb := gen ^ eB) (n := n) D hz0 hlow hn
  set σ := chσ rd (gen ^ eP) n (gen ^ eB) chain D with hσ
  -- the path
  have hw : walk σ (Fn.body fn% «claim_list_chain») =
      .ret (chP1.flatMap (Main.slEvs σ) ++ .call fn_idx% «claim_list_tail» [.n (val% «claim_list_chain» "last"), .n (val% «claim_list_chain» "d0~11"), .n (val% «claim_list_chain» "rest"),
          .n (val% «claim_list_chain» "byte_bits")] [.n (val% «claim_list_chain» "d0"), .n (val% «claim_list_chain» "d1")] ::
        chPost.flatMap (Main.slEvs σ)) [.n (val% «claim_list_chain» "s13#0"), .n (val% «claim_list_chain» "s13#0[1]")] := by
    rw [chain_body, ← List.cons_append, ← List.append_assoc, Main.walk_straight σ _ _ (by
      rw [List.all_append, chP1_straight, List.all_cons, chPost_straight]; rfl), List.flatMap_append,
      List.flatMap_cons]
    rfl
  set es := chP1.flatMap (Main.slEvs σ) ++ .call fn_idx% «claim_list_tail» [.n (val% «claim_list_chain» "last"), .n (val% «claim_list_chain» "d0~11"), .n (val% «claim_list_chain» "rest"),
      .n (val% «claim_list_chain» "byte_bits")] [.n (val% «claim_list_chain» "d0"), .n (val% «claim_list_chain» "d1")] ::
      chPost.flatMap (Main.slEvs σ) with hes
  have hmE : ∀ s ∈ chP1 ++ chPost, ∀ a, s = .atom a → a.Holds rd σ := by
    intro s hs a rfl
    refine hV.atoms a (cl_mem_atoms ?_)
    rw [chainFlat_split]
    simp only [List.mem_append, List.mem_cons] at hs ⊢
    rcases hs with hs | hs <;> simp [hs]
  have hev : ∀ e ∈ es, e.Holds rd σ := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · refine slEvs_holds (fun s hs => ?_) e he
      have hk := List.all_eq_true.mp chP1_kinds s hs
      simp only [Bool.or_eq_true] at hk
      rcases hk with (hk | hk) | hk
      · exact slOk_atomS hk (hmE s (by simp [hs]))
      · rw [stmtEqb_sound hk]
        show IsInK (σ (.n (val% «claim_list_chain» "s2#1"))); rw [hV.v49, ← pow_zero gen]; exact gen_pow_add_isInK _ _
      · rw [stmtEqb_sound hk]
        show IsInK (σ (.n (val% «claim_list_chain» "s5#1"))); rw [hV.v69, ← pow_zero gen]; exact gen_pow_add_isInK _ _
    rcases List.mem_cons.mp he with rfl | he
    · trivial
    · refine slEvs_holds (fun s hs => ?_) e he
      rw [chPost_eq] at hs
      rcases List.mem_append.mp hs with hs' | hs'
      · exact slOk_atomS (List.all_eq_true.mp chChk_atoms s hs') (hmE s (by rw [chPost_eq]; simp [hs']))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl <;> exact slOk_atomS rfl (hmE _ (by rw [chPost_eq]; simp))
  obtain ⟨hpd, hpa, hpad, hpc⟩ := Main.straight_parts σ _ chP1_straight
  obtain ⟨hqd, hqa, hqad, hqc⟩ := Main.straight_parts σ _ chPost_straight
  have hal : allocs σ es = [13 * (a + b + 1)] := by
    rw [hes, es3_allocs, hpa, hqa, chP1_allocs, chPost_parts.1]
    simp only [List.map_cons, List.map_nil, Sum.elim_inr, hV.v33, List.append_nil]
    rw [logG_gen_pow (show 13 * (n / 136 + n % 136 / 17 + 1) < 2 ^ 64 - 1 by omega)]
  have h49 : decide (σ (.n (val% «claim_list_chain» "s2#1")) ≠ 0) = decide (a ≠ 0) := by
    rw [hV.v49]; exact decide_eq_decide.mpr (one_add_gen_ne (by omega))
  have h69 : decide (σ (.n (val% «claim_list_chain» "s5#1")) ≠ 0) = decide (b ≠ 0) := by
    rw [hV.v69]; exact decide_eq_decide.mpr (one_add_gen_ne (by omega))
  have hcalls : calls es = chCalls n σ := by
    rw [hes, es3_calls, hpc, hqc, chP1_calls, chPost_parts.2.2.1]
    simp only [List.map_cons, List.map_nil, Main.mkCall, h49, h69, List.cons_append, List.nil_append, chCalls,
      hadef, hbdef]
  have hown : ∀ i, b0 ≤ i → i < b0 + 13 * (a + b + 1) →
      ownData cert fp (fp + fs fn_idx% «claim_list_chain») fn_idx% «claim_list_chain» [13 * (a + b + 1)] es i :=
    fun i h1 h2 => Or.inl ⟨(13 * (a + b + 1), b0), List.Mem.head _, h1, h2⟩
  have h := relAtInWT_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (R := RegionL Lin) (D := RegionL []) (fp := fp) (N := Nk)
    (args := [gen ^ eP, gen ^ n, gen ^ a, gen ^ b, gen ^ r, gen ^ eB]) (rets := digestCells D)
    (Dk := fun i => (fun _ => False) i ∨ outRegion ks [o1, o2, o3] i)
    coreProgram_wf find_claim_list_chain (Or.inl ch_loop)
    (by rw [ch_param, hV.v0, hV.v1, hV.v23, hV.v24, hV.v25, hV.vbb]) hw
    (by show [σ (.n (val% «claim_list_chain» "s13#0")), σ (.n (val% «claim_list_chain» "s13#0[1]"))] = _; rw [hV.v87, hV.v88]; rfl) hev
    (by
      rw [hal, hes, es3_allocDsts, hpd, hqd, chP1_allocs, chPost_parts.1]
      simp only [List.map_cons, List.map_nil, List.append_nil, bases, hV.v34]
      rw [hchain, gen_pow_eq_ofK])
    (fun q hq => by
      rw [hes, es3_addrs, hpad, hqad, chP1_addrs, chPost_parts.2.1] at hq
      simp at hq)
    (gapTs rd (chPss cells a b r)) ?_ ?_ (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq)
  · have h' := relAtInT_nodeHonest (Q := chQ n) (cs := chCalls n) (bs := chBufs n) h
      find_claim_list_chain hw ⟨hV.v23, hV.v24, hV.v25, hV.v33, hV.v50, hV.v70⟩
      hcalls (by rw [hal]; rfl) (by simp [chCalls, gapTs, chPss])
    rw [hal] at h'
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at h'
    obtain ⟨t, ht, hH⟩ := h'
    refine ⟨t, ht, nodeHonest_true hH (by simp [gapTs, chPss, chTs]) (by simp [chTs]), ?_⟩
    rw [nodeHonest_pops_noWit find_claim_list_chain ch_noWit ht.2.1 hH fun σ' _ => ?_]
    · simp only [chPss, List.flatten_cons, List.flatten_nil, List.append_nil]
      have e1 := claimsPops_append cells 0 (136 * a) (17 * b)
      have e2 := claimsPops_append cells 0 (136 * a + 17 * b) r
      rw [Nat.zero_add] at e1 e2
      rw [← List.append_assoc, e1, e2, hnm]
    · refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => absurd h0 (by simp), trivial⟩
      · simp only [decide_eq_false_iff_not, not_not] at h0
        rw [← hadef] at h0
        simp [claimsPops, h0]
      · simp only [decide_eq_false_iff_not, not_not] at h0
        rw [← hbdef] at h0
        simp [claimsPops, h0]
  · rw [hcalls, hal]
    rw [List.sum_cons, List.sum_nil, Nat.add_zero]
    refine hKids rd σ _ _ _ ?_ hlow hLk ?_ (regionsOk_of fun k hk _ i hi => ?_)
    · refine ⟨rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, rfl,
        fun _ => ⟨?_, ?_⟩, rfl, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
      · show [σ (.n (val% «claim_list_chain» "s2#2")), σ (.n (val% «claim_list_chain» "bigs")), σ (.n (val% «claim_list_chain» "chain")),
          σ (.n (val% «claim_list_chain» "entries_ptr")), σ (.n (val% «claim_list_chain» "byte_bits"))] = _
        rw [hV.v50, hV.v23, hV.v34, hV.v0, hV.vbb, Nat.mul_zero, Nat.add_zero]
      · rename_i ht; rw [(h1 ht).1]; rfl
      · show [σ (.n (val% «claim_list_chain» "s5#2")), σ (.n (val% «claim_list_chain» "groups")), σ (.n (val% «claim_list_chain» "mid")),
          σ (.n (val% «claim_list_chain» "mid_entries")), σ (.n (val% «claim_list_chain» "byte_bits"))] = _
        rw [hV.v70, hV.v24, hV.v56, hV.v67, hV.vbb, hchain, ← pow_add, ← pow_add, show 816 * a = 102 * (8 * a) by ring]
      · rename_i ht; rw [(h2 ht).1]; rfl
      · show [σ (.n (val% «claim_list_chain» "last")), σ (.n (val% «claim_list_chain» "d0~11")), σ (.n (val% «claim_list_chain» "rest")),
          σ (.n (val% «claim_list_chain» "byte_bits"))] = _
        rw [hV.v76, hV.v84, hV.v25, hV.vbb, hchain, ← pow_add, ← pow_add,
          show 816 * a + 102 * b = 102 * (8 * a + b) by ring]
      · rw [(h3 rfl).1]; show [σ (.n (val% «claim_list_chain» "d0")), σ (.n (val% «claim_list_chain» "d1"))] = _; rw [hV.v85, hV.v86]; rfl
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
    rw [hes, es3_loads, B1.loadAddrs_straight σ _ chP1_straight,
      B1.loadAddrs_straight σ _ chPost_straight, chP1_loads, chPost_parts.2.2.2] at hA
    simp only [List.map_nil, List.append_nil, List.map_map, List.mem_map, List.mem_range,
      Function.comp] at hA
    obtain ⟨c, hc13, rfl⟩ := hA
    refine ⟨b0 + c, by rw [hV.v34, hchain, limb0_gen_pow_mul], Or.inl ?_⟩
    rw [hal]
    exact hown _ (by omega) (by omega)

/-! ## `claim_list_digest` -/

theorem kidsT_impD : ∀ {cs : List Call} {Ts Ts' : List (Tree → Prop)} {ks : List Tree},
    KidsT cs Ts ks → List.Forall₂ (fun T T' => ∀ t, T t → T' t) Ts Ts' → KidsT cs Ts' ks
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h, hs⟩, .cons hT hTs => ⟨fun ht => hT _ (h ht), kidsT_impD hs hTs⟩
  | _ :: _, _ :: _, _ :: _, [], _, _ => trivial
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], [], _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _, h => nomatch h
  | _ :: _, [], _ :: _, _, _, h => nomatch h

theorem cl_noWit : Stmt.noWitList (Fn.body fn% «claim_list_digest») = true := by decide +kernel

/-- `claim_list_digest`'s callees' trees: `list_split`'s popping its split, `claim_list_chain`'s of honest shape
popping the claims' entries. -/
def clTsP (n : ℕ) (rd : Reader) (cells : List E) : List (Tree → Prop) :=
  [fun t => t.pops coreProgram rd = lsPops n, fun t => chHonest n t ∧ t.pops coreProgram rd = claimsPops cells 0 n]

/-- **`claim_list_digest` is complete, placed, by a tree of honest shape popping its entries (`clPops`), within
`clB`**: `n < 2^23` claims' cells at `g^eP`, their tail cells canonical, and the byte table at `g^eB` among the
caller's words; it returns their digest's cells. -/
theorem claim_list_digest_completeAtTBP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Main.Layout}
    {eP eB n : ℕ} {cells : List E} (hn : n < 2 ^ 23) (hl : cells.length = 6 * n) (hcan : TailWords cells n)
    (hLe : ∀ rd, LowDef 23 rd → MemL rd Lin → ReadsAt rd (gen ^ eP) cells ∧ Sig.ByteBits rd (gen ^ eB))
    (hRc : ∀ i < 6 * n, RegionL Lin (eP + i)) (hRb : ∀ v < 256, RegionL Lin (eB + v)) {SB : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) :
    CompleteAtDTBR fs cert 23 fn_idx% «claim_list_digest» Lin [gen ^ eP, gen ^ n, gen ^ eB]
      (Returns (digestCells (keccak256 (cellsBytes cells))))
      (fun rd t => NodeHonest coreProgram fn_idx% «claim_list_digest» (clQ n) (clCalls n) (clBufs n) (clTs n) t ∧
        t.pops coreProgram rd = clPops n cells)
      (clB fs SB n) := by
  intro fp
  have mH : ∀ s ∈ clHead, isAtomS s = true := by decide
  have mTl : ∀ s ∈ clTail, isAtomS s = true := by decide
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · -- the empty list
    have hcl : cells = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hcl
    refine ⟨fs fn_idx% «claim_list_digest», [], _, [], by simp [clB], ⟨rfl, rfl⟩, fun q hq => by simp at hq, B1.disj_nil,
      fun rd hlow hm => ?_⟩
    obtain ⟨hat, e0, e1, e2, h30, h3, hret⟩ := clz_core (rd := rd) (gen ^ eP) (gen ^ eB) (hlow.mono (by norm_num))
    set σ := clzσ rd (gen ^ eP) (gen ^ eB) with hσ
    have hb : (if σ (.n (val% «claim_list_digest» "s1#1")) = 0 then walk σ cl23Zero else walk σ cl23Else) =
        .fall (cl23Zero.flatMap (Main.slEvs σ)) := by
      simp only [h30, ↓reduceIte]; exact walk_straight_fall σ _ cl23Zero_straight
    have hw := walk_ite σ clTail clTail_straight (.n (val% «claim_list_digest» "s1#1")) cl23Zero cl23Else [.n (val% «claim_list_digest» "s3#0"), .n (val% «claim_list_digest» "s3#0[1]")] _ hb
      clHead clHead_straight
    rw [← cl_body] at hw
    set es := clHead.flatMap (Main.slEvs σ) ++ .inK (.n (val% «claim_list_digest» "s1#1")) ::
      (cl23Zero.flatMap (Main.slEvs σ) ++ clTail.flatMap (Main.slEvs σ)) with hes
    have hmZ : ∀ s ∈ clHead ++ cl23Zero ++ clTail, ∀ a, s = .atom a → a.Holds rd σ := by
      intro s hs a rfl
      refine hat a (cl_mem_atoms ?_)
      unfold clZEval
      simp only [List.mem_append] at hs ⊢
      rcases hs with (hs | hs) | hs
      · exact Or.inl (Or.inl (Or.inl hs))
      · exact Or.inl (Or.inl (Or.inr hs))
      · exact Or.inr hs
    have hev : ∀ e ∈ es, e.Holds rd σ := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact slEvs_holds (fun s hs => slOk_atomS (mH s hs) (hmZ s (by simp [hs]))) e he
      rcases List.mem_cons.mp he with rfl | he
      · show IsInK (σ (.n (val% «claim_list_digest» "s1#1"))); rw [h3]; exact gen_pow_add_isInK 0 0
      rcases List.mem_append.mp he with he | he
      · exact slEvs_holds (fun s hs => slOk_atomS (List.all_eq_true.mp cl23Zero_atoms s hs)
          (hmZ s (by simp [hs]))) e he
      · exact slEvs_holds (fun s hs => slOk_atomS (mTl s hs) (hmZ s (by simp [hs]))) e he
    obtain ⟨hhd, hha, hhad, hhc⟩ := Main.straight_parts σ _ clHead_straight
    obtain ⟨hzd, hza, hzad, hzc⟩ := Main.straight_parts σ _ cl23Zero_straight
    obtain ⟨htd, hta, htad, htc⟩ := Main.straight_parts σ _ clTail_straight
    obtain ⟨z1, z2, z3, z4⟩ := cl23Zero_parts
    have hal : allocs σ es = [] := by
      rw [hes, allocs_append, show allocs σ (.inK (.n (val% «claim_list_digest» "s1#1")) :: (cl23Zero.flatMap (Main.slEvs σ) ++
        clTail.flatMap (Main.slEvs σ))) = allocs σ (cl23Zero.flatMap (Main.slEvs σ) ++
        clTail.flatMap (Main.slEvs σ)) from rfl, allocs_append, hha, hza, hta, z1]
      rfl
    have hce : calls es = [] := by
      rw [hes, calls_append, show calls (.inK (.n (val% «claim_list_digest» "s1#1")) :: (cl23Zero.flatMap (Main.slEvs σ) ++
        clTail.flatMap (Main.slEvs σ))) = calls (cl23Zero.flatMap (Main.slEvs σ) ++
        clTail.flatMap (Main.slEvs σ)) from rfl, calls_append, hhc, hzc, htc, z3]
      rfl
    have h := relAtInWT_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
      (R := RegionL Lin) (D := RegionL []) (Dk := fun _ => False) (N := 0) (fp := fp)
      (args := [gen ^ eP, gen ^ 0, gen ^ eB]) (rets := digestCells (keccak256 (cellsBytes [])))
      coreProgram_wf find_claim_list_digest (Or.inl cl_loop) (by rw [cl_param, e0, e1, e2]) hw hret hev
      (by
        rw [hal, hes, allocDsts_append, show allocDsts (.inK (.n (val% «claim_list_digest» "s1#1")) :: (cl23Zero.flatMap
          (Main.slEvs σ) ++ clTail.flatMap (Main.slEvs σ))) = allocDsts (cl23Zero.flatMap
          (Main.slEvs σ) ++ clTail.flatMap (Main.slEvs σ)) from rfl, allocDsts_append, hhd, hzd, htd, z1]
        rfl)
      (fun q hq => by
        rw [hes, addrs_append, show addrs (.inK (.n (val% «claim_list_digest» "s1#1")) :: (cl23Zero.flatMap (Main.slEvs σ) ++
          clTail.flatMap (Main.slEvs σ))) = addrs (cl23Zero.flatMap (Main.slEvs σ) ++
          clTail.flatMap (Main.slEvs σ)) from rfl, addrs_append, hhad, hzad, htad, z2] at hq
        simp [clHead, clTail, Main.Stmt.addrS] at hq)
      (clTs 0) (by rw [hce]; exact ⟨rfl, fun _ h => h⟩)
      (fun A hA => by
        rw [hes, loadAddrs_append, show loadAddrs σ (.inK (.n (val% «claim_list_digest» "s1#1")) :: (cl23Zero.flatMap
          (Main.slEvs σ) ++ clTail.flatMap (Main.slEvs σ))) = loadAddrs σ (cl23Zero.flatMap
          (Main.slEvs σ) ++ clTail.flatMap (Main.slEvs σ)) from rfl, loadAddrs_append,
          B1.loadAddrs_straight σ _ clHead_straight, B1.loadAddrs_straight σ _ cl23Zero_straight,
          B1.loadAddrs_straight σ _ clTail_straight, z4] at hA
        simp [clHead, clTail, B1.Stmt.loadS] at hA)
      (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq)
    have h' := relAtInT_nodeHonest (Q := clQ 0) (cs := clCalls 0) (bs := clBufs 0) h
      find_claim_list_digest hw ⟨e1, fun h0 => absurd rfl h0⟩ (by rw [hce]; rfl) (by rw [hal]; rfl)
      (by simp [clCalls, clTs])
    rw [hal] at h'
    simp only [List.sum_nil, Nat.add_zero] at h'
    obtain ⟨t, ht, hH⟩ := h'
    refine ⟨t, ht, hH, ?_⟩
    obtain ⟨σ', ks, rfl, -, hcs, -, -⟩ := hH
    rw [valid_pops_noWit find_claim_list_digest cl_noWit ht.2.1]
    obtain ⟨fn', hf', -, es', vs', hw', -, -, hk⟩ := ht.2.1
    rw [hcs fn' es' vs' hf' hw'] at hk
    simp only [clCalls, ↓reduceIte] at hk
    cases ks with
    | nil => simp [clPops, claimsPops, Tree.popsKids]
    | cons _ _ => exact hk.elim
  · -- a nonempty list
    set D := keccak256 (cellsBytes cells) with hD
    let ks : List Kid :=
      [⟨fn_idx% «list_split», true, [gen ^ n], [], Returns [gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17)]⟩,
        ⟨fn_idx% «claim_list_chain», true, [gen ^ eP, gen ^ n, gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17),
          gen ^ eB], Lin, Returns (digestCells D)⟩]
    have hokB : KidsDTBR fs cert 23 ks (fun rd => clTsP n rd cells) [SB fn_idx% «list_split», chB fs n] :=
      ⟨fun _ => list_split_nBP fs cert (κ := 23) (by norm_num) (by simp only [claimBig, bigFramesCap]; omega) hLS,
        fun _ => claim_list_chain_completeAtTBP fs cert hn hl hcan hLe hRc hRb, trivial⟩
    obtain ⟨Nk, Lk, outs, hNk, hoo, hW, hDj, -, hKids⟩ :=
      kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) 23 ks (fun rd => clTsP n rd cells) _ hokB
        (fp + fs fn_idx% «claim_list_digest»)
    have hl0 : outs.length = 2 := hoo.length
    obtain ⟨o1, t1, rfl, hl1⟩ := exists_of_length_succ hl0
    obtain ⟨o2, t2, rfl, hl2⟩ := exists_of_length_succ hl1
    obtain rfl := List.eq_nil_of_length_eq_zero hl2
    obtain ⟨h1, h2, -⟩ := hoo
    refine ⟨fs fn_idx% «claim_list_digest» + Nk, Lk, _, [], ?_, ⟨rfl, rfl⟩, ?_, by rw [List.nil_append]; exact hDj,
      fun rd hlow hm => ?_⟩
    · have hb := hNk
      simp only [kidsBoundL, ks, List.headD_cons, List.tail_cons, ↓reduceIte] at hb
      simp only [clB, show n ≠ 0 by omega, ↓reduceIte]
      omega
    · rw [List.nil_append]; exact hW.mono (by omega) (by omega)
    simp only [List.nil_append] at hm
    obtain ⟨hLk, hLin'⟩ := memL_append.mp hm
    set σ := clEσ rd eP n (gen ^ eB) D with hσ
    have hgn : gen ^ n ≠ 1 := fun h => (Nat.pos_iff_ne_zero.mp hn0) ((gen_pow_eq_one_iff (by omega)).mp h)
    have h3ne : σ (.n (val% «claim_list_digest» "s1#1")) ≠ 0 := by
      show gen ^ n + word 1 0 ≠ 0
      rw [word_one, Ne, e_add_eq_zero_iff]; exact hgn
    have hb : (if σ (.n (val% «claim_list_digest» "s1#1")) = 0 then walk σ cl23Zero else walk σ cl23Else) =
        .fall (cl23Else.flatMap (Main.slEvs σ)) := by
      simp only [h3ne, ↓reduceIte]; exact walk_straight_fall σ _ cl23Else_straight
    have hw := walk_ite σ clTail clTail_straight (.n (val% «claim_list_digest» "s1#1")) cl23Zero cl23Else [.n (val% «claim_list_digest» "s3#0"), .n (val% «claim_list_digest» "s3#0[1]")] _ hb
      clHead clHead_straight
    rw [← cl_body] at hw
    set es := clHead.flatMap (Main.slEvs σ) ++ .inK (.n (val% «claim_list_digest» "s1#1")) ::
      (cl23Else.flatMap (Main.slEvs σ) ++ clTail.flatMap (Main.slEvs σ)) with hes
    have hev : ∀ e ∈ es, e.Holds rd σ := by
      intro e he
      simp only [hes, cl23Else_eq, clHead, clTail, clSplitS, clChainS, List.flatMap_cons, List.flatMap_nil,
        Main.slEvs, List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show σ (.n (val% «claim_list_digest» "s1#0")) = word 1 0; rfl
      · show σ (.n (val% «claim_list_digest» "s1#1")) = σ (.n (val% «claim_list_digest» "n_g")) + σ (.n (val% «claim_list_digest» "s1#0")); rfl
      · show IsInK (gen ^ n + word 1 0)
        rw [word_one, ← pow_zero gen]; exact gen_pow_add_isInK _ _
      · trivial
      · trivial
      · show σ (.n (val% «claim_list_digest» "digest[0]")) = σ (.n (val% «claim_list_digest» "d0")); rfl
      · show σ (.n (val% «claim_list_digest» "digest[1]")) = σ (.n (val% «claim_list_digest» "d1")); rfl
      · obtain ⟨t, ht⟩ := Sig.load_gpow hlow hn
        rw [← gen_pow_eq_ofK] at ht
        show LoadHolds rd (gen ^ n) 0 (rdAt rd (gen ^ n) 0)
        exact load_of_rdAt rfl ht.1 (by rw [ht.2]; rfl)
      · show σ (.n (val% «claim_list_digest» "s3#0")) = σ (.n (val% «claim_list_digest» "digest[0]")); rfl
      · show σ (.n (val% «claim_list_digest» "s3#0[1]")) = σ (.n (val% «claim_list_digest» "digest[1]")); rfl
    have hal : allocs σ es = [] := by simp [hes, cl23Else_eq, clHead, clTail, clSplitS, clChainS, allocs, Main.slEvs, Ev.alloc?]
    have hcalls : calls es = clCalls n σ := by
      simp only [clCalls, Nat.pos_iff_ne_zero.mp hn0, ↓reduceIte]
      simp only [hes, cl23Else_eq, clHead, clTail, clSplitS, clChainS, List.flatMap_cons, List.flatMap_nil,
        Main.slEvs, List.cons_append, List.nil_append, List.append_nil]
      rfl
    have h := relAtInWT_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
      (R := RegionL Lin) (D := RegionL []) (fp := fp) (N := Nk)
      (args := [gen ^ eP, gen ^ n, gen ^ eB]) (rets := digestCells D)
      (Dk := fun i => (fun _ => False) i ∨ outRegion ks [o1, o2] i)
      coreProgram_wf find_claim_list_digest (Or.inl cl_loop) rfl hw rfl hev
      (by
        rw [hal]
        simp only [hes, cl23Else_eq, clHead, clTail, clSplitS, clChainS, List.flatMap_cons, List.flatMap_nil,
          Main.slEvs, List.cons_append, List.nil_append, List.append_nil]
        rfl)
      (fun q hq => by simp [hes, cl23Else_eq, clHead, clTail, clSplitS, clChainS, addrs, Main.slEvs, Ev.addr?] at hq)
      (clTsP n rd cells) ?_ ?_ (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq)
    · rw [hal] at h
      simp only [List.sum_nil, Nat.add_zero] at h
      obtain ⟨t, ht, ks', rfl, hKt⟩ := h
      refine ⟨_, ht, ⟨σ, ks', rfl, ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun fn' es' vs' hf' hw' => ?_,
        by simp [clCalls, clTs, Nat.pos_iff_ne_zero.mp hn0], ?_⟩, ?_⟩
      · rw [find_claim_list_digest] at hf'
        cases hf'
        rw [hw] at hw'
        cases hw'
        exact hcalls
      · rw [← hcalls]
        exact kidsT_impD hKt (.cons (fun _ _ => trivial) (.cons (fun _ h => h.1) .nil))
      · obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := ht.2.1
        rw [find_claim_list_digest] at hf'
        cases hf'
        rw [hw] at hw'
        cases hw'
        rw [Tree.pops_node find_claim_list_digest hw,
          popsKids_of_kidsT (pss := [lsPops n, claimsPops cells 0 n]) hkv (kidsT_impD hKt (.cons (fun _ h => h)
            (.cons (fun _ h => h.2) .nil))) (by rw [hcalls]; simp [clCalls, Nat.pos_iff_ne_zero.mp hn0, KidsPopsOk])]
        simp [hes, cl23Else_eq, clHead, clTail, clSplitS, clChainS, Main.slEvs, splice, Atom.pops, clPops, lsPops,
          Nat.pos_iff_ne_zero.mp hn0]
    · rw [hcalls, hal]
      simp only [clCalls, Nat.pos_iff_ne_zero.mp hn0, ↓reduceIte, List.sum_nil, Nat.add_zero]
      refine hKids rd σ _ _ _ ?_ hlow hLk ?_ (regionsOk_of fun k hk _ i hi => ?_)
      · refine ⟨rfl, rfl, fun _ => ⟨rfl, ?_⟩, rfl, rfl, fun _ => ⟨rfl, ?_⟩, trivial⟩
        · rw [(h1 rfl).1]; rfl
        · rw [(h2 rfl).1]; rfl
      · intro q hq
        simp only [Kid.lins, ks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.nil_append] at hq
        exact hLin' q hq
      · simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · obtain ⟨q, hq, -⟩ := hi; simp at hq
        · exact Or.inl (Or.inl hi)
    · intro A hA
      simp [hes, cl23Else_eq, clHead, clTail, clSplitS, clChainS, loadAddrs, Main.slEvs, Ev.loadAddr?] at hA

end
end LeanVM.Guest.B1.Digest
