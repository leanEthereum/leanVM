/-
  LeanVM.Guest.Budget.MainCount

  `main`'s weight at one opcode's instruction counts on the tree of its bounded completeness: its
  frame's, its statically bounded callees' constants, and its other callees' by their trees' shapes.

  `main`'s weight and words on its tree, call by call: its own frame's, its `HeapBuf`s, and its
  callees' bounds at the calls `mCalls`.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Budget.Static
public import LeanVM.Guest.B1.Main.MainAtDefs
public import LeanVM.Guest.B1.Main.MainWalkChk
public import LeanVM.Guest.B1.Main.MainGoalsClT
public import LeanVM.Guest.B1.Da.DvShape
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.NormNum
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.Budget.LeanPcsShape
public import LeanVM.Guest.B1.LeanPcs.MergePlaced
import LeanVM.Guest.B1.Main.Interface

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (mEvs mCalls MainIn walk_main find_main)

@[expose] public section

variable {rd : Reader} {σ : Val} {bufs : List ℕ} {ks : List Tree} {m : MainIn}

/-- `main`'s node, valid with its path's `HeapBuf`s: its callees valid at `mCalls`, its `HeapBuf`s
its walk's. -/
theorem main_node (hv : (Memory.Tree.node fn_idx% «main» σ bufs ks).Valid coreProgram rd [] [])
    (hb : (Memory.Tree.node fn_idx% «main» σ bufs ks).BufsOk coreProgram) (hc : calls (mEvs σ) = mCalls σ m) :
    Tree.KidsValid coreProgram rd σ (mCalls σ m) ks ∧ Tree.BufsOkKids coreProgram ks ∧
      bufs = allocs σ (mEvs σ) := by
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
  rw [find_main, Option.some.injEq] at hf
  subst hf
  rw [walk_main, Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  rw [hc] at hk
  obtain ⟨hbufs, hbk⟩ := hb
  refine ⟨hk, hbk, ?_⟩
  rw [hbufs, events_node find_main (walk_main σ)]

/-- **`main`'s weight**: its frame's, and its callees' bounds call by call. -/
theorem main_weight_le (ω : FnId → ℕ) (W : Call → ℕ) (Ts : List (Tree → Prop))
    (hv : (Memory.Tree.node fn_idx% «main» σ bufs ks).Valid coreProgram rd [] [])
    (hb : (Memory.Tree.node fn_idx% «main» σ bufs ks).BufsOk coreProgram) (hc : calls (mEvs σ) = mCalls σ m)
    (hl : (mCalls σ m).length ≤ Ts.length) (hT : KidsT (mCalls σ m) Ts ks)
    (hB : ∀ c T, (c, T) ∈ (mCalls σ m).zip Ts → c.taken = true → ∀ (t : Tree) (rets : List E),
      t.name = c.f → t.Valid coreProgram rd (c.args.map σ) rets → t.BufsOk coreProgram → T t →
        t.weight ω ≤ W c) :
    (Memory.Tree.node fn_idx% «main» σ bufs ks).weight ω ≤ ω fn_idx% «main» + callsW W (mCalls σ m) := by
  obtain ⟨hk, hbk, -⟩ := main_node hv hb hc
  rw [Tree.weight]
  exact Nat.add_le_add_left (kids_weight_leT ω W _ Ts ks hk hbk hl hT hB) _

end
end LeanVM.Guest.Budget

/-!
# `main`'s instruction counts

`MainCounts ω fs`: per callee of `main`, a bound on every valid tree's weight at `ω` (an opcode's
instructions per frame, `Deployed.ωArm`):
* `exponent_tables`, `statement_digest`: constants (`WeightLe`);
* the loops `main_loop0` to `main_loop4` and `main_loop6` (`dupX`, `dupS`, `dupP`, `rawX`, `rawS`,
  `leanPcsPin`): per iteration (`LoopW`), run from `1` to `g^n` at `main`'s counts;
* `aggregate_claims`: affine in its children's count;
* `claim_list_digest`: affine in its entries' count on a tree of its honest shape (`clHonest n`);
* `da_verify`: affine in its rows and its padded rows `2^L` on a tree of its honest shape
  (`Da.dvNH r L`);
* `verify_lean_pcs_statement`: affine in its claims' count on a tree of the shape of a statement
  whose claims have the sizes `ns` (`Budget.statementShp ns`);
* `merge_lean_pcs_statements`: a constant on a tree of the shape of a merge (`LeanPcs.mergeShp`);
* the three claim lists, `da_verify`, the raw leanPCS statement's loop `main_loop5`, the
  children's loops `main_loop7` and `main_loop8` and the merge's loop `main_loop9`, in `main`: bounds
  `Kx`, `Ks`, `Kp`, `Kd`, `Kr`, `K5`, `K6`, `Km` on every valid tree of their predicates.
`main_weight_count`: on `main`'s node with `main`'s calls, honest values and callee predicates,
the weight is at most `mainCount`.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (MainIn MVals MainBounds mCalls mTs mEvs MainPreds MainBs mOrc)

@[expose] public section

/-- **The weights of `main`'s callees at `ω`.** -/
structure MainCounts (ω fs : FnId → ℕ) : Type where
  kExp : ℕ
  exp : WeightLe coreProgram ω fn_idx% «exponent_tables» fun _ => kExp
  kSd : ℕ
  sd : WeightLe coreProgram ω fn_idx% «statement_digest» fun _ => kSd
  kDupX : ℕ
  dupX : LoopW ω (fn_idx% main_loop0) kDupX
  kDupS : ℕ
  dupS : LoopW ω (fn_idx% main_loop1) kDupS
  kDupP : ℕ
  dupP : LoopW ω (fn_idx% main_loop2) kDupP
  kRawX : ℕ
  rawX : LoopW ω (fn_idx% main_loop3) kRawX
  kRawS : ℕ
  rawS : LoopW ω (fn_idx% main_loop4) kRawS
  kLeanPcsPin : ℕ
  leanPcsPin : LoopW ω (fn_idx% main_loop6) kLeanPcsPin
  aggC : ℕ
  aggD : ℕ
  agg : ∀ (rd : Reader) (t : Tree) (args rets : List E) (n : ℕ), t.name = fn_idx% «aggregate_claims» →
    t.Valid coreProgram rd args rets → t.BufsOk coreProgram → args.getD 0 0 = ofK
        (addressOfIndex n) →
    0 < n → n < 2 ^ 64 - 1 → t.weight ω ≤ aggC + aggD * n
  clA : ℕ
  clS : ℕ
  cl : ∀ (rd : Reader) (t : Tree) (args rets : List E) (n : ℕ), t.name = fn_idx% «claim_list_digest» →
    t.Valid coreProgram rd args rets → t.BufsOk coreProgram → B1.Main.clHonest n t →
    n / 17 < 2 ^ 64 - 1 → t.weight ω ≤ clA + clS * n
  dvA : ℕ
  dvR : ℕ
  dvP : ℕ
  dv : ∀ (rd : Reader) (t : Tree) (args rets : List E) (r L : ℕ), t.name = fn_idx% «da_verify» →
    t.Valid coreProgram rd args rets → t.BufsOk coreProgram → B1.Da.dvNH r L t → 1 ≤ r →
    r ≤ LeanDa.maxRows → 2 ^ L = LeanDa.maxRows → t.weight ω ≤ dvA + dvR * r + dvP * 2 ^ L
  leanPcsA : ℕ
  leanPcsS : ℕ
  leanPcs : ∀ (rd : Reader) (t : Tree) (args rets : List E) (ns : List ℕ),
    t.name = fn_idx% «verify_lean_pcs_statement» → t.Valid coreProgram rd args rets →
    t.BufsOk coreProgram → (statementShp ns).Holds coreProgram t → 1 ≤ ns.length →
    ns.length ≤ B1.LeanPcs.leanPcsMaxRaw →
    (∀ n ∈ ns, B1.LeanPcs.leanPcsMinVars ≤ n ∧ n ≤ B1.LeanPcs.leanPcsMaxVars) →
    t.weight ω ≤ leanPcsA + leanPcsS * ns.length
  mergeA : ℕ
  merge : ∀ (rd : Reader) (t : Tree) (args rets : List E) (a b : ℕ),
    t.name = fn_idx% «merge_lean_pcs_statements» → t.Valid coreProgram rd args rets →
    t.BufsOk coreProgram → (B1.LeanPcs.mergeShp stmtHashShp a b).Holds coreProgram t → 1 ≤ a → 1 ≤ b →
    a + b ≤ _root_.LeanPcs.maxClaimsPerStatement → t.weight ω ≤ mergeA

variable {ω fs : FnId → ℕ}

/-- **`main`'s weight bound** at the counts `m`, the three claim lists' weights `Kx`, `Ks`, `Kp`,
`da_verify`'s `Kd`, the raw leanPCS statement's loop's `Kr`, the children's loops' `K5`, `K6` and the
merge's loop's `Km`. -/
def mainCount (H : MainCounts ω fs) (m : MainIn) (Kx Ks Kp Kd Kr K5 K6 Km : ℕ) : ℕ :=
  ω fn_idx% «main» + (H.kExp + Kx + Ks + Kp + m.nxd * H.kDupX +
    m.nsd * H.kDupS + m.npd * H.kDupP + m.nrx * H.kRawX + m.nrs * H.kRawS + (if m.nrp = 0 then 0 else Kr) +
    (m.npc + m.npd) * H.kLeanPcsPin + (if m.nd = 1 then Kd else 0) +
    (if m.nc = 0 then 0 else K5 + K6 + (H.aggC + H.aggD * m.nc)) + (if m.nm = 0 then 0 else Km) + H.kSd)

/-- A call's bound, by its callee. -/
def mainCallW (H : MainCounts ω fs) (m : MainIn) (Kx Ks Kp Kd Kr K5 K6 Km : ℕ) (c : Call) : ℕ :=
  if c.f = fn_idx% «exponent_tables» then H.kExp
  else if c.f = fn_idx% «claim_list_digest» then
    (if c.args = [.n (val% «main» "lx_table"), .n (val% «main» "meta[0]")] then Kx
    else if c.args = [.n (val% «main» "lean_sphincs_table"), .n (val% «main» "meta[3]")] then Ks else Kp)
  else if c.f = (fn_idx% main_loop0) then m.nxd * H.kDupX
  else if c.f = (fn_idx% main_loop1) then m.nsd * H.kDupS
  else if c.f = (fn_idx% main_loop2) then m.npd * H.kDupP
  else if c.f = (fn_idx% main_loop3) then m.nrx * H.kRawX
  else if c.f = (fn_idx% main_loop4) then m.nrs * H.kRawS
  else if c.f = (fn_idx% main_loop5) then (if m.nrp = 0 then 0 else Kr)
  else if c.f = (fn_idx% main_loop6) then (m.npc + m.npd) * H.kLeanPcsPin
  else if c.f = fn_idx% «da_verify» then Kd
  else if c.f = (fn_idx% main_loop7) then (if m.nc = 0 then 0 else K5)
  else if c.f = (fn_idx% main_loop8) then (if m.nc = 0 then 0 else K6)
  else if c.f = (fn_idx% main_loop9) then (if m.nm = 0 then 0 else Km)
  else if c.f = fn_idx% «aggregate_claims» then H.aggC + H.aggD * m.nc
  else if c.f = fn_idx% «statement_digest» then H.kSd
  else 0

theorem callsW_le_sum (W : Call → ℕ) : ∀ cs : List Call, callsW W cs ≤ (cs.map W).sum
  | [] => le_rfl
  | c :: cs => by
    have := callsW_le_sum W cs
    unfold callsW at this ⊢
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    split <;> omega

/-- `main`'s calls' bounds sum to `mainCount` past its frame. -/
theorem mainCalls_sum (H : MainCounts ω fs) (σ : Val) (m : MainIn) (Kx Ks Kp Kd Kr K5 K6 Km : ℕ) :
    ω fn_idx% «main» + ((mCalls σ m).map (mainCallW H m Kx Ks Kp Kd Kr K5 K6 Km)).sum ≤
      mainCount H m Kx Ks Kp Kd Kr K5 K6 Km := by
  unfold mCalls mainCount
  by_cases hd : m.nd = 1 <;> by_cases hc : m.nc = 0 <;> by_cases hr : m.nrp = 0 <;> by_cases hm : m.nm = 0 <;>
    simp [hd, hc, hr, hm, mainCallW] <;> omega

/-! ## The callees, by kind -/

variable {rd : Reader} {σ : Val} {m : MainIn}

theorem orc_cnt (hMV : MVals rd σ m) (j : ℕ) (hj : j < 12) :
    σ (.n j) = gen ^ m.cnt.getD j 0 := by
  rw [hMV.orc j (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, Nat.zero_add j⟩))]
  simp [mOrc, hj]

/-- A loop of `main` from `1` to `g^n`, entered. -/
theorem loop_case {f : FnId} {K : ℕ} (hL : LoopW ω f K) {args : List V} {t : Tree} {rets : List E}
    {n : ℕ} (hn : t.name = f) (hv : t.Valid coreProgram rd (args.map σ) rets)
    (hb : t.BufsOk coreProgram) (h0 : σ (args.getD 0 (.n 0)) = 1)
    (h1 : σ (args.getD 1 (.n 0)) = gen ^ n) (hn0 : n ≠ 0) (hn64 : n < 2 ^ 64 - 1)
    (hlen : 2 ≤ args.length) : t.weight ω ≤ n * K := by
  refine hL.at hn hv hb ?_ ?_ hn0 hn64
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at h0
    simpa using h0
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at h1
    simpa using h1

set_option maxRecDepth 10000 in
/-- **`main`'s weight at `ω`** on its tree: its frame's and `mainCount`'s callees' bounds, the
three claim lists within `Kx`, `Ks`, `Kp`, `da_verify` within `Kd` (a direct blob held), the raw
leanPCS statement's loop within `Kr`, the children's loops within `K5`, `K6` and the merge's loop
within `Km` on their predicates' trees. -/
theorem main_weight_count (H : MainCounts ω fs) {bufs : List ℕ} {ks : List Tree} {p : MainPreds}
    {b : MainBs} (Kx Ks Kp Kd Kr K5 K6 Km : ℕ)
    (hclx : ∀ (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «claim_list_digest» →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram → p.Px t → t.weight ω ≤ Kx)
    (hcls : ∀ (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «claim_list_digest» →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram → p.Ps t → t.weight ω ≤ Ks)
    (hclp : ∀ (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «claim_list_digest» →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram → p.Pp t → t.weight ω ≤ Kp)
    (hdv : m.nd = 1 → ∀ (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «da_verify» →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram → p.Pd t → t.weight ω ≤ Kd)
    (hr : ∀ (rd : Reader) (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop5) →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram → p.Tr t → t.weight ω ≤ Kr)
    (h5 : ∀ (rd : Reader) (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop7) →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram → p.T5 t → t.weight ω ≤ K5)
    (h6 : ∀ (rd : Reader) (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop8) →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram → p.T6 t → t.weight ω ≤ K6)
    (hmg : ∀ (rd : Reader) (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop9) →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram → p.Tm t → t.weight ω ≤ Km)
    (hv : (Memory.Tree.node fn_idx% «main» σ bufs ks).Valid coreProgram rd [] [])
    (hb : (Memory.Tree.node fn_idx% «main» σ bufs ks).BufsOk coreProgram)
    (hc : calls (mEvs σ) = mCalls σ m) (hMV : MVals rd σ m) (hB : MainBounds (2 ^ 23) m)
    (hT : KidsT (mCalls σ m) ((fun _ => True) :: mTs m (p.withTotal fs b)) ks) :
    (Memory.Tree.node fn_idx% «main» σ bufs ks).weight ω ≤ mainCount H m Kx Ks Kp Kd Kr K5 K6 Km := by
  have hl : (mCalls σ m).length ≤ ((fun _ => True) :: mTs m (p.withTotal fs b)).length := by
    unfold mCalls mTs
    by_cases hd : m.nd = 1 <;> by_cases hc0 : m.nc = 0 <;> simp [hd, hc0]
  have h := main_weight_le ω (mainCallW H m Kx Ks Kp Kd Kr K5 K6 Km) _ hv hb hc hl hT ?_
  · exact le_trans h (le_trans (Nat.add_le_add_left (callsW_le_sum _ _) _)
      (mainCalls_sum H σ m Kx Ks Kp Kd Kr K5 K6 Km))
  intro c T hmem ht t rets hn hv' hb' hT'
  have hx := orc_cnt hMV
  unfold mCalls mTs at hmem
  by_cases hd : m.nd = 1 <;> by_cases hc0 : m.nc = 0 <;>
    simp only [hd, hc0, ↓reduceIte, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      MainPreds.withTotal] at hmem <;>
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [mainCallW, ↓reduceIte, Nat.reduceEqDiff, hc0] at hn ⊢ <;>
    first
    | exact H.exp rd t _ rets hn hv' hb'
    | exact H.sd rd t _ rets hn hv' hb'
    | exact hclx rd t _ rets hn hv' hb' hT'.1
    | exact hcls rd t _ rets hn hv' hb' hT'.1
    | exact hclp rd t _ rets hn hv' hb' hT'.1
    | exact hdv hd rd t _ rets hn hv' hb' hT'.1
    | exact h5 rd t _ rets hn hv' hb' hT'.1
    | exact h6 rd t _ rets hn hv' hb' hT'.1
    | exact absurd hc0 (ne_zero_of_guard (by simpa [hMV.gKidSt] using ht))
    | (rw [ite_eq_right (ne_zero_of_guard (by simpa [hMV.gMerge] using ht))]
       exact hmg rd t _ rets hn hv' hb' hT'.1)
    | exact loop_case (n := m.nxd) H.dupX hn hv' hb' (by simpa using hMV.cDupX)
        (by simpa [MainIn.cnt] using hx 1 (by norm_num))
        (ne_zero_of_guard (by simpa [hMV.gDupX] using ht)) (by have := hB.xd; omega) (by simp)
    | exact loop_case (n := m.nsd) H.dupS hn hv' hb' (by simpa using hMV.cDupS)
        (by simpa [MainIn.cnt] using hx 4 (by norm_num))
        (ne_zero_of_guard (by simpa [hMV.gDupS] using ht)) (by have := hB.sd; omega) (by simp)
    | exact loop_case (n := m.npd) H.dupP hn hv' hb' (by simpa using hMV.cDupP)
        (by simpa [MainIn.cnt] using hx 7 (by norm_num))
        (ne_zero_of_guard (by simpa [hMV.gDupP] using ht)) (by have := hB.pd; omega) (by simp)
    | exact loop_case (n := m.nrx) H.rawX hn hv' hb' (by simpa using hMV.cRawX)
        (by simpa [MainIn.cnt] using hx 2 (by norm_num))
        (ne_zero_of_guard (by simpa [hMV.gRawX] using ht)) (by have := hB.rx; omega) (by simp)
    | exact loop_case (n := m.nrs) H.rawS hn hv' hb' (by simpa using hMV.cRawS)
        (by simpa [MainIn.cnt] using hx 5 (by norm_num))
        (ne_zero_of_guard (by simpa [hMV.gRawS] using ht)) (by have := hB.rs; omega) (by simp)
    | (rw [ite_eq_right (ne_zero_of_guard (by simpa [hMV.gRawP] using ht))]
       exact hr rd t _ rets hn hv' hb' hT'.1)
    | exact loop_case (n := m.npc + m.npd) H.leanPcsPin hn hv' hb' (by simpa using hMV.cLeanPcsPin)
        (by simpa using hMV.pSlots)
        (ne_zero_of_guard (by simpa [hMV.gLeanPcsPin] using ht)) (by have := hB.pc; have := hB.pd; omega) (by simp)
    | exact H.agg rd t _ rets m.nc hn hv' hb'
        (by simpa [MainIn.cnt, Value.gen_pow_eq_ofK] using hx 10 (by norm_num))
        (Nat.pos_of_ne_zero hc0) (by have := hB.nc; omega)

end
end LeanVM.Guest.Budget
