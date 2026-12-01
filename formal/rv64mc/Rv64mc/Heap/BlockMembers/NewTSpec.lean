/-
  Rv64mc.Heap.BlockMembers.NewTSpec

  The model-side statements of `Rv64mc.Heap.BlockMembers.NewT`, proved (package P-M of batch P1).

  **The exact live set.** `run_spec`'s invariant says only that the entry's blocks survive and that the keys name
distinct blocks of the trace's own. `run_spec_exact` adds `Exact`: every block in use is the entry's or a key's,
given that every `.alloc` finds its key empty (`AllocFresh`, tracked by the keys' occupancy `occAfter`, which is
`run`'s: `run_occ`). For `block_members` (`membersOps_fresh_occ`) the keys left in use at the end are the result
and the groups' position vectors, so the blocks in use are exactly the entry's and `keptOf` (`membersOps_exact`).
The heap's ends never move (`run_ends`). The blocks in turn (`blocksTE_spec`) and the whole function
(`newFullT_spec`) follow as `Classes.blocksT_spec` and `Classes.newT_spec` do, with the IV preimage in the trace.

  ## Main definitions

  * `Exact`, `occAfter`, `Op.key`

  ## Main results

  * `groupOpsP_eq`: the per-pair grouping trace is `groupOps` on the groups' position counts (`GroupOpsPEqStmt`)
  * `groupOps_append`, `pushOps_snoc`: the grouping and push traces split
  * `Canon.bottom_le_hi`: a canonical list's top is at least its bottom
  * `run_spec_exact`, `runExact`: `run_spec` with the live set exact (`RunExactStmt`)
  * `run_occ`, `run_ends`: a trace's keys' occupancy, and the heap's ends kept
  * `membersOps_fresh_occ`, `membersOps_exact`, `blockMembersT_exact`, `blockMembersT_exact_zero`: a block
  * `blocksTE_spec`, `newFullT_spec`: the blocks, and `Bytecode::new`'s whole trace (`NewFullTSpecStmt`)
  * `valid_length`: a valid bytecode has `16 * 2^k` words, `k ≤ 30`
-/

import Rv64mc.Heap.BlockMembers.NewT

namespace Rv64mc.Heap.BlockMembers

open Rv64mc.Heap.Llff Rv64mc.Heap.Budget Rv64mc.Heap.Classes Rv64mc.Model

/-! ## The grouping trace, pair by pair -/

/-- `members`' capacity after the groups `cs`, from group `i` at capacity `cm`. -/
def cmAfter : Nat → Nat → List Nat → Nat
  | _, cm, [] => cm
  | i, cm, _ :: cs => cmAfter (i + 1) (if i = cm then newCap cm else cm) cs

theorem groupOps_append : ∀ (cs ds : List Nat) (i cm : Nat),
    groupOps i cm (cs ++ ds) = groupOps i cm cs ++ groupOps (i + cs.length) (cmAfter i cm cs) ds
  | [], ds, i, cm => by simp [groupOps, cmAfter]
  | c :: cs, ds, i, cm => by
    simp only [List.cons_append, groupOps, cmAfter, List.length_cons, List.append_assoc, List.cons.injEq,
      true_and]
    rw [groupOps_append cs ds (i + 1), show i + 1 + cs.length = i + (cs.length + 1) by omega]

theorem cmAfter_memCap : ∀ (cs : List Nat) (i : Nat), cmAfter i (memCap i) cs = memCap (i + cs.length)
  | [], i => by simp [cmAfter]
  | _ :: cs, i => by
    simp only [cmAfter, List.length_cons]
    rw [show (if i = memCap i then newCap (memCap i) else memCap i) = memCap (i + 1) from rfl, cmAfter_memCap cs,
      show i + 1 + cs.length = i + (cs.length + 1) by omega]

/-- The capacity after `n` pushes from length `len` and capacity `c`. -/
def capP : Nat → Nat → Nat → Nat
  | _, c, 0 => c
  | len, c, n + 1 => capP (len + 1) (if len = c then newCap c else c) n

/-- **A push trace one push further.** -/
theorem pushOps_snoc (k esz al : Nat) : ∀ (n len c : Nat),
    pushOps k esz al len c (n + 1) = pushOps k esz al len c n ++ pushOps k esz al (len + n) (capP len c n) 1
  | 0, len, c => by simp [pushOps, capP]
  | n + 1, len, c => by
    conv_lhs => unfold pushOps
    conv_rhs => rw [show pushOps k esz al len c (n + 1) = _ from by unfold pushOps; rfl]
    simp only [capP]
    split_ifs with h
    · rw [pushOps_snoc k esz al n (len + 1), show len + 1 + n = len + (n + 1) by omega]; rfl
    · rw [pushOps_snoc k esz al n (len + 1), show len + 1 + n = len + (n + 1) by omega]

theorem capP_posCap : ∀ (n j : Nat), 1 ≤ j → capP j (posCap j) n = posCap (j + n)
  | 0, j, _ => rfl
  | n + 1, j, hj => by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [capP]
    rw [show (if m + 1 = posCap (m + 1) then newCap (posCap (m + 1)) else posCap (m + 1)) = posCap (m + 2) from rfl,
      capP_posCap n (m + 2) (by omega), show m + 2 + n = m + 1 + (n + 1) by omega]

theorem pushOps_one (k esz al len c : Nat) :
    pushOps k esz al len c 1 = if len = c then [.grow k (esz * newCap c) al] else [] := by
  simp [pushOps]

/-- One group of `c + 1` positions is one of `c` and a push. -/
theorem groupOps_single_succ (i cm c : Nat) (hc : 1 ≤ c) :
    groupOps i cm [c + 1] = groupOps i cm [c] ++
      (if c = posCap c then [.grow (kPos i) (2 * newCap c) 2] else []) := by
  have h := pushOps_snoc (kPos i) 2 2 (c - 1) 1 1
  have h2 : capP 1 1 (c - 1) = posCap (1 + (c - 1)) := capP_posCap (c - 1) 1 le_rfl
  rw [h2, pushOps_one, show 1 + (c - 1) = c by omega, show c - 1 + 1 = c by omega] at h
  simp only [groupOps, List.append_nil, Nat.add_sub_cancel]
  rw [h]
  by_cases h1 : c = posCap c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1), ← h1]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1)]; simp

theorem groupOps_single_one (i cm : Nat) : groupOps i cm [1] = newMemberOps i cm := by
  simp [groupOps, newMemberOps, pushOps]

theorem dropLast_map_length {ms : List (BitVec 64 × List (BitVec 16))} {w : BitVec 64} {pos : List (BitVec 16)}
    (h : ms.getLast? = some (w, pos)) :
    ms.map (fun g => g.2.length) = (ms.dropLast.map fun g => g.2.length) ++ [pos.length] := by
  rw [← List.dropLast_append_getLast? _ h]
  simp

/-- **One pair's operations extend the grouping trace** of the groups before it (positions nonempty). -/
theorem groupOp1_spec (ms : List (BitVec 64 × List (BitVec 16))) (p : BitVec 64 × BitVec 16)
    (hne : ∀ g ∈ ms, g.2 ≠ []) :
    groupOps 0 0 (ms.map fun g => g.2.length) ++ groupOp1 ms p =
      groupOps 0 0 ((groupStep ms p).map fun g => g.2.length) := by
  have hnew : groupOps 0 0 (ms.map fun g => g.2.length) ++ newMemberOps ms.length (memCap ms.length) =
      groupOps 0 0 ((ms ++ [(p.1, [p.2])]).map fun g => g.2.length) := by
    rw [List.map_append, groupOps_append, ← groupOps_single_one]
    have := cmAfter_memCap (ms.map fun g => g.2.length) 0
    simp only [memCap, Nat.zero_add, List.length_map] at this ⊢
    rw [this]; rfl
  unfold groupOp1 groupStep
  rcases hl : ms.getLast? with _ | ⟨w, pos⟩
  · simp only; exact hnew
  · simp only
    by_cases hw : w = p.1
    · simp only [hw, ite_true]
      have hpos : pos ≠ [] := hne _ (List.mem_of_getLast? hl)
      have hc : 1 ≤ pos.length := List.length_pos_iff.2 hpos
      have hd : ms.dropLast.length = ms.length - 1 := List.length_dropLast
      rw [dropLast_map_length hl, List.map_append, List.map_singleton, List.length_append, List.length_singleton,
        groupOps_append, groupOps_append, groupOps_single_succ _ _ _ hc, List.append_assoc]
      congr 2
      rw [List.length_map, hd, Nat.zero_add]
    · simp only [hw, ite_false]; exact hnew

theorem groupStep_ne {ms : List (BitVec 64 × List (BitVec 16))} {p : BitVec 64 × BitVec 16}
    (h : ∀ g ∈ ms, g.2 ≠ []) : ∀ g ∈ groupStep ms p, g.2 ≠ [] := groupStep_ne_nil ms p h

theorem groupOpsPAux_spec : ∀ (ps : List (BitVec 64 × BitVec 16)) (ms : List (BitVec 64 × List (BitVec 16))),
    (∀ g ∈ ms, g.2 ≠ []) → groupOps 0 0 (ms.map fun g => g.2.length) ++ groupOpsPAux ms ps =
      groupOps 0 0 ((ps.foldl groupStep ms).map fun g => g.2.length)
  | [], ms, _ => by simp [groupOpsPAux]
  | p :: ps, ms, h => by
    simp only [groupOpsPAux, List.foldl_cons, ← List.append_assoc, groupOp1_spec ms p h]
    exact groupOpsPAux_spec ps _ (groupStep_ne h)

/-- **The per-pair grouping trace is `groupOps`** on the groups' position counts. -/
theorem groupOpsP_eq : GroupOpsPEqStmt := fun ps => by
  have := groupOpsPAux_spec ps [] (by simp)
  unfold groupOpsP
  simpa [groupOps] using this


/-! ## The live set, exact -/

/-- The blocks in use are distinct. -/
theorem canon_nodup {l : HoleList} {live : List Hole} (hc : Canon l live) : live.Nodup := by
  have hd := (List.pairwise_append.1 hc.disj).2.1
  refine hd.imp_of_mem fun {a b} ha _ hab he => ?_
  subst he
  have := (hc.block a ha).1
  simp only [Disj, Hole.stop, minSize] at hab this; omega

/-- **A canonical list's top is at least its bottom** (given `bottom ≤ top`). -/
theorem _root_.Rv64mc.Heap.Llff.Canon.bottom_le_hi {l : HoleList} {live : List Hole} (hc : Canon l live)
    (hbt : l.bottom ≤ l.top) :
    l.bottom ≤ l.hi := by
  unfold HoleList.hi topOf
  rcases hl : l.holes.getLast? with _ | g
  · simpa using hbt
  · simp only
    have := (hc.hole g (List.mem_of_getLast? hl)).2.2.2.1
    split <;> omega

/-- The live set is the entry's blocks and the keys' blocks only. -/
def Exact (live₀ live : List Hole) (env : Nat → Option Hole) : Prop :=
  ∀ b ∈ live, b ∈ live₀ ∨ ∃ k, env k = some b

variable {live₀ live : List Hole} {T U : Nat} {l : HoleList} {env : Nat → Option Hole}

/-- `Inv.drop`, with no block left in use named by the freed key. -/
theorem Inv.drop_ex (hi : Inv live₀ T U l live env) (k : Nat) :
    ∃ l' live', freeK l env k = some l' ∧ Inv live₀ T U l' live' (Function.update env k none) ∧
      (∀ b ∈ live', b ∈ live) ∧ (∀ b ∈ live, env k ≠ some b → b ∈ live') ∧
      ∀ b ∈ live', env k ≠ some b := by
  unfold freeK
  cases hk : env k with
  | none =>
    refine ⟨l, live, rfl, ?_, fun _ h => h, fun _ h _ => h, fun _ _ h => nomatch h⟩
    rw [← hk, Function.update_eq_self]; exact hi
  | some b =>
    obtain ⟨hb, hb₀⟩ := hi.keyed k b hk
    obtain ⟨l', hd, hc', hb', ht'⟩ := deallocate_canon l live b hi.canon hb
    have hne : ∀ c ∈ live₀, c ≠ b := fun c hc e => hb₀ (e ▸ hc)
    have hnd := canon_nodup hi.canon
    refine ⟨l', live.erase b, hd, ⟨hc', le_trans (hi.canon.dealloc_hi hb hd) hi.hi, by rw [hb']; exact hi.bot,
      by rw [ht', hi.top], fun c hc => (List.mem_erase_of_ne (hne c hc)).2 (hi.keep c hc),
      fun c hc hc₀ => hi.new c (List.mem_of_mem_erase hc) hc₀, fun j c hj => ?_, fun i j c hi' hj => ?_⟩,
      fun c hc => List.mem_of_mem_erase hc, fun c hc hkc => (List.mem_erase_of_ne fun e => hkc (by rw [e])).2 hc,
      fun c hc he => ?_⟩
    · rw [Function.update_apply] at hj
      split_ifs at hj with hjk
      obtain ⟨hc, hc₀⟩ := hi.keyed j c hj
      refine ⟨(List.mem_erase_of_ne fun e => hjk ?_).2 hc, hc₀⟩
      exact hi.inj j k c hj (e ▸ hk)
    · rw [Function.update_apply] at hi' hj
      split_ifs at hi' hj
      exact hi.inj i j c hi' hj
    · cases he
      exact hnd.not_mem_erase hc


theorem occ_some (env : Nat → Option Hole) (k : Nat) (b : Hole) :
    (fun j => (Function.update env k (some b) j).isSome) = Function.update (fun j => (env j).isSome) k true := by
  funext j; by_cases h : j = k <;> simp [h]

theorem occ_none (env : Nat → Option Hole) (k : Nat) :
    (fun j => (Function.update env k none j).isSome) = Function.update (fun j => (env j).isSome) k false := by
  funext j; by_cases h : j = k <;> simp [h]

/-- **`run_spec` with the live set exact.** -/
theorem run_spec_exact (live₀ : List Hole) (T X : Nat) :
    ∀ (ops : List Op) (l : HoleList) (live : List Hole) (env : Nat → Option Hole) (U : Nat),
      Inv live₀ T U l live env → Exact live₀ live env → AllocFresh (fun k => (env k).isSome) ops →
      (∀ o ∈ ops, o.Ok) → (∀ k S, Op.sort k S ∈ ops → S + 2128 ≤ X) →
      U + cost ops + X + minSize ≤ T →
      ∃ l' live' env' m, run ops l env = some (l', env', m) ∧ m ≤ U + cost ops ∧
        Inv live₀ T (U + cost ops) l' live' env' ∧ Exact live₀ live' env'
  | [], l, live, env, U, hi, hex, _, _, _, _ =>
    ⟨l, live, env, l.hi, rfl, by simp [cost_nil, hi.hi], by simpa [cost_nil], hex⟩
  | .alloc k s a :: ops, l, live, env, U, hi, hex, hfr, hok, hX, hroom => by
    simp only [cost_cons, Op.cost] at hroom ⊢
    obtain ⟨hk0, hfr⟩ := hfr
    have hkn : env k = none := by simpa using hk0
    have hal : a ∣ 8 := hok (.alloc k s a) (by simp)
    obtain ⟨⟨p, t, l₁⟩, ha⟩ := hi.canon.alloc_ok (size := s) hal (by have := hi.hi; rw [hi.top]; omega)
    obtain ⟨rfl, h₁, hn, hi₁⟩ := hi.alloc hal ha
    have hi₂ := hi₁.set (by simp) (fun h => hn (hi.keep _ h)) (fun j hj => hn (hi.keyed j _ hj).1) k
    have hex₂ : Exact live₀ (⟨p, alignSize s⟩ :: live) (Function.update env k (some ⟨p, alignSize s⟩)) := by
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact .inr ⟨k, by simp⟩
      · rcases hex b hb with h | ⟨j, hj⟩
        · exact .inl h
        · refine .inr ⟨j, ?_⟩
          have : j ≠ k := fun e => by rw [e, hkn] at hj; cases hj
          rw [Function.update_of_ne this]; exact hj
    rw [← occ_some env k ⟨p, alignSize s⟩] at hfr
    obtain ⟨l', live', env', m, hr, hm, hi', hex'⟩ := run_spec_exact live₀ T X ops l₁ _ _ _ hi₂ hex₂ hfr
      (fun o ho => hok o (by simp [ho])) (fun k S h => hX k S (by simp [h])) (by omega)
    refine ⟨l', live', env', max l₁.hi m, ?_, max_le (by omega) (by omega), by rwa [Nat.add_assoc] at hi', hex'⟩
    simp only [run, ha, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | .grow k s a :: ops, l, live, env, U, hi, hex, hfr, hok, hX, hroom => by
    simp only [cost_cons, Op.cost] at hroom ⊢
    have hal : a ∣ 8 := hok (.grow k s a) (by simp)
    obtain ⟨⟨p, t, l₁⟩, ha⟩ := hi.canon.alloc_ok (size := s) hal (by have := hi.hi; rw [hi.top]; omega)
    obtain ⟨rfl, h₁, hn, hi₁⟩ := hi.alloc hal ha
    obtain ⟨l₂, live₂, hf, hi₂, hsub, hkeep, hnk⟩ := hi₁.drop_ex k
    have hn₂ : (⟨p, alignSize s⟩ : Hole) ∈ live₂ :=
      hkeep _ (by simp) fun h => hn (hi.keyed k _ h).1
    have hi₃ := hi₂.set hn₂ (fun h => hn (hi.keep _ h))
      (fun j hj => by
        rw [Function.update_apply] at hj
        split_ifs at hj
        exact hn (hi.keyed j _ hj).1) k
    rw [Function.update_idem] at hi₃
    have hex₃ : Exact live₀ live₂ (Function.update env k (some ⟨p, alignSize s⟩)) := by
      intro b hb
      rcases List.mem_cons.1 (hsub b hb) with rfl | hb'
      · exact .inr ⟨k, by simp⟩
      · rcases hex b hb' with h | ⟨j, hj⟩
        · exact .inl h
        · refine .inr ⟨j, ?_⟩
          have : j ≠ k := fun e => hnk b hb (e ▸ hj)
          rw [Function.update_of_ne this]; exact hj
    change AllocFresh (Function.update (fun j => (env j).isSome) k true) ops at hfr
    rw [← occ_some env k ⟨p, alignSize s⟩] at hfr
    obtain ⟨l', live', env', m, hr, hm, hi', hex'⟩ := run_spec_exact live₀ T X ops l₂ _ _ _ hi₃ hex₃ hfr
      (fun o ho => hok o (by simp [ho])) (fun k S h => hX k S (by simp [h])) (by omega)
    refine ⟨l', live', env', max l₁.hi m, ?_, max_le (by omega) (by omega), by rwa [Nat.add_assoc] at hi', hex'⟩
    simp only [run, ha, hf, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | .free k :: ops, l, live, env, U, hi, hex, hfr, hok, hX, hroom => by
    simp only [cost_cons, Op.cost, Nat.zero_add] at hroom ⊢
    obtain ⟨l₁, live₁, hf, hi₁, hsub, -, hnk⟩ := hi.drop_ex k
    have hex₁ : Exact live₀ live₁ (Function.update env k none) := by
      intro b hb
      rcases hex b (hsub b hb) with h | ⟨j, hj⟩
      · exact .inl h
      · refine .inr ⟨j, ?_⟩
        have : j ≠ k := fun e => hnk b hb (e ▸ hj)
        rw [Function.update_of_ne this]; exact hj
    change AllocFresh (Function.update (fun j => (env j).isSome) k false) ops at hfr
    rw [← occ_none env k] at hfr
    obtain ⟨l', live', env', m, hr, hm, hi', hex'⟩ := run_spec_exact live₀ T X ops l₁ _ _ _ hi₁ hex₁ hfr
      (fun o ho => hok o (by simp [ho])) (fun k S h => hX k S (by simp [h])) hroom
    refine ⟨l', live', env', m, ?_, hm, hi', hex'⟩
    simp only [run, hf, hr, Option.bind_eq_bind, Option.bind_some]
  | .sort k S :: ops, l, live, env, U, hi, hex, hfr, hok, hX, hroom => by
    simp only [cost_cons, Op.cost] at hroom ⊢
    have hS : alignSize S = S := hok (.sort k S) (by simp)
    have hSX := hX k S (by simp)
    have hal : (8 : Nat) ∣ 8 := dvd_refl 8
    have hhi := hi.hi
    have hT := hi.top
    have hsc : 3 * S + 2072 ≤ sortCost S ∧ 32832 ≤ sortCost S := ⟨le_max_left _ _, le_max_right _ _⟩
    change AllocFresh (fun j => (env j).isSome) ops at hfr
    cases hk : env k with
    | none =>
      have h2056 : alignSize 2056 = 2056 := by decide
      obtain ⟨l₁, pk, hidle, hpk, hc₁, hhi₁, hb₁, ht₁⟩ :=
        idle_spec (stS := 2056) hal 8 l live U hi.canon hi.hi hi.bot (by rw [h2056, hT]; omega)
      have hi₁ : Inv live₀ T (U + sortCost S) l₁ live env :=
        (⟨hc₁, hhi₁, by rw [hb₁]; exact hi.bot, by rw [ht₁, hT], hi.keep, hi.new, hi.keyed, hi.inj⟩ :
          Inv live₀ T U l₁ live env).mono (by omega)
      obtain ⟨l', live', env', m, hr, hm, hi', hex'⟩ := run_spec_exact live₀ T X ops l₁ _ _ _ hi₁ hex hfr
        (fun o ho => hok o (by simp [ho])) (fun k S h => hX k S (by simp [h])) (by omega)
      refine ⟨l', live', env', max pk m, ?_, max_le (by rw [h2056] at hpk; omega) (by omega),
        by rwa [Nat.add_assoc] at hi', hex'⟩
      simp only [run, hk, hidle, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    | some x =>
      have hx := (hi.keyed k x hk).1
      have hcx : Canon l (x :: live.erase x) := hi.canon.perm (List.perm_cons_erase hx)
      have hS8 := (Llff.alignSize_spec S); rw [hS] at hS8
      obtain ⟨⟨l₁, x', pk⟩, hsl⟩ : ∃ r, sortLoop S 2056 8 8 l x = some r := by
        by_cases hS2 : 2056 ≤ S
        · exact sortLoop_some_of_hi hal hS hS2 hcx hhi (by rw [hT]; omega)
        · exact sortLoop_small_some hal hS 8 l x _ U hcx hhi (by rw [hT]; simp only [minSize] at *; omega)
      have hends := sortLoop_ends 8 l x hsl
      obtain ⟨hpk, hx', hc₁⟩ :
          pk ≤ U + sortCost S ∧ x'.stop ≤ U + sortCost S ∧ Canon l₁ (x' :: live.erase x) := by
        by_cases hS2 : 2056 ≤ S
        · obtain ⟨h1, h2, h3, -⟩ := sortLoop_hi hal hS hS2 hcx hhi (by rw [hT]; omega) hsl
          exact ⟨by omega, by omega, h3⟩
        · obtain ⟨h1, h2, h3⟩ := sortLoop_vtop hal hS 8 l x _ l₁ x' pk U hcx hhi hsl
          simp only [minSize] at hS8
          exact ⟨by omega, by omega, h3⟩
      have hi₁ := hi.sort hk hc₁ hx' (by omega) (by omega) hends.1 hends.2
      have hnd := canon_nodup hi.canon
      have hex₁ : Exact live₀ (x' :: live.erase x) (Function.update env k (some x')) := by
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact .inr ⟨k, by simp⟩
        · rcases hex b (List.mem_of_mem_erase hb) with h | ⟨j, hj⟩
          · exact .inl h
          · refine .inr ⟨j, ?_⟩
            have : j ≠ k := fun e => by
              rw [e, hk] at hj; cases hj; exact hnd.not_mem_erase hb
            rw [Function.update_of_ne this]; exact hj
      have hocc : (fun j => (Function.update env k (some x') j).isSome) = fun j => (env j).isSome := by
        rw [occ_some]; funext j; by_cases h : j = k <;> simp [h, hk]
      rw [← hocc] at hfr
      obtain ⟨l', live', env', m, hr, hm, hi', hex'⟩ := run_spec_exact live₀ T X ops l₁ _ _ _ hi₁ hex₁ hfr
        (fun o ho => hok o (by simp [ho])) (fun k S h => hX k S (by simp [h])) (by omega)
      refine ⟨l', live', env', max pk m, ?_, max_le (by omega) (by omega), by rwa [Nat.add_assoc] at hi', hex'⟩
      simp only [run, hk, hsl, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- `RunExactStmt` holds. -/
theorem runExact : RunExactStmt := fun live₀ T X ops l live env U hi hex hfr hok hX hroom =>
  run_spec_exact live₀ T X ops l live env U hi hex hfr hok hX hroom


/-! ## The keys' occupancy along a trace -/

/-- The keys' occupancy after a trace, as `run` changes it. -/
def occAfter : (Nat → Bool) → List Op → Nat → Bool
  | occ, [] => occ
  | occ, .alloc k _ _ :: ops => occAfter (Function.update occ k true) ops
  | occ, .grow k _ _ :: ops => occAfter (Function.update occ k true) ops
  | occ, .free k :: ops => occAfter (Function.update occ k false) ops
  | occ, .sort _ _ :: ops => occAfter occ ops

/-- The key an operation names. -/
def Op.key : Op → Nat
  | .alloc k _ _ => k
  | .grow k _ _ => k
  | .free k => k
  | .sort k _ => k

theorem run_occ : ∀ (ops : List Op) (l : HoleList) (env : Nat → Option Hole) {l' : HoleList}
    {env' : Nat → Option Hole} {m : Nat}, run ops l env = some (l', env', m) →
    (fun k => (env' k).isSome) = occAfter (fun k => (env k).isSome) ops
  | [], l, env, l', env', m, h => by
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
  | .alloc k s a :: ops, l, env, l', env', m, h => by
    simp only [run, Option.bind_eq_bind] at h
    cases ha : l.allocate s a with
    | none => rw [ha] at h; simp at h
    | some r =>
      obtain ⟨p, t, l₁⟩ := r
      rw [ha] at h; simp only [Option.bind_some] at h
      cases hr : run ops l₁ (Function.update env k (some ⟨p, t⟩)) with
      | none => rw [hr] at h; simp at h
      | some r' =>
        obtain ⟨l₂, e₂, m₂⟩ := r'
        rw [hr] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        rw [run_occ ops _ _ hr, occ_some]; rfl
  | .grow k s a :: ops, l, env, l', env', m, h => by
    simp only [run, Option.bind_eq_bind] at h
    cases ha : l.allocate s a with
    | none => rw [ha] at h; simp at h
    | some r =>
      obtain ⟨p, t, l₁⟩ := r
      rw [ha] at h; simp only [Option.bind_some] at h
      cases hf : freeK l₁ env k with
      | none => rw [hf] at h; simp at h
      | some l₂ =>
        rw [hf] at h; simp only [Option.bind_some] at h
        cases hr : run ops l₂ (Function.update env k (some ⟨p, t⟩)) with
        | none => rw [hr] at h; simp at h
        | some r' =>
          obtain ⟨l₃, e₃, m₃⟩ := r'
          rw [hr] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          rw [run_occ ops _ _ hr, occ_some]; rfl
  | .free k :: ops, l, env, l', env', m, h => by
    simp only [run, Option.bind_eq_bind] at h
    cases hf : freeK l env k with
    | none => rw [hf] at h; simp at h
    | some l₁ =>
      rw [hf] at h; simp only [Option.bind_some] at h
      rw [run_occ ops _ _ h, occ_none]; rfl
  | .sort k S :: ops, l, env, l', env', m, h => by
    simp only [run, Option.bind_eq_bind] at h
    cases hk : env k with
    | some x =>
      rw [hk] at h; simp only at h
      cases hs : sortLoop S 2056 8 8 l x with
      | none => rw [hs] at h; simp at h
      | some r =>
        obtain ⟨l₁, x', pk⟩ := r
        rw [hs] at h; simp only [Option.bind_some] at h
        cases hr : run ops l₁ (Function.update env k (some x')) with
        | none => rw [hr] at h; simp at h
        | some r' =>
          obtain ⟨l₂, e₂, m₂⟩ := r'
          rw [hr] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          rw [run_occ ops _ _ hr, occ_some]
          show occAfter _ ops = occAfter _ ops
          congr 1; funext j; by_cases hj : j = k <;> simp [hj, hk]
    | none =>
      rw [hk] at h; simp only at h
      cases hs : idleLoop 2056 8 8 l with
      | none => rw [hs] at h; simp at h
      | some r =>
        obtain ⟨l₁, pk⟩ := r
        rw [hs] at h; simp only [Option.bind_some] at h
        cases hr : run ops l₁ env with
        | none => rw [hr] at h; simp at h
        | some r' =>
          obtain ⟨l₂, e₂, m₂⟩ := r'
          rw [hr] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          exact run_occ ops _ _ hr


theorem occAfter_append : ∀ (a b : List Op) (occ : Nat → Bool), occAfter occ (a ++ b) = occAfter (occAfter occ a) b
  | [], _, _ => rfl
  | .alloc _ _ _ :: a, b, _ => occAfter_append a b _
  | .grow _ _ _ :: a, b, _ => occAfter_append a b _
  | .free _ :: a, b, _ => occAfter_append a b _
  | .sort _ _ :: a, b, _ => occAfter_append a b _

/-- A key no operation names keeps its occupancy. -/
theorem occAfter_notin {k : Nat} : ∀ (ops : List Op) (occ : Nat → Bool), (∀ o ∈ ops, o.key ≠ k) →
    occAfter occ ops k = occ k
  | [], _, _ => rfl
  | .alloc j _ _ :: ops, occ, h => by
    rw [occAfter, occAfter_notin ops _ fun o ho => h o (by simp [ho]),
      Function.update_of_ne fun e => h _ (List.mem_cons_self ..) (by simp [Op.key, e])]
  | .grow j _ _ :: ops, occ, h => by
    rw [occAfter, occAfter_notin ops _ fun o ho => h o (by simp [ho]),
      Function.update_of_ne fun e => h _ (List.mem_cons_self ..) (by simp [Op.key, e])]
  | .free j :: ops, occ, h => by
    rw [occAfter, occAfter_notin ops _ fun o ho => h o (by simp [ho]),
      Function.update_of_ne fun e => h _ (List.mem_cons_self ..) (by simp [Op.key, e])]
  | .sort j _ :: ops, occ, h => by rw [occAfter, occAfter_notin ops _ fun o ho => h o (by simp [ho])]

theorem allocFresh_append : ∀ (a b : List Op) (occ : Nat → Bool),
    AllocFresh occ a → AllocFresh (occAfter occ a) b → AllocFresh occ (a ++ b)
  | [], _, _, _, h => h
  | .alloc _ _ _ :: a, b, _, ⟨h0, ha⟩, hb => ⟨h0, allocFresh_append a b _ ha hb⟩
  | .grow _ _ _ :: a, b, _, ha, hb => allocFresh_append a b _ ha hb
  | .free _ :: a, b, _, ha, hb => allocFresh_append a b _ ha hb
  | .sort _ _ :: a, b, _, ha, hb => allocFresh_append a b _ ha hb

/-- A trace with no `.alloc` allocates under no key in use. -/
theorem allocFresh_noAlloc : ∀ (ops : List Op) (occ : Nat → Bool), (∀ k s a, Op.alloc k s a ∉ ops) →
    AllocFresh occ ops
  | [], _, _ => trivial
  | .alloc k s a :: _, _, h => absurd (List.mem_cons_self ..) (h k s a)
  | .grow _ _ _ :: ops, _, h => allocFresh_noAlloc ops _ fun k s a hm => h k s a (List.mem_cons_of_mem _ hm)
  | .free _ :: ops, _, h => allocFresh_noAlloc ops _ fun k s a hm => h k s a (List.mem_cons_of_mem _ hm)
  | .sort _ _ :: ops, _, h => allocFresh_noAlloc ops _ fun k s a hm => h k s a (List.mem_cons_of_mem _ hm)

theorem pushOps_key {k esz al : Nat} : ∀ (n len c : Nat), ∀ o ∈ pushOps k esz al len c n,
    o.key = k ∧ ∀ j s a, o ≠ .alloc j s a
  | 0, _, _, o, ho => by simp [pushOps] at ho
  | n + 1, len, c, o, ho => by
    unfold pushOps at ho
    split_ifs at ho
    · rcases List.mem_cons.1 ho with rfl | ho
      · exact ⟨rfl, fun _ _ _ h => nomatch h⟩
      · exact pushOps_key n _ _ o ho
    · exact pushOps_key n _ _ o ho

/-- The grouping loop's keys: `members` and the position vectors of its groups. -/
theorem groupOps_key : ∀ (cs : List Nat) (i cm : Nat), ∀ o ∈ groupOps i cm cs,
    o.key = kMembers ∨ ∃ j, i ≤ j ∧ j < i + cs.length ∧ o.key = kPos j
  | [], _, _, o, ho => by simp [groupOps] at ho
  | c :: cs, i, cm, o, ho => by
    simp only [groupOps, List.mem_cons, List.mem_append] at ho
    rcases ho with rfl | (ho | ho | ho)
    · exact .inr ⟨i, le_rfl, by simp, rfl⟩
    · split_ifs at ho
      · simp only [List.mem_singleton] at ho; subst ho; exact .inl rfl
      · simp at ho
    · exact .inr ⟨i, le_rfl, by simp, (pushOps_key _ _ _ o ho).1⟩
    · rcases groupOps_key cs _ _ o ho with h | ⟨j, h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨j, by omega, by simp; omega, h3⟩

/-- **The grouping loop allocates each group's vector under an empty key.** -/
theorem groupOps_fresh : ∀ (cs : List Nat) (i cm : Nat) (occ : Nat → Bool),
    (∀ j, i ≤ j → occ (kPos j) = false) →
    AllocFresh occ (groupOps i cm cs)
  | [], _, _, _, _ => trivial
  | c :: cs, i, cm, occ, h => by
    simp only [groupOps]
    refine ⟨h i le_rfl, ?_⟩
    have hk : ∀ j, i + 1 ≤ j → Function.update occ (kPos i) true (kPos j) = false := fun j hj => by
      rw [Function.update_of_ne (by unfold kPos; omega)]; exact h j (by omega)
    refine allocFresh_append _ _ _ (allocFresh_noAlloc _ _ ?_)
      (allocFresh_append _ _ _ (allocFresh_noAlloc _ _ ?_) (groupOps_fresh cs _ _ _ fun j hj => ?_))
    · intro k s a hm
      split_ifs at hm <;> simp at hm
    · exact fun k s a hm => (pushOps_key _ _ _ _ hm).2 k s a rfl
    · rw [occAfter_notin _ _ fun o ho => by rw [(pushOps_key _ _ _ o ho).1]; unfold kPos; omega,
        occAfter_notin _ _ fun o ho => ?_]
      · exact hk j hj
      · split_ifs at ho
        · simp only [List.mem_singleton] at ho; subst ho; simp only [Op.key, kMembers, kPos]; omega
        · simp at ho


theorem occ_false_of {k : Nat} {ops : List Op} {occ : Nat → Bool} (h : ∀ o ∈ ops, o.key ≠ k)
    (h0 : occ k = false) :
    occAfter occ ops k = false := by rw [occAfter_notin ops occ h, h0]

theorem allocV_key {k n a : Nat} : ∀ o ∈ allocV k n a, o.key = k := by
  unfold allocV; split_ifs <;> simp [Op.key]

theorem allocV_fresh {k n a : Nat} {occ : Nat → Bool} (h : occ k = false) : AllocFresh occ (allocV k n a) := by
  unfold allocV; split_ifs
  · trivial
  · exact ⟨h, trivial⟩

/-- **`block_members` allocates under empty keys only**, and leaves in use no key but the result and the groups'
position vectors. -/
theorem membersOps_fresh_occ (cs : List Nat) (L : Nat) :
    AllocFresh (fun _ => false) (membersOps cs L) ∧
      ∀ k, k ≠ kResult → (∀ j < cs.length, k ≠ kPos j) →
        occAfter (fun _ => false) (membersOps cs L) k = false := by
  have hA : ∀ o ∈ opsC cs.sum, o.key = kPairs ∧ ∀ j s a, o ≠ .alloc j s a := pushOps_key _ _ _
  have hG := groupOps_key cs 0 0
  rw [membersOps_split]
  simp only [List.append_assoc]
  set occ0 : Nat → Bool := fun _ => false
  set o1 := occAfter occ0 (opsC cs.sum)
  set o2 := occAfter o1 (opsS cs.sum)
  set o3 := occAfter o2 (groupOps 0 0 cs)
  set o4 := occAfter o3 opsF
  set o5 := occAfter o4 (opsO cs.length)
  set o6 := occAfter o5 (opsK L cs.length)
  set o7 := occAfter o6 (opsR cs.length)
  -- keys before the second half: the pairs, `members`, the groups' vectors
  have hpre : ∀ k, k ≠ kPairs → k ≠ kMembers → (∀ j < cs.length, k ≠ kPos j) → o4 k = false := by
    intro k h1 h2 h3
    refine occ_false_of (by simp [opsF, Op.key]; exact Ne.symm h1) (occ_false_of (fun o ho => ?_)
      (occ_false_of (by simp [opsS, Op.key]; exact Ne.symm h1) (occ_false_of (fun o ho => ?_) rfl)))
    · rcases hG o ho with h | ⟨j, -, hj, h⟩ <;> rw [h]
      · exact Ne.symm h2
      · exact Ne.symm (h3 j (by omega))
    · rw [(hA o ho).1]; exact Ne.symm h1
  have hk : ∀ j, kOrder ≠ kPos j ∧ kStarts ≠ kPos j ∧ kSorted ≠ kPos j ∧ kResult ≠ kPos j := fun j => by
    simp only [kOrder, kStarts, kSorted, kResult, kPos]; omega
  have h4o : o4 kOrder = false := hpre _ (by decide) (by decide) fun j _ => (hk j).1
  have h4s : o4 kStarts = false := hpre _ (by decide) (by decide) fun j _ => (hk j).2.1
  have h4t : o4 kSorted = false := hpre _ (by decide) (by decide) fun j _ => (hk j).2.2.1
  have h4r : o4 kResult = false := hpre _ (by decide) (by decide) fun j _ => (hk j).2.2.2
  have h5s : o5 kStarts = false := occ_false_of (fun o ho => by rw [allocV_key o ho]; decide) h4s
  have h5t : o5 kSorted = false := occ_false_of (fun o ho => by rw [allocV_key o ho]; decide) h4t
  have h5r : o5 kResult = false := occ_false_of (fun o ho => by rw [allocV_key o ho]; decide) h4r
  have hKk : ∀ o ∈ opsK L cs.length, o.key = kStarts ∨ o.key = kSorted := by
    intro o ho
    simp only [opsK, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | ho | rfl
    · exact .inl rfl
    · exact .inr (allocV_key o ho)
    · exact .inl rfl
  have h6r : o6 kResult = false := occ_false_of (fun o ho => by rcases hKk o ho with h | h <;> rw [h] <;> decide) h5r
  refine ⟨?_, fun k hkr hkp => ?_⟩
  · refine allocFresh_append _ _ _ (allocFresh_noAlloc _ _ fun j s a hm => (hA _ hm).2 j s a rfl) ?_
    refine allocFresh_append _ _ _ (allocFresh_noAlloc _ _ fun j s a hm => by simp [opsS] at hm) ?_
    refine allocFresh_append _ _ _ (groupOps_fresh cs 0 0 _ fun j _ => ?_) ?_
    · exact occ_false_of (by simp [opsS, Op.key, kPairs, kPos]; omega) (occ_false_of
        (fun o ho => by rw [(hA o ho).1]; simp [kPairs, kPos]; omega) rfl)
    refine allocFresh_append _ _ _ (allocFresh_noAlloc _ _ fun j s a hm => by simp [opsF] at hm) ?_
    refine allocFresh_append _ _ _ (allocV_fresh h4o) ?_
    refine allocFresh_append _ _ _ ?_ ?_
    · refine ⟨h5s, allocFresh_append _ _ _ (allocV_fresh ?_) trivial⟩
      rw [Function.update_of_ne (by decide)]; exact h5t
    refine allocFresh_append _ _ _ (allocV_fresh h6r) ?_
    exact allocFresh_noAlloc _ _ fun j s a hm => by simp [opsD] at hm
  · -- the last trace's keys
    rw [occAfter_append, occAfter_append, occAfter_append, occAfter_append, occAfter_append, occAfter_append,
      occAfter_append]
    show occAfter o7 opsD k = false
    simp only [opsD, occAfter]
    by_cases h1 : k = kMembers
    · subst h1; simp
    rw [Function.update_of_ne h1]
    by_cases h2 : k = kOrder
    · subst h2; simp
    rw [Function.update_of_ne h2]
    by_cases h3 : k = kSorted
    · subst h3; simp
    rw [Function.update_of_ne h3]
    refine occ_false_of (fun o ho => by rw [allocV_key o ho]; exact fun e => hkr e.symm) ?_
    by_cases h4 : k = kStarts
    · subst h4
      show occAfter o5 (opsK L cs.length) kStarts = false
      simp only [opsK, occAfter]
      rw [occAfter_append]
      simp [occAfter]
    refine occ_false_of (fun o ho => by
      rcases hKk o ho with h | h <;> rw [h]
      · exact fun e => h4 e.symm
      · exact fun e => h3 e.symm) ?_
    refine occ_false_of (fun o ho => by rw [allocV_key o ho]; exact fun e => h2 e.symm) ?_
    by_cases h5 : k = kPairs
    · subst h5
      show occAfter o3 opsF kPairs = false
      simp [opsF, occAfter]
    exact hpre k h5 h1 hkp


/-! ## The heap's ends along a trace -/

theorem freeK_ends {l l' : HoleList} {env : Nat → Option Hole} {k : Nat} (h : freeK l env k = some l') :
    l'.bottom = l.bottom ∧ l'.top = l.top := by
  unfold freeK at h
  split at h
  · exact deallocate_ends h
  · cases h; exact ⟨rfl, rfl⟩

theorem idleLoop_ends {stS align : Nat} : ∀ (k : Nat) (l : HoleList) {l' : HoleList} {m : Nat},
    idleLoop stS align k l = some (l', m) → l'.bottom = l.bottom ∧ l'.top = l.top
  | 0, l, l', m, h => by simp only [idleLoop, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; simp
  | k + 1, l, l', m, h => by
    simp only [idleLoop, Option.bind_eq_bind] at h
    cases ha : l.allocate stS align with
    | none => rw [ha] at h; simp at h
    | some r =>
      obtain ⟨q, t, l₁⟩ := r
      rw [ha] at h; simp only [Option.bind_some] at h
      cases hd : l₁.deallocate q t with
      | none => rw [hd] at h; simp at h
      | some l₂ =>
        rw [hd] at h; simp only [Option.bind_some] at h
        cases hr : idleLoop stS align k l₂ with
        | none => rw [hr] at h; simp at h
        | some r' =>
          obtain ⟨l₃, m₃⟩ := r'
          rw [hr] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have e₁ := allocate_ends ha; have e₂ := deallocate_ends hd; have e₃ := idleLoop_ends k l₂ hr
          exact ⟨by rw [e₃.1, e₂.1, e₁.1], by rw [e₃.2, e₂.2, e₁.2]⟩

/-- **A trace keeps the heap's ends.** -/
theorem run_ends : ∀ (ops : List Op) (l : HoleList) (env : Nat → Option Hole) {l' : HoleList}
    {env' : Nat → Option Hole} {m : Nat}, run ops l env = some (l', env', m) →
      l'.bottom = l.bottom ∧ l'.top = l.top
  | [], l, env, l', env', m, h => by
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -, -⟩ := h; simp
  | .alloc k s a :: ops, l, env, l', env', m, h => by
    simp only [run, Option.bind_eq_bind] at h
    cases ha : l.allocate s a with
    | none => rw [ha] at h; simp at h
    | some r =>
      obtain ⟨p, t, l₁⟩ := r
      rw [ha] at h; simp only [Option.bind_some] at h
      cases hr : run ops l₁ (Function.update env k (some ⟨p, t⟩)) with
      | none => rw [hr] at h; simp at h
      | some r' =>
        obtain ⟨l₂, e₂, m₂⟩ := r'
        rw [hr] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        have e₁ := allocate_ends ha; have e₃ := run_ends ops _ _ hr
        exact ⟨by rw [e₃.1, e₁.1], by rw [e₃.2, e₁.2]⟩
  | .grow k s a :: ops, l, env, l', env', m, h => by
    simp only [run, Option.bind_eq_bind] at h
    cases ha : l.allocate s a with
    | none => rw [ha] at h; simp at h
    | some r =>
      obtain ⟨p, t, l₁⟩ := r
      rw [ha] at h; simp only [Option.bind_some] at h
      cases hf : freeK l₁ env k with
      | none => rw [hf] at h; simp at h
      | some l₂ =>
        rw [hf] at h; simp only [Option.bind_some] at h
        cases hr : run ops l₂ (Function.update env k (some ⟨p, t⟩)) with
        | none => rw [hr] at h; simp at h
        | some r' =>
          obtain ⟨l₃, e₃, m₃⟩ := r'
          rw [hr] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          have e₁ := allocate_ends ha; have e₂ := freeK_ends hf; have e₄ := run_ends ops _ _ hr
          exact ⟨by rw [e₄.1, e₂.1, e₁.1], by rw [e₄.2, e₂.2, e₁.2]⟩
  | .free k :: ops, l, env, l', env', m, h => by
    simp only [run, Option.bind_eq_bind] at h
    cases hf : freeK l env k with
    | none => rw [hf] at h; simp at h
    | some l₁ =>
      rw [hf] at h; simp only [Option.bind_some] at h
      have e₁ := freeK_ends hf; have e₂ := run_ends ops _ _ h
      exact ⟨by rw [e₂.1, e₁.1], by rw [e₂.2, e₁.2]⟩
  | .sort k S :: ops, l, env, l', env', m, h => by
    simp only [run, Option.bind_eq_bind] at h
    cases hk : env k with
    | some x =>
      rw [hk] at h; simp only at h
      cases hs : sortLoop S 2056 8 8 l x with
      | none => rw [hs] at h; simp at h
      | some r =>
        obtain ⟨l₁, x', pk⟩ := r
        rw [hs] at h; simp only [Option.bind_some] at h
        cases hr : run ops l₁ (Function.update env k (some x')) with
        | none => rw [hr] at h; simp at h
        | some r' =>
          obtain ⟨l₂, e₂, m₂⟩ := r'
          rw [hr] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          have e₁ := sortLoop_ends 8 l x hs; have e₃ := run_ends ops _ _ hr
          exact ⟨by rw [e₃.1, e₁.1], by rw [e₃.2, e₁.2]⟩
    | none =>
      rw [hk] at h; simp only at h
      cases hs : idleLoop 2056 8 8 l with
      | none => rw [hs] at h; simp at h
      | some r =>
        obtain ⟨l₁, pk⟩ := r
        rw [hs] at h; simp only [Option.bind_some] at h
        cases hr : run ops l₁ env with
        | none => rw [hr] at h; simp at h
        | some r' =>
          obtain ⟨l₂, e₂, m₂⟩ := r'
          rw [hr] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          have e₁ := idleLoop_ends 8 l hs; have e₃ := run_ends ops _ _ hr
          exact ⟨by rw [e₃.1, e₁.1], by rw [e₃.2, e₁.2]⟩

/-! ## A block, exact -/

/-- The keys `keptOf` reads are distinct. -/
theorem keptKeys_nodup (d : Nat) : (kResult :: (List.range d).map kPos).Nodup := by
  refine List.nodup_cons.2 ⟨?_, (List.nodup_range).map (fun a b h => by unfold kPos at h; omega)⟩
  simp only [List.mem_map, List.mem_range, kResult, kPos, not_exists, not_and]
  intro x _; omega

theorem membersOps_fresh_none (cs : List Nat) (L : Nat) :
    AllocFresh (fun k => ((fun _ => none : Nat → Option Hole) k).isSome) (membersOps cs L) := by
  have e : (fun k => ((fun _ => none : Nat → Option Hole) k).isSome) = fun _ => false := by funext k; rfl
  rw [e]; exact (membersOps_fresh_occ cs L).1

/-- **`membersOps_spec` with the live set exact**: on return the blocks in use are exactly the entry's and the
trace's `keptOf`, each of the latter ending at most `τ + blockBound m d L`; the heap's ends kept. -/
theorem membersOps_exact {cs : List Nat} {L : Nat} (hcs : ∀ c ∈ cs, 1 ≤ c) (hm0 : 1 ≤ cs.sum)
    (hm : cs.sum ≤ 2 ^ 31) {l : HoleList} {live : List Hole} {τ : Nat} (hc : Canon l live) (hhi : l.hi ≤ τ)
    (hbot : l.bottom ≤ τ) (hroom : τ + blockBound cs.sum cs.length L + 16 * cs.sum + 2144 + minSize ≤ l.top) :
    ∃ l' env' pk, run (membersOps cs L) l (fun _ => none) = some (l', env', pk) ∧
      pk ≤ τ + blockBound cs.sum cs.length L ∧ l'.hi ≤ τ + blockBound cs.sum cs.length L ∧
      Canon l' (keptOf env' cs.length ++ live) ∧
      (∀ b ∈ keptOf env' cs.length, b.stop ≤ τ + blockBound cs.sum cs.length L) ∧
      l'.bottom = l.bottom ∧ l'.top = l.top := by
  have hcost := membersOps_cost L hcs hm0 hm
  obtain ⟨hok, hsort⟩ := membersOps_ok (cs := cs) L hm0
  have hocc := (membersOps_fresh_occ cs L).2
  have hroom' : τ + cost (membersOps cs L) + (16 * cs.sum + 2144) + minSize ≤ l.top := by
    have := Nat.add_le_add_right (Nat.add_le_add_left hcost τ) (16 * cs.sum + 2144 + minSize)
    simp only [← Nat.add_assoc] at this ⊢
    exact le_trans this hroom
  obtain ⟨l', live', env', pk, hr, hpk, hi', hex'⟩ := run_spec_exact live l.top (16 * cs.sum + 2144)
    (membersOps cs L) l live (fun _ => none) τ (Inv.init hc hhi hbot)
    (fun b hb => .inl hb) (membersOps_fresh_none cs L) hok (fun k S h => by rw [hsort k S h]; omega) hroom'
  have hi'' := Inv.mono hi' (Nat.add_le_add_left hcost τ)
  have hro := run_occ _ _ _ hr
  have hends := run_ends _ _ _ hr
  have hK : ∀ b ∈ keptOf env' cs.length, ∃ k, env' k = some b := fun b hb => by
    obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hb; exact ⟨k, hk⟩
  have hKl : ∀ b ∈ keptOf env' cs.length, b ∈ live' ∧ b ∉ live := fun b hb => by
    obtain ⟨k, hk⟩ := hK b hb; exact hi''.keyed k b hk
  have hsub : ∀ b ∈ live', b ∈ keptOf env' cs.length ∨ b ∈ live := fun b hb => by
    rcases hex' b hb with h | ⟨k, hk⟩
    · exact .inr h
    · left
      refine List.mem_filterMap.2 ⟨k, ?_, hk⟩
      by_contra hn
      have h1 : k ≠ kResult := fun e => hn (by simp [e])
      have h2 : ∀ j < cs.length, k ≠ kPos j := fun j hj e => hn (by
        simp only [List.mem_cons, List.mem_map, List.mem_range]; exact .inr ⟨j, hj, e.symm⟩)
      have := congrFun hro k
      simp only [hk, Option.isSome_some] at this
      rw [show (fun k => ((fun _ => none : Nat → Option Hole) k).isSome) = fun _ => false from rfl,
        hocc k h1 h2] at this
      exact Bool.noConfusion this
  have hndK : (keptOf env' cs.length).Nodup :=
    (keptKeys_nodup cs.length).filterMap fun a a' b ha ha' => hi''.inj a a' b ha ha'
  have hnd : (keptOf env' cs.length ++ live).Nodup :=
    List.nodup_append.2 ⟨hndK, canon_nodup hc, fun a ha b hb e => (hKl a ha).2 (e ▸ hb)⟩
  have hperm : live'.Perm (keptOf env' cs.length ++ live) := by
    refine (List.perm_ext_iff_of_nodup (canon_nodup hi''.canon) hnd).2 fun b => ⟨fun hb => ?_, fun hb => ?_⟩
    · rcases hsub b hb with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h
    · rcases List.mem_append.1 hb with h | h
      · exact (hKl b h).1
      · exact hi''.keep b h
  exact ⟨l', env', pk, hr, le_trans hpk (Nat.add_le_add_left hcost τ), hi''.hi, hi''.canon.perm hperm,
    fun b hb => hi''.new b (hKl b hb).1 (hKl b hb).2, hends.1, hends.2⟩

/-- **`block_members`, `m ≥ 1`, with the live set exact** (`membersOps_exact` at the block's counts). -/
theorem blockMembersT_exact {block : List (BitVec 64)} (hm0 : 1 ≤ block.countP (· != 0))
    (hlen : block.length ≤ 2 ^ 31) {l : HoleList} {live : List Hole} {τ : Nat} (hc : Canon l live)
    (hhi : l.hi ≤ τ) (hbot : l.bottom ≤ τ)
    (hroom : τ + blockD' block + 16 * block.countP (· != 0) + 2144 + minSize ≤ l.top) :
    ∃ l' env' pk, blockMembersT block l = some (l', env', pk) ∧ pk ≤ τ + blockD' block ∧
      l'.hi ≤ τ + blockD' block ∧ Canon l' (keptOf env' (groupByWordRust block).length ++ live) ∧
      (∀ b ∈ keptOf env' (groupByWordRust block).length, b.stop ≤ τ + blockD' block) ∧
      l'.bottom = l.bottom ∧ l'.top = l.top := by
  have hs := counts_sum block
  have hd := counts_length block
  have hD : blockD' block = blockBound (counts block).sum (counts block).length block.length := by
    unfold blockD'; rw [hs, hd]
  rw [hD, ← hd]
  rw [hD, ← hs] at hroom
  exact membersOps_exact (counts_pos block) (by omega) (le_trans (by rw [hs]; exact List.countP_le_length) hlen)
    hc hhi hbot hroom

/-- **`block_members`, `m = 0`, with the live set exact**: nothing kept. -/
theorem blockMembersT_exact_zero {block : List (BitVec 64)} (hm0 : block.countP (· != 0) = 0) {l : HoleList}
    {live : List Hole} {τ : Nat} (hc : Canon l live) (hhi : l.hi ≤ τ) (hbot : l.bottom ≤ τ)
    (hroom : τ + zeroPeak block.length + minSize ≤ l.top) :
    ∃ l' env' pk, blockMembersT block l = some (l', env', pk) ∧ pk ≤ τ + zeroPeak block.length ∧
      l'.hi ≤ τ ∧ keptOf env' (groupByWordRust block).length = [] ∧ Canon l' live ∧
      l'.bottom = l.bottom ∧ l'.top = l.top := by
  obtain ⟨l', env', pk, hr, hpk, hhi', hc', hnone, hb', ht'⟩ := blockMembersT_zero hm0 hc hhi hbot hroom
  refine ⟨l', env', pk, hr, hpk, hhi', ?_, hc', hb', ht'⟩
  simp [keptOf, hnone]


/-! ## The blocks and the whole function -/

/-- **The blocks in turn, with the live set exact**: `Classes.blocksT_spec` for `blocksTE`, the blocks in use on
return exactly the buffers kept and the entry's, the heap's ends kept. -/
theorem blocksTE_spec {Lm : Nat} (hLm : Lm ≤ 2 ^ 31) : ∀ (bs : List (List (BitVec 64))) (l : HoleList)
    (live : List Hole) (τ : Nat), (∀ b ∈ bs, b.length ≤ Lm) → Canon l live → l.hi ≤ τ →
    l.bottom ≤ τ →
    τ + (bs.map blockD').sum + zeroPeak Lm + 16 * Lm + 2144 + minSize ≤ l.top →
    ∃ l' kb pk, blocksTE bs l = some (l', kb, pk) ∧ pk ≤ τ + (bs.map blockD').sum + zeroPeak Lm ∧
      l'.hi ≤ τ + (bs.map blockD').sum ∧ Canon l' (kb ++ live) ∧
      (∀ b ∈ kb, b.stop ≤ τ + (bs.map blockD').sum) ∧ l'.bottom = l.bottom ∧ l'.top = l.top
  | [], l, live, τ, _, hc, hhi, _, _ =>
    ⟨l, [], l.hi, rfl, by simp only [List.map_nil, List.sum_nil]; omega, by simpa using hhi, hc, by simp, rfl, rfl⟩
  | b :: bs, l, live, τ, hlen, hc, hhi, hbot, hroom => by
    simp only [List.map_cons, List.sum_cons] at hroom ⊢
    have hb := hlen b (by simp)
    have hbs : ∀ b ∈ bs, b.length ≤ Lm := fun b' h => hlen b' (by simp [h])
    have hz := zeroPeak_mono hb
    have hmL : b.countP (· != 0) ≤ b.length := List.countP_le_length
    by_cases hm0 : b.countP (· != 0) = 0
    · have hD : blockD' b = 0 := by unfold blockD' blockBound; rw [hm0]; rfl
      rw [hD, Nat.zero_add] at hroom ⊢
      obtain ⟨l₁, env₁, pk₁, hr, hpk, hhi₁, hK, hc₁, hb₁, ht₁⟩ :=
        blockMembersT_exact_zero hm0 hc hhi hbot (by omega)
      obtain ⟨l', kb, pk, hr', hpk', hhi', hc', hst, hbot', ht'⟩ :=
        blocksTE_spec hLm bs l₁ live τ hbs hc₁ hhi₁ (by rw [hb₁]; exact hbot) (by rw [ht₁]; omega)
      refine ⟨l', kb, max pk₁ pk, ?_, max_le (by omega) (by omega), hhi', hc', hst, by rw [hbot', hb₁],
        by rw [ht', ht₁]⟩
      simp only [blocksTE, hr, hr', hK, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.nil_append]
    · obtain ⟨l₁, env₁, pk₁, hr, hpk, hhi₁, hc₁, hst₁, hb₁, ht₁⟩ :=
        blockMembersT_exact (block := b) (by omega) (le_trans hb hLm) hc hhi hbot (by omega)
      obtain ⟨l', kb, pk, hr', hpk', hhi', hc', hst, hbot', ht'⟩ :=
        blocksTE_spec hLm bs l₁ _ (τ + blockD' b) hbs hc₁ hhi₁ (by rw [hb₁]; omega) (by rw [ht₁]; omega)
      refine ⟨l', keptOf env₁ (groupByWordRust b).length ++ kb, max pk₁ pk, ?_, max_le (by omega) (by omega),
        by omega, ?_, fun c hc => ?_, by rw [hbot', hb₁], by rw [ht', ht₁]⟩
      · simp only [blocksTE, hr, hr', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      · refine hc'.perm ?_
        rw [List.append_assoc]
        simpa [List.append_assoc] using (List.perm_append_comm (l₁ := kb)
          (l₂ := keptOf env₁ (groupByWordRust b).length)).append_right live
      · rcases List.mem_append.1 hc with h | h
        · have := hst₁ c h; omega
        · have := hst c h; omega

/-- **`Bytecode::new`'s whole trace** (`NewFullTSpecStmt`). -/
theorem newFullT_spec : NewFullTSpecStmt := by
  intro words k hv hlen l live τ hc hbt hhi hroom hpre
  have hsum := sum_blockD_le hv hlen
  have hbot : l.bottom ≤ τ := le_trans (hc.bottom_le_hi hbt) hhi
  have hnb : (chunksW 16384 words).length = nBlocks k := by rw [chunks_eq hlen, List.length_map, List.length_range]
  have hBL : blockLen k ≤ 16384 := min_le_left _ _
  have hPe : alignSize (9 + 8 * words.length) = preimage k := by rw [hlen]; rfl
  -- the preimage, allocated and freed
  obtain ⟨q, t, l₁, l₂, ha₁, hd₂, h₁, hc₂, h₂, hb₂, ht₂⟩ :=
    transient (size := 9 + 8 * words.length) (align := 1) hc hhi hbot (by rw [hPe]; exact hpre) (by norm_num)
  -- the outer vector
  have hO : alignSize (24 * (chunksW 16384 words).length) = outerBound k := by rw [hnb]; rfl
  obtain ⟨⟨p, s, l₃⟩, ha₃⟩ := hc₂.alloc_ok (size := 24 * (chunksW 16384 words).length) (dvd_refl 8)
    (by rw [hO, ht₂]; simp only [minSize] at *; omega)
  obtain ⟨hs, hb₃, ht₃, -⟩ := hc₂.alloc_spec (dvd_refl 8) ha₃
  have hc₃ := allocate_canon l₂ l₃ live _ 8 p s hc₂ (pow_of_dvd_eight (dvd_refl 8)) ha₃
  have h₃ := hc₂.alloc_hi (dvd_refl 8) ha₃
  rw [hs, hO] at h₃ hc₃
  obtain ⟨hp₃, h₃⟩ := h₃
  have hlenB : ∀ b ∈ chunksW 16384 words, b.length ≤ blockLen k := by
    intro b hb
    rw [chunks_eq hlen, List.mem_map] at hb
    obtain ⟨i, -, rfl⟩ := hb
    simp only [List.length_take]; exact min_le_left _ _
  have hostop : (⟨p, outerBound k⟩ : Hole).stop ≤ τ + outerBound k := by
    simp only [Hole.stop]; omega
  obtain ⟨l', kb, pk, hr, hpk, hhi', hc', hst, hbot', ht'⟩ := blocksTE_spec (le_trans hBL (by norm_num))
    (chunksW 16384 words) l₃ _ (τ + outerBound k) hlenB hc₃ (by omega) (by rw [hb₃, hb₂]; omega)
    (by rw [ht₃, ht₂]; omega)
  have hhead : newHeadT words l = some (l₃, ⟨p, outerBound k⟩, max l₁.hi l₃.hi) := by
    simp only [newHeadT, ha₁, hd₂, ha₃, hs, hO, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨l', ⟨p, outerBound k⟩ :: kb, max (max l₁.hi l₃.hi) pk, ?_, ?_, by omega, ?_, fun b hb => ?_,
    by rw [hbot', hb₃, hb₂], by rw [ht', ht₃, ht₂]⟩
  · rw [newFullT_valid hv, hhead]
    simp only [Option.bind_some, hr, Option.map_some]
  · rw [hPe] at h₁
    have hM1 := le_max_left (outerBound k + newBound k) (preimage k)
    have hM2 := le_max_right (outerBound k + newBound k) (preimage k)
    have hl₃ : l₃.hi ≤ τ + (outerBound k + newBound k) := by omega
    have hpk₂ : pk ≤ τ + (outerBound k + newBound k) := by omega
    exact max_le (max_le (le_trans h₁ (Nat.add_le_add_left hM2 τ)) (le_trans hl₃ (Nat.add_le_add_left hM1 τ)))
      (le_trans hpk₂ (Nat.add_le_add_left hM1 τ))
  · exact hc'.perm (List.perm_middle)
  · rcases List.mem_cons.1 hb with rfl | hb
    · omega
    · have := hst b hb; omega


/-! ## A valid bytecode's length -/

private theorem testBit_of_range' {n i : ℕ} (h1 : 2 ^ i ≤ n) (h2 : n < 2 ^ (i + 1)) : n.testBit i = true := by
  have : n / 2 ^ i = 1 := by
    rw [pow_succ] at h2
    exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)))
      ((Nat.le_div_iff_mul_le (by positivity)).mpr (by omega))
  rw [Nat.testBit_eq_decide_div_mod_eq, this]; rfl

private theorem pow_log2_of_and_sub_one' {N : ℕ} (h0 : N ≠ 0) (h : N &&& (N - 1) = 0) : 2 ^ N.log2 = N := by
  have hle := Nat.log2_self_le h0
  have hlt := Nat.lt_log2_self (n := N)
  by_contra hne
  have h1 := testBit_of_range' hle hlt
  have h2 := testBit_of_range' (n := N - 1) (i := N.log2) (by omega) (by omega)
  have := congrArg (·.testBit N.log2) h
  simp [Nat.testBit_and, h1] at this
  rw [h2] at this
  cases this

/-- **A valid bytecode has `16 * 2^k` words**, `k = log2 (len / 16) ≤ 30`. -/
theorem valid_length {words : List (BitVec 64)} (hv : validEncodingRust words = true) :
    words.length = 16 * 2 ^ Nat.log2 (words.length / 16) ∧ Nat.log2 (words.length / 16) ≤ 30 := by
  unfold validEncodingRust at hv
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hv
  obtain ⟨⟨⟨⟨hn0, hpow⟩, hlen⟩, h30⟩, -⟩ := hv
  have e : words.length >>> 4 = words.length / 16 := by rw [Nat.shiftRight_eq_div_pow]
  rw [e] at hn0 hpow hlen h30
  rw [Nat.shiftLeft_eq] at hlen
  have hp := pow_log2_of_and_sub_one' hn0 hpow
  refine ⟨by rw [hp]; omega, ?_⟩
  by_contra h
  have : 2 ^ 31 ≤ 2 ^ Nat.log2 (words.length / 16) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end Rv64mc.Heap.BlockMembers

/-! ## Axioms -/

/-- info: 'Rv64mc.Heap.BlockMembers.groupOpsP_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.Heap.BlockMembers.groupOpsP_eq

/-- info: 'Rv64mc.Heap.BlockMembers.runExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.Heap.BlockMembers.runExact

/-- info: 'Rv64mc.Heap.BlockMembers.membersOps_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.Heap.BlockMembers.membersOps_exact

/-- info: 'Rv64mc.Heap.BlockMembers.blocksTE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.Heap.BlockMembers.blocksTE_spec

/-- info: 'Rv64mc.Heap.BlockMembers.newFullT_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.Heap.BlockMembers.newFullT_spec

/-- info: 'Rv64mc.Heap.BlockMembers.valid_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.Heap.BlockMembers.valid_length

/-- info: 'Rv64mc.Heap.Llff.Canon.bottom_le_hi' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rv64mc.Heap.Llff.Canon.bottom_le_hi
