/-
  Rv64mcFaithful.ProofF.Walk.Obligations.CutCharges

  **What `walk`'s own buffers charge at each cut** (`HeapAt.budget`'s `oc` in `Walk/Cut.lean`), as proof-help
  facts for the walk parts: each cut's charge within `walkOwnP` under the matching run record, each own allocation
  or reserve in program order as one step from a cut's charge to the next, and the first words that tell an `Ok`
  from an `Err`. Neutral: it imports no completeness module (`Rv64mc/Model/Complete`) and no `BoolVerdict`
  obligation module, so the safety, `BoolVerdict` and budget obligations may all import it.

  The definitions it reads are `Walk/Stages.lean`'s and `Walk/Cut.lean`'s, the stages at a run record's values
  `CutStages.lean`'s (`RunA.stA_eq`, `RunC.stC_eq`, `RunR.stE_eq`).

  **The steps.** `table_rows` (`tableRows_le_walkOwnP`, `ocTables_zero`), the reserve and the first clone of a
  table's values (`ocTables_one`), each later clone (`ocTables_succ`), the table done (`ocTables_next`,
  `ocTables_next_le`), the public point (`ocPub_zero`, `RunB.capTo_capT`), a public clone (`ocPub_clone`), a push
  at the claims' capacity word (`ocPub_push`, `grow_one` at `capTo`), the ring claim's box and the OOD claim's
  push (`ocOpen_eq`, `grow_one` at `capTo 1 nStack`). The charges only grow along the loops (`ocTables_le_next`,
  `ocTables_mono`, `ocTables_le_ocPub`, `ocPub_mono`, `ocPub_le_ocOpen`).

  ## Main results

  * `alignSize48_le_walkOwnP`, `ocTables_le`, `ocPub_le`, `ocPub_le_kc`, `ocOpen_le`: each cut's charge within
    `walkOwnP`; `tableRows_le_walkOwnP`: `table_rows`' allocation in `budget_own`'s form
  * `ocTables_zero` to `ocOpen_eq`: the steps; `pushesB_one`, `lenT_le_capT`, `RunB.lenT_le_capT`,
    `busClaims_length`
  * `six_ne_errTag`, `buildLayoutErrTag_eq`: the first words
-/

import Rv64mcFaithful.ProofF.Walk.Obligations.CutStages

namespace Rv64mc.ProofF.Walk.Cut

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared Rv64mc.ProofF.Walk
open Rv64mc.ProofF.Shared.Contracts (capTo buildLayoutErrTag)

/-! ## The tables' loop -/

private theorem tableClaimsB_append : ∀ (a b : List (List E × List E)) (cap len : Nat),
    tableClaimsB (a ++ b) cap len = tableClaimsB a cap len +
      tableClaimsB b (tableClaimsCap a cap len) (len + (a.map fun e => e.2.length).sum)
  | [], b, cap, len => by simp [tableClaimsB, tableClaimsCap]
  | (pt, vs) :: a, b, cap, len => by
    simp only [List.cons_append, tableClaimsB, tableClaimsCap, List.map_cons, List.sum_cons]
    rw [tableClaimsB_append a b, Nat.add_assoc len]
    omega

private theorem tableClaimsB_single (pt vs : List E) (cap len : Nat) :
    tableClaimsB [(pt, vs)] cap len = reserveB GenF.Layouts.ColumnClaim.byteSize cap len vs.length +
      vs.length * allocP (GenF.Layouts.E.byteSize * pt.length) := by
  simp [tableClaimsB]

/-- `table_rows`' buffer: the charge from `C2` to `C6` at table `0`. -/
theorem ocTables_zero (bus : Model.BusResultRust) (evs : List (List E × List E)) :
    ocTables bus evs 0 0 = alignSize 48 := by
  simp [ocTables, tableClaimsB]

/-- **Table `t`'s reserve and its first clone**: `C6` at `t` to `C7` at `t`, `0`. -/
theorem ocTables_one (bus : Model.BusResultRust) (evs : List (List E × List E)) (t : Nat) :
    ocTables bus evs t 1 = ocTables bus evs t 0 +
      reserveB GenF.Layouts.ColumnClaim.byteSize (capT bus (evs.take t)) (lenT bus (evs.take t))
        (evs.getD t ([], [])).2.length +
      allocP (GenF.Layouts.E.byteSize * (evs.getD t ([], [])).1.length) := by
  simp [ocTables]
  omega

/-- **A later clone of table `t`'s point**: `C7` at `t`, `j - 1` to `C7` at `t`, `j`. -/
theorem ocTables_succ (bus : Model.BusResultRust) (evs : List (List E × List E)) (t : Nat) {j : Nat}
    (hj : 0 < j) :
    ocTables bus evs t (j + 1) = ocTables bus evs t j +
      allocP (GenF.Layouts.E.byteSize * (evs.getD t ([], [])).1.length) := by
  simp only [ocTables, Nat.add_one_ne_zero, ↓reduceIte, show j ≠ 0 by omega, Nat.succ_mul]
  omega

/-- The tables' loop through `t + 1` tables: through `t`, then table `t`'s reserve and clones. -/
private theorem ocTables_succ_zero (bus : Model.BusResultRust) (evs : List (List E × List E)) (t : Nat) :
    ocTables bus evs (t + 1) 0 = ocTables bus evs t 0 +
      (if t < evs.length then
        reserveB GenF.Layouts.ColumnClaim.byteSize (capT bus (evs.take t)) (lenT bus (evs.take t))
          (evs.getD t ([], [])).2.length +
        (evs.getD t ([], [])).2.length * allocP (GenF.Layouts.E.byteSize * (evs.getD t ([], [])).1.length)
      else 0) := by
  simp only [ocTables, ↓reduceIte, Nat.add_zero, List.take_add_one, tableClaimsB_append, capT, lenT]
  split
  · rename_i ht
    rw [List.getElem?_eq_getElem ht, List.getD_eq_getElem _ _ ht]
    obtain ⟨pt, vs⟩ := evs[t]
    simp only [Option.toList_some, tableClaimsB_single]
    omega
  · rename_i ht
    rw [List.getElem?_eq_none (by omega)]
    simp [tableClaimsB]

/-- **Table `t` done**, its last clone made: the last `C7` of table `t` to `C6` at `t + 1`, or to `CT`. -/
theorem ocTables_next (bus : Model.BusResultRust) (evs : List (List E × List E)) (t : Nat)
    (h : 0 < (evs.getD t ([], [])).2.length) :
    ocTables bus evs t (evs.getD t ([], [])).2.length = ocTables bus evs (t + 1) 0 := by
  have ht : t < evs.length := by
    by_contra ht
    rw [List.getD_eq_default _ _ (by omega)] at h
    simp at h
  rw [ocTables_succ_zero]
  simp only [ocTables, ht, show (evs.getD t ([], [])).2.length ≠ 0 by omega, ↓reduceIte, Nat.add_zero]

/-- **Table `t` done**, any number of values (none: `C6` at `t` to `C6` at `t + 1`). -/
theorem ocTables_next_le (bus : Model.BusResultRust) (evs : List (List E × List E)) (t : Nat) :
    ocTables bus evs t (evs.getD t ([], [])).2.length ≤ ocTables bus evs (t + 1) 0 := by
  rcases Nat.eq_zero_or_pos (evs.getD t ([], [])).2.length with h | h
  · rw [h, ocTables_succ_zero]; omega
  · exact (ocTables_next bus evs t h).le

/-- **Inside table `t`**, the charge stays within the table done. -/
theorem ocTables_le_next (bus : Model.BusResultRust) (evs : List (List E × List E)) (t : Nat) {j : Nat}
    (hj : j ≤ (evs.getD t ([], [])).2.length) : ocTables bus evs t j ≤ ocTables bus evs (t + 1) 0 := by
  refine le_trans ?_ (ocTables_next_le bus evs t)
  unfold ocTables
  have := Nat.mul_le_mul_right (allocP (GenF.Layouts.E.byteSize * (evs.getD t ([], [])).1.length)) hj
  split <;> split <;> omega

/-- **The tables' loop only grows** from table to table. -/
theorem ocTables_mono (bus : Model.BusResultRust) (evs : List (List E × List E)) {t t' : Nat} (h : t ≤ t') :
    ocTables bus evs t 0 ≤ ocTables bus evs t' 0 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (ocTables_le_next bus evs _ (Nat.zero_le _))

/-- **The claims' length within their capacity** through the tables' loop, from a capacity holding the length. -/
private theorem le_tableClaimsCap : ∀ (evs : List (List E × List E)) (cap len : Nat), len ≤ cap →
    len + (evs.map fun e => e.2.length).sum ≤ tableClaimsCap evs cap len
  | [], cap, len, h => by simpa [tableClaimsCap] using h
  | (pt, vs) :: rest, cap, len, h => by
    simp only [tableClaimsCap, List.map_cons, List.sum_cons]
    have := le_tableClaimsCap rest
      (if len + vs.length ≤ cap then cap else max (max (2 * cap) (len + vs.length)) 4) (len + vs.length)
      (by split <;> omega)
    omega

/-- **The claims' length after the tables' loop within their capacity**, the bus's claims at most `4`. -/
theorem lenT_le_capT {bus : Model.BusResultRust} (evs : List (List E × List E)) (h : bus.claims.length ≤ 4) :
    lenT bus evs ≤ capT bus evs :=
  le_tableClaimsCap evs 4 bus.claims.length h

/-! ## The public claims' loop -/

/-- **One push** (`grow_one`): a new buffer exactly when the length reaches the capacity. -/
theorem pushesB_one (sz c len : Nat) :
    pushesB sz 1 c len = if len < c then 0 else alignSize (sz * max (2 * c) 4) := by
  simp only [pushesB]
  split <;> rfl

/-- **The last of `p + 1` pushes** is one push at the capacity `grow_one`'s chain reaches for the first `p`. -/
private theorem pushesB_succ (sz : Nat) : ∀ (p cap len : Nat), len ≤ cap →
    pushesB sz (p + 1) cap len = pushesB sz p cap len + pushesB sz 1 (capTo cap (len + p)) (len + p)
  | 0, cap, len, h => by
    simp only [Nat.add_zero, Shared.Contracts.capTo_le_eq h]; simp [pushesB]
  | p + 1, cap, len, h => by
    have hr : pushesB sz (p + 1 + 1) cap len = (if len < cap then pushesB sz (p + 1) cap (len + 1)
        else alignSize (sz * max (2 * cap) 4) + pushesB sz (p + 1) (max (2 * cap) 4) (len + 1)) := rfl
    have hl : pushesB sz (p + 1) cap len = (if len < cap then pushesB sz p cap (len + 1)
        else alignSize (sz * max (2 * cap) 4) + pushesB sz p (max (2 * cap) 4) (len + 1)) := rfl
    rw [hr, hl]
    split
    · rw [pushesB_succ sz p cap (len + 1) (by omega), show len + 1 + p = len + (p + 1) by omega]
    · rw [pushesB_succ sz p (max (2 * cap) 4) (len + 1) (by omega), show len + 1 + p = len + (p + 1) by omega,
        Shared.Contracts.capTo_gt_eq (c := cap) (by omega)]
      omega

private theorem pushesB_mono (sz : Nat) : ∀ {p p' : Nat} (cap len : Nat), p ≤ p' →
    pushesB sz p cap len ≤ pushesB sz p' cap len
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, _, h => absurd h (by omega)
  | p + 1, p' + 1, cap, len, h => by
    simp only [pushesB]
    split
    · exact pushesB_mono sz cap (len + 1) (by omega)
    · exact Nat.add_le_add_left (pushesB_mono sz _ (len + 1) (by omega)) _

/-- **The public point** (`from_elem`): `CT` to `C8` at `0`. -/
theorem ocPub_zero (bus : Model.BusResultRust) (evs : List (List E × List E)) (n : Nat) :
    ocPub bus evs n 0 0 = ocTables bus evs evs.length 0 + allocP (GenF.Layouts.E.byteSize * n) := by
  simp [ocPub, pushesB]

/-- **A public clone of the point.** -/
theorem ocPub_clone (bus : Model.BusResultRust) (evs : List (List E × List E)) (n k p : Nat) :
    ocPub bus evs n (k + 1) p = ocPub bus evs n k p + allocP (GenF.Layouts.E.byteSize * n) := by
  simp only [ocPub, Nat.succ_mul]
  omega

/-- **A push onto the claims** at the capacity word the cuts carry (`capTo`). -/
theorem ocPub_push {bus : Model.BusResultRust} {evs : List (List E × List E)} (n k p : Nat)
    (h : lenT bus evs ≤ capT bus evs) :
    ocPub bus evs n k (p + 1) = ocPub bus evs n k p +
      pushesB GenF.Layouts.ColumnClaim.byteSize 1 (capTo (capT bus evs) (lenT bus evs + p))
        (lenT bus evs + p) := by
  simp only [ocPub, pushesB_succ _ p _ _ h]
  omega

/-- The tables' loop's charge within the public phase's, for monotone charges across the loops. -/
theorem ocTables_le_ocPub (bus : Model.BusResultRust) (evs : List (List E × List E)) (n k p : Nat) :
    ocTables bus evs evs.length 0 ≤ ocPub bus evs n k p := by
  unfold ocPub; omega

/-- **The public phase only grows**, for monotone charges across the loops. -/
theorem ocPub_mono (bus : Model.BusResultRust) (evs : List (List E × List E)) (n : Nat) {k k' p p' : Nat}
    (hk : k ≤ k') (hp : p ≤ p') : ocPub bus evs n k p ≤ ocPub bus evs n k' p' := by
  unfold ocPub
  have := Nat.mul_le_mul_right (allocP (GenF.Layouts.E.byteSize * n)) hk
  have := pushesB_mono GenF.Layouts.ColumnClaim.byteSize (capT bus evs) (lenT bus evs) hp
  omega

/-- The Keccak output's claims: none or one. -/
theorem kClaims_length_le (ko : Model.KeccakOpenings) : (kClaims ko).length ≤ 1 := by
  unfold kClaims; cases ko.outputs <;> simp

/-! ## The opening -/

/-- **The ring claim's box and the OOD claim's push** (`grow_one` on the stack claims at length `nStack` and
capacity `capTo 1 nStack`): `C9` to `C10`. -/
theorem ocOpen_eq (v : V) : ocOpen v = ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (kClaims v.ko).length) +
    alignSize GenF.Layouts.StackClaim.byteSize +
    (if nStack v < capTo 1 (nStack v) then 0
      else alignSize (GenF.Layouts.StackClaim.byteSize * max (2 * capTo 1 (nStack v)) 4)) := by
  rw [ocOpen, pushesB_one]

/-- The public phase's charge within the opening's, for monotone charges across the loops. -/
theorem ocPub_le_ocOpen (v : V) :
    ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (kClaims v.ko).length) ≤ ocOpen v := by
  unfold ocOpen; omega

variable {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {v : V}

/-! ## Each cut's charge within `walkOwnP` -/

/-- **`table_rows`' buffer within `walk`'s own buffers**, with no run record: the charge from `C2` to `C5`. -/
theorem alignSize48_le_walkOwnP : alignSize 48 ≤ walkOwnP bc pi pf := by
  unfold walkOwnP; omega

/-- **`table_rows`' allocation** (`C1` to `C2`) in `budget_own`'s form, from no own buffers. -/
theorem tableRows_le_walkOwnP : 0 + alignSize 48 ≤ walkOwnP bc pi pf := by
  rw [Nat.zero_add]; exact alignSize48_le_walkOwnP

/-- **The bus's four claims** past step 3. -/
theorem busClaims_length (h : RunB bc pi pf v) : v.bus.claims.length = 4 :=
  (Layout.returns_bus h.a.layoutOk bc _ _ _ h.vbb).2.1

/-- **The claims' length after the tables' loop within their capacity** past step 3. -/
theorem RunB.lenT_le_capT (h : RunB bc pi pf v) : lenT v.bus v.evs ≤ capT v.bus v.evs :=
  Cut.lenT_le_capT v.evs (busClaims_length h).le

/-- **The claims' capacity word at `CT`** (`C8` at `0`, before any push): the capacity itself. -/
theorem RunB.capTo_capT (h : RunB bc pi pf v) : capTo (capT v.bus v.evs) (lenT v.bus v.evs) = capT v.bus v.evs :=
  Shared.Contracts.capTo_le_eq h.lenT_le_capT

/-- `walk`'s own buffers past step 4: `table_rows`, the box, the column claims' buffers, at least. -/
private theorem walkOwnP_ge_C (h : RunC bc pi pf v) :
    alignSize 48 + alignSize GenF.Layouts.StackClaim.byteSize + claimsB v.bus v.evs ≤ walkOwnP bc pi pf := by
  unfold walkOwnP
  rw [h.stC_eq]
  simp only [Option.map_some, Option.getD_some]
  omega

/-- **The tables' loop's charge** (`C6`, `C7`, `CT`) within `walk`'s own buffers. -/
theorem ocTables_le (h : RunC bc pi pf v) {t j : Nat} (ht : t ≤ 6)
    (hj : j ≤ (v.evs.getD t ([], [])).2.length) : ocTables v.bus v.evs t j ≤ walkOwnP bc pi pf := by
  have hlen := h.evsLen
  have h6 : ocTables v.bus v.evs t j ≤ ocTables v.bus v.evs 6 0 := by
    rcases Nat.lt_or_ge t 6 with ht6 | ht6
    · exact (ocTables_le_next _ _ t hj).trans (ocTables_mono _ _ ht6)
    · obtain rfl : t = 6 := by omega
      rw [List.getD_eq_default _ _ (by omega)] at hj
      obtain rfl : j = 0 := by simpa using hj
      exact le_rfl
  have hC := walkOwnP_ge_C h
  have h60 : ocTables v.bus v.evs 6 0 = alignSize 48 + tableClaimsB v.evs 4 v.bus.claims.length := by
    rw [← hlen]; simp [ocTables]
  simp only [claimsB] at hC
  omega

/-- **The public phase's charge** (`C8`, `C8x`, `C9`, `C10`'s `ocPub` part) within `walk`'s own buffers. -/
theorem ocPub_le (h : RunP bc pi pf v) {k p : Nat} (hk : k ≤ 2) (hp : p ≤ 3) :
    ocPub v.bus v.evs v.m0p.variableCount k p ≤ walkOwnP bc pi pf := by
  have hC := walkOwnP_ge_C h.c
  have hA : 3 * allocP (GenF.Layouts.E.byteSize * v.m0p.variableCount) +
      (alignSize 48 + alignSize GenF.Layouts.StackClaim.byteSize + claimsB v.bus v.evs) ≤
      walkOwnP bc pi pf := by
    unfold walkOwnP
    rw [h.c.g.b.a.stA_eq, h.c.stC_eq]
    simp only [Option.map_some, Option.getD_some, h.m0]
    omega
  have hm := Nat.mul_le_mul_right (allocP (GenF.Layouts.E.byteSize * v.m0p.variableCount)) hk
  have hpu := pushesB_mono GenF.Layouts.ColumnClaim.byteSize (capT v.bus v.evs) (lenT v.bus v.evs) hp
  simp only [claimsB] at hA
  simp only [ocPub, ocTables, ↓reduceIte, Nat.add_zero, List.take_length, capT, lenT] at hpu ⊢
  omega

/-- **The public phase's charge after the Keccak claim** (`C9`, `C10`) within `walk`'s own buffers. -/
theorem ocPub_le_kc (h : RunP bc pi pf v) :
    ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (kClaims v.ko).length) ≤ walkOwnP bc pi pf :=
  ocPub_le h le_rfl (by have := kClaims_length_le v.ko; omega)

/-- **The opening's charge** (`C10`) within `walk`'s own buffers. -/
theorem ocOpen_le (h : RunR bc pi pf v) : ocOpen v ≤ walkOwnP bc pi pf := by
  have hP := ocPub_le h.k.p (k := 2) (p := 3) le_rfl le_rfl
  have hn : v.scs.length - 1 = nStack v := by
    simp only [V.scs, stackClaimsOf, nStack, List.length_cons, List.length_append, List.length_nil]
    omega
  have hE : alignSize 48 + alignSize GenF.Layouts.StackClaim.byteSize +
      3 * allocP (GenF.Layouts.E.byteSize * v.m0p.variableCount) + claimsB v.bus v.evs +
      pushesB GenF.Layouts.StackClaim.byteSize 1 (capTo 1 (nStack v)) (nStack v) = walkOwnP bc pi pf := by
    unfold walkOwnP
    rw [h.k.p.c.g.b.a.stA_eq, h.k.p.c.stC_eq, h.stE_eq]
    simp only [Option.map_some, Option.getD_some, h.k.p.m0, hn]
  have hm := pushesB_mono GenF.Layouts.ColumnClaim.byteSize (capT v.bus v.evs) (lenT v.bus v.evs)
    (show 2 + (kClaims v.ko).length ≤ 3 by have := kClaims_length_le v.ko; omega)
  simp only [claimsB] at hE
  simp only [ocOpen, ocPub, ocTables, ↓reduceIte, Nat.add_zero, List.take_length, capT, lenT] at hm hP ⊢
  omega

/-! ## The first words -/

/-- **The `Summary`'s first word**, `table_rows`' capacity `6`, is not the `Err` niche. -/
theorem six_ne_errTag : (6#64 : Word) ≠ BitVec.ofNat 64 GenF.Layouts.ResultSummary.Err.tag := by decide +kernel

/-- `build_layout`'s `Err` niche is `Result<Summary, VerifierError>`'s. -/
theorem buildLayoutErrTag_eq : buildLayoutErrTag = BitVec.ofNat 64 GenF.Layouts.ResultSummary.Err.tag := by
  decide +kernel

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocTables_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms ocTables_zero

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocTables_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ocTables_one

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocTables_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ocTables_succ

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocTables_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ocTables_next

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocTables_next_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ocTables_next_le

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocTables_le_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ocTables_le_next

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocTables_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ocTables_mono

/-- info: 'Rv64mc.ProofF.Walk.Cut.lenT_le_capT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lenT_le_capT

/-- info: 'Rv64mc.ProofF.Walk.Cut.pushesB_one' does not depend on any axioms -/
#guard_msgs in #print axioms pushesB_one

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocPub_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms ocPub_zero

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocPub_clone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ocPub_clone

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocPub_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ocPub_push

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocTables_le_ocPub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ocTables_le_ocPub

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocPub_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ocPub_mono

/-- info: 'Rv64mc.ProofF.Walk.Cut.kClaims_length_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms kClaims_length_le

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocOpen_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ocOpen_eq

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocPub_le_ocOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ocPub_le_ocOpen

/-- info: 'Rv64mc.ProofF.Walk.Cut.alignSize48_le_walkOwnP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alignSize48_le_walkOwnP

/-- info: 'Rv64mc.ProofF.Walk.Cut.tableRows_le_walkOwnP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tableRows_le_walkOwnP

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunB.lenT_le_capT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunB.lenT_le_capT

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunB.capTo_capT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunB.capTo_capT

/-- info: 'Rv64mc.ProofF.Walk.Cut.busClaims_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms busClaims_length

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocTables_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ocTables_le

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocPub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ocPub_le

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocPub_le_kc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ocPub_le_kc

/-- info: 'Rv64mc.ProofF.Walk.Cut.ocOpen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ocOpen_le

/-- info: 'Rv64mc.ProofF.Walk.Cut.six_ne_errTag' does not depend on any axioms -/
#guard_msgs in #print axioms six_ne_errTag

/-- info: 'Rv64mc.ProofF.Walk.Cut.buildLayoutErrTag_eq' does not depend on any axioms -/
#guard_msgs in #print axioms buildLayoutErrTag_eq


end Rv64mc.ProofF.Walk.Cut
