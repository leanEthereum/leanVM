/-
  Rv64mc.Proof.WalkC.S5Defs

  What `walk`'s combined part `S5C` (template labels 285 to 524, functional and with no abort) needs for the column
  claims' loop (labels 321 to 381), beside the no-abort cuts of `WalkB` (`OInvB`, `N321B`, `RowIB`, `IInvB`,
  `I382B`).

  **The claims robust to the spare capacity.** The loop pushes claims into the spare capacity of the claims' buffer
  (`[q + 48 l, q + 48 c)`), and allocates the clones of the points. Track P8's `FCw` holds the claims at the state
  (`CCs`), which a store into the buffer does not keep by itself (a claim's point could lie in the spare capacity).
  `CCsS` holds them at every memory agreeing with the state below `NEXT` outside the spare capacity, at and above
  `top`, and on the frame words `PW` the functional facts read (`Keep5`): at the loop's head it is `Sep5`'s
  third conjunct (`CCsS.ofSep`), a push keeps it (`CCsS.push`), and so does every step `Keep5` to the state
  (`CCsS.keep`).

  **The functional fact of the loop** (`FLw`, `FL`): P8's `FCw` with `CCsS` for `CCs` and `PtsAway`, the rest of the
  run and the transcript at the loop's first state `Ms` (the loop reads no scalar), and the words `PW` kept since
  `Ms`.

  ## Main definitions

  * `Keep5`, `CCsS`, `rowC`, `FLw`, `FL`
  * the loop's combined cuts `OInvC`, `N321C`, `RowIC`, `IInvC`, `I382C`

  ## Main results

  * `CCsS.self`, `CCsS.keep`, `CCsS.ofSep`, `CCsS.push`, `tableClaims_succ`
-/

import Rv64mc.Proof.WalkC.Defs
import Rv64mc.Proof.WalkB.S5
import Rv64mc.Proof.WalkW.S5NW

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 Rl H5 RowsS OInv N321 RowI IInv I382 W5)
open Rv64mc.Proof.WalkW (InvW Gh GhOk BusOk Rest Sep5 W5F CCs kPub)
open Rv64mc.Proof.WalkW.S5P (PW)
open Rv64mc.Proof.WalkB (OInvB N321B RowIB IInvB I382B cb5)
open Rv64mc.Spec.Bus (ColumnClaimAt)

variable {env : Env}

/-! ## Memories agreeing outside the spare capacity -/

/-- **`X` agrees with `M` where the loop's functional facts read, but on `[lo, hi)`**: below `NEXT M` outside it,
    at and above `top`, on the frame words `PW`; `NEXT` no lower. -/
def Keep5 (env : Env) (top : Word) (M X : MachineState) (lo hi : Nat) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧
    (∀ b : Word, b.toNat < (env.next M).toNat → (b.toNat < lo ∨ hi ≤ b.toNat) → X.getMem b = M.getMem b) ∧
    (∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b) ∧ ∀ b, PW top b → X.getMem b = M.getMem b

theorem Keep5.refl {top : Word} {M : MachineState} {lo hi : Nat} : Keep5 env top M M lo hi :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Keep5.trans {top : Word} {M X Y : MachineState} {lo hi : Nat} (h1 : Keep5 env top M X lo hi)
    (h2 : Keep5 env top X Y lo hi) : Keep5 env top M Y lo hi :=
  ⟨h1.1.trans h2.1, fun b hb ho => (h2.2.1 b (by have := h1.1; omega) ho).trans (h1.2.1 b hb ho),
    fun b hb => (h2.2.2.1 b hb).trans (h1.2.2.1 b hb), fun b hb => (h2.2.2.2 b hb).trans (h1.2.2.2 b hb)⟩

/-- `Keep5` of a smaller range gives it of a larger one. -/
theorem Keep5.widen {top : Word} {M X : MachineState} {lo hi lo' hi' : Nat} (h : Keep5 env top M X lo' hi')
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : Keep5 env top M X lo hi :=
  ⟨h.1, fun b hb ho => h.2.1 b hb (by omega), h.2.2.1, h.2.2.2⟩

theorem pw_of_w5 {top b : Word} (h : W5 top b) : PW top b := by
  unfold W5 at h
  rcases h with h | h | h
  · exact .inl ⟨by omega, h.2⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨by omega, h.2⟩))

theorem pw_of_w5f {top b : Word} (h : W5F top b) : PW top b := by
  unfold W5F at h
  rcases h with h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact .inr (.inr (.inr h))

/-! ## The claims robust to their buffer's spare capacity -/

/-- **The claims `cs` (capacity `c`, pointer `q`, length `l`) at every memory `Keep5` to `M` outside the spare
    capacity `[q + 48 l, q + 48 c)`.** -/
def CCsS (env : Env) (top : Word) (M : MachineState) (c q l : Word) (cs : List ColumnClaim) : Prop :=
  ∀ X, Keep5 env top M X (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) → CCs env X q l cs

theorem CCsS.self {top : Word} {M : MachineState} {c q l : Word} {cs : List ColumnClaim}
    (h : CCsS env top M c q l cs) : CCs env M q l cs :=
  h M Keep5.refl

/-- **`CCsS` kept** by a memory `Keep5` to the state outside the spare capacity. -/
theorem CCsS.keep {top : Word} {M X : MachineState} {c q l : Word} {cs : List ColumnClaim}
    (h : CCsS env top M c q l cs) (hk : Keep5 env top M X (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat)) :
    CCsS env top X c q l cs :=
  fun Y hY => h Y (hk.trans hY)

/-- The claims' count is their length. -/
theorem ccs_len {M : MachineState} {q l : Word} {cs : List ColumnClaim} (h : CCs env M q l cs) :
    l.toNat = cs.length := by
  have e := h.1.1
  have hl := h.2
  unfold Env.Live at hl
  have := (env.next M).isLt
  simp only [Layouts.ColumnClaim.byteSize] at hl
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **`CCsS` at the loop's first state**, from `Sep5`: the bus claims at the first buffer, its capacity `c0`. -/
theorem CCsS.ofSep {bc : Model.BytecodeRust} {top : Word} {Ms : MachineState} {c0 q0 rq rn l : Word} {g : Gh}
    {bus : Model.BusResultRust} {evs : List (List E × List E)} (hsep : Sep5 env bc top Ms c0 q0 rq rn g bus evs)
    (hcc : CCs env Ms q0 l bus.claims) :
    CCsS env top Ms c0 q0 l bus.claims := by
  intro X ⟨hn, hb, ht, hp⟩
  have hl := ccs_len hcc
  have hlv := hcc.2
  unfold Env.Live at hlv
  simp only [Layouts.ColumnClaim.byteSize] at hlv
  have e : l = BitVec.ofNat 64 bus.claims.length := hcc.1.1
  have := (hsep X ⟨hn, fun b b1 b2 => hb b b1 (by omega), ht, fun b hb' => hp b (pw_of_w5 hb')⟩
    fun b hb' => hp b (pw_of_w5f hb')).2.2 fun b b1 b2 => hb b (by omega) (by omega)
  rw [e]; exact this

/-- **A column claim kept** by a memory keeping its 48 bytes and its point's elements, `NEXT` no lower. -/
theorem ccAt_keeps {M X : MachineState} {a : Word} {cl : ColumnClaim} (h : ColumnClaimAt env M a cl)
    (ha : a.toNat + 48 < 2 ^ 64) (hk : Keeps M X a 48)
    (hp : Keeps M X (vecPtr M (a + BitVec.ofNat 64 Layouts.ColumnClaim.point)) (16 * cl.point.length))
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : ColumnClaimAt env X a cl := by
  obtain ⟨h1, h2, ⟨cap, hv⟩, h4, h5⟩ := h
  have k : ∀ o, o + 8 ≤ 48 → X.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o) := fun o ho =>
    hk _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  have hv' := hv.keep (by simp only [Layouts.ColumnClaim.point, Layouts.Vec.byteSize]; rw [BitVec.add_zero]; omega)
    (fun b hb => hk b ⟨by have := hb.1; simp only [Layouts.ColumnClaim.point, BitVec.add_zero] at this; omega,
      by have := hb.2; simp only [Layouts.ColumnClaim.point, BitVec.add_zero, Layouts.Vec.byteSize] at this; omega⟩)
    fun he => he.keep (by rw [List.length_map]; exact hv.ptr_eq ▸ hp)
  have ep := hv'.ptr_eq
  refine ⟨by rw [k 24 (by omega)]; exact h1, h2, ⟨cap, by rw [ep]; exact hv'⟩, by
    rw [ep]; unfold Env.Live at h4 ⊢; rw [← hv.ptr_eq]; omega, ?_⟩
  simp only [EAt, Layouts.ColumnClaim.value, Layouts.E.c0, Layouts.E.c1] at h5 ⊢
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, k _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, k _ (by omega)]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at h5
  exact h5

/-- **A claim pushed at the length**: `CCsS` of one more claim, the new claim kept by every memory `Keep5` to the
    state outside the smaller spare capacity. -/
theorem CCsS.push {top : Word} {M : MachineState} {c q l : Word} {cs : List ColumnClaim} {cl : ColumnClaim}
    (h : CCsS env top M c q l cs) (hl : l.toNat < c.toNat) (hlive : env.Live M q (48 * c.toNat))
    (hcl : ∀ X, Keep5 env top M X (q.toNat + 48 * (l.toNat + 1)) (q.toNat + 48 * c.toNat) →
      ColumnClaimAt env X (q + BitVec.ofNat 64 (48 * l.toNat)) cl) :
    CCsS env top M c q (l + 1#64) (cs ++ [cl]) := by
  have hnl := (env.next M).isLt
  unfold Env.Live at hlive
  have e1 : (l + 1#64).toNat = l.toNat + 1 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  intro X hX
  rw [e1] at hX
  have hc := h X (hX.widen (by omega) (Nat.le_refl _))
  have hlen := ccs_len hc
  obtain ⟨⟨_, ha⟩, hv⟩ := hc
  refine ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
  · rw [List.length_append, List.length_singleton]
    apply BitVec.eq_of_toNat_eq
    rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge k cs.length with hk' | hk'
    · rw [List.getElem_append_left hk']; exact ha k hk'
    · obtain rfl : k = cs.length := by omega
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton, Layouts.ColumnClaim.byteSize]
      rw [← hlen]; exact hcl X hX
  · unfold Env.Live
    rw [List.length_append, List.length_singleton]
    simp only [Layouts.ColumnClaim.byteSize]
    have := hX.1
    omega

/-! ## A row's claims -/

/-- **Row `k`'s claims**: one per value, of column `GLOBAL_COLUMN_BASES[k]` plus its position, at the row's point. -/
def rowC (k : Nat) (evs : List (List E × List E)) : List ColumnClaim :=
  (evs.getD k ([], [])).2.zipIdx.map fun vc => ⟨Model.globalColumnBasesRust.getD k 0 + vc.2,
    (evs.getD k ([], [])).1, vc.1⟩

theorem zip_take_succ {α β : Type} : ∀ (xs : List α) (ys : List β) (n : Nat) (ha : n < xs.length)
    (hb : n < ys.length), xs.zip (ys.take (n + 1)) = xs.zip (ys.take n) ++ [(xs[n], ys[n])]
  | _ :: _, _ :: _, 0, _, _ => by simp
  | a :: xs, b :: ys, n + 1, ha, hb => by
    simp only [List.take_succ_cons, List.zip_cons_cons, List.getElem_cons_succ, List.cons_append]
    rw [zip_take_succ xs ys n (by simpa using ha) (by simpa using hb)]

/-- **The claims of one more row**: row `k`'s claims after those of the rows before it. -/
theorem tableClaims_succ {evs : List (List E × List E)} {k : Nat} (hk : k < 6) (hke : k < evs.length) :
    Model.tableClaimsRust (evs.take (k + 1)) = Model.tableClaimsRust (evs.take k) ++ rowC k evs := by
  have hb : Model.globalColumnBasesRust.length = 6 := by decide
  unfold Model.tableClaimsRust rowC
  rw [zip_take_succ _ _ k (by omega) hke, List.flatMap_append, List.flatMap_singleton,
    List.getD_eq_getElem _ _ hke, List.getD_eq_getElem _ _ (by omega)]

theorem bases_eq {k : Nat} (hk : k < 6) : Model.globalColumnBasesRust.getD k 0 = cb5 k := by
  interval_cases k <;> decide

/-- Row `k`'s claim `t`. -/
theorem rowC_get {evs : List (List E × List E)} {k t : Nat} (hk : k < 6) (ht : t < (evs.getD k ([], [])).2.length) :
    (rowC k evs)[t]'(by simp [rowC]; exact ht) =
      ⟨cb5 k + t, (evs.getD k ([], [])).1, (evs.getD k ([], [])).2[t]⟩ := by
  simp only [rowC, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, bases_eq hk]

theorem rowC_len {evs : List (List E × List E)} {k : Nat} : (rowC k evs).length = (evs.getD k ([], [])).2.length := by
  simp [rowC]

/-! ## The loop's functional fact -/

section Loop

variable (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word)

/-- **The column claims' functional fact** from the loop's first state `Ms` (claims' first buffer `c0`, `q0`; rows
    `rq`, `rn`), the claims (capacity `c`, pointer `q`, length `l`) `cs`: at `Ms` the rest is `kPub` of the rows
    `evs` and `Sep5` holds, the rows fewer than `2^63`, the words `PW` kept since `Ms`, the claims the bus claims and
    `cs evs` robust to the spare capacity (`CCsS`). -/
def FLw (Ms : MachineState) (c0 q0 rq rn : Word) (cs : List (List E × List E) → List ColumnClaim) (c q l : Word)
    (M : MachineState) : Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (evs : List (List E × List E)) (tk : Model.TState),
    Rest env bc pi pf top Ms (kPub pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus evs) tk ∧
      GhOk bc g ∧ BusOk g.layout bc bus ∧ Sep5 env bc top Ms c0 q0 rq rn g bus evs ∧ evs.length < 2 ^ 63 ∧
      (∀ b, PW top b → M.getMem b = Ms.getMem b) ∧ CCsS env top M c q l (bus.claims ++ cs evs)

/-- **`FLw` of the claims' header** at `sp + 0x3c8` (capacity, pointer, length). -/
def FL (Ms : MachineState) (c0 q0 rq rn : Word) (cs : List (List E × List E) → List ColumnClaim) (M : MachineState) :
    Prop :=
  FLw env bc pi pf top Ms c0 q0 rq rn cs (M.getMem (top + 18446744073709551320#64))
    (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64)) M

end Loop

/-! ## The loop's combined cuts -/

/-- **The loop head**, `k` rows done: `OInvB` with `FL` of the first `k` rows' claims. -/
def OInvC (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) (k : Nat) : InvW :=
  fun bc pi pf env ret top regs m R M => OInvB Ms c0 q0 rq rn La k env ret top regs m R M ∧
    FL env bc pi pf top Ms c0 q0 rq rn (fun evs => Model.tableClaimsRust (evs.take k)) M

/-- **Row `k` done**: `N321B` with `FLw` of the first `k + 1` rows' claims, the length in `s2`. -/
def N321C (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) (k : Nat) : InvW :=
  fun bc pi pf env ret top regs m R M => N321B Ms c0 q0 rq rn La k env ret top regs m R M ∧
    FLw env bc pi pf top Ms c0 q0 rq rn (fun evs => Model.tableClaimsRust (evs.take (k + 1)))
      (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64)) (R .x18) M

/-- **Row `k` started**: `RowIB` with `FL` of the first `k` rows' claims. -/
def RowIC (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) (k r : Nat)
    (P : Word → Word → Word → Prop) : InvW := fun bc pi pf env ret top regs m R M =>
  RowIB Ms c0 q0 rq rn La k r P env ret top regs m R M ∧
    FL env bc pi pf top Ms c0 q0 rq rn (fun evs => Model.tableClaimsRust (evs.take k)) M

/-- **The inner loop's head**, `t` of row `k`'s values done: `IInvB`, the values' count and pointer row `k`'s at
    `Ms`, with `FLw` of the first `k` rows' claims and row `k`'s first `t`. -/
def IInvC (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) (k : Nat) (c q l0 vn vp : Word)
    (t : Nat) : InvW := fun bc pi pf env ret top regs m R M =>
  IInvB Ms c0 q0 rq rn La k c q l0 vn vp t env ret top regs m R M ∧
    (vn = Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 40)) ∧ vp = Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 32))) ∧
    FLw env bc pi pf top Ms c0 q0 rq rn (fun evs => Model.tableClaimsRust (evs.take k) ++ (rowC k evs).take t) c q
      (BitVec.ofNat 64 (l0.toNat + t)) M

/-- **The column claims done** (label 382): `I382B` with `FL` of every row's claims. -/
def I382C (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) : InvW :=
  fun bc pi pf env ret top regs m R M => I382B Ms c0 q0 rq rn La env ret top regs m R M ∧
    FL env bc pi pf top Ms c0 q0 rq rn Model.tableClaimsRust M

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.CCsS.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.CCsS.push
