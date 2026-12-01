/-
  Rv64mc.Proof.WalkB.S5TDefs

  What the tail of `walk`'s part `S5X` with no abort (template labels 382 to 524, the public input's two claims)
  carries besides `WalkT`'s `T5`.

  * **The tail's state** `XT5`: no ground challenge waiting, `NEXT` at most a running bound, the column claims
    fitting the Model layout (`ColFit5`). Kept by a call writing only the frame (`XT5.call`), a store into the frame
    apart from the ground word (`XT5.frame`) or into the claims' buffer at or after its length (`XT5.heap`), a grow
    copying the claims (`XT5.grow`); a claim pushed (`XT5.push`).
  * **The public point's length** `PubLen5 L n`: the point `vec![0; n]` the public claims share is `n` long, `n` the
    `variables` of column `MEMORY_0`'s placement (`committed(0)`'s `Ok`), and every placement of columns `0` and `1`
    has `n` variables (both kappas are `log_memory`, `kappas_eq`), `1 ≤ n ≤ 30` (`LayoutBounds`). `pub_res` reads it
    from `committed`'s result, `pubFit` makes the claims of columns `0` and `1` fit.
  * **The budget**: the tail's charges `cFe5` (`from_elem` at `n ≤ 30`), `cC5` (a clone), `cMl5`
    (`multilinear_eval::<K>`), `cGr5` (`grow_one` at a capacity at most `158`), their total `cT5`, from the loop's
    bound `cL5 = 487 * 157 + 25000 * 6`; `cS5_all` (the loop and the tail within `cS5`), `fitT` (each charge's
    `Fits`).

  ## Main definitions

  * `XT5`, `PubLen5`, `cFe5`, `cMl5`, `cGr5`, `cA5`, `cT5`, `cL5`

  ## Main results

  * `XT5.ofXL`, `XT5.call`, `XT5.frame`, `XT5.heap`, `XT5.push`, `XT5.grow`, `pub_res`, `pubFit`, `cS5_all`,
    `fitT`
-/

import Rv64mc.Proof.WalkB.S5Loop

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Spec.Layout (ResultPlacementAt)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOk LayoutOkI kappasOf)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.WalkT (tr sp St5)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The tail's state -/

/-- **What `S5`'s tail carries beside `T5`**, at `M` with the claims (pointer `q`, length `l`): no ground challenge
    waiting, `NEXT` at most `n`, the claims fitting the Model layout `L`. -/
structure XT5 (env : Env) (top : Word) (L : Model.LayoutRust) (q l : Word) (n : Nat) (M : MachineState) : Prop where
  gr : Ground M (tr top) false
  nx : (env.next M).toNat ≤ n
  fit : ∀ j, j < l.toNat → ColFit5 L M (q + BitVec.ofNat 64 (48 * j))

theorem XT5.ofXL {top q l : Word} {L : Model.LayoutRust} {n : Nat} {M : MachineState} (h : XL5 env top L q l n M) :
    XT5 env top L q l n M :=
  ⟨h.gr, h.nx, h.fit⟩

theorem XT5.mono {top q l : Word} {L : Model.LayoutRust} {n n' : Nat} {M : MachineState} (h : XT5 env top L q l n M)
    (hn : n ≤ n') : XT5 env top L q l n' M :=
  ⟨h.gr, h.nx.trans hn, h.fit⟩

/-- **`XT5` kept** by a memory agreeing on the claims' words, the ground state given. -/
theorem XT5.keep {top q l : Word} {L : Model.LayoutRust} {n n' : Nat} {M X : MachineState}
    (h : XT5 env top L q l n M) (hn : (env.next X).toNat ≤ n') (hg : Ground X (tr top) false)
    (hc : ∀ j, j < l.toNat → X.getMem (q + BitVec.ofNat 64 (48 * j) + 16#64) =
      M.getMem (q + BitVec.ofNat 64 (48 * j) + 16#64) ∧
      X.getMem (q + BitVec.ofNat 64 (48 * j) + 24#64) = M.getMem (q + BitVec.ofNat 64 (48 * j) + 24#64)) :
    XT5 env top L q l n' X :=
  ⟨hg, hn, fun j hj => colFit_keep (h.fit j hj) (hc j hj).1 (hc j hj).2⟩

/-- **`XT5` across a call** from `walk`'s stack pointer writing at most `out'`, words of the frame, the ground state
    after it given. -/
theorem XT5.callG {ret top : Word} {regs : Reg → Word} {m Ms M X : MachineState} {c0 q0 c q l : Word}
    {L : Model.LayoutRust} {n n' : Nat} {out' : Word → Prop} (h : XT5 env top L q l n M)
    (hS : St5 env ret top regs m Ms c0 q0 M c q l) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hf : env.Frame (sp top) out' M X) (hout : ∀ a, out' a → top.toNat - 1264 ≤ a.toNat)
    (hn : (env.next X).toNat ≤ n') (hg : Ground X (tr top) false) : XT5 env top L q l n' X := by
  have hlay := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  refine h.keep hn hg fun j hj => ⟨?_, ?_⟩
  · obtain ⟨e, b⟩ := claimW hS (o := 16) hj (by omega)
    exact hf.getMem_below_next hnM (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e]; omega)
      fun ho => by have := hout _ ho; rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e] at this; omega
  · obtain ⟨e, b⟩ := claimW hS (o := 24) hj (by omega)
    exact hf.getMem_below_next hnM (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, e]; omega)
      fun ho => by have := hout _ ho; rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, e] at this; omega

/-- **`XT5` across a call** writing at most words of the frame apart from the ground word. -/
theorem XT5.call {ret top : Word} {regs : Reg → Word} {m Ms M X : MachineState} {c0 q0 c q l : Word}
    {L : Model.LayoutRust} {n n' : Nat} {out' : Word → Prop} (h : XT5 env top L q l n M)
    (hS : St5 env ret top regs m Ms c0 q0 M c q l) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hf : env.Frame (sp top) out' M X)
    (hout : ∀ a, out' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat ≠ top.toNat - 1112)
    (hn : (env.next X).toNat ≤ n') : XT5 env top L q l n' X := by
  have hlay := env.layout
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  refine h.callG hS hlim hf (fun a ha => (hout a ha).1) hn ?_
  have := h.gr
  unfold Ground at this ⊢
  rw [hf.getMem_above (by rw [hsp]; omega) (by rw [hsp, etr]; omega) fun ho => (hout _ ho).2 etr]
  exact this

/-- **`XT5` across a store into the frame** apart from the ground word. -/
theorem XT5.frame {ret top : Word} {regs : Reg → Word} {m Ms M : MachineState} {c0 q0 c q l a v : Word}
    {L : Model.LayoutRust} {n : Nat} (h : XT5 env top L q l n M) (hS : St5 env ret top regs m Ms c0 q0 M c q l)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hlo : top.toNat - 1264 ≤ a.toNat)
    (htr : a.toNat ≠ top.toNat - 1112) : XT5 env top L q l n (M.setMem a v) := by
  have hlay := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have ne : ∀ b : Word, b.toNat ≠ a.toNat → (M.setMem a v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hb)
  refine h.keep (by unfold Env.next; rw [ne _ (by omega)]; exact h.nx) ?_ fun j hj => ⟨ne _ ?_, ne _ ?_⟩
  · have := h.gr
    unfold Ground at this ⊢
    rw [ne _ (by rw [show (tr top).toNat = top.toNat - 1112 by tn]; omega)]
    exact this
  · obtain ⟨e, b⟩ := claimW hS (o := 16) hj (by omega)
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e]; omega
  · obtain ⟨e, b⟩ := claimW hS (o := 24) hj (by omega)
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, e]; omega

/-- **`XT5` across a store into the claims' buffer** at element `j` (not below the length) and offset `o`. -/
theorem XT5.heap {ret top : Word} {regs : Reg → Word} {m Ms M : MachineState} {c0 q0 c q l v : Word}
    {L : Model.LayoutRust} {n : Nat} (h : XT5 env top L q l n M) (hS : St5 env ret top regs m Ms c0 q0 M c q l)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) {j o : Nat} (hj : j < c.toNat) (hl : l.toNat ≤ j)
    (ho : o + 8 ≤ 48) : XT5 env top L q l n (M.setMem (q + BitVec.ofNat 64 (48 * j + o)) v) := by
  have hlay := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  obtain ⟨ea, h1, h2, h3⟩ := hS.win hj ho
  have ne : ∀ b : Word, b.toNat ≠ q.toNat + 48 * j + o →
      (M.setMem (q + BitVec.ofNat 64 (48 * j + o)) v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ea]; exact hb))
  refine h.keep (by unfold Env.next; rw [ne _ (by omega)]; exact h.nx) ?_ fun j' hj' => ⟨ne _ ?_, ne _ ?_⟩
  · have := h.gr
    unfold Ground at this ⊢
    rw [ne _ (by rw [show (tr top).toNat = top.toNat - 1112 by tn]; omega)]
    exact this
  · obtain ⟨e, -⟩ := claimW hS (o := 16) hj' (by omega)
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e]; omega
  · obtain ⟨e, -⟩ := claimW hS (o := 24) hj' (by omega)
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, e]; omega

/-- **A claim pushed**: `XT5` with one more claim fitting. -/
theorem XT5.push {top q l : Word} {L : Model.LayoutRust} {n : Nat} {M : MachineState} (h : XT5 env top L q l n M)
    (hl : l.toNat + 1 < 2 ^ 64) (hf : ColFit5 L M (q + BitVec.ofNat 64 (48 * l.toNat))) :
    XT5 env top L q (l + 1#64) n M := by
  have e : (l + 1#64).toNat = l.toNat + 1 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨h.gr, h.nx, fun j hj => ?_⟩
  rw [e] at hj
  rcases Nat.lt_or_ge j l.toNat with h1 | h1
  · exact h.fit j h1
  · obtain rfl : j = l.toNat := by omega
    exact hf

/-! ## The public point's length -/

/-- **The public point is `n` long**, `n` from `1` to `30`, the `variables` of every placement of columns `0` and
    `1` of `L`. -/
def PubLen5 (L : Model.LayoutRust) (n : Nat) : Prop :=
  1 ≤ n ∧ n ≤ 30 ∧ ∀ c q, c < 2 → L.placements[c]? = some (some q) → n = q.variableCount

/-- **A public claim fits**: its column `0` or `1`, its point `n` long. -/
theorem pubFit {L : Model.LayoutRust} {M : MachineState} {a : Word} {n col : Nat} (hOk : LayoutOk L)
    (hp : PubLen5 L n) (hc : col < 2) (h24 : (M.getMem (a + 24#64)).toNat = col)
    (h16 : (M.getMem (a + 16#64)).toNat = n) : ColFit5 L M a := by
  have hlen : L.placements.length = 158 := by rw [hOk.columns]; exact kappas_len _ _ _
  refine ⟨by rw [h24, hlen]; omega, fun q hq => ?_⟩
  rw [h24] at hq
  rw [h16]
  exact hp.2.2 col q hc hq

/-- The first two kappas are `log_memory`. -/
theorem kappas_01 (L : Model.LayoutRust) :
    (kappasOf L)[0]? = some L.logMemory ∧ (kappasOf L)[1]? = some L.logMemory := by
  unfold kappasOf
  rw [kappas_eq]
  exact ⟨rfl, rfl⟩

/-- **`committed(0)`'s `Ok`**: the placement's variables (`a + 8`) are the public point's length. -/
theorem pub_res {M : MachineState} {a : Word} {L : Model.LayoutRust} (hOk : LayoutOkI L)
    (h : ResultPlacementAt M a (L.placements.getD 0 none)) (h0 : M.getMem a = 0#64) :
    PubLen5 L (M.getMem (a + 8#64)).toNat := by
  have hb1 := hOk.ok.bounds.logMemory1
  have hb2 := hOk.ok.bounds.logMemory
  obtain ⟨k0, k1⟩ := kappas_01 L
  have hn : ∀ {x : Option (Option Model.PlacementRust)}, x.getD none = none →
      ¬ ResultPlacementAt M a (x.getD none) := fun {x} hx hr => by
    rw [hx] at hr
    simp only [ResultPlacementAt, Layouts.ResultPlacement.tagOffset, Layouts.ResultPlacement.Err.tag,
      Layouts.ResultPlacement.Err.f0, BitVec.add_zero] at hr
    rw [h0] at hr
    exact absurd hr.1 (by decide)
  rw [List.getD_eq_getElem?_getD] at h
  cases hq : L.placements[0]? with
  | none => rw [hq] at h; exact absurd h (hn rfl)
  | some o =>
    cases o with
    | none => rw [hq] at h; exact absurd h (hn rfl)
    | some p =>
      rw [hq] at h
      simp only [Option.getD_some, ResultPlacementAt, Layouts.ResultPlacement.tagOffset,
        Layouts.ResultPlacement.Ok.tag, Layouts.ResultPlacement.Ok.f0, Layouts.Placement.variables,
        Layouts.Placement.index, Nat.add_zero, BitVec.add_zero] at h
      have e0 := hOk.ok.kappa 0 p hq
      rw [k0] at e0
      have ep : p.variableCount = L.logMemory := (Option.some.inj e0).symm
      rw [h.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ep]
      refine ⟨hb1, hb2, fun c q hc hcq => ?_⟩
      have e := hOk.ok.kappa c q hcq
      obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
      · rw [k0] at e; exact Option.some.inj e
      · rw [k1] at e; exact Option.some.inj e

/-! ## The budget -/

/-- `from_elem` at a point of at most `30` coordinates (`64 * 30 + 160`). -/
def cFe5 : Nat := 2080

/-- `multilinear_eval::<K>`'s charge. -/
abbrev cMl5 : Nat := Multilinear.MultilinearEvalKB.mlkBudget

/-- `grow_one<ColumnClaim>` at a capacity at most `158` (`(3 * 158 + 9) * 48 + 7`). -/
def cGr5 : Nat := 23191

/-- The tail's charges to the first claim's push: `from_elem`, a clone, `multilinear_eval::<K>`. -/
def cA5 : Nat := cFe5 + cC5 + cMl5

/-- The tail's charges: two of each but `from_elem`, two grows. -/
def cT5 : Nat := cA5 + cGr5 + cC5 + cMl5 + cGr5

/-- The loop's bound at label 382. -/
def cL5 : Nat := cC5 * 157 + cR5 * 6

theorem cMl5_val : cMl5 = 90542 := rfl

/-- **The loop and the tail within `cS5`.** -/
theorem cS5_all : cL5 + cT5 ≤ cS5 := by
  unfold cL5 cT5 cA5
  rw [cMl5_val]
  unfold cC5 cR5 cFe5 cGr5 cS5
  omega

/-- **A charge of the tail fits** below the heap's end, `x` charged before it. -/
theorem fitT {nM nMs nm he x c : Nat} (h1 : nM ≤ nMs + cL5 + x) (hx : x + c ≤ cT5) (h2 : nMs ≤ nm + k4)
    (h3 : nm + wB ≤ he) : nM + c ≤ he := by
  have h4 := cS5_all
  rw [wB_k4] at h3
  generalize cL5 = a at h1 h4
  generalize cT5 = b at hx h4
  generalize k4 = d at h2 h3
  generalize cS5 = e at h3 h4
  generalize cS6 = c6 at h3
  generalize cS7 = c7 at h3
  generalize cS8 = c8 at h3
  generalize cS9 = c9 at h3
  generalize cP66 = c66 at h3
  omega

/-- **`NEXT` at the end within `k5`.** -/
theorem nx_k5 {nM nMs nm : Nat} (h1 : nM ≤ nMs + cL5 + cT5) (h2 : nMs ≤ nm + k4) : nM ≤ nm + k5 := by
  have h4 := cS5_all
  have e : k5 = k4 + cS5 := rfl
  rw [e]
  generalize cL5 = a at h1 h4
  generalize cT5 = b at h1 h4
  generalize k4 = d at h2
  generalize cS5 = c at h4
  omega

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.pub_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.pub_res

/-- info: 'Rv64mc.Proof.WalkB.XT5.callG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.XT5.callG

/-- info: 'Rv64mc.Proof.WalkB.pubFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.pubFit
