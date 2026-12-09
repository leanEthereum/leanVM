/-
  LeanVM.Guest.B1.Gkr.VbgPlain

  `verify_bus_gkr`'s re-chosen tree reads, but by its token loads, only in its caller's words or in its own buffers
  off its token cells, and its leaves' buffer holds no token cell.
-/

module

public import LeanVM.Guest.B1.Gkr.GlPlain
public import LeanVM.Guest.B1.Gkr.VbgKSC
public import LeanVM.Guest.Memory.RetokPlainOwner
import LeanVM.Guest.B1.Gkr.VbgHp
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Bridge.Pair
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_bus_gkr»
import Mathlib.Tactic.Ring

/-!
# `verify_bus_gkr`'s plain reads

`vbg_tree_plain`: on a node of `verify_bus_gkr_completeAtTRQ`'s honest shape, the re-chosen tree reads, but by its
token loads, only in its caller's words or in its own buffers off its token cells (the cells `gkOffs` past `layers`,
the only ones its token accesses take, `vbg_accs`), by `plainIn_owner`:
* its own loads: its buffers but the slots' and records' tokens, the stream below `14` or `8` words by its root-most
  layer's arm (`vbg_plain_chk`, by the kernel);
* the radix-four layers' dispatch: `glcLs_readsIn`;
* the point's copy `verify_bus_gkr_loop0`: the last point row and the caller's point (`vbgLoop_everyP`).
It also returns its leaves' buffer, whose three words are no token cell of its tree (`VbgRetsOff`).

`verify_bus_gkr_completeAtTBKSOP`: `verify_bus_gkr_completeAtTBKSO` with both.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1 (CompleteAtDTBR)
open LeanVM.Guest.B1.Main (RegionL)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-- **The leaves' buffer `verify_bus_gkr` returns holds no token cell of its tree**: its third result points at
three words no token access of `t` takes, on every call `t` is valid on. -/
def VbgRetsOff (rd : Reader) (t : Memory.Tree) : Prop :=
  ∀ args rets, t.Valid coreProgram rd args rets → ∀ b, rets.getD 2 0 = ofK (addressOfIndex b) →
    ∀ k < 3, (true, addressOfIndex (b + k)) ∉ t.accs coreProgram guestTk

/-! ## Atoms of a path -/

theorem lAtoms_append : ∀ l1 l2 : List Stmt, B2C.lAtoms (l1 ++ l2) = B2C.lAtoms l1 ++ B2C.lAtoms l2
  | [], _ => rfl
  | s :: l1, l2 => by rw [List.cons_append, B2C.lAtoms, B2C.lAtoms, lAtoms_append l1 l2, List.append_assoc]

/-- An atom event of a straight run is an atom of it. -/
theorem lAtoms_of_slEvs {σ : Val} {a : Atom} : ∀ {l : List Stmt}, Ev.atom a ∈ l.flatMap (slEvs σ) → a ∈ B2C.lAtoms l
  | [], h => by simp at h
  | s :: l, h => by
    rw [List.flatMap_cons, List.mem_append] at h
    rw [B2C.lAtoms, List.mem_append]
    rcases h with h | h
    · left
      cases s with
      | atom b =>
        simp only [slEvs, List.mem_singleton, Ev.atom.injEq] at h
        subst h
        simp [B2C.sAtoms]
      | callIf c f args =>
        simp only [slEvs, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false] at h
        split at h <;> cases h
      | _ => simp [slEvs] at h
    · exact Or.inr (lAtoms_of_slEvs h)

/-- An atom event of `verify_bus_gkr`'s path is an atom of its runs and the arm it takes. -/
theorem vbgEvs_atom {σ : Val} {sh : ℕ} {a : Atom} (h : Ev.atom a ∈ vbgEvs σ sh) :
    a ∈ B2C.lAtoms (vbgA ++ (if sh = 0 then vbgZ else vbgN) ++ vbgB ++ vbgC) := by
  simp only [lAtoms_append, List.mem_append]
  simp only [vbgEvs, List.mem_append, List.mem_cons, reduceCtorEq, false_or] at h
  rcases h with h | h | h | h
  · exact Or.inl (Or.inl (Or.inl (lAtoms_of_slEvs h)))
  · exact Or.inl (Or.inl (Or.inr (lAtoms_of_slEvs h)))
  · exact Or.inl (Or.inr (lAtoms_of_slEvs h))
  · exact Or.inr (lAtoms_of_slEvs h)

/-! ## The bodies, by the kernel -/

/-- `verify_bus_gkr`'s plain loads, the stream read below `cb`: `gkr_sizes` (`vpv 2`, `3`, `6`), the stream
(`vprm 1`), the depth tables (`vpv 9 ..= 12`, `17`, `19`), the first point row's `40`, `41` (`vpv 8`), the root-most
slot off its token (`vpv 15`), the last slot's cursor and values (`vpv 22`), the leaves (`vpv 26`). -/
noncomputable def vbgLdOk (cb : ℕ) (q : V) (off : ℕ) : Bool :=
  (q == vpv 2 && Nat.blt off 66) || (q == vpv 3 && off == 0) || (q == vpv 6 && off == 33) ||
    (q == vprm 1 && Nat.blt off cb) || ((q == vpv 9 || q == vpv 10 || q == vpv 11) && Nat.blt off 33) ||
    (q == vpv 12 && off == 0) || (q == vpv 8 && (off == 40 || off == 41)) ||
    (q == vpv 15 && Nat.ble 1 off && Nat.ble off 5) || ((q == vpv 17 || q == vpv 19) && off == 0) ||
    (q == vpv 22 && Nat.ble 1 off && Nat.ble off 4) || (q == vpv 26 && Nat.blt off 3)

/-- The pointers `verify_bus_gkr`'s plain loads and buffers go through, none re-chosen. -/
noncomputable def vbgPtrs : List V :=
  [vpv 1, vpv 2, vpv 3, vpv 5, vpv 6, vpv 8, vpv 9, vpv 10, vpv 11, vpv 12, vpv 15, vpv 17, vpv 19, vpv 22,
    vpv 26, vprm 1]

theorem vbg_plain_chk :
    (B2C.lAtoms (vbgA ++ vbgZ ++ vbgB ++ vbgC)).all
        (plainLdOk (guestTk fn_idx% «verify_bus_gkr») (vbgLdOk 14)) = true ∧
      (B2C.lAtoms (vbgA ++ vbgN ++ vbgB ++ vbgC)).all
        (plainLdOk (guestTk fn_idx% «verify_bus_gkr») (vbgLdOk 8)) = true ∧
      vbgPtrs.all (fun v => !(gkU fn_idx% «verify_bus_gkr»).contains v) = true ∧
      (Bridge.spine (fn% «verify_bus_gkr»).body).contains (.copy (vbgRets.getD 2 default) (vpv 26)) = true := by
  decide +kernel

/-- `verify_bus_gkr_loop0`'s plain loads: the row (`.n 4 = .n 3 · x`) and the point (`.n 6 = .n 2 · x`). -/
def vbgLoopLdOk (q : V) (off : ℕ) : Bool := (q == .n 4 || q == .n 6) && off == 0

/-- The loop's atoms its plain reads and its next iteration read. -/
def vbgLoopAtoms : List Atom :=
  [.mul (.n 4) (.n 3) (.n 0), .mul (.n 6) (.n 2) (.n 0), .const (.n 7) (word 2 0), .mul (.n 8) (.n 0) (.n 7),
    .add (.n 9) (.n 8) (.n 1), .const (.n 10) (word 2 0), .mul (.n 11) (.n 0) (.n 10)]

/-- **The kernel's checks of `verify_bus_gkr_loop0`.** -/
noncomputable def vbgLoopPlainChk : Bool :=
  let b := (fn% «verify_bus_gkr_loop0»).body
  (B2C.lAtoms b).all (plainLdOk (guestTk vbgLoopName) vbgLoopLdOk) &&
    vbgLoopAtoms.all (Bridge.spine b).contains && endsRetNil b && b.dropLast.all Stmt.flat &&
    b.dropLast.all noDispB &&
    decide (b.dropLast.filterMap Main.Stmt.callS = [(some (.n 9), vbgLoopName, [.n 11, .n 1, .n 2, .n 3], [])]) &&
    decide ((fn% «verify_bus_gkr_loop0»).params = (List.range 4).map V.n)

theorem vbgLoop_plain_chk : vbgLoopPlainChk = true := by decide +kernel

/-- **What `vbgLoopPlainChk` gives.** -/
structure VbgLoopOk : Prop where
  reads : (B2C.lAtoms (fn% «verify_bus_gkr_loop0»).body).all (plainLdOk (guestTk vbgLoopName) vbgLoopLdOk) = true
  atoms : ∀ a ∈ vbgLoopAtoms, a ∈ Bridge.spine (fn% «verify_bus_gkr_loop0»).body
  body : (fn% «verify_bus_gkr_loop0»).body = (fn% «verify_bus_gkr_loop0»).body.dropLast ++ [.ret []]
  flat : (fn% «verify_bus_gkr_loop0»).body.dropLast.all Stmt.flat = true
  noDisp : (fn% «verify_bus_gkr_loop0»).body.dropLast.all noDispB = true
  calls : (fn% «verify_bus_gkr_loop0»).body.dropLast.filterMap Main.Stmt.callS =
    [(some (.n 9), vbgLoopName, [.n 11, .n 1, .n 2, .n 3], [])]
  params : (fn% «verify_bus_gkr_loop0»).params = (List.range 4).map V.n

theorem vbgLoopOk : VbgLoopOk := by
  have h := vbgLoop_plain_chk
  simp only [vbgLoopPlainChk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨List.all_eq_true.mpr h1, h2, eq_of_endsRetNil h3, List.all_eq_true.mpr h4, List.all_eq_true.mpr h5, h6, h7⟩

/-! ## The point's copy -/

/-- **Reads at a node of the point's copy**: in `verify_bus_gkr`'s buffers from `b` off their token cells, or among
the point's `d` words at `ez`. -/
def VbgLoopAt (d b ez : ℕ) (f : FnId) (σ : Val) : Prop :=
  ∀ e ∈ (Memory.Tree.node f σ [] []).events coreProgram, ∀ A ∈ e.plainAddrs (guestTk f) σ,
    ∃ i, A = addressOfIndex i ∧ ((∃ x, GkOwn d x ∧ i = b + x) ∨ (ez ≤ i ∧ i < ez + d))

/-- **Every iteration of the point's copy from `g^i` on reads the last point row and the point**, `k + 1`
iterations left. -/
theorem vbgLoop_everyP {d b ez : ℕ} (hd : d ≤ 32) {rd : Reader} :
    ∀ (k i : ℕ) (t : Memory.Tree) {rets : List E}, i + k + 1 = d → t.name = vbgLoopName →
      t.Valid coreProgram rd [gen ^ i, gen ^ d, ofK (addressOfIndex ez),
        ofK (addressOfIndex (vbgEP d b)) * gen ^ (40 * ((d - 1) / 2 + 1))] rets →
      t.Every (VbgLoopAt d b ez) := by
  have ok := vbgLoopOk
  obtain ⟨e1, e2, e3, e4⟩ := vbg_offs d
  intro k
  induction k with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    intro i t rets hik hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    simp only [Memory.Tree.name] at hn
    subst hn
    obtain ⟨fn, hf, hpar, es, vs, hw, -, hes, hk⟩ := hv
    rw [vbgLoop_find, Option.some.injEq] at hf
    subst hf
    have A : ∀ a ∈ vbgLoopAtoms, a.Holds rd σ := fun a ha => spine_holds hw hes a (ok.atoms a ha)
    rw [ok.params] at hpar
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hpar
    obtain ⟨p0, p1, p2, p3⟩ := hpar
    have m4 : σ (.n 4) = σ (.n 3) * σ (.n 0) := A (.mul (.n 4) (.n 3) (.n 0)) (by simp [vbgLoopAtoms])
    have m6 : σ (.n 6) = σ (.n 2) * σ (.n 0) := A (.mul (.n 6) (.n 2) (.n 0)) (by simp [vbgLoopAtoms])
    have c7 : σ (.n 7) = word 2 0 := A (.const (.n 7) (word 2 0)) (by simp [vbgLoopAtoms])
    have m8 : σ (.n 8) = σ (.n 0) * σ (.n 7) := A (.mul (.n 8) (.n 0) (.n 7)) (by simp [vbgLoopAtoms])
    have a9 : σ (.n 9) = σ (.n 8) + σ (.n 1) := A (.add (.n 9) (.n 8) (.n 1)) (by simp [vbgLoopAtoms])
    have c10 : σ (.n 10) = word 2 0 := A (.const (.n 10) (word 2 0)) (by simp [vbgLoopAtoms])
    have m11 : σ (.n 11) = σ (.n 0) * σ (.n 10) := A (.mul (.n 11) (.n 0) (.n 10)) (by simp [vbgLoopAtoms])
    have e11 : σ (.n 11) = gen ^ (i + 1) := by rw [m11, c10, B1.word_gen, p0, pow_succ]
    have e9 : σ (.n 9) = gen ^ (i + 1) + gen ^ d := by rw [a9, m8, c7, B1.word_gen, p0, p1, pow_succ]
    have h4 : σ (.n 4) = ofK (addressOfIndex (b + vbgEP d 0 + 40 * ((d - 1) / 2 + 1) + i)) := by
      rw [m4, p3, p0, vbgEP_eq, ofK_addr_mul_gen_pow, ofK_addr_mul_gen_pow]
    have h6 : σ (.n 6) = ofK (addressOfIndex (ez + i)) := by rw [m6, p2, p0, ofK_addr_mul_gen_pow]
    rw [Memory.Tree.every_node]
    refine ⟨fun e he A hA => ?_, ?_⟩
    · obtain ⟨q, off, hok, rfl⟩ := node_plain_of_chk vbgLoop_find ok.reads σ e he A hA
      simp only [vbgLoopLdOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
      obtain ⟨rfl | rfl, rfl⟩ := hok
      · rw [h4, Main.addr_ofK]
        exact ⟨_, rfl, Or.inl ⟨vbgEP d 0 + 40 * ((d - 1) / 2 + 1) + i + 0,
          Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), by ring⟩⟩
      · rw [h6, Main.addr_ofK]
        exact ⟨_, rfl, Or.inr ⟨by omega, by omega⟩⟩
    rw [calls_of_walk_flat vbgLoop_find ok.body ok.flat
      (fun s hs => dispOk_of_noDisp (List.all_eq_true.mp ok.noDisp s hs)) _ es vs vbgLoop_find hw,
      flatCalls, filterMap_callSF ok.noDisp, ok.calls] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    obtain _ | ⟨k', _ | ⟨k'', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Memory.Tree.EveryKids, Memory.Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h9 : σ (.n 9) = 0
      · simp only [h9, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        exact Memory.Tree.every_phantom
      · simp only [h9, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e11, p1, p2, p3] at hkv
        first
          | exact ih (i + 1) k' (by omega) hkn hkv
          | exact absurd (by rw [e9, show i + 1 = d by omega]; exact e_add_eq_zero_iff.mpr rfl) h9
    · exact hk.2.2.elim

/-! ## The node -/

theorem vbg_bases0 (d b : ℕ) : vbgES d b = b + vbgES d 0 ∧ vbgEO d b = b + vbgEO d 0 ∧
    vbgEB d b = b + vbgEB d 0 ∧ vbgEM d b = b + vbgEM d 0 ∧ vbgEO d 0 = vbgEP d 0 + (d / 2 + 2) * 40 ∧
    vbgEB d 0 = vbgEO d 0 + 33 ∧ vbgEM d 0 = vbgEB d 0 + 33 ∧ vbgEV d 0 = vbgEM d 0 + 33 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [vbgEV, vbgEM, vbgEB, vbgEO, vbgEP, vbgER, vbgES] <;> omega

private theorem vpv_eq {σ : Val} {p : VbgPins} (h : vbgPinVs.map σ = p.vals) (i : ℕ) (hi : i < 28) :
    σ (vpv i) = p.vals.getD i 0 := by
  have hl : i < vbgPinVs.length := by rw [vbgPinVs_length]; exact hi
  rw [← h, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, vpv, List.getD_eq_getElem _ _ hl]

private theorem vprm_eq {σ : Val} {args : List E} (h : (fn% «verify_bus_gkr»).params.map σ = args) (i : ℕ)
    (hi : i < 6) : σ (vprm i) = args.getD i 0 := by
  have hl : i < (fn% «verify_bus_gkr»).params.length := by rw [vbg_params_length]; exact hi
  rw [← h, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, vprm, List.getD_eq_getElem _ _ hl]

-- The linter reduces the callees' list `calls (retEvs ..)` of `hT`'s type, a walk of the whole body.
set_option linter.constructorNameAsVariable false in
/-- **`verify_bus_gkr`'s honest tree, re-chosen, reads, but by its token loads, only in its caller's words or in its
own buffers off its token cells, and its leaves' buffer holds no token cell.** -/
theorem vbg_tree_plain {rd : Reader} (hfree : rd.free = true) {depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32)
    {S : KeccakState} {xs : List E} {r : E × List E × List E} {sF : Fs}
    (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF) {ec ez : ℕ} {tl tr : ℕ → E} {fs0 tabs stream : E}
    {t : Memory.Tree} {rets : List E}
    (hv : t.Valid coreProgram rd [fs0, ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream]
      rets)
    (hT : NodeHonest coreProgram fn_idx% «verify_bus_gkr» (VbgQ depth S xs (ofK (addressOfIndex ec)) tl tr rd)
      (fun σ ↦ calls (retEvs (fn% «verify_bus_gkr») σ)) (fun _ ↦ vbgSizes depth)
      [fun t ↦ t.Every (glQ S xs (depth % 2)), fun _ ↦ True] t) (ν : FnId → Val → V → E) :
    (t.reout gkU ν).PlainIn coreProgram guestTk (RegionL [(ec, xs), (ez, r.2.1)]) ∧
      VbgRetsOff rd (t.reout gkU ν) := by
  obtain ⟨σ, ks, rfl, hQ, -, -, hK⟩ := hT
  beta_reduce at hK hv ⊢
  obtain ⟨-, hx, b, hpins, hm⟩ := hQ
  obtain ⟨-, -, hodd, hsteps, -, -, hr, hplm⟩ := gk_walk hrun
  obtain ⟨e1, e2, e3, e4⟩ := vbg_offs depth
  obtain ⟨bS, bO, bB, bM, f5, f6, f7, f8⟩ := vbg_bases0 depth b
  have bR := vbgER_eq depth b
  have bP := vbgEP_eq depth b
  have bV := vbgEV_eq depth b
  have hrc := (vbgCnt_le depth hd).2.2
  have v := vpv_eq hpins
  have p1 : σ (vpv 1) = ofK (addressOfIndex b) := v 1 (by omega)
  have p2 : σ (vpv 2) = ofK (addressOfIndex (vbgES depth b)) := v 2 (by omega)
  have p3 : σ (vpv 3) = ofK (addressOfIndex (vbgES depth b)) * gen ^ depth := v 3 (by omega)
  have p5 : σ (vpv 5) = ofK (addressOfIndex (vbgER depth b)) := v 5 (by omega)
  have p6 : σ (vpv 6) = ofK (addressOfIndex (vbgES depth b)) * gen ^ depth := v 6 (by omega)
  have p8 : σ (vpv 8) = ofK (addressOfIndex (vbgEP depth b)) := v 8 (by omega)
  have p9 : σ (vpv 9) = ofK (addressOfIndex (vbgEO depth b)) := v 9 (by omega)
  have p10 : σ (vpv 10) = ofK (addressOfIndex (vbgEB depth b)) := v 10 (by omega)
  have p11 : σ (vpv 11) = ofK (addressOfIndex (vbgEM depth b)) := v 11 (by omega)
  have p12 : σ (vpv 12) = ofK (addressOfIndex (vbgEO depth b)) * gen ^ depth := v 12 (by omega)
  have p13 : σ (vpv 13) = gen ^ (depth % 2) := v 13 (by omega)
  have p14 : σ (vpv 14) = gen ^ (2 - depth % 2) := v 14 (by omega)
  have p15 : σ (vpv 15) = ofK (addressOfIndex b) * gen ^ (6 * (2 - depth % 2)) := v 15 (by omega)
  have p16 : σ (vpv 16) = gen ^ (depth % 2) + 1 := v 16 (by omega)
  have p17 : σ (vpv 17) = ofK (addressOfIndex (vbgEB depth b)) * gen ^ depth := v 17 (by omega)
  have p18 : σ (vpv 18) = gen ^ ((depth - 1) / 8) := v 18 (by omega)
  have p19 : σ (vpv 19) = ofK (addressOfIndex (vbgEM depth b)) * gen ^ depth := v 19 (by omega)
  have p20 : σ (vpv 20) = gen ^ ((depth - 1) / 2 % 4) := v 20 (by omega)
  have p22 : σ (vpv 22) = ofK (addressOfIndex b) * gen ^ (6 * depth) := v 22 (by omega)
  have p23 : σ (vpv 23) = ofK (addressOfIndex (vbgEP depth b)) * gen ^ (40 * ((depth - 1) / 2 + 1)) :=
    v 23 (by omega)
  have p24 : σ (vpv 24) = 1 + gen ^ depth := v 24 (by omega)
  have p25 : σ (vpv 25) = 1 := v 25 (by omega)
  have p26 : σ (vpv 26) = ofK (addressOfIndex (vbgEV depth b)) := v 26 (by omega)
  -- the node: its walk, its callees
  have hv0 := hv
  obtain ⟨fn, hf, hp, es, vs, hw, -, -, hkv⟩ := hv0
  rw [vbg_findK, Option.some.injEq] at hf
  subst hf
  have a := vprm_eq hp
  have a1 : σ (vprm 1) = ofK (addressOfIndex ec) := a 1 (by omega)
  have a2 : σ (vprm 2) = gen ^ depth := a 2 (by omega)
  have a3 : σ (vprm 3) = ofK (addressOfIndex ez) := a 3 (by omega)
  have a4 : σ (vprm 4) = tabs := a 4 (by omega)
  have a5 : σ (vprm 5) = stream := a 5 (by omega)
  rw [vbg_walk p13 p16, Memory.Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  rw [vbg_callsE] at hkv
  rw [retEvs_of_walk (vbg_walk p13 p16), vbg_callsE] at hK
  obtain _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, ks'⟩⟩⟩ := ks
  · exact hkv.elim
  · exact hkv.2.2.elim
  swap
  · exact hkv.2.2.2.2.elim
  obtain ⟨hn0, hk0, hn1, hk1, -⟩ := hkv
  simp only [↓reduceIte] at hk0
  have hne : (1 : E) + gen ^ depth ≠ 0 := by
    rw [Ne, e_add_eq_zero_iff, eq_comm, gen_pow_eq_one_iff (by omega)]; omega
  simp only [mkCall, p24, ne_eq, hne, not_false_eq_true, decide_true, ↓reduceIte] at hk1 hn1
  have hE0 : k0.Every (glQ S xs (depth % 2)) := hK.1 rfl
  -- the re-chosen valuation keeps the pointers
  have hO := gkU_outOnly _ _ vbg_findK
  obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = reoutVal gkU ν fn_idx% «verify_bus_gkr» σ := ⟨_, rfl⟩
  have hkeep : ∀ v ∈ vbgPtrs, σ' v = σ v := fun v hv' => by
    rw [hσ']
    exact reoutVal_eq (by simpa using List.all_eq_true.mp vbg_plain_chk.2.2.1 v hv')
  have hw' : walk σ' (fn% «verify_bus_gkr»).body = .ret (vbgEvs σ (depth % 2)) vbgRets := by
    rw [hσ', walk_reout hO]; exact vbg_walk p13 p16
  have hev : ∀ (bs : List ℕ) (ks : List Memory.Tree),
      (Memory.Tree.node fn_idx% «verify_bus_gkr» σ' bs ks).events coreProgram = vbgEvs σ (depth % 2) :=
    fun _ _ => Memory.events_node vbg_findK hw'
  -- the token cells
  set Tok : K → Prop := fun A => ∃ o ∈ gkOffs depth, A = addressOfIndex (b + o) with hTok
  have htokAll : ∀ A, (true, A) ∈ (Memory.Tree.node fn_idx% «verify_bus_gkr» σ (vbgSizes depth) [k0, k1]).accs
      coreProgram guestTk → Tok A := fun A hA => by
    rw [(vbg_accs hd1 hd hv (vbgTokPins_of hpins) hm).1] at hA
    have hm' : A ∈ _ := mem_cellChain hA
    have hcells : recCell (ofK (addressOfIndex b)) (6 * (2 - depth % 2)) ::
        (((List.range ((depth - 1) / 2)).map (gkLayOffs depth)).flatten).map (recCell (ofK (addressOfIndex b))) =
          (gkOffs depth).map (recCell (ofK (addressOfIndex b))) := rfl
    rw [hcells] at hm'
    obtain ⟨o, ho, he⟩ := List.mem_map.mp hm'
    exact ⟨o, ho, by rw [← he, recCell, Main.addr_ofK]⟩
  have hacc : ((Memory.Tree.node fn_idx% «verify_bus_gkr» σ (vbgSizes depth) [k0, k1]).reout gkU ν).accs coreProgram
      guestTk = (Memory.Tree.node fn_idx% «verify_bus_gkr» σ (vbgSizes depth) [k0, k1]).accs coreProgram guestTk :=
    accs_reout gkU_outOnly _
  have hnt : ∀ x, GkOwn depth x → ¬ Tok (addressOfIndex (b + x)) := fun x hx ⟨o, ho, he⟩ => by
    obtain ⟨hno, hlt⟩ := gkOwn_off hd1 hd hx
    have ho' := ((gkOffs_ok depth (by omega) hd1).2 o ho).1
    have hxo := addr_off_inj (by omega) (by omega) he
    exact hno (hxo ▸ ho)
  -- the own cells: data cells of the node
  set node' := Memory.Tree.node fn_idx% «verify_bus_gkr» σ' (vbgSizes depth) (Tree.reoutKids gkU ν [k0, k1])
    with hnode'
  have hdata : ∀ x, x < vbgEV depth 0 + 3 → node'.DataAddrs coreProgram (addressOfIndex (b + x)) := by
    intro x hx
    refine Or.inl (bufAddrs_node.mpr (Or.inl ?_))
    rw [hev, ownBufAddrs, vbg_allocDstsE]
    have mk : ∀ (w : V) (sz base : ℕ), (w, sz) ∈ [vpv 1, vpv 2, vpv 5, vpv 8, vpv 9, vpv 10, vpv 11, vpv 26].zip
        (vbgSizes depth) → w ∈ vbgPtrs → σ w = ofK (addressOfIndex (b + base)) → base ≤ x → x < base + sz →
        ∃ q ∈ [vpv 1, vpv 2, vpv 5, vpv 8, vpv 9, vpv 10, vpv 11, vpv 26].zip (vbgSizes depth), ∃ k < q.2,
          addressOfIndex (b + x) = (σ' q.1).limb 0 * addressOfIndex k :=
      fun w sz base hq hw hσw h1 h2 => ⟨(w, sz), hq, x - base, show x - base < sz by omega, by
        rw [hkeep w hw, hσw, Main.addr_ofK, show b + base + (x - base) = b + x by omega]⟩
    have z : (vbgSizes depth) = [6 * (depth + 2), 66, 3 * gkRecCount depth, (depth / 2 + 2) * 40, 33, 33, 33, 3] :=
      rfl
    rcases (by omega : x < vbgES depth 0 ∨ (vbgES depth 0 ≤ x ∧ x < vbgER depth 0) ∨
        (vbgER depth 0 ≤ x ∧ x < vbgEP depth 0) ∨ (vbgEP depth 0 ≤ x ∧ x < vbgEO depth 0) ∨
        (vbgEO depth 0 ≤ x ∧ x < vbgEB depth 0) ∨ (vbgEB depth 0 ≤ x ∧ x < vbgEM depth 0) ∨
        (vbgEM depth 0 ≤ x ∧ x < vbgEV depth 0) ∨ (vbgEV depth 0 ≤ x ∧ x < vbgEV depth 0 + 3)) with
      h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mk (vpv 1) (6 * (depth + 2)) 0 (by rw [z]; simp) (by simp [vbgPtrs]) (by rw [p1, Nat.add_zero])
        (by omega) (by omega)
    · exact mk (vpv 2) 66 _ (by rw [z]; simp) (by simp [vbgPtrs]) (by rw [p2, bS]) h1 (by omega)
    · exact mk (vpv 5) (3 * gkRecCount depth) _ (by rw [z]; simp) (by simp [vbgPtrs]) (by rw [p5, bR]) h1 (by omega)
    · exact mk (vpv 8) ((depth / 2 + 2) * 40) _ (by rw [z]; simp) (by simp [vbgPtrs]) (by rw [p8, bP]) h1 (by omega)
    · exact mk (vpv 9) 33 _ (by rw [z]; simp) (by simp [vbgPtrs]) (by rw [p9, bO]) h1 (by omega)
    · exact mk (vpv 10) 33 _ (by rw [z]; simp) (by simp [vbgPtrs]) (by rw [p10, bB]) h1 (by omega)
    · exact mk (vpv 11) 33 _ (by rw [z]; simp) (by simp [vbgPtrs]) (by rw [p11, bM]) h1 (by omega)
    · exact mk (vpv 26) 3 _ (by rw [z]; simp) (by simp [vbgPtrs]) (by rw [p26, bV]) h1 (by omega)
  have hown : ∀ x, GkOwn depth x → node'.DataAddrs coreProgram (addressOfIndex (b + x)) ∧
      ¬ Tok (addressOfIndex (b + x)) := fun x hx => ⟨hdata x (gkOwn_off hd1 hd hx).2, hnt x hx⟩
  refine ⟨?_, ?_⟩
  · rw [reout_node', ← hσ']
    refine plainIn_owner Tok (fun A hA => htokAll A (by rw [← hacc, reout_node', ← hσ']; exact hA)) ?_ ?_
    · -- its own reads
      obtain ⟨cb, hcb, hchk⟩ : ∃ cb, cb ≤ xs.length ∧
          (B2C.lAtoms (vbgA ++ (if depth % 2 = 0 then vbgZ else vbgN) ++ vbgB ++ vbgC)).all
            (plainLdOk (guestTk fn_idx% «verify_bus_gkr») (vbgLdOk cb)) = true := by
        rcases Nat.mod_two_eq_zero_or_one depth with hs | hs
        · refine ⟨14, ?_, by simp only [hs, ↓reduceIte]; exact vbg_plain_chk.1⟩
          rw [hs] at hsteps
          obtain ⟨hok, hd0⟩ := hsteps 0 (by omega)
          obtain ⟨-, -, h0l, h1l, h2l, -⟩ := hok
          have hl := congrArg List.length hd0
          change (xs.drop 2).length = ((gkD S xs 0 0).ch0 ++ ((gkD S xs 0 0).ch1 ++ (gkD S xs 0 0).ch2) ++ _).length
            at hl
          simp only [List.length_drop, List.length_append] at hl h0l h1l h2l
          omega
        · refine ⟨8, ?_, by simp only [hs, one_ne_zero, ↓reduceIte]; exact vbg_plain_chk.2.1⟩
          obtain ⟨hok, hd2⟩ := hodd hs
          obtain ⟨-, -, h0l, h1l, h2l, -⟩ := hok
          have hl := congrArg List.length hd2
          change (xs.drop 2).length = ((gkOdd xs).ch0 ++ ((gkOdd xs).ch1 ++ (gkOdd xs).ch2) ++ _).length at hl
          simp only [List.length_drop, List.length_append] at hl h0l h1l h2l
          omega
      intro e he A hA
      rw [hev] at he
      cases e with
      | atom at' =>
        obtain ⟨q, off, hok, rfl⟩ := plainAddrs_of_ok (List.all_eq_true.mp hchk at' (vbgEvs_atom he)) hA
        simp only [vbgLdOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, Nat.ble_eq, or_assoc] at hok
        have kp : ∀ w ∈ vbgPtrs, σ' w = σ w := hkeep
        rcases hok with ⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl | rfl | rfl, h⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl | rfl⟩ | ⟨⟨rfl, h1⟩, h2⟩ | ⟨rfl | rfl, rfl⟩ | ⟨⟨rfl, h1⟩, h2⟩ | ⟨rfl, h⟩
        · rw [kp _ (by simp [vbgPtrs]), p2, bS, Main.addr_ofK, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · rw [kp _ (by simp [vbgPtrs]), p3, bS, ofK_addr_mul_gen_pow, Main.addr_ofK, Nat.add_assoc, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · rw [kp _ (by simp [vbgPtrs]), p6, bS, ofK_addr_mul_gen_pow, Main.addr_ofK, Nat.add_assoc, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · rw [kp _ (by simp [vbgPtrs]), a1, Main.addr_ofK]
          exact Or.inl ⟨_, rfl, (ec, xs), List.mem_cons_self, by simp, by simp; omega⟩
        · rw [kp _ (by simp [vbgPtrs]), p9, bO, Main.addr_ofK, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
        · rw [kp _ (by simp [vbgPtrs]), p10, bB, Main.addr_ofK, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
        · rw [kp _ (by simp [vbgPtrs]), p11, bM, Main.addr_ofK, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
        · rw [kp _ (by simp [vbgPtrs]), p12, bO, ofK_addr_mul_gen_pow, Main.addr_ofK, Nat.add_assoc, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
        · rw [kp _ (by simp [vbgPtrs]), p8, bP, Main.addr_ofK, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
        · rw [kp _ (by simp [vbgPtrs]), p8, bP, Main.addr_ofK, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
        · rw [kp _ (by simp [vbgPtrs]), p15, ofK_addr_mul_gen_pow, Main.addr_ofK, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inl ⟨by omega, by omega⟩))
        · rw [kp _ (by simp [vbgPtrs]), p17, bB, ofK_addr_mul_gen_pow, Main.addr_ofK, Nat.add_assoc, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
        · rw [kp _ (by simp [vbgPtrs]), p19, bM, ofK_addr_mul_gen_pow, Main.addr_ofK, Nat.add_assoc, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
        · rw [kp _ (by simp [vbgPtrs]), p22, ofK_addr_mul_gen_pow, Main.addr_ofK, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inl ⟨by omega, by omega⟩))
        · rw [kp _ (by simp [vbgPtrs]), p26, bV, Main.addr_ofK, Nat.add_assoc]
          exact Or.inr (hown _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
      | _ => simp [Ev.plainAddrs] at hA
    · -- its callees
      intro k' hk'
      rw [reoutKids_eq_map] at hk'
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl
      · -- the radix-four layers' dispatch
        have hv0 : k0.Valid coreProgram rd [ofK (addressOfIndex b), ofK (addressOfIndex (vbgER depth b)),
            ofK (addressOfIndex (vbgEP depth b)), gen ^ ((depth - 1) / 8), gen ^ ((depth - 1) / 2 % 4),
            gen ^ (2 - depth % 2), gen ^ depth, tabs, stream] ([vpv 21].map σ) := by
          have e := hk0
          simp only [vbgDArgs, List.map_cons, List.map_nil] at e ⊢
          rw [p1, p5, p8, p18, p20, p14, a2, a4, a5] at e
          exact e
        refine ⟨GkReg depth b ec xs.length, fun A hA => Or.inl (glcLs_readsIn hfree hd1 hd hrun hx hm hn0 hv0 hE0 A hA),
          fun i hi => ?_⟩
        rcases hi with ⟨h1, h2⟩ | ⟨x, hx', rfl⟩
        · exact Or.inl ⟨i, rfl, (ec, xs), List.mem_cons_self, h1, h2⟩
        · exact Or.inr (hown x hx')
      · -- the point's copy
        simp only [List.map_cons, List.map_nil] at hk1
        rw [p25, a2, a3, p23, ← pow_zero gen] at hk1
        have hlen : r.2.1.length = depth := by rw [hr]; exact hplm
        refine ⟨fun i => (∃ x, GkOwn depth x ∧ i = b + x) ∨ (ez ≤ i ∧ i < ez + depth),
          fun A hA => Or.inl (readsIn_of_every _ (vbgLoop_everyP hd (depth - 1) 0 (k1.reout gkU ν) (by omega)
            (by rw [name_reout]; exact hn1) (valid_reout gkU_outOnly hfree k1 hk1)) A hA), fun i hi => ?_⟩
        rcases hi with ⟨x, hx', rfl⟩ | ⟨h1, h2⟩
        · exact Or.inr (hown x hx')
        · exact Or.inl ⟨i, rfl, (ez, r.2.1), List.mem_cons_of_mem _ List.mem_cons_self, h1, by rw [hlen]; exact h2⟩
  · -- the leaves
    intro args' rets' hv' b' hb' k hk hA
    rw [hacc] at hA
    obtain ⟨o, ho, he⟩ := htokAll _ hA
    rw [reout_node', ← hσ'] at hv'
    obtain ⟨fn', hf', -, es', vs', hw'', hvs, hes', -⟩ := hv'
    rw [vbg_findK, Option.some.injEq] at hf'
    subst hf'
    rw [hw', Memory.Out.ret.injEq] at hw''
    obtain ⟨rfl, rfl⟩ := hw''
    have hc : σ' (vbgRets.getD 2 default) = σ' (vpv 26) :=
      spine_holds hw' hes' _ (List.contains_iff_mem.mp vbg_plain_chk.2.2.2)
    have h2 : rets'.getD 2 0 = σ' (vbgRets.getD 2 default) := by
      rw [← hvs]
      simp only [vbgRets, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
    rw [h2, hc, hkeep _ (by simp [vbgPtrs]), p26, bV] at hb'
    have hb2 := (ofK_injective hb').symm
    have e : addressOfIndex (b' + k) = addressOfIndex (b + (vbgEV depth 0 + k)) := by
      rw [← Main.addr_ofK, hb2, Main.addr_ofK, Nat.add_assoc]
    rw [e] at he
    exact hnt _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) ⟨o, ho, he⟩

/-- **`verify_bus_gkr_completeAtTBKSO`, its trees also reading, but by their token loads, only in its words or in its
own buffers off its token cells, its leaves' buffer off them.** -/
theorem verify_bus_gkr_completeAtTBKSOP {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ depth : ℕ}
    (hd1 : 1 ≤ depth) (hd : depth ≤ 32) (hκ : 6 ≤ κ) {S : KeccakState} {xs : List E}
    {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF)
    (fs0 tabs stream : E) (ec ez : ℕ) (tl tr : ℕ → E) {KL K8 : ℕ}
    (hL : ∀ o < 2, TotalLeOn coreProgram fs (glcLsN o)
      (fun a ↦ ∃ n ≤ 3, ∃ r < 4, a.getD 3 0 = gen ^ n ∧ a.getD 4 0 = gen ^ r) (fun _ ↦ KL))
    (h8 : TotalLeOn coreProgram fs vbgLoopName LoopPre
      (fun a ↦ logG (a.getD 1 0) * K8 + fs vbgLoopName)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_bus_gkr» [(ec, xs), (ez, r.2.1)]
      [fs0, ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream]
      (VbgOut (tl depth) (ofK (addressOfIndex ec) * gen ^ xs.length) r.2.2)
      (fun rd t ↦ (t.Every (ExactAt coreProgram rd) ∧ VbgKS S sF.state t ∧ t.TokOwn coreProgram guestTk) ∧
        t.PlainIn coreProgram guestTk (RegionL [(ec, xs), (ez, r.2.1)]) ∧ VbgRetsOff rd t)
      (vbgBound fs KL K8 depth) :=
  (verify_bus_gkr_completeAtTRQ hd1 hd hκ hrun fs0 tabs stream ec ez tl tr hL h8).reout gkU_outOnly
    (ν := gkNu S xs (depth % 2)) fun _ _ _ hlow _ _ hv hT =>
      ⟨vbg_honest_ks hlow.free_eq hd1 hd hrun hv hT glEveryKH, vbg_tree_plain hlow.free_eq hd1 hd hrun hv hT _⟩

end
end LeanVM.Guest.B1.Tables
