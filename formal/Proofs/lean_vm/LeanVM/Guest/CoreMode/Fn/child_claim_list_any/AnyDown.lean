/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_any.AnyDown

  `child_claim_list_any`'s callees at the honest instances: their claim table, count of slots and last slot, carried down
  the honest tree, and the slots they read.
-/

module

public import LeanVM.Guest.CoreMode.Fn.child_claim_list_any.Data
public import LeanVM.Guest.CoreMode.Fam.LinkDefs
public import LeanVM.Guest.CoreMode.Fam.TermDefs
public import LeanVM.Guest.CoreMode.Fam.ResA
public import LeanVM.Guest.CoreMode.Fam.SlotRun
import LeanVM.Guest.CoreMode.Fam.ResExpC
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.CoreMode.Fam.LoopTree
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.Memory.LoopPath
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_any
import Mathlib.Tactic.Ring

/-!
# The slots at hinted offsets

`AnyQ M J`: an instance `J` of a callee of `child_claim_list_any` over its claim table has a header naming the caller's
frame `a`, whose parameter `2` holds `limit = g^N`; its table parameter is the caller's parameter `0`, and its parameter `last_g` the
last slot's offset, `last_g · g^slotStride = g^(slotStride·N)`. `anyQ_all`: at every honest instance (`AnyOk`, the
checks), by `insts_all`: `child_claim_list_any` computes `last_g` from its `limit`, a power of `g` (`expCarryQ_all`), and a
loop's tail call keeps its header and both parameters.

`any_inst`: a callee's offsets are the values it hints (`ixHint`), whole slots at an honest instance (`SlotQ`), and range
checks against `last_g` (`ixRc`), so each names a slot below `N`, and its reads hold (`cm_holds`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Core.Value (gen_pow_eq_ofK gen_pow_inj)
open LeanVM.Guest.B1.Digest (cclNames rc_sound)
open LeanVM.Guest.CoreMode (slotStride cmK cmCell CmReads setG setG_eq vw)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Prover.Exec
open LeanVM.Compiler (argBase)

@[expose] public section

/-- `child_claim_list_any`'s frame loops. -/
def anyLoops : List FnId := [fn_idx% «child_claim_list_any_loop0», fn_idx% «child_claim_list_any_loop1»]

/-- **The callees over its table.** -/
def anyCallees : List FnId := anyLoops ++ cclNames

/-- A callee's parameters holding the table and the last slot's offset. -/
def anyPos (f : FnId) : ℕ × ℕ := if anyLoops.contains f then (2, 4) else (1, 3)

/-- **An instance over its caller's table**: the caller's frame `a`, `limit = g^N` in its parameter `2` (the cell
`argBase + 2`), the table in its parameter `0`, the last slot's offset. -/
def AnyQ (M : ℕ → E) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → f ∈ anyCallees → ∀ fn, coreProgram.find? f = some fn →
    ∃ a N l, J.hdr.2 = ofK (addressOfIndex a) ∧ a + (argBase + 2) < maxCells ∧ M (a + (argBase + 2)) = gen ^ N ∧
      N < 2 ^ 33 ∧
      (fn.params.map σ)[(anyPos f).1]? = some (M (a + (argBase + 0))) ∧ (fn.params.map σ)[(anyPos f).2]? = some l ∧
      l * gen ^ slotStride = gen ^ (slotStride * N)

/-- A call site of a callee passes the table and `last_g`. -/
noncomputable def anySiteB (f : FnId) (args _rets : List V) : Bool :=
  !anyCallees.contains f ||
    (decide (args[(anyPos f).1]? = some (.n (val% «child_claim_list_any» "entries_ptr"))) &&
      decide (args[(anyPos f).2]? = some (.n (val% «child_claim_list_any» "last_g"))))

/-- **`child_claim_list_any`'s check**: no loop, its parameters, its call sites, and `last_g = (limit_g / g)^slotStride`,
product by product. -/
noncomputable def anyOriginB : Bool :=
  !(fn% «child_claim_list_any»).loop &&
  decide ((fn% «child_claim_list_any»).params[0]? = some (.n (val% «child_claim_list_any» "entries_ptr"))) &&
  decide ((fn% «child_claim_list_any»).params[2]? = some (.n (val% «child_claim_list_any» "limit_g"))) &&
  Res.sitesB anySiteB (fn% «child_claim_list_any»).body &&
  [Atom.const (.n (val% «child_claim_list_any» "last_g.g")) (word 2 0),
    .mul (.n (val% «child_claim_list_any» "limit_g")) (.n (val% «child_claim_list_any» "last_g.w"))
      (.n (val% «child_claim_list_any» "last_g.g")),
    .mul (.n (val% «child_claim_list_any» "last_g.w2")) (.n (val% «child_claim_list_any» "last_g.w"))
      (.n (val% «child_claim_list_any» "last_g.w")),
    .mul (.n (val% «child_claim_list_any» "last_g.w3")) (.n (val% «child_claim_list_any» "last_g.w2"))
      (.n (val% «child_claim_list_any» "last_g.w")),
    .mul (.n (val% «child_claim_list_any» "last_g")) (.n (val% «child_claim_list_any» "last_g.w3"))
      (.n (val% «child_claim_list_any» "last_g.w3"))].all fun a ↦
    decide (a ∈ Res.topAtoms (fn% «child_claim_list_any»).body)

/-- The value a slot's offset is hinted into. -/
def ixHint : Atom → Option V
  | .hint (.witness s (.stack [v])) => if s = "child_claim_index" then some v else none
  | _ => none

/-- The value range checked against `l`. -/
def ixRc (l : V) : Atom → Option V
  | .rangeCheck x _ _ _ k => if k = l then some x else none
  | _ => none

/-- **A callee's check**: its table's parameter the value its reads name, and their offsets the values its body hints and
range checks against its parameter `last_g`, on every returning path, some, each no ghost. -/
noncomputable def anyCalleeB (c : FnId × CmReads × List ℕ) : Bool :=
  anyCallees.contains c.1 && match coreProgram.find? c.1, c.2.1 with
    | some fn, .idx ent offs => decide (fn.params[(anyPos c.1).1]? = some (.n ent)) &&
        decide ((Res.topAtoms fn.body).filterMap ixHint = offs.map .n) &&
        (match fn.params[(anyPos c.1).2]? with
          | some l => decide ((Res.topAtoms fn.body).filterMap (ixRc l) = offs.map .n)
          | none => false) &&
        Nat.blt ent CoreMode.GB && offs.all (Nat.blt · CoreMode.GB) && !offs.isEmpty
    | _, _ => false

/-- A frame loop's check: a loop ending at a parameter, calling itself only in its tail. -/
noncomputable def anyLoopB (f : FnId) : Bool :=
  match coreProgram.find? f with
  | some fn => fn.loop && decide (Res.endOfFn fn = some none) && !(Stmt.blockCallees (loopBody fn)).contains f
  | none => false

/-- The last claims are no loops. -/
noncomputable def anyLastB : Bool :=
  cclNames.all fun f => match coreProgram.find? f with
    | some fn => !fn.loop
    | none => true

/-- **The checks.** -/
structure AnyOk : Prop where
  origin : anyOriginB = true
  loops : anyLoops.all anyLoopB = true
  last : anyLastB = true
  callees : CoreMode.Own.child_claim_list_any.cmLoops.all anyCalleeB = true
  callers : ∀ fn ∈ coreProgram, Res.callersG Res.termCallers fn = true

variable {r : PRef}

/-- **`child_claim_list_any`'s `last_g`**: the last of the `N` slots its `limit = g^N` counts. -/
theorem any_last {rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hO : anyOriginB = true) (hw : walk σ (fn% «child_claim_list_any»).body = .ret es vs)
    (hh : ∀ e ∈ es, e.Holds rd σ) {N : ℕ} (hN : σ (.n (val% «child_claim_list_any» "limit_g")) = gen ^ N) :
    σ (.n (val% «child_claim_list_any» "last_g")) * gen ^ slotStride = gen ^ (slotStride * N) := by
  simp only [anyOriginB, Bool.and_eq_true, List.all_cons, List.all_nil, decide_eq_true_eq, Bool.and_true] at hO
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := hO
  have at_ : ∀ a ∈ Res.topAtoms (fn% «child_claim_list_any»).body, a.Holds rd σ :=
    fun a ha ↦ hh _ (topAtoms_on_path hw ha)
  have e1 : σ (.n (val% «child_claim_list_any» "last_g.g")) = word 2 0 := at_ _ h1
  have e2 : σ (.n (val% «child_claim_list_any» "limit_g")) = σ (.n (val% «child_claim_list_any» "last_g.w")) *
    σ (.n (val% «child_claim_list_any» "last_g.g")) := at_ _ h2
  have e3 : σ (.n (val% «child_claim_list_any» "last_g.w2")) = σ (.n (val% «child_claim_list_any» "last_g.w")) *
    σ (.n (val% «child_claim_list_any» "last_g.w")) := at_ _ h3
  have e4 : σ (.n (val% «child_claim_list_any» "last_g.w3")) = σ (.n (val% «child_claim_list_any» "last_g.w2")) *
    σ (.n (val% «child_claim_list_any» "last_g.w")) := at_ _ h4
  have e5 : σ (.n (val% «child_claim_list_any» "last_g")) = σ (.n (val% «child_claim_list_any» "last_g.w3")) *
    σ (.n (val% «child_claim_list_any» "last_g.w3")) := at_ _ h5
  rw [e1, B1.word_gen, hN] at e2
  rw [Nat.mul_comm, pow_mul, e2, e5, e4, e3]
  simp only [slotStride]
  ring

/-- **A callee's table passes down a call.** -/
theorem anyQ_step (hO : AnyOk) (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read r.H (honestInsts coreProgram r.fs r.H r.hdr r.T)
      (AnyQ (refMem r.img)) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ hhdr hname hval hph hQI
    f σ bufs kids hJt hfm fn hfn
  have hcf : c.f = f := by rw [← hname, hJt]; rfl
  have hct : c.taken = true := by
    cases h : c.taken
    · obtain ⟨g', σ', h'⟩ := hph h
      rw [hJt] at h'; cases h'
    · rfl
  have hJv := hval hct
  rw [hJt] at hJv
  obtain ⟨fn', hfn', hpar, -⟩ := hJv
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hfn')
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have hfnI : fnI ∈ coreProgram := List.mem_of_find?_eq_some hfI
  have hnI : fnI.id = fI := Program.id_of_find? hfI
  have hHk := hr.kidHdr I hI fI σI bufsI kidsI hIt fnI hfI es vs hw i c hci
  have hcaller : fI = fn_idx% «child_claim_list_any» ∨ (fI = f ∧ fnI.loop = true) := by
    have := List.all_eq_true.mp (Res.calls_sites (hO.callers fnI hfnI) hw c hc) (f, fn_idx% «child_claim_list_any»)
      (CoreMode.FnReg.stCallers_of_child_claim_list_any _ (List.mem_map.mpr ⟨f, hfm, rfl⟩))
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.and_eq_true, hnI, hcf] at this
    rcases this with (h | h) | h
    · exact absurd trivial h
    · exact Or.inl h
    · exact Or.inr h
  rcases hcaller with rfl | ⟨rfl, hl⟩
  · -- called by `child_claim_list_any`
    have hfa : coreProgram.find? fn_idx% «child_claim_list_any» = some fn% «child_claim_list_any» :=
      coreProgram_find?_at (j := idx% «child_claim_list_any») rfl
    obtain rfl : fnI = fn% «child_claim_list_any» := Option.some.inj (hfI.symm.trans hfa)
    have hO' := hO.origin
    simp only [anyOriginB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hO'
    obtain ⟨⟨⟨⟨hloop, hp0⟩, hp2⟩, hsites⟩, -⟩ := hO'
    obtain ⟨N, -, hN, hL⟩ := expCarryQ_all hr I hI _
      (CoreMode.FnReg.expCarry_of_child_claim_list_any _ List.mem_cons_self) σI bufsI kidsI hIt _ hfa
      (.n (val% «child_claim_list_any» "limit_g")) hp2
    rw [← gen_pow_eq_ofK] at hL
    have hH := hHk.2 (by rw [hloop]; simp)
    obtain ⟨hk0, hg0⟩ := List.getElem?_eq_some_iff.mp hp0
    obtain ⟨hk2, hg2⟩ := List.getElem?_eq_some_iff.mp hp2
    obtain ⟨-, htabW⟩ := param_mem hr hI hIt hfI hk0
    obtain ⟨hlimLt, hlimW⟩ := param_mem hr hI hIt hfI hk2
    rw [hg0] at htabW
    rw [hg2] at hlimW
    have hs := Res.calls_sites hsites hw c hc
    simp only [anySiteB, hcf, List.contains_iff_mem.mpr hfm, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hs
    refine ⟨I.fp, N, _, by rw [hhdr, hH], hlimLt, by rw [hlimW, hL], hN, ?_, ?_, any_last hO.origin hw hh hL⟩
    · rw [hpar, List.getElem?_map, hs.1, Option.map_some, htabW]
    · rw [hpar, List.getElem?_map, hs.2, Option.map_some]
  · -- a loop's tail call
    obtain rfl : fn = fnI := Option.some.inj (hfn.symm.trans hfI)
    have hfl : fI ∈ anyLoops := by
      rcases List.mem_append.mp hfm with h | h
      · exact h
      · have := List.all_eq_true.mp hO.last fI h
        rw [hfn] at this
        simp [hl] at this
    have hlb := List.all_eq_true.mp hO.loops fI hfl
    simp only [anyLoopB, hfn, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlb
    obtain ⟨⟨-, hend⟩, hnc⟩ := hlb
    obtain ⟨-, e0, he0, hsh, -⟩ := progOk_guest.loop fI _ hfn hl
    obtain rfl : e0 = none := Option.some.inj (he0.symm.trans hend)
    obtain ⟨p0, prest, c0, i0, es1, hps, hw1, hes, hi0, hc0⟩ := Res.loop_path hsh hw hh
    subst hes
    rw [Res.loop_calls, hnI] at hci
    have hi : i = (calls es1).length := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · rw [List.getElem?_append_left hlt] at hci
        have hc1 := walk_callees (σ := σI) (loopBody fn) (c := c) (by rw [hw1]; exact List.mem_of_getElem? hci)
        rw [hcf] at hc1
        rw [List.contains_iff_mem.mpr hc1] at hnc
        cases hnc
      · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by simp; omega)] at hci
        cases hci
    subst hi
    rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hci
    simp only [List.getElem?_singleton, ↓reduceIte, Option.some.injEq] at hci
    subst hci
    have hH := hHk.1 ⟨hl, by rw [Res.loop_calls]; simp⟩
    obtain ⟨a, N, l, hh2, haLt, haLim, hN, h1, h2, hlN⟩ := hQI fI σI bufsI kidsI hIt hfm fn hfn
    have hpos : anyPos fI = (2, 4) := by simp only [anyPos, List.contains_iff_mem.mpr hfl, ite_true]
    rw [hpos, hps] at h1 h2
    simp only [List.map_cons, List.getElem?_cons_succ] at h1 h2
    refine ⟨a, N, l, by rw [hhdr, hH, hh2], haLt, haLim, hN, ?_, ?_, hlN⟩ <;>
      rw [hpos, hpar] <;> simp only [List.map_cons, List.getElem?_cons_succ]
    · exact h1
    · exact h2

/-- **A callee's table at every honest instance.** -/
theorem anyQ_all (hO : AnyOk) (hr : r.Ok) :
    ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, AnyQ (refMem r.img) J := by
  refine insts_all hr (anyQ_step hO hr) fun J hm ↦ ?_
  intro f σ bufs kids hJt h fn _
  have hn := hm _ _ _ _ hJt
  subst hn
  exact absurd h (by decide)

/-- **A callee's reads at an honest instance**, its header naming its caller's frame `a`. -/
theorem any_inst (hr : r.Ok) (hO : AnyOk) {c : FnId × CmReads × List ℕ}
    (hc : c ∈ CoreMode.Own.child_claim_list_any.cmLoops) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (ht : I.t = .node c.1 σ bufs kids) {fn : Fn} (hf : coreProgram.find? c.1 = some fn) (hk : cmK fn = some c.2) :
    ∃ a, I.hdr.2 = ofK (addressOfIndex a) ∧ a + (argBase + 2) < maxCells ∧ ∀ x, CoreMode.cmSub fn x = true →
      x.Holds (setG σ [refMem r.img (a + (argBase + 0)), refMem r.img (a + (argBase + 2))]) := by
  have hB := List.all_eq_true.mp hO.callees c hc
  simp only [anyCalleeB, hf, Bool.and_eq_true] at hB
  obtain ⟨hmem, hB⟩ := hB
  obtain ⟨a, N, l, hh2, haLt, haLim, hN, h1, h2, hlN⟩ :=
    anyQ_all hO hr I hI c.1 σ bufs kids ht (List.contains_iff_mem.mp hmem) fn hf
  refine ⟨a, hh2, haLt, ?_⟩
  rw [haLim]
  split at hB
  swap
  · cases hB
  next fn' ent offs hfe hrd =>
  cases hfe
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Nat.blt_eq, List.all_eq_true] at hB
  obtain ⟨⟨⟨⟨⟨hent, hix⟩, hrc⟩, hentG⟩, hoffG⟩, hne⟩ := hB
  split at hrc
  swap
  · cases hrc
  next lv hlv =>
  rw [decide_eq_true_eq] at hrc
  rw [List.getElem?_map, hent, Option.map_some, Option.some.injEq] at h1
  rw [List.getElem?_map, hlv, Option.map_some, Option.some.injEq] at h2
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  obtain ⟨fn', hf', -, es, vs, hw, -, hh, -⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  have hQ : SlotQ c.1 σ := (Tree.every_node.mp (ht ▸ hr.slotQ hI)).1
  -- each offset is a slot below `N`
  have hslot : ∀ o ∈ offs, ∃ k < N, σ (.n o) = gen ^ (slotStride * k) := by
    intro o ho
    obtain ⟨x, hx, hxo⟩ := List.mem_filterMap.mp (hix ▸ List.mem_map_of_mem (f := V.n) ho)
    obtain ⟨y, hy, hyo⟩ := List.mem_filterMap.mp (hrc ▸ List.mem_map_of_mem (f := V.n) ho)
    obtain ⟨k, hk', hσk⟩ : ∃ k < 2 ^ 32, σ (.n o) = gen ^ (slotStride * k) := by
      unfold ixHint at hxo
      split at hxo
      · split at hxo
        · next hs =>
          cases hxo; subst hs
          exact hQ fn hf es vs hw _ _ (topAtoms_on_path hw hx) (Or.inr rfl) _ (by simp)
        · cases hxo
      · cases hxo
    obtain ⟨e, e', he, he', hσe, hle⟩ : ∃ e e', e < 2 ^ 32 ∧ e' < 2 ^ 32 ∧ σ (.n o) = gen ^ e ∧ l = gen ^ (e + e') := by
      unfold ixRc at hyo
      split at hyo
      · split at hyo
        · next hs =>
          cases hyo; subst hs
          have h := hh _ (topAtoms_on_path hw hy)
          rw [← h2]
          exact rc_sound (ref_memOk hr) h
        · cases hyo
      · cases hyo
    have e1 := gen_pow_inj (by simp only [slotStride]; omega) (by omega) (hσk.symm.trans hσe)
    rw [hle, ← pow_add] at hlN
    have e2 := gen_pow_inj (by simp only [slotStride]; omega) (by simp only [slotStride]; omega) hlN
    exact ⟨k, by simp only [slotStride] at e1 e2; omega, hσk⟩
  have hw' : ∀ k < CoreMode.GB, vw (setG σ [refMem r.img (a + (argBase + 0)), gen ^ N]) k = σ (V.n k) := fun k hk ↦
    setG_eq (show (V.n k).idx < CoreMode.GB from hk)
  refine cm_holds hk hN ?_ fun x hx ↦ ?_
  · obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil offs (by rintro rfl; simp at hne)
    obtain ⟨k, hk', -⟩ := hslot o ho
    omega
  · rw [hrd] at hx
    simp only [cmCell, Bool.and_eq_true, Nat.blt_eq] at hx
    obtain ⟨hoff, hx⟩ := hx
    split at hx
    swap
    · cases hx
    next e o hb =>
    simp only [Bool.and_eq_true, Nat.beq_eq, List.any_eq_true] at hx
    obtain ⟨rfl, o', ho', hoo⟩ := hx
    obtain rfl : o = o' := by simpa using hoo
    obtain ⟨k, hk', hσk⟩ := hslot o ho'
    refine ⟨k, hk', ?_⟩
    unfold CoreMode.CCell.valW
    rw [hb]
    simp only [CoreMode.prodW, pow_one, mul_one]
    rw [hw' _ hentG, hw' _ (hoffG o ho'), h1, hσk, ← gen_pow_eq_ofK, Nat.mod_eq_of_lt hoff, pow_add, mul_assoc]

end

end LeanVM.Guest.EndExec
