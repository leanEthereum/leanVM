/-
  LeanVM.Guest.B1.VerifySub.SubKP

  `verify_sub` complete on an honest child by a node reading in its input words or off its token cells, given its
  callees with token values so.
-/

module

public import LeanVM.Guest.B1.VerifySub.SubKO
public import LeanVM.Guest.B1.Terminal.KidsDepBPV
public import LeanVM.Guest.Memory.RetokPlainData
public import LeanVM.Guest.B1.Main.PlainKids
import LeanVM.Guest.B1.Common.PlainFlat
import LeanVM.Guest.B1.Common.PlainKid
import LeanVM.Guest.B1.Terminal.KidsDepBT
import LeanVM.Guest.B1.Exact.FlatShape
import LeanVM.Guest.Memory.GuestHints
import LeanVM.Guest.Memory.HintsLocal
import LeanVM.Guest.B1.VerifySub.CMatch
import LeanVM.Guest.B1.VerifySub.CLoads
import LeanVM.Guest.B1.VerifySub.CSig
import LeanVM.Guest.B1.VerifySub.H.KidLin
import LeanVM.Guest.B1.VerifySub.H.WhirLen
import LeanVM.Guest.B1.Whir.WhKinds
import LeanVM.Guest.B1.Common.PathKeccak
import LeanVM.Guest.B1.Exact.GPower
import LeanVM.Guest.B1.Bits.BusGrindPlacedE
import LeanVM.Guest.B1.Bits.Log2PlacedAll
import LeanVM.Guest.Budget.BoundedE
import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.B1.VerifySub.CompleteB
import LeanVM.Guest.B1.VerifySub.H.KidsB
import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.Ring.CompleteB
import LeanVM.Guest.B1.VerifySub.Body
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# `verify_sub`, reading in its words or off its token cells

`verify_sub` loads no token. Its callees read its words, its own buffers, and buffers earlier callees returned:
`verify_tables` reads the GKR leaves `verify_bus_gkr` returned (its result `2`), the terminal reads
`certify_placement`'s buffers and `open_stacked`'s point buffers (its results `1`, `2`). Its `PlainIn` on its input
words (`vs_plainIn`, by `plainIn_node_win`) asks each callee's `PlainIn` on its own words, and those returned
buffers off their producer's token cells: `certify_placement` has none, `verify_bus_gkr` and `open_stacked` say so of
their results' cells (`RetsOff`).

* `VsKidKP`, `VsOsKP`, `VsKidsP`: `VsKidK`, `VsOsK`, `VsKidsK` with each tree reading in its words or off its token
  cells, `verify_bus_gkr`'s leaves and `open_stacked`'s point buffers off them.
* `vs_kidsDepBPRKP`: `verify_sub`'s callees with those predicates at the results before them (`KidsDepBPRV`), the
  callees without token values by `CompleteAtDTBR.andPlain`.
* `verify_sub_completeBTGKP`: `verify_sub_completeBTGK`'s tree, also reading in `verify_sub`'s words or off its token
  cells (`completeAt_flatDepRBPRV`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Main (RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The callees' statements -/

/-- **`t`'s results at `js` point at `n` words no token load of `t` takes**, on every call it is valid on. -/
def RetsOff (rd : Reader) (js : List ℕ) (n : ℕ) (t : Tree) : Prop :=
  ∀ args rets, t.Valid coreProgram rd args rets → ∀ j ∈ js, ∀ b, rets.getD j 0 = ofK (addressOfIndex b) →
    ∀ k < n, (true, addressOfIndex (b + k)) ∉ t.accs coreProgram guestTk

/-- **`VsKidK`, each tree also reading in the callee's words or off its token cells, and `X`.** -/
def VsKidKP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ j : ℕ) (f : FnId) (B : ℕ) (X : Reader → Tree → Prop) :
    Prop :=
  ∀ {bytecode : List K}, bytecode.length = 2 ^ 23 → ∀ {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots) (pv : List (List E × Main.Layout)),
    CompleteAtDTBR fs cert κ f ((S.kids bs sqE tk Q).getD j noKid pv).Lin
      ((S.kids bs sqE tk Q).getD j noKid pv).args ((S.kids bs sqE tk Q).getD j noKid pv).Out
      (fun rd t => (t.Every (ExactAt coreProgram rd) ∧ KSlot (S.vsIO.getD j fun _ _ => True) t) ∧
        t.PlainIn coreProgram guestTk (RegionL ((S.kids bs sqE tk Q).getD j noKid pv).Lin) ∧ X rd t) B

theorem VsKidKP.toK {κ j : ℕ} {f : FnId} {B : ℕ} {X : Reader → Tree → Prop} (h : VsKidKP fs cert κ j f B X) :
    VsKidK fs cert κ j f B :=
  fun {_} hbl {_ _} S bs sqE tk Q pv => (h hbl S bs sqE tk Q pv).mono le_rfl fun _ _ h => h.1

/-! ## The callees without token values -/

theorem vs_hintsS_ok : (fn_idx% «verify_sub» :: (vsPlainFns ++ vsLeafFns)).all
    (fun g => !hintsX.contains g && g != fn_idx% «main») = true := by decide +kernel

theorem vs_hintsS {f : FnId} (hf : f ∈ fn_idx% «verify_sub» :: (vsPlainFns ++ vsLeafFns)) : HintsS f := by
  have h := List.all_eq_true.mp vs_hintsS_ok f hf
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨not_mem_hintsX h.1, h.2⟩

/-- **A valid tree of a plain callee of `verify_sub` accesses no token cell.** -/
theorem vs_accs_plain {t : Tree} {rd : Reader} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    {f : FnId} (hf : f ∈ vsPlainFns) (hn : t.name = f) : t.accs coreProgram guestTk = [] :=
  Main.accs_nil_of_noLoad vsPlain_cover vsPlain_sub vsPlain_noLoad hv
    ⟨f - 1, (vsPlain_fns f hf).1, (vsPlain_fns f hf).2.1, hn.trans (vsPlain_fns f hf).2.2⟩

/-- **A valid tree of `squeeze_point_from` or `opening_message__L1_L1` accesses no token cell.** -/
theorem vs_accs_leaf {t : Tree} {rd : Reader} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    {f : FnId} (hf : f ∈ vsLeafFns) (hn : t.name = f) : t.accs coreProgram guestTk = [] :=
  Main.accs_nil_of_noLoad vsLeaf_cover vsLeaf_sub vsLeaf_noLoad hv
    ⟨f - 1, (vsLeaf_fns f hf).1, (vsLeaf_fns f hf).2.1, hn.trans (vsLeaf_fns f hf).2.2⟩

/-- A plain callee's completeness, its trees also `KSlot` at any states and reading in its words. -/
theorem plainKP {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E} {Out : List E → Main.Layout → Prop}
    {T : Reader → Tree → Prop} {B : ℕ} (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hf : f ∈ vsPlainFns) :
    CompleteAtDTBR fs cert k f Lin args Out
      (fun rd t => (T rd t ∧ KSlot (fun _ _ => True) t) ∧ t.PlainIn coreProgram guestTk (RegionL Lin) ∧ True) B :=
  ((plainK h hf).andPlain (vs_hintsS (List.mem_cons_of_mem _ (List.mem_append_left _ hf)))
    fun _ _ _ hn hv => vs_accs_plain hv hf hn).mono le_rfl fun _ _ h => ⟨h.1, h.2, trivial⟩

/-- A leaf callee's completeness, its trees also reading in its words. -/
theorem leafKP {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E} {Out : List E → Main.Layout → Prop}
    {T : Reader → Tree → Prop} {B : ℕ} (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hf : f ∈ vsLeafFns) :
    CompleteAtDTBR fs cert k f Lin args Out
      (fun rd t => T rd t ∧ t.PlainIn coreProgram guestTk (RegionL Lin) ∧ True) B :=
  (h.andPlain (vs_hintsS (List.mem_cons_of_mem _ (List.mem_append_right _ hf)))
    fun _ _ _ hn hv => vs_accs_leaf hv hf hn).mono le_rfl fun _ _ h => ⟨h.1, h.2, trivial⟩

/-! ## The callees' predicates -/

/-- What `verify_sub`'s callees say of their returned buffers: `verify_bus_gkr`'s leaves and `open_stacked`'s point
buffers off their token cells. -/
def vsXs : List (Reader → Tree → Prop) :=
  List.replicate 8 (fun _ _ => True) ++ [fun rd t => RetsOff rd [2] 3 t] ++ List.replicate 4 (fun _ _ => True) ++
    [fun rd t => RetsOff rd [1, 2] Whir.pointCap t, fun _ _ => True]

/-- **`verify_sub`'s callees' predicates at the results before them**: `vsPsRK`'s, reading in the callee's words
`K` gives at those results, and `vsXs`'. -/
noncomputable def vsPsRKP (W : VsWordsOs fs) (Pcp Pvt Pos : Reader → Tree → Prop)
    (IOs : List ((ℕ → KeccakState) → (ℕ → KeccakState) → Prop)) (K : List KidD) : List KidPredV :=
  (List.range 15).map fun j pv rd t => ((vsPsRK W Pcp Pvt Pos IOs).getD j fun _ _ => True) rd t ∧
    t.PlainIn coreProgram guestTk (RegionL (K.getD j noKid pv).Lin) ∧ (vsXs.getD j fun _ _ => True) rd t

theorem vsPsRKP_getD (W : VsWordsOs fs) (Pcp Pvt Pos : Reader → Tree → Prop)
    (IOs : List ((ℕ → KeccakState) → (ℕ → KeccakState) → Prop)) (K : List KidD) {j : ℕ} (hj : j < 15) :
    (vsPsRKP W Pcp Pvt Pos IOs K).getD j (fun _ _ _ => True) = fun pv rd t =>
      ((vsPsRK W Pcp Pvt Pos IOs).getD j fun _ _ => True) rd t ∧
        t.PlainIn coreProgram guestTk (RegionL (K.getD j noKid pv).Lin) ∧ (vsXs.getD j fun _ _ => True) rd t := by
  simp [vsPsRKP, List.getD_eq_getElem?_getD, hj]

theorem vsPsRKP_length (W : VsWordsOs fs) (Pcp Pvt Pos : Reader → Tree → Prop)
    (IOs : List ((ℕ → KeccakState) → (ℕ → KeccakState) → Prop)) (K : List KidD) :
    (vsPsRKP W Pcp Pvt Pos IOs K).length = 15 := by
  simp [vsPsRKP]

/-- **`verify_sub`'s callees on an honest child, each within its bound by a tree of its predicate at the results
before it**, `vs_kidsDepBPRK`'s also reading in its words, given `verify_bus_gkr`'s, `verify_tables`',
`verify_shift`'s, `verify_keccak`'s and `open_stacked`'s so. -/
theorem vs_kidsDepBPRKP {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) {κ : ℕ} (hκ : 16 ≤ κ) (W : VsWordsOs fs) {Bvk : ℕ}
    (hvbg : VsKidKP fs cert κ 8 fn_idx% «verify_bus_gkr» (Tables.vbgMax fs W.vbg) (fun rd t => RetsOff rd [2] 3 t))
    (hvsh : VsKidKP fs cert κ 10 fn_idx% «verify_shift» W.Bsh (fun _ _ => True))
    (hvk : VsKidKP fs cert κ 11 fn_idx% «verify_keccak» Bvk (fun _ _ => True))
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) {Pcp Pvt Pos : Reader → Tree → Prop}
    (hcp : CompleteAtDTBR fs cert κ fn_idx% «certify_placement» (Tables.cpLin S.logMem S.hs (vb bs 4) sqE)
      [ptr (vb bs 4), ptr sqE] (Tables.cpOut S.logMem S.hs) Pcp (fs fn_idx% «certify_placement» + Tables.cpSizes.sum))
    (hvt : ∀ pv, CompleteAtDTBR fs cert κ fn_idx% «verify_tables» ((S.honQ bs sqE tk).vt pv).Lin
      ((S.honQ bs sqE tk).vt pv).args ((S.honQ bs sqE tk).vt pv).Out
      (fun rd t ↦ ((((∀ op, Budget.WeighsLe coreProgram (W.ωv op) (vtWB W.toVsWords op) t) ∧ Pvt rd t) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KSlot (fun ins outs => ins 0 = S.H.S ∧ outs 0 = S.H.S') t) ∧
        t.PlainIn coreProgram guestTk (RegionL ((S.honQ bs sqE tk).vt pv).Lin))
      (Tables.vtMax fs W.vt))
    (hos : ∀ pv, CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.honQ bs sqE tk).os pv).Lin
      ((S.honQ bs sqE tk).os pv).args ((S.honQ bs sqE tk).os pv).Out
      (fun rd t => ((Pos rd t ∧ t.Every (ExactAt coreProgram rd)) ∧ KSlot (fun ins _ => ins 1 = S.s7.perm) t) ∧
        t.PlainIn coreProgram guestTk (RegionL ((S.honQ bs sqE tk).os pv).Lin) ∧
        RetsOff rd [1, 2] Whir.pointCap t)
      (osBosAt fs W.Bnd S.μs))
    (hterm : ∀ pv, ((S.honQ bs sqE tk).term pv).taken = true →
      CompleteAtDTBR fs cert κ ((S.honQ bs sqE tk).term pv).f
        ((S.honQ bs sqE tk).term pv).Lin ((S.honQ bs sqE tk).term pv).args
        ((S.honQ bs sqE tk).term pv).Out
        (fun rd t ↦ (∀ op, Budget.WeighsLe coreProgram (W.ωv op) (termWB W.toVsWords op) t) ∧
          t.Every (ExactAt coreProgram rd))
        (termBound fs W.Beqc W.K15 W.Bcs W.Brs)) :
    KidsDepBPRV fs cert κ (S.kids bs sqE tk (S.honQ bs sqE tk)) (vsBsAt W Bvk S.μs S.rate)
      (vsPsRKP W Pcp Pvt Pos S.vsIO (S.kids bs sqE tk (S.honQ bs sqE tk))) := by
  refine kidsDepBPRV_of _ _ _ (by rw [ChildSegs.kids_length]; rfl) (by rw [ChildSegs.kids_length, vsPsRKP_length])
    fun j hj pv ↦ ?_
  have hj15 : j < 15 := by simpa [ChildSegs.kids_length] using hj
  rw [vsPsRKP_getD W Pcp Pvt Pos S.vsIO _ hj15]
  have hμ1 := S.hmu20
  have hμ2 := S.hmu30
  have hd := S.d_bounds hbl
  have hst := S.stackTotal_le hbl
  have hgp : ExactOk fn_idx% «g_power_of_word» := gpw_exactOk
  interval_cases j <;> simp only [vsBsAt, vsBsWith, vsXs, List.getD_cons_succ, List.getD_cons_zero,
    List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
  · exact ⟨fun _ ↦ plainKP (f := fn_idx% «g_power_of_word»)
      ((vs_gpw_completeAtB κ [] (by have := S.hr4; omega) W.hg).toDTB.toR.andEvery (everyOn_exactOk hgp))
      (by simp [vsPlainFns]), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ plainKP (f := fn_idx% «g_power_of_word»)
      ((vs_gpw_completeAtB κ [] (by have := S.h30; omega) W.hg).toDTB.toR.andEvery (everyOn_exactOk hgp))
      (by simp [vsPlainFns]), fun h ↦ by cases h⟩
  · refine ⟨fun _ ↦ plainKP (f := fn_idx% «log2_ceil_in_the_exponent__L0_L34»)
      ((log2_L0_completeAtBE κ (by omega) S.pushT sqE ?_ ?_).mono le_rfl fun _ _ h => ⟨trivial, h⟩)
      (by simp [vsPlainFns]), fun h ↦ by cases h⟩
    · have := log2Ceil_le_iff.mp (show log2Ceil S.pushT ≤ 31 by have := S.d_eq hbl; omega)
      calc S.pushT ≤ 2 ^ 31 := this
        _ < 2 ^ 34 := by norm_num
    · show max 0 (log2Ceil S.pushT) < 34; have := S.d_eq hbl; omega
  · exact ⟨fun _ ↦ plainKP (f := fn_idx% «certify_placement») (hcp.andEvery (everyOn_exactOk (.free cp_exactFree)))
      (by simp [vsPlainFns]), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ plainKP (f := fn_idx% «log2_ceil_in_the_exponent__L16_L34»)
      ((log2_L16_completeAtBE κ (by omega) _ sqE (lt_of_le_of_lt hst (by norm_num))
      (by have : log2Ceil (Tables.stackTotal S.kappas) ≤ 30 := log2Ceil_le_iff.mpr hst; omega)).mono
      le_rfl fun _ _ h => ⟨trivial, h⟩) (by simp [vsPlainFns]), fun h ↦ by cases h⟩
  · have hm := squeezeName_mem hμ1 hμ2
    exact ⟨fun _ ↦ leafKP ((S.spf_kidK κ W bs (tk 0) (tk 0)).monoOut fun r L h ↦ by rw [h.1]; rfl)
      (List.mem_append_left _ hm), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ leafKP (f := fn_idx% «opening_message__L1_L1»)
      ((S.om_kidK κ W bs _ 0).monoOut fun r L h ↦ by rw [h.1]; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by simp [vsLeafFns]), fun h ↦ by cases h⟩
  · refine ⟨fun _ ↦ plainKP (f := busGrindNames.getD (S.d - 20) 0) (S.busGrind_kidE hbl (by omega) sqE)
      (List.mem_append_right _ ?_), fun h ↦ by cases h⟩
    rw [List.getD_eq_getElem _ _ (by simp [busGrindNames]; omega)]
    exact List.getElem_mem _
  · exact ⟨fun _ ↦ (hvbg hbl S bs sqE tk _ pv).mono le_rfl fun _ _ h => ⟨⟨⟨trivial, h.1.1⟩, h.1.2⟩, h.2⟩,
      fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (hvt pv).mono le_rfl fun _ _ h => ⟨h.1, h.2, trivial⟩, fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (hvsh hbl S bs sqE tk _ pv).mono le_rfl fun _ _ h => ⟨⟨⟨trivial, h.1.1⟩, h.1.2⟩, h.2⟩,
      fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (hvk hbl S bs sqE tk _ pv).mono le_rfl fun _ _ h => ⟨⟨⟨trivial, h.1.1⟩, h.1.2⟩, h.2⟩,
      fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ plainKP (f := fn_idx% «ring_switch_target») (((rst_completeAtB κ (S.slices_length hbl)
      S.rchs_length W.hl14).monoOut
      fun r L h ↦ by rw [h.1]; exact (congrArg (fun x => [x]) S.ring_inv.2.2.1).symm).toDTB.toR.andEvery
      (everyOn_exactOk (.free rst_exactFree))) (by simp [vsPlainFns]), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ hos pv, fun h ↦ by cases h⟩
  · have hpt : fn_idx% «check_opening_terminal» ∈ vsPlainFns := by simp [vsPlainFns]
    refine ⟨fun ht ↦ plainKP (f := fn_idx% «check_opening_terminal») (hterm pv ht) hpt, fun _ ↦ ?_⟩
    show fs (tailKey fn_idx% «check_opening_terminal») ≤ termBound fs W.Beqc W.K15 W.Bcs W.Brs
    have := W.htl fn_idx% «check_opening_terminal»
    unfold termBound
    omega

/-! ## Callees by position -/

theorem kidsT_getD : ∀ {cs : List Call} {Ts : List (Tree → Prop)} {ks : List Tree}, KidsT cs Ts ks →
    ∀ j (d : Tree), j < cs.length → j < Ts.length → j < ks.length → (cs.getD j noCall).taken = true →
      (Ts.getD j fun _ => True) (ks.getD j d)
  | _ :: _, _ :: _, _ :: _, ⟨h, _⟩, 0, _, _, _, _, ht => by simpa using h ht
  | _ :: _, _ :: _, _ :: _, ⟨_, h⟩, j + 1, d, h1, h2, h3, ht => by
    simpa using kidsT_getD h j d (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using ht)
  | [], _, _, _, _, _, h, _, _, _ | _ :: _, [], _, _, _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, _, _, h, _ => by
    simp at h

theorem kidsValid_getD {rd : Reader} {σ : Val} : ∀ {cs : List Call} {ks : List Tree},
    Tree.KidsValid coreProgram rd σ cs ks → ∀ j (d : Tree), j < ks.length →
      (ks.getD j d).name = (cs.getD j noCall).f ∧
      ((cs.getD j noCall).taken = true →
        (ks.getD j d).Valid coreProgram rd ((cs.getD j noCall).args.map σ) ((cs.getD j noCall).rets.map σ)) ∧
      ((cs.getD j noCall).taken = false → ∃ g σ', ks.getD j d = .phantom g σ')
  | c :: cs, k :: ks, ⟨hn, hc, _⟩, 0, _, _ => by
    simp only [List.getD_cons_zero]
    refine ⟨hn, fun ht => by rw [ite_eq_left ht] at hc; exact hc, fun ht => ?_⟩
    rw [ite_eq_right (by simp [ht])] at hc
    exact hc.1
  | _ :: _, _ :: _, ⟨_, _, h⟩, j + 1, d, hj => by
    simpa using kidsValid_getD h j d (by simpa using hj)
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim

theorem kidsValid_length {rd : Reader} {σ : Val} : ∀ {cs : List Call} {ks : List Tree},
    Tree.KidsValid coreProgram rd σ cs ks → cs.length = ks.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [kidsValid_length h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem callsMatch_getD {σ : Val} : ∀ {cs : List Call} {ks : List KidD} {prev outs : List (List E × Main.Layout)},
    CallsMatch σ cs (kidsAt ks prev outs) outs → ∀ j, j < cs.length →
      (cs.getD j noCall).f = (kidAt ks prev outs j).f ∧
      (cs.getD j noCall).taken = (kidAt ks prev outs j).taken ∧
      ((kidAt ks prev outs j).taken = true → (cs.getD j noCall).rets.map σ = (outs.getD j ([], [])).1)
  | _ :: _, _ :: _, _, _ :: _, ⟨hf, hct, hcar, _⟩, 0, _ => by
    simp only [List.getD_cons_zero, kidAt_zero]
    exact ⟨hf, hct, fun ht => (hcar ht).2⟩
  | _ :: _, k :: ks, prev, o :: os, ⟨_, _, _, h⟩, j + 1, hj => by
    simp only [List.getD_cons_succ, kidAt_succ]
    exact callsMatch_getD h j (by simpa using hj)
  | [], _, _, _, _, _, hj => by simp at hj
  | _ :: _, [], _, _, h, _, _ => by simp [kidsAt, CallsMatch] at h
  | _ :: _, _ :: _, _, [], h, _, _ => by simp [kidsAt, CallsMatch] at h

/-- A named callee's predicate gives its own. -/
theorem namedP_getD {ns : List FnId} {Bs : List ℕ} : ∀ {Ps : List (Tree → Prop)} {j : ℕ} {t : Tree},
    (namedP fs ns Bs Ps).getD j (fun _ => True) t → j < (namedP fs ns Bs Ps).length →
      (Ps.getD j fun _ => True) t := by
  induction ns generalizing Bs with
  | nil => intro Ps j t _ hj; simp [namedP] at hj
  | cons n ns ih =>
    intro Ps j t h hj
    match Bs, Ps, j with
    | [], _, _ => simp [namedP] at hj
    | _ :: _, [], _ => simp [namedP] at hj
    | b :: Bs, P :: Ps, 0 => exact (by simpa [namedP] using h : _ ∧ P t).2
    | b :: Bs, P :: Ps, j + 1 =>
      simpa using ih (Bs := Bs) (by simpa [namedP] using h) (by simpa [namedP] using hj)

/-! ## The node -/

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`verify_tables`' words**: the caller's, the own buffers', and the GKR leaves where `verify_bus_gkr` returned
them. -/
theorem kid9_lin_leaves (hbl : bytecode.length = 2 ^ 23) (b : ℕ) {sqE : ℕ} {Lin : Main.Layout}
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (tk : ℕ → E) (pv : List (List E × Main.Layout)) :
    ∀ q ∈ ((S.kids (bases b (vsSizes)) sqE tk (S.honQ (bases b (vsSizes)) sqE tk)).getD 9 noKid pv).Lin,
      SubOf Lin q ∨ SubOf (bufL b (vsSizes) S.ownW) q ∨ q = (S.leavesB pv, S.rG.2.2) := by
  set bs := bases b (vsSizes)
  have own : ∀ i < 18, SubOf (bufL b (vsSizes) S.ownW) (vb bs i, S.ownW.getD i []) :=
    fun i hi ↦ S.sub_own b hi
  obtain ⟨-, hcur, -, -⟩ := S.H_run hbl
  intro q hq
  simp only [ChildSegs.kids, ChildSegs.honQ, List.getD_cons_succ, List.getD_cons_zero,
    Tables.VtHonest.linL, ChildSegs.vtB, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Tables.VtHonest.curW, ← hcur]; exact Or.inr (Or.inl (S.sub_xsT b hbl))
  · exact Or.inr (Or.inl (own 5 (by norm_num)))
  · rw [S.dimsW_eq hbl]; exact Or.inr (Or.inl (own 3 (by norm_num)))
  · exact Or.inr (Or.inl (own 2 (by norm_num)))
  · exact Or.inl (subOf_expTableWordsW hexp)
  · exact Or.inr (Or.inl (own 8 (by norm_num)))
  · exact Or.inr (Or.inl (own 0 (by norm_num)))
  · exact Or.inr (Or.inl (own 9 (by norm_num)))
  · exact Or.inr (Or.inl (own 10 (by norm_num)))
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (own 11 (by norm_num)))

/-- `verify_sub`'s callees on an honest child at the frame pointer `fp`. -/
noncomputable abbrev vsK (fs : FnId → ℕ) (sqE fp : ℕ) : List KidD :=
  S.kids (bases (fp + fs fn_idx% «verify_sub») (vsSizes)) sqE S.tkH
    (S.honQ (bases (fp + fs fn_idx% «verify_sub») (vsSizes)) sqE S.tkH)

/-- **`verify_sub`'s node reads in its words or off its token cells**: placed at `fp`, its callees `vsK` returning
`outs`, its own loads in its words or own buffers, its callees covered, their trees satisfying `vsPsRKP` at
`outs`. -/
theorem vs_plainIn (hbl : bytecode.length = 2 ^ 23) (hfit : ∀ t : Tree, t.Every (RunsFitAt coreProgram fs cert))
    {sqE outE : ℕ} {Lin : Main.Layout} (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    {W : VsWordsOs fs} {Bvk : ℕ} {Pcp Pvt Pos : Reader → Tree → Prop} {fp : ℕ}
    {outs : List (List E × Main.Layout)} (hlen : outs.length = 15)
    (ho : OutsOk (kidsAt (S.vsK fs sqE fp) [] outs) outs) {rd : Reader} {σ : Val} {ks : List Tree}
    {rets : List E} (hcm : CallsMatch σ (flatCalls vsCPre σ) (kidsAt (S.vsK fs sqE fp) [] outs) outs)
    (hdo : ∀ s ∈ vsCPre, DispOk σ s)
    (hld : ∀ q ∈ vsCPre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
      (RegionL Lin i ∨ RegionL (bufL (fp + fs fn_idx% «verify_sub») (vsSizes) S.ownW) i))
    (hv : (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).Valid coreProgram rd (vsArgs iv c sqE outE) rets)
    (hb : (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).BufsOk coreProgram)
    (hp : (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).Placed coreProgram fs cert
      (fp, fp + (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).block fs coreProgram.loop))
    (htot : (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).total fs ≤ 2 ^ 64 - 1)
    (hkc : ∀ k ∈ ks, k.TokCover coreProgram guestTk)
    (hF : Budget.FlatShape coreProgram fn_idx% «verify_sub» (namedP fs (vsNames S.μs S.rate (S.d - 20))
      (vsBsAt W Bvk S.μs S.rate) (predsAt rd (vsPsRKP W Pcp Pvt Pos S.vsIO (S.vsK fs sqE fp)) [] outs))
      (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks)) :
    (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).PlainIn coreProgram guestTk (RegionL Lin) := by
  -- the node's path and its calls
  have hw0 : walk σ (fn% «verify_sub»).body = .ret (vsCPre.flatMap (flEvs σ)) [] := by
    rw [vs_body, vsT_splitPre]; exact walk_flat σ [] vsCPre vs_cflat hdo
  have hev := Memory.events_node (P := coreProgram) (σ := σ) (bufs := vsSizes) (kids := ks) find_vs hw0
  have hcalls : calls (vsCPre.flatMap (flEvs σ)) = flatCalls vsCPre σ := (flat_parts σ vsCPre vs_cflat).2.2.2.1
  have hatoms : ∀ a, Ev.atom a ∈ vsCPre.flatMap (flEvs σ) → vsNoTokB a = true := by
    have h := walk_atomsAll (σ := σ) vs_noTokAtoms
    rw [hw0] at h
    exact h
  have hn : ∀ e ∈ (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).events coreProgram,
      NoTokLoad (guestTk fn_idx% «verify_sub») e := by
    rw [hev]
    intro e he
    cases e with
    | atom a =>
      cases a with
      | load x q off => simpa [vsNoTokB, NoTokLoad] using hatoms _ he
      | _ => trivial
    | _ => trivial
  have hkv : Tree.KidsValid coreProgram rd σ (flatCalls vsCPre σ) ks := by
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := id hv
    rw [find_vs, Option.some.injEq] at hf
    subst hf
    rw [hw0] at hw
    obtain ⟨rfl, rfl⟩ := Out.ret.inj hw
    rwa [hcalls] at hk
  have hKT : KidsT (flatCalls vsCPre σ) (namedP fs (vsNames S.μs S.rate (S.d - 20)) (vsBsAt W Bvk S.μs S.rate)
      (predsAt rd (vsPsRKP W Pcp Pvt Pos S.vsIO (S.vsK fs sqE fp)) [] outs)) ks := by
    obtain ⟨σ', bufs', ks', e, hwF⟩ := hF
    cases e
    have h := (hwF _ _ _ find_vs hw0).2
    rwa [hcalls] at h
  have hcs : (flatCalls vsCPre σ).length = 15 := by
    rw [callsMatch_length hcm, kidsAt_length _ _ _ (by rw [hlen, ChildSegs.kids_length]), ChildSegs.kids_length]
  have hks : ks.length = 15 := (kidsValid_length hkv).symm.trans hcs
  have hTs : (namedP fs (vsNames S.μs S.rate (S.d - 20)) (vsBsAt W Bvk S.μs S.rate)
      (predsAt rd (vsPsRKP W Pcp Pvt Pos S.vsIO (S.vsK fs sqE fp)) [] outs)).length = 15 :=
    namedP_length (by simp [vsNames]) (by simp [vsBsAt, vsBsWith])
      (by rw [predsAt_length, vsPsRKP_length, hlen]; rfl)
  -- the placement
  have hblk : (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).block fs coreProgram.loop =
      fs fn_idx% «verify_sub» := by
    rw [block_node, nodeBlock, vs_not_loop]; simp
  have htot' : (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).total fs ≤
      2 ^ 64 - 1 + (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).block fs coreProgram.loop := by omega
  have hW : ∀ i, InReg ((Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).sz fs coreProgram.loop)
      (fp, fp + (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).block fs coreProgram.loop) i →
      fp ≤ i ∧ i < fp + (2 ^ 64 - 1) := fun i hi => inReg_win htot hi
  -- a callee's data cell off its own token cells is the node's, off the node's
  set C : ℕ → Prop := fun i => (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).DataAddrs coreProgram
    (addressOfIndex i) ∧ (true, addressOfIndex i) ∉ (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).accs
      coreProgram guestTk with hC
  have hoff : ∀ k ∈ ks, ∀ i, k.DataAddrs coreProgram (addressOfIndex i) →
      (true, addressOfIndex i) ∉ k.accs coreProgram guestTk → C i :=
    fun k hk i hA hnt => dataOff_kid_win hv hb hp le_rfl htot' hW (hfit _) hn hkc hk hA hnt
  set d : Tree := .phantom 0 fun _ => 0
  have hmem : ∀ j < 15, ks.getD j d ∈ ks := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  -- an entered callee: valid at its results, of its name, its predicate
  have hkid : ∀ j < 15, (kidAt (S.vsK fs sqE fp) [] outs j).taken = true →
      (ks.getD j d).Valid coreProgram rd (((flatCalls vsCPre σ).getD j noCall).args.map σ)
        (outs.getD j ([], [])).1 ∧ (ks.getD j d).name = (kidAt (S.vsK fs sqE fp) [] outs j).f ∧
      ((vsPsRKP W Pcp Pvt Pos S.vsIO (S.vsK fs sqE fp)).getD j fun _ _ _ => True) (outs.take j) rd (ks.getD j d) ∧
      ∀ i, RegionL (outs.getD j ([], [])).2 i → (ks.getD j d).DataAddrs coreProgram (addressOfIndex i) := by
    intro j hj ht
    obtain ⟨hcf, hct, hcr⟩ := callsMatch_getD hcm j (by omega)
    obtain ⟨hnm, hval, -⟩ := kidsValid_getD hkv j d (by omega)
    have hct' : ((flatCalls vsCPre σ).getD j noCall).taken = true := hct.trans ht
    have hT := namedP_getD (kidsT_getD hKT j d (by omega) (by omega) (by omega) hct') (by omega)
    obtain ⟨hP, hD⟩ := predsAt_getD rd _ [] outs j (by rw [vsPsRKP_length]; omega) (by omega) _ hT
    rw [List.nil_append] at hP
    exact ⟨by rw [← hcr ht]; exact hval hct', hnm.trans hcf, hP, hD⟩
  -- the buffers callees hand on: `certify_placement`'s, `verify_bus_gkr`'s leaves, `open_stacked`'s points
  have hC3 : ∀ i, RegionL (outs.getD 3 ([], [])).2 i → C i := by
    obtain ⟨hv3, hn3, -, hD3⟩ := hkid 3 (by norm_num) rfl
    have hacc := vs_accs_plain hv3 (f := fn_idx% «certify_placement») (by simp [vsPlainFns]) hn3
    exact fun i hi => hoff _ (hmem 3 (by norm_num)) i (hD3 i hi) (by rw [hacc]; exact List.not_mem_nil)
  have hC8 : ∀ i, S.leavesB (outs.take 9) ≤ i → i < S.leavesB (outs.take 9) + 3 → C i := by
    obtain ⟨hv8, -, hP8, hD8⟩ := hkid 8 (by norm_num) rfl
    rw [vsPsRKP_getD _ _ _ _ _ _ (by norm_num)] at hP8
    have hX : RetsOff rd [2] 3 (ks.getD 8 d) := hP8.2.2
    have h8 := outsOk_at ho 8 (by simp [ChildSegs.kids_length]) (by omega) rfl
    rw [vs_kidsAt_getD] at h8
    obtain ⟨e, he, hm⟩ := h8
    have hL : (outs.take 9).getD 8 ([], []) = outs.getD 8 ([], []) := vs_take_getD _ (by norm_num) _
    have hlb : (outs.getD 8 ([], [])).1.getD 2 0 = ptr (S.leavesB (outs.take 9)) ∧
        (S.leavesB (outs.take 9), S.rG.2.2) ∈ (outs.getD 8 ([], [])).2 := by
      have hex : ∃ b', (ChildSegs.gkRes (outs.take 9)).1.getD 2 0 = ptr b' ∧
          (b', S.rG.2.2) ∈ (ChildSegs.gkRes (outs.take 9)).2 :=
        ⟨e, show ((outs.take 9).getD 8 ([], [])).1.getD 2 0 = _ by rw [hL, he]; rfl,
          show (e, S.rG.2.2) ∈ ((outs.take 9).getD 8 ([], [])).2 by rw [hL]; exact hm⟩
      unfold ChildSegs.leavesB
      split
      · rename_i h'
        have h'' : ((outs.take 9).getD 8 ([], [])).1.getD 2 0 = ptr (Classical.choose h') ∧
            (Classical.choose h', S.rG.2.2) ∈ ((outs.take 9).getD 8 ([], [])).2 := Classical.choose_spec h'
        rw [hL] at h''
        exact h''
      · exact absurd hex ‹_›
    have h3 := (S.gkr_inv hbl).2.2.2
    intro i h1 h2
    have hnt := hX _ _ hv8 2 (by simp) _ hlb.1 (i - S.leavesB (outs.take 9)) (by omega)
    rw [show S.leavesB (outs.take 9) + (i - S.leavesB (outs.take 9)) = i by omega] at hnt
    exact hoff _ (hmem 8 (by norm_num)) i (hD8 i ⟨_, hlb.2, h1, by rw [h3]; exact h2⟩) hnt
  have hC13 : ∀ i, RegionL (outs.getD 13 ([], [])).2 i → C i := by
    obtain ⟨hv13, -, hP13, hD13⟩ := hkid 13 (by norm_num) rfl
    rw [vsPsRKP_getD _ _ _ _ _ _ (by norm_num)] at hP13
    have hX : RetsOff rd [1, 2] Whir.pointCap (ks.getD 13 d) := hP13.2.2
    have h13 := outsOk_at ho 13 (by simp [ChildSegs.kids_length]) (by omega) rfl
    rw [vs_kidsAt_getD] at h13
    obtain ⟨b0, b1, hr, hLo⟩ := h13
    have hμ : S.μs ≤ 30 := S.hmu30
    have hwl := S.w_point_length
    intro i hi
    obtain ⟨q, hq, h1, h2⟩ := hi
    have hD := hD13 i ⟨q, hq, h1, h2⟩
    rw [hLo] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp only [List.length_append, List.length_replicate, hwl] at h2
      have hnt := hX _ _ hv13 1 (by simp) b0 (by rw [hr]; rfl) (i - b0) (by unfold Whir.pointCap at h2 ⊢; omega)
      rw [show b0 + (i - b0) = i by omega] at hnt
      exact hoff _ (hmem 13 (by norm_num)) i hD hnt
    · simp only [List.length_append, List.length_replicate, List.length_map, hwl] at h2
      have hnt := hX _ _ hv13 2 (by simp) b1 (by rw [hr]; rfl) (i - b1) (by unfold Whir.pointCap at h2 ⊢; omega)
      rw [show b1 + (i - b1) = i by omega] at hnt
      exact hoff _ (hmem 13 (by norm_num)) i hD hnt
  -- the node's region, own data and those buffers
  set X : ℕ → Prop := fun i => RegionL Lin i ∨ C i ∨ ownData cert fp
    (fp + (Memory.Tree.node fn_idx% «verify_sub» σ (vsSizes) ks).block fs coreProgram.loop) fn_idx% «verify_sub»
      (vsSizes) (vsCPre.flatMap (flEvs σ)) i with hXdef
  have hown : ∀ i, RegionL (bufL (fp + fs fn_idx% «verify_sub») (vsSizes) S.ownW) i → X i :=
    fun i h => Or.inr (Or.inr (Or.inl (by rw [hblk]; exact bufL_region _ _ _ (S.ownW_fits hbl hst) i h)))
  have hreg : ∀ j < 15, ∀ i, RegionL ((S.vsK fs sqE fp).getD j noKid (outs.take j)).Lin i → X i := by
    intro j hj i ⟨q, hq, h1, h2⟩
    have lin : SubOf Lin q → X i := fun h => Or.inl (subOf_region h h1 h2)
    have own : SubOf (bufL (fp + fs fn_idx% «verify_sub») (vsSizes) S.ownW) q → X i :=
      fun h => hown i (subOf_region h h1 h2)
    by_cases h9 : j = 9
    · subst h9
      rcases S.kid9_lin_leaves hbl _ hexp S.tkH (outs.take 9) q hq with h | h | rfl
      · exact lin h
      · exact own h
      · exact Or.inr (Or.inl (hC8 i h1 (by rw [(S.gkr_inv hbl).2.2.2] at h2; exact h2)))
    by_cases h14 : j = 14
    · subst h14
      rcases kid14_lin_sub hbl S _ hexp S.tkH (outs.take 14) q hq with h | h | h | h
      · exact lin h
      · exact own h
      · rw [vs_take_getD _ (by norm_num : 3 < 14)] at h
        exact Or.inr (Or.inl (hC3 i ⟨q, h, h1, h2⟩))
      · rw [vs_take_getD _ (by norm_num : 13 < 14)] at h
        exact Or.inr (Or.inl (hC13 i ⟨q, h, h1, h2⟩))
    rcases kid_lin_sub hbl S _ hexp S.tkH hj h9 h14 (outs.take j) q hq with h | h
    · exact lin h
    · exact own h
  -- each callee reads there
  have hkids : ∀ k ∈ ks, k.PlainIn coreProgram guestTk X := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
    have hj15 : j < 15 := by omega
    rw [← List.getD_eq_getElem ks d hj]
    by_cases ht : (kidAt (S.vsK fs sqE fp) [] outs j).taken = true
    · obtain ⟨-, -, hP, -⟩ := hkid j hj15 ht
      rw [vsPsRKP_getD _ _ _ _ _ _ hj15] at hP
      exact hP.2.1.mono (hreg j hj15)
    · have hct := (callsMatch_getD hcm j (by omega)).2.1
      obtain ⟨-, -, hph⟩ := kidsValid_getD hkv j d (by omega)
      obtain ⟨g, σ', e⟩ := hph (by rw [hct]; simpa using ht)
      rw [e]
      exact plainAt_phantom.plainIn
  -- the node's own reads
  have hp' := hp
  rw [placed_node, hev] at hp'
  have hsh := plainShapedAll guestTk rd _ _ _ hv
  rw [Tree.every_node, Memory.events_node (bufs := []) (kids := []) find_vs hw0] at hsh
  have hQ := hintsQ_of_closed (rd := rd) coreProgram_hintsClosed X _ _ hv hb hp
    (vs_hintsS List.mem_cons_self)
  rw [hintsQ_node, hev] at hQ
  have hload : ∀ A ∈ loadAddrs σ (vsCPre.flatMap (flEvs σ)), ∃ i, A = addressOfIndex i ∧ X i := by
    intro A hA
    rw [(flat_parts σ vsCPre vs_cflat).2.2.2.2] at hA
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
    obtain ⟨i, hi, h | h⟩ := hld q (filterMap_of_loadsEv vs_notIte hq)
    · exact ⟨i, hi, Or.inl h⟩
    · exact ⟨i, hi, hown i h⟩
  have hreads := own_plain_loc (X := X) hp'.1 hsh.1 hload
    (fun A hA => (hQ.1 A hA).imp_right fun ⟨i, e, h⟩ => ⟨i, e, h.elim (fun h => Or.inr (Or.inr h)) id⟩)
    (fun i h => Or.inr (Or.inr h))
  refine plainIn_node_win (a := fp) (C := C) hv hb hp le_rfl htot' hW (hfit _) hn hkc (fun i h => h)
    (by rw [hev]; exact hreads) (fun k q hx _ _ _ _ _ => ⟨X, hkids k (List.of_mem_zip hx).1, ?_⟩)
  rw [hev]
  exact fun i h => h

end ChildSegs

theorem vsPsRK_length (W : VsWordsOs fs) (Pcp Pvt Pos : Reader → Tree → Prop) {bytecode : List K} {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) : (vsPsRK W Pcp Pvt Pos S.vsIO).length = 15 := by
  simp [vsPsRK, vsPsRE, vsPsR, ChildSegs.vsIO]

/-! ## `verify_sub` -/

/-- **`verify_sub` is complete on an honest child within its own bound, exact at every node, decorated on its token
accesses, covered by owners, reading in its words or off its token cells**: `verify_sub_completeBTGK` with every
callee reading in its words or off its token cells (`VsKidKP`, `verify_tables`' and `open_stacked`'s with that
conjunct, `open_stacked`'s point buffers off its token cells), every run fitting its frame. -/
theorem verify_sub_completeBTGKP {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) (W : VsWordsOs fs)
    {Bvk κ : ℕ} (hκ : 16 ≤ κ) (hfit : ∀ t : Tree, t.Every (RunsFitAt coreProgram fs cert))
    (hvbg : VsKidKP fs cert κ 8 fn_idx% «verify_bus_gkr» (Tables.vbgMax fs W.vbg) (fun rd t => RetsOff rd [2] 3 t))
    (hvsh : VsKidKP fs cert κ 10 fn_idx% «verify_shift» W.Bsh (fun _ _ => True))
    (hvk : VsKidKP fs cert κ 11 fn_idx% «verify_keccak» Bvk (fun _ _ => True))
    {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin)
    {Pcp Pvt Pos : Reader → Tree → Prop}
    (hcp : ∀ e1 e2, CompleteAtDTBR fs cert κ fn_idx% «certify_placement» (Tables.cpLin S.logMem S.hs e1 e2)
      [ptr e1, ptr e2] (Tables.cpOut S.logMem S.hs) Pcp (fs fn_idx% «certify_placement» + Tables.cpSizes.sum))
    (hvt : ∀ bs pv, CompleteAtDTBR fs cert κ fn_idx% «verify_tables» ((S.honQ bs sqE S.tkH).vt pv).Lin
      ((S.honQ bs sqE S.tkH).vt pv).args ((S.honQ bs sqE S.tkH).vt pv).Out
      (fun rd t ↦ ((((∀ op, Budget.WeighsLe coreProgram (W.ωv op) (vtWB W.toVsWords op) t) ∧ Pvt rd t) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KSlot (fun ins outs => ins 0 = S.H.S ∧ outs 0 = S.H.S') t) ∧
        t.PlainIn coreProgram guestTk (RegionL ((S.honQ bs sqE S.tkH).vt pv).Lin))
      (Tables.vtMax fs W.vt))
    (hos : ∀ bs pv, CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.honQ bs sqE S.tkH).os pv).Lin
      ((S.honQ bs sqE S.tkH).os pv).args ((S.honQ bs sqE S.tkH).os pv).Out
      (fun rd t => ((Pos rd t ∧ t.Every (ExactAt coreProgram rd)) ∧ KSlot (fun ins _ => ins 1 = S.s7.perm) t) ∧
        t.PlainIn coreProgram guestTk (RegionL ((S.honQ bs sqE S.tkH).os pv).Lin) ∧
        RetsOff rd [1, 2] Whir.pointCap t)
      (osBosAt fs W.Bnd S.μs))
    (hPos : ∀ rd t, Pos rd t → OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t)
    (hterm : ∀ bs pv, ((S.honQ bs sqE S.tkH).term pv).taken = true →
      CompleteAtDTBR fs cert κ ((S.honQ bs sqE S.tkH).term pv).f
        ((S.honQ bs sqE S.tkH).term pv).Lin ((S.honQ bs sqE S.tkH).term pv).args
        ((S.honQ bs sqE S.tkH).term pv).Out
        (fun rd t ↦ (∀ op, Budget.WeighsLe coreProgram (W.ωv op) (termWB W.toVsWords op) t) ∧
          t.Every (ExactAt coreProgram rd))
        (termBound fs W.Beqc W.K15 W.Bcs W.Brs))
    (hB : vsBoundAt W Bvk S.μs S.rate ≤ 2 ^ 64 - 1) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE) (Returns [])
      (fun rd t ↦ (((vsTsAny fs W Bvk S.μs S.rate t ∧ ∃ σ ks, t = .node fn_idx% «verify_sub» σ (vsSizes) ks ∧
        vsQn S sqE outE rd σ ∧ ∀ k ∈ ks, (∃ a r, k.Valid coreProgram rd a r) → VsKidQ Pcp Pvt Pos rd k) ∧
        t.Every (ExactAt coreProgram rd)) ∧ Main.KO t) ∧ t.PlainIn coreProgram guestTk (RegionL Lin))
      (vsBoundAt W Bvk S.μs S.rate) := by
  have hd := S.d_bounds hbl
  obtain ⟨hkr, hkm, hσ⟩ := vs_obligations hbl S fs (κ := κ) (by omega) hexp hout (vs_callsMatch hbl S hexp)
  have hl : (vsNames S.μs S.rate (S.d - 20)).length = (vsBsAt W Bvk S.μs S.rate).length ∧
      (vsNames S.μs S.rate (S.d - 20)).length = (vsPsRE W Pcp Pvt Pos).length ∧
      (vsPsRE W Pcp Pvt Pos).length = S.vsIO.length :=
    ⟨by simp [vsNames, vsBsAt, vsBsWith], by simp [vsNames, vsPsRE, vsPsR], by simp [vsPsRE, vsPsR, ChildSegs.vsIO]⟩
  have hBd : fs fn_idx% «verify_sub» + (vsSizes).sum + (vsBsAt W Bvk S.μs S.rate).sum ≤
      vsBoundAt W Bvk S.μs S.rate := by
    simp only [vsSizes, List.sum_cons, List.sum_nil, vsBoundAt, vsOwnBufs, ChildSegs.μs]; omega
  refine CompleteAtDTBR.mono ?_ hBd fun _ _ h => h
  refine completeAt_flatDepRBPRV (fs := fs) (cert := cert) find_vs vs_not_loop κ Lin _ []
    (vs_body.trans vsT_splitPre) vs_cflat vs_caddrs vs_notIte (vsSizes) (fun _ ↦ S.ownW)
    (fun _ ↦ S.ownW_fits hbl hst) (S.vsK fs sqE) (vsNames S.μs S.rate (S.d - 20)) (vsBsAt W Bvk S.μs S.rate)
    (fun fp ↦ vsPsRKP W Pcp Pvt Pos S.vsIO (S.vsK fs sqE fp))
    (fun fp _ rd σ ↦ ((vsQn S sqE outE rd σ ∧
      allocs σ ((Memory.Tree.node fn_idx% «verify_sub» σ [] []).events coreProgram) = vsSizes ∧
      ∀ a ∈ vsSPg1 ++ vsSPg2, a.Exact rd σ) ∧ ∀ s ∈ vsCPre, DispOk σ s) ∧
      ∀ q ∈ vsCPre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL Lin i ∨ RegionL (bufL (fp + fs fn_idx% «verify_sub») (vsSizes) S.ownW) i))
    (fun _ ↦ vs_names S _ sqE S.tkH)
    (fun _ ↦ vs_kidsDepBPRKP hbl S hκ W hvbg hvsh hvk _ sqE S.tkH (hcp _ _) (hvt _) (hos _) (hterm _))
    hkr hkm (fun fp outs hlen ho rd hlow hB' hL hLo => ?_) ?_
  · obtain ⟨σ, e, h⟩ := hσ fp outs hlen ho rd hlow hB' hL hLo
    have O := vs_outs S _ sqE S.tkH _ outs (by rw [hlen]; rfl) (S.honQ_vt hbl _ sqE S.tkH) ho
    obtain ⟨D⟩ := vs_sig hbl S (fp + fs fn_idx% «verify_sub») sqE outE hexp hout O (by omega) hlow hB' hL
    exact ⟨σ, ⟨⟨⟨⟨_, outs, e, hB', O.o11⟩, vs_allocs_events h.2.1 h.2.2.2.1, by rw [e]; exact vs_sites_exactD D⟩,
      h.2.1⟩, by rw [e]; exact vs_loads hbl S _ sqE outE hexp hout O hB' D⟩, h⟩
  · intro fp outs rd σ ks hlen ho hQ _ hcm hv hbo hp htot _ hF
    have hF0 := flatShape_mono hF (namedP_mono _ _ _ _
      (predsAt_imp (Qs := vsPsRK W Pcp Pvt Pos S.vsIO) rd _ [] outs
      (by rw [vsPsRKP_length, vsPsRK_length W Pcp Pvt Pos S]) (by rw [vsPsRKP_length, hlen]; rfl)
      fun j hj pv t ht => by
        rw [vsPsRKP_getD _ _ _ _ _ _ (by rwa [vsPsRKP_length] at hj)] at ht
        exact ht.1))
    obtain ⟨hK1, hK2⟩ := namedP_zipK (fs := fs) (rd := rd) _ _ _ _ hl.1 hl.2.1 hl.2.2
    have hE := vs_nodeE hbl W S hPos hv hbo (flatShape_mono hF0 hK2) ⟨σ, _, ks, rfl, hQ.1.1⟩
    obtain ⟨b, outs', hσe, hBm, h11⟩ := hQ.1.1.1
    obtain ⟨σ', bufs', ks', e, hw⟩ := hF0
    cases e
    obtain ⟨fn, hf, -, es, vs, hwk, -, -, hkv⟩ := id hv
    have hK := (hw fn es vs hf hwk).2
    have hcf := calls_of_walk_flat find_vs (vs_body.trans vsT_splitPre) vs_cflat hQ.1.2 fn es vs hf hwk
    rw [hcf] at hK hkv
    have hKS := kidsT_mono' _ _ _ _ hK1 hK
    have htot' := htot.trans (hBd.trans hB)
    have hko := S.vs_ko hbl hBm h11 hσe hQ.1.2 hv hbo hp (le_refl _) (by omega) hKS
    have hlen' : outs.length = 15 := hlen.trans (ChildSegs.kids_length _ _ _ _ _)
    have hkc : ∀ k ∈ ks, k.TokCover coreProgram guestTk :=
      Main.kidsT_all (X := fun t => t.TokCover coreProgram guestTk) (fun g σ' => by rw [Tree.TokCover]; trivial)
        hkv (by rw [List.length_map, show (flatCalls vsCPre σ).length = _ from callsMatch_length hcm,
          kidsAt_length _ _ _ hlen, ChildSegs.kids_length]; rfl)
        hKS fun T hT t ht => by
          obtain ⟨IO, -, rfl⟩ := List.mem_map.mp hT
          exact ht.2
    exact ⟨⟨hE, hko⟩, S.vs_plainIn hbl hfit hexp hst hlen' ho hcm hQ.1.2 hQ.2 hv hbo hp htot' hkc hF⟩

end
end LeanVM.Guest.B1.VerifySub
