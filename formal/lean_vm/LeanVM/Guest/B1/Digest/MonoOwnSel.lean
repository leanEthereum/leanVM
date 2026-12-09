/-
  LeanVM.Guest.B1.Digest.MonoOwnSel

  `child_claim_list_mono`'s runs, statically: their first frame's walk and message, their token accesses, the
  records they name, and where their pops come from.
-/

module

public import LeanVM.Guest.B1.Digest.MonoOwnLast
public import LeanVM.Guest.B1.Digest.ClaimOwnChNode
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono

/-!
# The gap walk's runs

A run whose witness hints all come before its first call (`witSplit`) pops its own hints, then its callees' in turn
(`splice_witSplit`). `mbo_sel0`, `mbo_sel1`, `mbo_sel2`: what each of `child_claim_list_mono`'s three runs reads,
walks, hashes, stores and returns, decided. `mbo_knode`: its kinds as `KNode.of_paths` needs them.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## Pops of a run -/

/-- A statement setting up no call. -/
def callFreeS : Stmt → Bool
  | .atom _ => true
  | .ite _ z n => z.isEmpty && n.isEmpty
  | _ => false

/-- A statement with no witness hint. -/
def noWitStmt : Stmt → Bool
  | .atom a => (atomWit a).isEmpty
  | _ => true

/-- The statements before a run's first call. -/
def witSplit (l : List Stmt) : ℕ := l.findIdx fun s => !callFreeS s

/-- A run whose witness hints all come before its first call. -/
def witsFirst (l : List Stmt) : Bool :=
  (l.take (witSplit l)).all callFreeS && (l.drop (witSplit l)).all noWitStmt

variable {rd : Reader} {σ : Val}

theorem callFree_parts : ∀ l : List Stmt, l.all callFreeS = true →
    calls (l.flatMap (flEvs σ)) = [] ∧ evPops rd σ (l.flatMap (flEvs σ)) = (atomsIn l).flatMap (Atom.pops rd σ)
  | [], _ => by simp [calls, evPops, atomsIn]
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := callFree_parts l h.2
    rw [List.flatMap_cons]
    cases s with
    | atom a =>
      have he : flEvs σ (.atom a) = [.atom a] := rfl
      rw [he]
      refine ⟨by rw [List.singleton_append, calls_atom, h1], ?_⟩
      rw [evPops_append, h2]
      simp [evPops, Ev.pops, atomsIn]
    | ite c z n =>
      simp only [callFreeS, Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h
      have he : flEvs σ (.ite c [] []) = [.inK c] := by simp [flEvs, atomsOf]
      rw [he]
      refine ⟨by rw [List.singleton_append, calls_inK, h1], ?_⟩
      rw [evPops_append, h2]
      simp [evPops, Ev.pops, atomsIn]
    | _ => simp [callFreeS] at h

theorem noWit_pops : ∀ l : List Stmt, l.all sFlat = true → l.all noWitStmt = true →
    ∀ e ∈ l.flatMap (flEvs σ), Ev.pops rd σ e = []
  | [], _, _, e, he => by simp at he
  | s :: l, hf, hw, e, he => by
    simp only [List.all_cons, Bool.and_eq_true] at hf hw
    rw [List.flatMap_cons, List.mem_append] at he
    rcases he with he | he
    · cases s with
      | atom a =>
        have : e = .atom a := by simpa [flEvs, Main.slEvs] using he
        subst this
        simp only [noWitStmt, List.isEmpty_iff] at hw
        rw [Ev.pops, atom_pops, hw.1]; rfl
      | call => simp [flEvs, Main.slEvs] at he; subst he; rfl
      | callIf c g args =>
        simp only [flEvs, Main.slEvs, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | he
        · rfl
        · split at he <;> (subst he; rfl)
      | dispatch => simp [flEvs] at he; subst he; rfl
      | ite c z n =>
        simp only [sFlat, Bool.and_eq_true, List.isEmpty_iff] at hf
        obtain ⟨⟨rfl, rfl⟩, -⟩ := hf
        have : e = .inK c := by simpa [flEvs, atomsOf] using he
        subst this; rfl
      | match_ => simp [sFlat] at hf
      | ret => simp [sFlat] at hf
    · exact noWit_pops l hf.2 hw.2 e he

theorem splice_noPops : ∀ (es : List Ev) (ks : List (List Pop)), (∀ e ∈ es, Ev.pops rd σ e = []) →
    splice rd σ es ks = (ks.take (calls es).length).flatten
  | [], ks, _ => by simp [splice, calls]
  | e :: es, ks, h => by
    have ih := fun ks => splice_noPops es ks fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have h0 := h e List.mem_cons_self
    cases e with
    | atom a =>
      simp only [Ev.pops] at h0
      rw [splice, h0, List.nil_append, ih, calls_atom]
    | inK c => rw [splice, ih, calls_inK]
    | call g args rets =>
      rw [splice, ih]
      cases ks <;> simp [calls, Ev.call?, List.take_succ_cons]
    | skip g args =>
      rw [splice, ih]
      cases ks <;> simp [calls, Ev.call?, List.take_succ_cons]

/-- **A run whose hints come first pops its own hints, then its callees'.** -/
theorem splice_witSplit {l : List Stmt} (hf : l.all sFlat = true) (hw : witsFirst l = true)
    (ks : List (List Pop)) (hk : (calls (l.flatMap (flEvs σ))).length = ks.length) :
    splice rd σ (l.flatMap (flEvs σ)) ks =
      ((atomsIn (l.take (witSplit l))).flatMap atomWit).map (fun p => (p.1, p.2.words rd σ)) ++ ks.flatten := by
  simp only [witsFirst, Bool.and_eq_true] at hw
  obtain ⟨h1, h2⟩ := callFree_parts (σ := σ) (rd := rd) _ hw.1
  have hfd : (l.drop (witSplit l)).all sFlat = true :=
    List.all_eq_true.mpr fun s hs => List.all_eq_true.mp hf s (List.mem_of_mem_drop hs)
  conv_lhs => rw [← List.take_append_drop (witSplit l) l]
  rw [List.flatMap_append, splice_append_of_calls_nil _ _ h1, h2, flatMap_atom_pops,
    splice_noPops _ _ (noWit_pops _ hfd hw.2)]
  congr 1
  have : calls ((l.drop (witSplit l)).flatMap (flEvs σ)) = calls (l.flatMap (flEvs σ)) := by
    conv_rhs => rw [← List.take_append_drop (witSplit l) l]
    rw [List.flatMap_append, calls_append, h1, List.nil_append]
  rw [this, hk, List.take_length]

/-! ## The runs -/

/-- The first frame's atoms of a run. -/
noncomputable def mbAs (l : List Stmt) : List Atom := atomsIn (l.take (witSplit l))

/-- **A first frame's walk and message**: its `G` gap hints, the slot and entry it stores in the record after
`chain` (from `region`, `entries`, the step constants `kc`, `ke`), its chain's message past the gaps, its token
`tout` stored there, its chain's shape. -/
noncomputable def frameOk (l : List Stmt) (s : ChainSpec) (G cw ew : ℕ) (kc ke cv ev tout : V) : Bool :=
  let as := mbAs l
  let ws := as.flatMap atomWit
  let cp : V := .n (val% «child_claim_list_mono» "region")
  let ep : V := .n (val% «child_claim_list_mono» "entries_ptr")
  let ch : V := .n (val% «child_claim_list_mono» "chain")
  witsFirst l && decide (ws.length = G) &&
    (match covPtr as ws cp G, gapPtr as ws ep G with
      | some cq, some eq => decide (mulBy as cq kc = some cv) && decide (mulBy as eq ke = some ev)
      | _, _ => false) &&
    as.any (isConstAt kc cw 0) && as.any (isConstAt ke ew 0) &&
    loadedAt as cv ch (monoRec + keccakState) && loadedAt as ev ch (monoRec + keccakState + 1) &&
    decide (s.msg.length = claimCells * G) &&
    (List.range (claimCells * G)).all (fun i =>
      msgCellAt as i (s.msg.getD i none) (gapPtr as ws ep (i / claimCells + 1))) &&
    decide (16 * (claimCells * G) = rate * s.nb) && decide (0 < s.nb) && s.spOk &&
    decide (s.outTok (s.nb - 1) = tout) && s.more (s.nb - 1) &&
    decide (sItems (tb mcBits) [] l = .ld true tout ch (monoRec + fsToken) ::
      List.replicate ((l.filterMap Main.Stmt.callS).length + 1) .kid) &&
    decide (tokLoads (tb mcBits) l = [(tout, ch, monoRec + fsToken)])

/-- The walk's slot `lc` and entry `le` loaded from `last`. -/
noncomputable def lastLoadsB (l : List Stmt) (lc le : V) : Bool :=
  loadedAt (atomsIn l) lc (.n (val% «child_claim_list_mono» "last")) keccakState &&
    loadedAt (atomsIn l) le (.n (val% «child_claim_list_mono» "last")) (keccakState + 1)

/-- **A run's records and returns**: `last` (and `mid`) from `chain`, `bigs`, `groups`; the returned digest copied from the last claims' `d0`, `d1`; the branches' conditions
`bigs + 1` and `groups + 1`; its kinds. -/
noncomputable def runOk (l : List Stmt) (d0 d1 : V) : Bool :=
  let as := atomsIn l
  let ch : V := .n (val% «child_claim_list_mono» "chain")
  let bg : V := .n (val% «child_claim_list_mono» "bigs")
  let gr : V := .n (val% «child_claim_list_mono» "groups")
  l.all sFlat && noTokCopy (tb mcBits) l &&
    (monoOf as 40 (.n (val% «child_claim_list_mono» "last"))).isPerm
      (ch :: List.replicate monoRec bg ++ List.replicate monoRec gr) &&
    monoIs as (.n (val% «child_claim_list_mono» "mid")) ch bg monoRec &&
    as.any (isCopyAt (.n (val% «child_claim_list_mono» "s7#0")) (.n 28)) && as.any (isCopyAt (.n 28) d0) &&
    as.any (isCopyAt (.n (val% «child_claim_list_mono» "s7#0[1]")) (.n 29)) && as.any (isCopyAt (.n 29) d1) &&
    as.any (isAddAt mbC bg (.n 22)) && as.any (isConstAt (.n 22) 1 0)

theorem mbo_sel0 : runOk mbSel0 (.n (val% «child_claim_list_mono» "d0@1"))
      (.n (val% «child_claim_list_mono» "d1@1")) = true ∧
    sItems (tb mcBits) [] mbSel0 = [.kid] ∧ tokLoads (tb mcBits) mbSel0 = [] ∧
    (atomsIn mbSel0).flatMap atomWit = [] ∧
    (atomsIn mbSel0).any (isAddAt mbC2 (.n (val% «child_claim_list_mono» "groups")) (.n 24)) = true ∧
    (atomsIn mbSel0).any (isConstAt (.n 24) 1 0) = true := by
  decide +kernel

theorem mbo_sel1 : runOk mbSel1 (.n (val% «child_claim_list_mono» "d0@2"))
      (.n (val% «child_claim_list_mono» "d1@2")) = true ∧
    lastLoadsB mbSel1 (.n (val% «child_claim_list_mono» "s4.e.s0.t.s3#0"))
      (.n (val% «child_claim_list_mono» "s4.e.s0.t.s4#0")) = true ∧
    frameOk mbSel1 (grpSpec (fn% «child_claim_list_mono»)) claimGroup 131072 17179869184 (.n 149) (.n 151)
      (.n 150) (.n 152) (.n 160) = true ∧
    (atomsIn mbSel1).any (isAddAt mbC2 (.n (val% «child_claim_list_mono» "groups")) (.n 24)) = true ∧
    (atomsIn mbSel1).any (isConstAt (.n 24) 1 0) = true := by
  decide +kernel

theorem mbo_sel2 : runOk mbSel2 (.n (val% «child_claim_list_mono» "d0@3"))
      (.n (val% «child_claim_list_mono» "d1@3")) = true ∧
    lastLoadsB mbSel2 (.n (val% «child_claim_list_mono» "s4.t.s4#0"))
      (.n (val% «child_claim_list_mono» "s4.t.s5#0")) = true ∧
    frameOk mbSel2 (bigSpec (fn% «child_claim_list_mono»)) claimBig 83200 4564516864 (.n 1120) (.n 1122)
      (.n 1121) (.n 1123) (.n 1159) = true := by
  decide +kernel

/-- **`child_claim_list_mono`'s kinds**, as `KNode.of_paths` and the decoration's clauses need them. -/
theorem mbo_knode :
    (fn% «child_claim_list_mono»).params.all (fun v => !tb mcBits v) = true ∧
    [V.n (val% «child_claim_list_mono» "s7#0"), .n (val% «child_claim_list_mono» "s7#0[1]")].all
      (fun v => !tb mcBits v) = true ∧
    (pathsKeep (fn% «child_claim_list_mono»).body [([(mbC, false)], bigSpec (fn% «child_claim_list_mono»)),
      ([(mbC, true), (mbC2, false)], grpSpec (fn% «child_claim_list_mono»))]).all
        (fun v => !tb mcBits v && !(Stmt.tmpsList (fn% «child_claim_list_mono»).body).contains v) = true ∧
    (pathsToks [([(mbC, false)], bigSpec (fn% «child_claim_list_mono»)),
      ([(mbC, true), (mbC2, false)], grpSpec (fn% «child_claim_list_mono»))]).all (tb mcBits) = true ∧
    (pathsK (fn% «child_claim_list_mono»).body).all (fun p => p.1.all fun c =>
      !tb mcBits c.1 && !(Stmt.tmpsList (fn% «child_claim_list_mono»).body).contains c.1) = true := by
  decide +kernel

end

end LeanVM.Guest.B1.Digest
