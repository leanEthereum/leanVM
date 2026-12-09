/-
  LeanVM.Guest.B1.Bits.QueryWindowsAt

  `decode_query_windows` complete in the placed form `open_stacked`'s squeeze loop takes: its
  frame's `wins` run holds the honest windows, the caller's words its positions and pointers.
-/

module

import LeanVM.Guest.B1.Bits.QueryWindowsComplete
public import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.Memory.PopsNil
public import LeanVM.Guest.B1.Main.RelAtInE
import LeanVM.Guest.Exact.Free
import LeanVM.Guest.ValRef
import LeanVM.Guest.LitRef
import LeanVM.Guest.Data.ValNames.decode_query_windows__L
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Bits.QueryWindowsHonest
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Value.Bits
import Statement.Verifier.Layout
import LeanVM.Guest.Source

/-!
# `decode_query_windows`, placed (`guests/lean_ethereum.py`)

**The form**: at every frame pointer `fp`, for arguments whose loads lie in a region `R`
(`QwRegs`: `queries` at the positions below `128 / d` and at their pointers from `qWins`, the
window table `tabs` below `256`), on every memory defined below `2^k` where the caller's words
hold the window table, and in the records the word's positions and the pointers
`g^(fp + cert name wins[0])·g^(j·qwN)` into the `wins` run (`qwPtrAt`), a tree of `fs name` words
holds (the word bound: the function is a leaf with no `HeapBuf`), its data holding the run of the
honest windows (`qwRunL`: `qwRunList`, the positions' windows in order, at the certificate's cell
of `wins[0]`).

**The lift**: the honest valuation (`qw_holds`) on the memory; its atoms are of
the kinds `QwEnv.Ok` names, so the walk's loads read the caller's words, its `frameAddr`s are
the run's address and its tails' (the run's cells consecutive in the frame, `RunsConsec`, the
certificates' fact as `Lift.RunsFit` is), and `relAtIn_of_walk` places it.

**Exact** (`QwDecodeAtDE`, `qwDecodeAtDE_of`): the statement, by a tree popping nothing whose every node is exact on
the memory, its windows the executor's of the word (`QwEnv.Ok`'s hint case).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-! ## The form -/

/-- The `wins` run of the honest run at `fp`: the positions' windows at the certificate's cell of
`wins[0]`. -/
def qwRunL (cert : FnId → V → ℕ) (name : FnId) (fp d cd : ℕ) (w : E) : Layout :=
  [(fp + cert name (.n (valf% «decode_query_windows» "wins[0]")), qwRunList d cd w)]

/-- Position `j`'s window pointer at `fp`: the `wins` run's address, shifted to the position's first
window. -/
def qwPtrAt (cert : FnId → V → ℕ) (name : FnId) (fp d cd j : ℕ) : E :=
  ofK (Parameters.addressOfIndex (fp + cert name (.n (valf% «decode_query_windows» "wins[0]")))) * gen ^ (j * qwN d cd)

/-- The loads of `decode_query_windows(word, queries, tabs)` lie in `R`: `queries` at the
positions below `128 / d` and at their pointers from `qWins`, `tabs` below `256`: for each
`(argument, first offset, count)`. -/
def QwRegs (d : ℕ) (args : List E) (R : ℕ → Prop) : Prop :=
  ∀ p ∈ [(1, 0, 128 / d), (1, qWins, 128 / d), (2, 0, 256)], ∀ t < p.2.2,
    ∃ i, (args.getD p.1 0).limb 0 * Parameters.addressOfIndex (p.2.1 + t) =
      Parameters.addressOfIndex i ∧ R i

/-- **`decode_query_windows` complete, placed, by a tree popping nothing, every node exact on the memory**, its loads
in any region `R` holding its arguments' words. -/
def QwDecodeAtDE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (d cd : ℕ) (name : FnId) :
    Prop :=
  ∀ (w queries tabs : E) (Lin : Layout) (R : ℕ → Prop) (fp : ℕ),
    QwRegs d [w, queries, tabs] R →
    (∀ rd, LowDef k rd → MemL rd Lin → WinTabs rd tabs ∧ ∀ j < 128 / d,
      LoadHolds rd queries j (eOfNat (qwPosOf d w j)) ∧
      LoadHolds rd queries (qWins + j) (qwPtrAt cert name fp d cd j)) →
    ∃ Lown : Layout, Within (qwRunL cert name fp d cd w ++ Lown) fp (fs name) ∧
      DisjL (qwRunL cert name fp d cd w ++ Lown) ∧
      ∀ rd, LowDef k rd → MemL rd (qwRunL cert name fp d cd w ++ Lown ++ Lin) →
        RelAtInPE coreProgram fs cert rd (ExactAt coreProgram rd) R
          (RegionL (qwRunL cert name fp d cd w)) fp (fs name) name [w, queries, tabs] [] []

/-- **Every frame run's cells are consecutive**: value `k` of a `frameAddr` run of a function's
body sits `k` cells past the run's first. The certificates' fact (`B2C.FnStatic.run`), as
`Lift.RunsFit` is. -/
def RunsConsec (cert : FnId → V → ℕ) : Prop :=
  ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs,
    Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body →
    ∀ (k : ℕ) (hk : k < (r :: rs).length), cert f (r :: rs)[k] = cert f r + k

/-! ## The walk -/

theorem qw_mem_blockAtoms {a : Atom} : ∀ {ss : List Stmt}, Stmt.atom a ∈ ss → a ∈ Lift.blockAtoms ss
  | [], h => by cases h
  | s :: ss, h => by
    rw [Lift.blockAtoms, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (by simp [Lift.stmtAtoms])
    · exact Or.inr (qw_mem_blockAtoms h)

/-- The body's statements before its `ret`. -/
def qwPre (d cd : ℕ) : List Stmt :=
  [.atom (.frameAddr (.n (valf% «decode_query_windows» "s4#0")) qwRun)] ⧺ (qwPositions d cd 0 (128 / d) lit% qwK0 none).1 ⧺
    (qwRest d 0 (qwRestN d) (qwPositions d cd 0 (128 / d) lit% qwK0 none).2.1
      (qwPositions d cd 0 (128 / d) lit% qwK0 none).2.2).1 ⧺
    [.atom (.assertEq ((qwRest d 0 (qwRestN d) (qwPositions d cd 0 (128 / d) lit% qwK0 none).2.1
      (qwPositions d cd 0 (128 / d) lit% qwK0 none).2.2).2.2.getD (.n (valf% «decode_query_windows» "squeezed_word"))) (.n (valf% «decode_query_windows» "squeezed_word")))]

theorem qwBody_eq (d cd : ℕ) : qwBody d cd = qwPre d cd ⧺ [.ret []] := by
  simp [qwBody, qwPre]

theorem qwPre_atoms (d cd : ℕ) : AllAtoms (qwPre d cd) := by
  refine allAtoms_append (allAtoms_of_all (qwBody_atoms d cd)) ?_
  exact allAtoms_cons allAtoms_nil

theorem qwPre_straight (d cd : ℕ) : (qwPre d cd).all Stmt.straight = true :=
  List.all_eq_true.mpr fun s hs ↦ by
    obtain ⟨a, rfl⟩ := qwPre_atoms d cd s hs
    rfl

theorem qw_ev_mem {σ : Val} {d cd : ℕ} {e : Ev} (he : e ∈ (qwPre d cd).flatMap (slEvs σ)) :
    ∃ a, Stmt.atom a ∈ qwBody d cd ∧ e = .atom a := by
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp he
  obtain ⟨a, rfl⟩ := qwPre_atoms d cd s hs
  simp only [slEvs, List.mem_singleton] at he
  exact ⟨a, by rw [qwBody_eq]; exact List.mem_append_left _ hs, he⟩

/-! ## The lift -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`decode_query_windows__L{d}_L{cd}` placed and exact**, from its template, the certificates' frame runs
fitting their frames and their cells consecutive. -/
theorem qwDecodeAtDE_of {name : FnId} {d cd : ℕ} (hfit : Lift.RunsFit fs cert)
    (hcons : RunsConsec cert) (hs : QwShape d cd) (hq : QwIsP coreProgram name (qwBody d cd)) {k : ℕ}
    (hk : 8 ≤ k) : QwDecodeAtDE fs cert k d cd name := by
  obtain ⟨fn, hfind, hps, hbody⟩ := hq
  intro w queries tabs Lin R fp hreg hpre
  have hM : 128 / d * qwN d cd ≤ lit% qwCap := hs.2.2.1
  have hrunA : Atom.frameAddr (.n (valf% «decode_query_windows» "s4#0")) qwRun ∈ Lift.blockAtoms fn.body := by
    rw [hbody]; exact qw_mem_blockAtoms (by simp [qwBody])
  have hc5 : cert name (.n (valf% «decode_query_windows» "wins[0]")) + lit% qwCap ≤ fs name := by
    have h := hfit name fn hfind (.n (valf% «decode_query_windows» "s4#0")) (.n (valf% «decode_query_windows» "wins[0]"))
      ((List.range (lit% qwCap - 1)).map fun i ↦ V.n ((valf% «decode_query_windows» "wins[0]") + (i + 1)))
      (by rw [← qwRun_eq]; exact hrunA)
    simpa using h
  have hcell : ∀ x < lit% qwCap, cert name (.n ((valf% «decode_query_windows» "wins[0]") + x)) = cert name (.n (valf% «decode_query_windows» "wins[0]")) + x := fun x hx ↦ by
    have hx' : x < (V.n (valf% «decode_query_windows» "wins[0]") ::
        (List.range (lit% qwCap - 1)).map fun i ↦ V.n ((valf% «decode_query_windows» "wins[0]") + (i + 1))).length := by
      simpa using hx
    have h := hcons name fn hfind (.n (valf% «decode_query_windows» "s4#0")) (.n (valf% «decode_query_windows» "wins[0]"))
      ((List.range (lit% qwCap - 1)).map fun i ↦ V.n ((valf% «decode_query_windows» "wins[0]") + (i + 1)))
      (by rw [← qwRun_eq]; exact hrunA) x hx'
    have e : (V.n (valf% «decode_query_windows» "wins[0]") ::
        (List.range (lit% qwCap - 1)).map fun i ↦ V.n ((valf% «decode_query_windows» "wins[0]") + (i + 1)))[x] = V.n ((valf% «decode_query_windows» "wins[0]") + x) := by
      rcases x with _ | x
      · rfl
      · simp [Nat.add_comm]
    rw [e] at h
    exact h
  refine ⟨[], fun q hq ↦ ?_, ?_, fun rd hlow hL ↦ ?_⟩
  · simp only [qwRunL, List.append_nil, List.mem_singleton] at hq
    subst hq
    simp only [qwRunList, List.length_map, List.length_range]
    omega
  · simp [DisjL, qwRunL]
  rw [List.append_nil] at hL
  obtain ⟨hR, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hT, hrd⟩ := hpre rd hlow hLin
  set run : E := ofK (Parameters.addressOfIndex (fp + cert name (.n (valf% «decode_query_windows» "wins[0]")))) with hrun
  have hlow7 : ∀ i < 256, (rd (Parameters.addressOfIndex i)).isSome := fun i hi ↦
    hlow i (lt_of_lt_of_le hi (by
      calc 256 = 2 ^ 8 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk))
  have hrunF : FrameRun rd run (128 / d * qwN d cd) (qwRunW d cd w) := by
    refine ⟨ofK_isInK _, fun i hi v hv ↦ ?_⟩
    have h := (hR _ (List.mem_singleton_self _) i (by simpa [qwRunList] using hi)).2
    rw [hv, Option.some.injEq] at h
    rw [h]
    simp [qwRunList]
  obtain ⟨σ, hp, hAK, -⟩ := qw_holds hs hlow7 hT hrunF fun j hj ↦ hrd j hj
  -- the walk
  have hw : walk σ fn.body = .ret ((qwPre d cd).flatMap (slEvs σ)) [] := by
    rw [hbody, qwBody_eq]
    exact walk_straight σ [] (qwPre d cd) (qwPre_straight d cd)
  set es := (qwPre d cd).flatMap (slEvs σ)
  have hes : ∀ e ∈ es, e.Holds rd σ := fun e he ↦ by
    obtain ⟨a, ha, rfl⟩ := qw_ev_mem he
    exact (hAK a ha).1
  have hcalls : calls es = [] := List.filterMap_eq_nil_iff.mpr fun e he ↦ by
    obtain ⟨a, -, rfl⟩ := qw_ev_mem he
    rfl
  have hal : allocs σ es = [] := List.filterMap_eq_nil_iff.mpr fun e he ↦ by
    obtain ⟨a, ha, rfl⟩ := qw_ev_mem he
    have hok := (hAK a ha).2
    cases a with
    | hint h => cases h <;> first | rfl | exact hok.elim
    | _ => rfl
  have hald : allocDsts es = [] := List.filterMap_eq_nil_iff.mpr fun e he ↦ by
    obtain ⟨a, ha, rfl⟩ := qw_ev_mem he
    have hok := (hAK a ha).2
    cases a with
    | hint h => cases h <;> first | rfl | exact hok.elim
    | _ => rfl
  have hp' := hp
  rw [← hps] at hp'
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hp
  obtain ⟨h0, h1, h2, -⟩ := hp
  have hrunEs : (V.n (valf% «decode_query_windows» "wins[0]"), lit% qwCap) ∈ runs es := by
    refine List.mem_filterMap.mpr ⟨.atom (.frameAddr (.n (valf% «decode_query_windows» "s4#0")) qwRun), ?_, by rw [qwRun_eq]; rfl⟩
    exact List.mem_flatMap.mpr ⟨.atom (.frameAddr (.n (valf% «decode_query_windows» "s4#0")) qwRun), by simp [qwPre], by simp [slEvs]⟩
  have hnw : ∀ e ∈ es, e.noWit := fun e he ↦ by
    obtain ⟨a, ha, rfl⟩ := qw_ev_mem he
    have hok := (hAK a ha).2
    cases a with
    | hint h => cases h <;> first | rfl | exact hok.elim
    | _ => rfl
  have hex : ∀ e ∈ es, e.Exact rd σ := fun e he ↦ by
    obtain ⟨a, ha, rfl⟩ := qw_ev_mem he
    have hok := (hAK a ha).2
    cases a with
    | hint h =>
      cases h with
      | windowsExp v st wd c dst =>
        cases dst with
        | stack ds =>
          obtain ⟨rfl, hd⟩ := hok
          show ds.map σ = _
          rw [h0]
          exact hd
        | heap => exact hok.elim
      | _ => exact hok.elim
    | _ => trivial
  have h := relAtInPE_of_walk (P := coreProgram) (fs := fs) (cert := cert) (Q := ExactAt coreProgram rd)
    (R := R) (D := RegionL (qwRunL cert name fp d cd w)) (Dk := fun _ => False) (N := 0) (fp := fp)
    (pss := []) (ps := [])
    coreProgram_wf hfind (Or.inr hcalls) hp' hw rfl hes (by rw [hald, hal]; rfl)
    (fun q hq ↦ ?_) (by rw [hcalls]; exact ⟨rfl, fun _ h => h⟩) (fun A hA ↦ ?_) (fun i hi ↦ ?_)
    (splice_nil_of _ _ hnw (by simp)) (exactAt_of_walk hfind hw hex)
  · simpa only [hal, List.sum_nil, Nat.add_zero, List.map_nil] using h
  · -- a `frameAddr`: the run's address, or its tail's
    obtain ⟨e, he, hq⟩ := List.mem_filterMap.mp hq
    obtain ⟨a, ha, rfl⟩ := qw_ev_mem he
    have hok := (hAK a ha).2
    cases a with
    | frameAddr p run' =>
      cases run' with
      | nil => exact hok.elim
      | cons r rs =>
        simp only [Ev.addr?, Option.some.injEq] at hq
        subst hq
        obtain ⟨hr, hr5, hr61, hσ⟩ := hok
        obtain ⟨y, hy⟩ : ∃ y, r.idx = (valf% «decode_query_windows» "wins[0]") + y := ⟨r.idx - (valf% «decode_query_windows» "wins[0]"), by omega⟩
        rw [hy] at hr hσ hr61
        rw [hr]
        show σ p = ofK (Parameters.addressOfIndex (fp + cert name (.n ((valf% «decode_query_windows» "wins[0]") + y))))
        rw [hσ, show (valf% «decode_query_windows» "wins[0]") + y - (valf% «decode_query_windows» "wins[0]") = y by omega, hcell y (by omega), gen_pow_eq_ofK, ← ofK_mul,
          Parameters.addressOfIndex, Parameters.addressOfIndex, Parameters.addressOfIndex, ← pow_add,
          Nat.add_assoc]
    | _ => simp [Ev.addr?] at hq
  · -- a load: the caller's words
    obtain ⟨e, he, hA⟩ := List.mem_filterMap.mp hA
    obtain ⟨a, ha, rfl⟩ := qw_ev_mem he
    have hok := (hAK a ha).2
    cases a with
    | load dv q off =>
      simp only [Ev.loadAddr?, Option.some.injEq] at hA
      subst hA
      rcases hok with ⟨hq, hoff⟩ | ⟨hq, j, hj, rfl⟩ | ⟨e, he256, hq, rfl⟩
      · obtain ⟨i, hi, hRi⟩ := hreg (1, 0, 128 / d) (by simp) off hoff
        exact ⟨i, by rw [hq, ← hi, Nat.zero_add]; rfl, Or.inr (Or.inl hRi)⟩
      · obtain ⟨i, hi, hRi⟩ := hreg (1, qWins, 128 / d) (by simp) j hj
        exact ⟨i, by rw [hq, ← hi]; rfl, Or.inr (Or.inl hRi)⟩
      · obtain ⟨i, hi, hRi⟩ := hreg (2, 0, 256) (by simp) e he256
        refine ⟨i, ?_, Or.inr (Or.inl hRi)⟩
        rw [hq, ← hi, Nat.zero_add]
        show (tabs * gen ^ e).limb 0 * Parameters.addressOfIndex 0 =
          tabs.limb 0 * Parameters.addressOfIndex e
        rw [gen_pow_eq_ofK, limb0_mul_ofK]
        simp [Parameters.addressOfIndex]
    | _ => simp [Ev.loadAddr?] at hA
  · -- the claimed run: the frame's
    obtain ⟨q, hq, hq1, hq2⟩ := hi
    simp only [qwRunL, List.mem_singleton] at hq
    subst hq
    simp only [qwRunList, List.length_map, List.length_range] at hq2
    exact Or.inl (Or.inr ⟨(V.n (valf% «decode_query_windows» "wins[0]"), lit% qwCap), hrunEs, by show fp + cert name (.n (valf% «decode_query_windows» "wins[0]")) ≤ i; exact hq1,
      by show i < fp + cert name (.n (valf% «decode_query_windows» "wins[0]")) + lit% qwCap; omega⟩)

end
end LeanVM.Guest.B1
