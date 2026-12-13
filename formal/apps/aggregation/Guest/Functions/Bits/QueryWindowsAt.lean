/-
  Guest.Functions.Bits.QueryWindowsAt

  `decode_query_windows` complete in the placed form `open_stacked`'s squeeze loop takes: its
  frame's `wins` run holds the honest windows, the caller's words its positions and pointers.
-/

module

import Guest.Functions.Bits.QueryWindowsComplete
public import Guest.Memory.LiftPure
import Guest.Memory.PopsNil
public import Guest.Functions.Main.RelAtInE
import Guest.Exact.Free
import Guest.ValRef
import Guest.LitRef
import Guest.Data.ValNames.decode_query_windows__L
import Guest.StmtsAppend
public import Guest.Functions.Bits.QueryWindowsHonest
import Guest.Memory.GuestWf
import Guest.Value.Bits
import Spec.Zkvm.Verifier.Layout
import Guest.Source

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

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters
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
  ofK (Common.Parameters.addressOfIndex (fp + cert name (.n (valf% «decode_query_windows» "wins[0]")))) * gen ^ (j * qwN d cd)

/-- The loads of `decode_query_windows(word, queries, tabs)` lie in `R`: `queries` at the
positions below `128 / d` and at their pointers from `qWins`, `tabs` below `256`: for each
`(argument, first offset, count)`. -/
def QwRegs (d : ℕ) (args : List E) (R : ℕ → Prop) : Prop :=
  ∀ p ∈ [(1, 0, 128 / d), (1, qWins, 128 / d), (2, 0, 256)], ∀ t < p.2.2,
    ∃ i, (args.getD p.1 0).limb 0 * Common.Parameters.addressOfIndex (p.2.1 + t) =
      Common.Parameters.addressOfIndex i ∧ R i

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
body sits `k` cells past the run's first. The certificates' fact (`BytecodeLevel.FnStatic.run`), as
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
  let p0 := qwPos d cd none 0 lit% qwK0 none
  let p := qwPositions d cd (some (qwBase p0.2.1)) 1 (128 / d - 1) p0.2.1 p0.2.2
  let r := qwRest d 0 (qwRestN d) p.2.1 p.2.2
  p0.1 ⧺ p.1 ⧺ r.1 ⧺
    [.atom (.assertEq (r.2.2.getD (.n (valf% «decode_query_windows» "squeezed_word"))) (.n (valf% «decode_query_windows» "squeezed_word")))]

theorem qwBody_eq (d cd : ℕ) : qwBody d cd = qwPre d cd ⧺ [.ret []] := by
  simp [qwBody, qwPre]

theorem qwPre_atoms (d cd : ℕ) : AllAtoms (qwPre d cd) := by
  refine allAtoms_append (allAtoms_of_all (qwBody_atoms d cd _ _ _ _ _ _ _ _)) ?_
  exact allAtoms_cons allAtoms_nil

private theorem qwRun0_memPre (d cd : ℕ) :
    Stmt.atom (.frameAddr (.n (qwKp0 d cd)) (qwRun0 d cd)) ∈ qwPre d cd :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (qwRun0_mem d cd)))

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
  obtain ⟨rs0, hrs0, hlen0⟩ := qwRun0_cons hs
  have hrunA : Atom.frameAddr (.n (qwKp0 d cd)) (.n (valf% «decode_query_windows» "wins[0]") :: rs0) ∈
      Lift.blockAtoms fn.body := by
    rw [hbody, ← hrs0]; exact qw_mem_blockAtoms (by rw [qwBody_eq]; exact List.mem_append_left _ (qwRun0_memPre d cd))
  have hc5 : cert name (.n (valf% «decode_query_windows» "wins[0]")) + lit% qwCap ≤ fs name := by
    have h := hfit name fn hfind _ _ _ hrunA
    rwa [hlen0] at h
  have hcell : ∀ x (hx : x < (V.n (valf% «decode_query_windows» "wins[0]") :: rs0).length),
      cert name (V.n (valf% «decode_query_windows» "wins[0]") :: rs0)[x] =
        cert name (.n (valf% «decode_query_windows» "wins[0]")) + x :=
    fun x hx ↦ hcons name fn hfind _ _ _ hrunA x hx
  refine ⟨[], fun q hq ↦ ?_, ?_, fun rd hlow hL ↦ ?_⟩
  · simp only [qwRunL, List.append_nil, List.mem_singleton] at hq
    subst hq
    simp only [qwRunList, List.length_map, List.length_range]
    omega
  · simp [DisjL, qwRunL]
  rw [List.append_nil] at hL
  obtain ⟨hR, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hT, hrd⟩ := hpre rd hlow hLin
  set run : E := ofK (Common.Parameters.addressOfIndex (fp + cert name (.n (valf% «decode_query_windows» "wins[0]")))) with hrun
  have hlow7 : ∀ i < 256, (rd (Common.Parameters.addressOfIndex i)).isSome := fun i hi ↦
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
    refine List.mem_filterMap.mpr ⟨.atom (.frameAddr (.n (qwKp0 d cd)) (qwRun0 d cd)), ?_,
      by rw [hrs0]; simp [Ev.run?, hlen0]⟩
    exact List.mem_flatMap.mpr ⟨.atom (.frameAddr (.n (qwKp0 d cd)) (qwRun0 d cd)), qwRun0_memPre d cd,
      by simp [slEvs]⟩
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
      | nil => simp [Ev.addr?] at hq
      | cons r rs =>
        simp only [Ev.addr?, Option.some.injEq] at hq
        subst hq
        obtain ⟨y, hy, hhd, hσ⟩ := hok
        have hy' : y < (V.n (valf% «decode_query_windows» "wins[0]") :: rs0).length := by simp; omega
        have hr : r = (V.n (valf% «decode_query_windows» "wins[0]") :: rs0)[y] := by
          have h1 : (qwRun0 d cd)[y]? = some r := hhd.symm
          rw [hrs0, List.getElem?_eq_getElem hy'] at h1
          exact (Option.some.inj h1).symm
        show σ p = ofK (Common.Parameters.addressOfIndex (fp + cert name r))
        rw [hσ, hr, hcell y hy', gen_pow_eq_ofK, ← ofK_mul,
          Common.Parameters.addressOfIndex, Common.Parameters.addressOfIndex, Common.Parameters.addressOfIndex, ← pow_add,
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
        show (tabs * gen ^ e).limb 0 * Common.Parameters.addressOfIndex 0 =
          tabs.limb 0 * Common.Parameters.addressOfIndex e
        rw [gen_pow_eq_ofK, limb0_mul_ofK]
        simp [Common.Parameters.addressOfIndex]
    | _ => simp [Ev.loadAddr?] at hA
  · -- the claimed run: the frame's
    obtain ⟨q, hq, hq1, hq2⟩ := hi
    simp only [qwRunL, List.mem_singleton] at hq
    subst hq
    simp only [qwRunList, List.length_map, List.length_range] at hq2
    exact Or.inl (Or.inr ⟨(V.n (valf% «decode_query_windows» "wins[0]"), lit% qwCap), hrunEs, by show fp + cert name (.n (valf% «decode_query_windows» "wins[0]")) ≤ i; exact hq1,
      by show i < fp + cert name (.n (valf% «decode_query_windows» "wins[0]")) + lit% qwCap; omega⟩)

end
end LeanVM.Guest.Functions
