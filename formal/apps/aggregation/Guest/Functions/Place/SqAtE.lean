/-
  Guest.Functions.Place.SqAtE

  `open_stacked`'s squeeze loop placed by trees popping nothing whose every node is exact on the memory.
-/

module

public import Guest.Functions.Place.SqAt
public import Guest.Functions.Main.RelAtInE
public import Guest.Memory.PlacedIn
import Guest.Exact.Free
public import Guest.Memory.PopsNil
import Guest.ValRef
import Guest.Data.ValNames.level_positions__L_loop0
import Guest.StmtsAppend
public import Guest.Exact.Atoms
import Guest.Memory.GuestWf
import Guest.Value.Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The squeeze loop, placed and exact

The loop helper's body has no hint (`sqLoopPre_hints`), so its paths pop nothing and are exact (`evs_noHint`); its
decoders are exact by `QwDecodeAtDE`. `sqLoop_iterE`: one iteration from its decoder's and
its tail's placed relations; `sqLoop_relAtInE`: the loop, by such trees. Both at any node predicate `Q` an
iteration's exact node satisfies given its row `X`, its squeeze's second cell (`SqIterCD`: `d1`; iteration `t`'s
`dv t`) and its decoder's arguments, and the decoders' exact trees placed loading from their region `Rd` satisfy (`hQd`); `ExactAt` the plain case.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open Common.Parameters
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Transcript
open Common

@[expose] public section

/-- A statement's hint. -/
def hintS : Stmt → Option Hint
  | .atom (.hint h) => some h
  | _ => none

/-- **A straight run with no hint** pops nothing and is exact, on every reader. -/
theorem evs_noHint {σ : Val} {pre : List Stmt} (h : pre.filterMap hintS = []) :
    ∀ e ∈ pre.flatMap (Main.slEvs σ), e.noWit ∧ ∀ rd, e.Exact rd σ := by
  intro e he
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp he
  have hn : hintS s = none := List.filterMap_eq_nil_iff.mp h s hs
  cases s with
  | atom a =>
    simp only [Main.slEvs, List.mem_singleton] at he
    subst he
    cases a with
    | hint => simp [hintS] at hn
    | _ => exact ⟨rfl, fun _ => trivial⟩
  | call f args rets =>
    simp only [Main.slEvs, List.mem_singleton] at he
    subst he
    exact ⟨trivial, fun _ => trivial⟩
  | callIf c f args =>
    simp only [Main.slEvs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨trivial, fun _ => trivial⟩
    · split <;> exact ⟨trivial, fun _ => trivial⟩
  | _ => simp [Main.slEvs] at he

/-- **A straight run whose hints are none computed** is exact, on every reader. -/
theorem evs_exact_of_hints {σ : Val} {pre : List Stmt}
    (h : ∀ x ∈ pre.filterMap hintS, isComputed (.hint x) = false) :
    ∀ e ∈ pre.flatMap (Main.slEvs σ), ∀ rd, e.Exact rd σ := by
  intro e he rd
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp he
  cases s with
  | atom a =>
    simp only [Main.slEvs, List.mem_singleton] at he
    subst he
    cases a with
    | hint x => exact exact_of_not_computed (h x (List.mem_filterMap.mpr ⟨_, hs, rfl⟩))
    | _ => trivial
  | call f args rets =>
    simp only [Main.slEvs, List.mem_singleton] at he
    subst he
    trivial
  | callIf c f args =>
    simp only [Main.slEvs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · trivial
    · split <;> trivial
  | _ => simp [Main.slEvs] at he

theorem sqLoopPre_hints (lv : OsLv) (name : FnId) : (sqLoopPre lv name).filterMap hintS = [] := by
  simp only [sqLoopPre, sqLoopA, List.filterMap_append,
    fm_pow_nil hintS (fun _ _ _ => rfl),
    List.append_nil]
  rfl

theorem RelAtInCT.dmono' {P : Core.Program} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader}
    {R D D' : ℕ → Prop} {fp c B n : ℕ} {f : FnId} {args rets : List E} {T : Tree → Prop}
    (h : RelAtInCT P fs cert rd R D fp c B n f args rets T) (hD : ∀ i, D' i → D i) :
    RelAtInCT P fs cert rd R D' fp c B n f args rets T :=
  let ⟨t, ⟨hn, hv, hb, hp, hB, ht, hl, hd⟩, hT⟩ := h
  ⟨t, ⟨hn, hv, hb, hp, hB, ht, hl, fun i hi => hd i (hD i hi)⟩, hT⟩

/-- **A tree popping `ps` whose nodes satisfy `Q'`** when every valid tree of `f` whose nodes satisfy `Q` does. -/
theorem RelAtInPE.qmono {P : Core.Program} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader}
    {Q Q' : FnId → Val → Prop} {R D : ℕ → Prop} {fp n : ℕ} {f : FnId} {args rets : List E} {ps : List Pop}
    (h : RelAtInPE P fs cert rd Q R D fp n f args rets ps)
    (hq : ∀ t : Tree, t.name = f → t.Valid P rd args rets → t.Every Q → t.Every Q') :
    RelAtInPE P fs cert rd Q' R D fp n f args rets ps :=
  let ⟨t, ht, hp, hE⟩ := h
  ⟨t, ht, hp, hq t ht.1 ht.2.1 hE⟩

/-- **`RelAtInPE.qmono` given the tree placed loading from `R`.** -/
theorem RelAtInPE.qmonoIn {P : Core.Program} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader}
    {Q Q' : FnId → Val → Prop} {R D : ℕ → Prop} {fp n : ℕ} {f : FnId} {args rets : List E} {ps : List Pop}
    (h : RelAtInPE P fs cert rd Q R D fp n f args rets ps)
    (hq : ∀ t : Tree, t.name = f → t.Valid P rd args rets → t.PlacedIn P fs cert R → t.Every Q → t.Every Q') :
    RelAtInPE P fs cert rd Q' R D fp n f args rets ps :=
  let ⟨t, ⟨hn, hv, hb, hpl, htot, hl, hd⟩, hp, hE⟩ := h
  ⟨t, ⟨hn, hv, hb, hpl, htot, hl, hd⟩, hp, hq t hn hv ⟨_, rd, args, rets, hv, hb, hpl, hl⟩ hE⟩

/-- The squeeze's output run of an iteration of `name` entered at `fp`: its frame's run at `17`. -/
def sqRunAt (cert : FnId → V → ℕ) (name : FnId) (fp : ℕ) : ℕ := fp + cert name (.n 17)

/-- The words of a run of the state `S`'s cells hold the state there. -/
theorem sq_stateAt_of_reads {rd : Reader} {q : E} {S : KeccakState} (hq : ReadsAt rd q (cellsList S)) :
    StateAt rd q S :=
  ⟨(hq 0 (by simp [cellsList])).1, fun k hk w hw ↦ by
    have h := (hq k (by simpa [cellsList] using hk)).2
    rw [hw.2] at h
    rw [Option.some.inj h]
    interval_cases k <;> rfl⟩

/-- The words of a run of the state `S`'s cells hold its pointer's five loads. -/
theorem sq_ptrAt_of_reads {rd : Reader} {q : E} {S : KeccakState} (hq : ReadsAt rd q (cellsList S)) :
    PtrAt rd q S := by
  intro j hj
  interval_cases j
  exacts [hq 8 (by simp [cellsList]), hq 9 (by simp [cellsList]), hq 10 (by simp [cellsList]),
    hq 11 (by simp [cellsList]), hq 12 (by simp [cellsList])]

theorem sqLoopPre_run_mem (lv : OsLv) (name : FnId) (σ : Val) :
    ((.n 17 : V), 13) ∈ runs ((sqLoopPre lv name).flatMap (Main.slEvs σ)) := by
  refine List.mem_filterMap.mpr ⟨.atom (.frameAddr (.n 30) (osRun 17 13)), List.mem_flatMap.mpr
    ⟨.atom (.frameAddr (.n 30) (osRun 17 13)), ?_, List.mem_singleton_self _⟩, rfl⟩
  simp [sqLoopPre, sqLoopA, addrT]

/-- **One iteration of a squeeze loop, placed at `(fp, c)`, its nodes satisfying `Q`**: its decoder at `c`, its
tail's frames at `fp + fs L` and the rest after the decoder (or skipped at the last), its loads through the row
and through the row's pointer `t` to the sponge `S` in `R`, its tail's in `R` or its own output run; on a memory
holding at the row `t` and the address `t'` of its output run, a run of the squeeze's state. -/
theorem sqLoop_iterE (fs : FnId → ℕ) (cert : FnId → V → ℕ) {lv : OsLv} {name : FnId}
    {fn : Fn} (hfind : coreProgram.find? name = some fn) (hp : fn.params = osParams 5)
    (hb : fn.body = sqLoopBody lv name) (hlp : coreProgram.loop name = true) (hit : SqIterC lv)
    {rd : Reader} {R Rt Rd Dd Dt : ℕ → Prop} {X N sqz queries tabs : E}
    {t t' ch : E} {S : KeccakState} (hch : ch = challengeOf (⟨S, []⟩ : Fs).perm) (Q : FnId → Val → Prop)
    (hQ : ∀ σ : Val, SqIterF lv X N sqz queries tabs t t' S σ → ExactAt coreProgram rd name σ → Q name σ)
    (fp c : ℕ) {Bt m : ℕ}
    (hrow : LoadHolds rd (sqz * X) 0 t) (hptr : PtrAt rd t S) (hnext : LoadHolds rd (sqz * X) 1 t')
    (hst : StateAt rd t' (⟨S, []⟩ : Fs).perm) (ht' : t' = ofK (addressOfIndex (sqRunAt cert name fp)))
    (hdec : RelAtInPE coreProgram fs cert rd Q Rd Dd c (fs (sqDecName lv))
      (sqDecName lv) [ch, queries * X ^ (128 / lv.depth), tabs] [] [])
    (hRd : ∀ i, Rd i → R i) (hK : IsInK (X * gen + N))
    (hRt : ∀ i, Rt i → R i ∨ (sqRunAt cert name fp ≤ i ∧ i < sqRunAt cert name fp + 13))
    (htail : if X * gen + N ≠ 0 then
      RelAtInCPE coreProgram fs cert rd Q Rt Dt (fp + fs name) (c + fs (sqDecName lv)) Bt m
        name [X * gen, N, sqz, queries, tabs] [] []
      else Bt = fs (Memory.tailKey name) ∧ m = 0)
    (hreg : ∀ o < 2, ∃ i, (sqz * X).limb 0 * Common.Parameters.addressOfIndex o =
        Common.Parameters.addressOfIndex i ∧ R i)
    (hregt : ∀ o, 8 ≤ o → o < 13 → ∃ i, t.limb 0 * Common.Parameters.addressOfIndex o =
        Common.Parameters.addressOfIndex i ∧ R i) :
    RelAtInCPE coreProgram fs cert rd Q R
      (fun i => Dd i ∨ (sqRunAt cert name fp ≤ i ∧ i < sqRunAt cert name fp + 13) ∨ (X * gen + N ≠ 0 ∧ Dt i))
      fp c (fs name + Bt) (fs (sqDecName lv) + m) name [X, N, sqz, queries, tabs] [] [] := by
  obtain ⟨σ, hA, hF⟩ := hit rd X N sqz queries tabs t t' S hrow hptr hnext hst
  obtain ⟨hpar, h8, hdargs, hg, hta, h6, h30⟩ := id hF
  have hpre : fn.body = sqLoopPre lv name ⧺ [.ret []] := hb.trans (sqLoopBody_pre lv name)
  have hst' := sqLoopPre_straight lv name
  set es := (sqLoopPre lv name).flatMap (Main.slEvs σ) with hes_def
  have hw : walk σ fn.body = .ret es [] := by rw [hpre]; exact Main.walk_straight σ [] _ hst'
  have hholds : Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun rs => rs = []) := by
    rw [hpre, holdsList_flat_ret _ (sqLoopPre_flat lv name)]
    refine ⟨?_, rfl⟩
    rw [sqLoopPre, allOk_append]
    refine ⟨hA, allOk_cons.mpr ⟨⟨by rw [hg]; exact hK, fun _ => trivial⟩, allOk_nil⟩⟩
  have hev : ∀ e ∈ es, e.Holds rd σ := by
    have := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hfind))
      hholds
    rw [hw] at this
    exact fun e he => (this.1 e he).1
  obtain ⟨had, hal, hadr, hcl'⟩ := Main.straight_parts σ _ hst'
  have hal0 : allocs σ es = [] := by rw [hal, sqLoopPre_allocs]; rfl
  have hcalls : calls es = [⟨sqDecName lv, sqDecArgs lv, [], true⟩] ++
      [⟨name, sqTailArgs lv, [], decide (σ (.n (sqLoopE lv + 1 + 2)) ≠ 0)⟩] := by
    rw [hcl', sqLoopPre_calls]; rfl
  have hno := evs_noHint (σ := σ) (sqLoopPre_hints lv name)
  have hown : ∀ i, sqRunAt cert name fp ≤ i → i < sqRunAt cert name fp + 13 →
      ownData cert fp c name (allocs σ es) es i :=
    fun i h1 h2 => Or.inr ⟨_, sqLoopPre_run_mem lv name σ, h1, h2⟩
  have h := relAtInPE_of_walk_loop (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (Q := Q) (pss := [[]]) (pt := []) (ps := [])
    coreProgram_wf (R := R)
    (D := fun i => Dd i ∨ (sqRunAt cert name fp ≤ i ∧ i < sqRunAt cert name fp + 13) ∨ (X * gen + N ≠ 0 ∧ Dt i))
    (Dk := fun i => False ∨ (true = true ∧ Dd i)) (Rt := Rt) (Dt := Dt) (fp := fp) (c := c)
    (Bt := Bt) (m := m)
    (N := fs (sqDecName lv)) (args := [X, N, sqz, queries, tabs]) (rets := [])
    hfind hlp (by rw [hp]; exact hpar) hw rfl hev hcalls ?_
    (by rw [had, sqLoopPre_allocs, hal0]; rfl)
    (fun q hq' => by
      rw [hadr, sqLoopPre_addrs, List.mem_singleton] at hq'
      subst hq'
      rw [h30, ht']; rfl)
    ?_ (fun i hi => (hRt i hi).elim Or.inl fun h => Or.inr (Or.inl (hown i h.1 h.2))) (fun A hA => ?_) ?_
    (splice_nil_of _ _ (fun e he => (hno e he).1) (by simp))
    (hQ σ hF (exactAt_of_walk hfind hw fun e he => (hno e he).2 rd))
  · rwa [hal0, List.sum_nil, Nat.zero_add] at h
  · rw [hal0, List.sum_nil, Nat.add_zero]
    simp only [hg]
    split
    · next hc =>
      have hne : X * gen + N ≠ 0 := by simpa using hc
      rw [List.map_nil, hta]
      simpa [hne] using htail
    · next hc =>
      have h0 : X * gen + N = 0 := by simpa using hc
      simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte] at htail
      exact ⟨htail.1, htail.2, by trivial⟩
  · rw [hal0, List.sum_nil, Nat.add_zero]
    refine ⟨fs (sqDecName lv), 0, Rd, Dd, rfl, fun i hi => Or.inl (Or.inl (hRd i hi)), ?_, rfl,
      fun i hi => hi⟩
    simp only [↓reduceIte, List.map_nil]
    rw [hdargs, ← hch]; exact hdec
  · rw [loadAddrs_straight σ _ hst'] at hA
    obtain ⟨⟨p, off⟩, hq', rfl⟩ := List.mem_map.mp hA
    rcases sqLoopPre_loads lv name _ hq' with ⟨hp8, hoff⟩ | ⟨hp6, ho1, ho2⟩
    · obtain ⟨i, hi, hR⟩ := hreg off hoff
      refine ⟨i, ?_, Or.inr (Or.inl hR)⟩
      simp only at hp8
      rw [hp8, h8]; exact hi
    · obtain ⟨i, hi, hR⟩ := hregt off ho1 ho2
      refine ⟨i, ?_, Or.inr (Or.inl hR)⟩
      simp only at hp6
      rw [hp6, h6]; exact hi
  · intro i hi
    rcases hi with hi | ⟨h1, h2⟩ | ⟨ht, hi⟩
    · exact Or.inr (Or.inl (Or.inr ⟨rfl, hi⟩))
    · exact Or.inl (hown i h1 h2)
    · refine Or.inr (Or.inr ⟨?_, hi⟩)
      simp only [hg]
      exact decide_eq_true ht

/-- The squeezes' states from `S0`: state `t + 1` the permutation of state `t`, nothing waiting. -/
def sqStates (S0 : KeccakState) : ℕ → KeccakState
  | 0 => S0
  | t + 1 => (⟨sqStates S0 t, []⟩ : Fs).perm

/-- Iteration `t`'s output run, the loop entered at `fp`. -/
def sqRunT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name : FnId) (fp t : ℕ) : ℕ :=
  sqRunAt cert name (fp + t * fs name)

/-- The pointer iteration `t` loads from its row: `p0` at the first, else the run of the one before. -/
def sqPtr (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name : FnId) (fp : ℕ) (p0 : E) : ℕ → E
  | 0 => p0
  | t + 1 => ofK (addressOfIndex (sqRunT fs cert name fp t))

/-- The iterations' output runs from iteration `t`, of `m`: iteration `t'`'s holds the state `t' + 1`. -/
def sqStRuns (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name : FnId) (fp : ℕ) (S0 : KeccakState) (m t : ℕ) :
    Layout :=
  ((List.range (m - t)).map fun i => (sqRunT fs cert name fp (t + i), cellsList (sqStates S0 (t + i + 1))))

theorem regionL_sqStRuns {fs : FnId → ℕ} {cert : FnId → V → ℕ} {name : FnId} {fp : ℕ} {S0 : KeccakState}
    {m t i : ℕ} : RegionL (sqStRuns fs cert name fp S0 m t) i ↔
      ∃ t', t ≤ t' ∧ t' < m ∧ sqRunT fs cert name fp t' ≤ i ∧ i < sqRunT fs cert name fp t' + 13 := by
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    simp only [sqStRuns, List.mem_map, List.mem_range] at hq
    obtain ⟨s, hs, rfl⟩ := hq
    exact ⟨t + s, by omega, by omega, h1, by simpa [cellsList] using h2⟩
  · rintro ⟨t', h1, h2, h3, h4⟩
    refine ⟨(sqRunT fs cert name fp t', cellsList (sqStates S0 (t' + 1))), ?_, h3,
      by simpa [cellsList] using h4⟩
    simp only [sqStRuns, List.mem_map, List.mem_range]
    exact ⟨t' - t, by omega, by rw [show t + (t' - t) = t' by omega]⟩

/-- A word of iteration `t'`'s output run, the loop entered at `fp`, lies in iteration `t'`'s frame. -/
theorem sqRunT_frame {fs : FnId → ℕ} {cert : FnId → V → ℕ} {name : FnId} {fp t' i : ℕ}
    (hfit : cert name (.n 17) + 13 ≤ fs name) (h1 : sqRunT fs cert name fp t' ≤ i)
    (h2 : i < sqRunT fs cert name fp t' + 13) : fp + t' * fs name ≤ i ∧ i < fp + (t' + 1) * fs name := by
  unfold sqRunT sqRunAt at h1 h2
  rw [Nat.succ_mul]
  omega

/-- **A level's squeeze loop, placed, its nodes satisfying `Q rd`** from its first iteration `x = g^e` at `fp`,
`m = n - e` iterations, its first row's pointer `p0` to the sponge `S0`: on every memory holding in the rows
`sqz·g^j`, `sqz·g^(j+1)` the pointers to the iterations' sponges (`sqPtr`: `p0`, then each iteration's output
run), the sponge `S0` at `p0`, the window table at `tabs` and, in the records at `queries`, what each decoder
stores (the positions of `w t` and, `qWins` past them, the pointers into its `wins` run at `sqDecAt`), the loop
holds, its output runs (`sqStRuns`, iteration `t`'s the squeeze state `t + 1`) and its decoders' runs its data
(`sqRuns`, decoder `t` decoding `w t`, the challenge of the squeeze state `t + 1`). -/
theorem sqLoop_relAtInE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) {lv : OsLv}
    {name : FnId} {fn : Fn} (hfind : coreProgram.find? name = some fn)
    (hp : fn.params = osParams 5) (hb : fn.body = sqLoopBody lv name)
    (hlp : coreProgram.loop name = true) (hit : SqIterC lv) (Q : Reader → FnId → Val → Prop)
    (hdec : QwDecodeAtDE fs cert k lv.depth lv.capDepth (sqDecName lv))
    (hfit : cert name (.n 17) + 13 ≤ fs name)
    {e n : ℕ} (hen : e < n) (hn' : n < ordG) {sqz queries tabs : E} (S0 : KeccakState) (p0 : E) (w : ℕ → E)
    (hw : ∀ t < n - e, w t = challengeOf (sqStates S0 (t + 1))) {Lin : Layout} (fp : ℕ)
    (hQ : ∀ rd t (σ : Val), t < n - e → SqIterF lv (gen ^ (e + t)) (gen ^ n) sqz queries tabs
      (sqPtr fs cert name fp p0 t) (sqPtr fs cert name fp p0 (t + 1)) (sqStates S0 t) σ →
      ExactAt coreProgram rd name σ → Q rd name σ)
    {Rd : ℕ → Prop} (hRd : ∀ i, Rd i → RegionL Lin i)
    (hQd : ∀ rd (t : Tree) args rets, t.name = sqDecName lv → t.Valid coreProgram rd args rets →
      t.PlacedIn coreProgram fs cert Rd → t.Every (ExactAt coreProgram rd) → t.Every (Q rd))
    (hmem : ∀ rd, LowDef k rd → MemL rd Lin → PtrAt rd p0 S0 ∧ ∀ t < n - e,
      LoadHolds rd (sqz * gen ^ (e + t)) 0 (sqPtr fs cert name fp p0 t) ∧
        LoadHolds rd (sqz * gen ^ (e + t)) 1 (sqPtr fs cert name fp p0 (t + 1)))
    (hdmem : ∀ rd, LowDef k rd → MemL rd Lin → WinTabs rd tabs ∧ ∀ t < n - e, ∀ i < 128 / lv.depth,
      LoadHolds rd (queries * (gen ^ (e + t)) ^ (128 / lv.depth)) i
          (eOfNat (qwPosOf lv.depth (w t) i)) ∧
        LoadHolds rd (queries * (gen ^ (e + t)) ^ (128 / lv.depth)) (qWins + i)
          (qwPtrAt cert (sqDecName lv) (sqDecAt fs lv name (n - e) fp t) lv.depth lv.capDepth i))
    (hreg : ∀ j, e ≤ j → j < n → ∀ o < 2, ∃ i,
      (sqz * gen ^ j).limb 0 * Common.Parameters.addressOfIndex o =
        Common.Parameters.addressOfIndex i ∧ RegionL Lin i)
    (hreg0 : ∀ o, 8 ≤ o → o < 13 → ∃ i, p0.limb 0 * Common.Parameters.addressOfIndex o =
        Common.Parameters.addressOfIndex i ∧ RegionL Lin i)
    (hregd : ∀ t < n - e, QwRegs lv.depth [w t,
        queries * (gen ^ (e + t)) ^ (128 / lv.depth), tabs] Rd) :
    ∃ Lown : Layout,
      Within (sqStRuns fs cert name fp S0 (n - e) 0 ++ sqRuns fs cert lv name (n - e) fp w 0 ++ Lown)
        fp (sqTot fs lv name (n - e) 0) ∧
      DisjL (sqStRuns fs cert name fp S0 (n - e) 0 ++ sqRuns fs cert lv name (n - e) fp w 0 ++ Lown) ∧
      ∀ rd, LowDef k rd →
        MemL rd (sqStRuns fs cert name fp S0 (n - e) 0 ++ sqRuns fs cert lv name (n - e) fp w 0 ++
          Lown ++ Lin) →
        RelAtInPE coreProgram fs cert rd (Q rd) (RegionL Lin)
          (RegionL (sqStRuns fs cert name fp S0 (n - e) 0 ++ sqRuns fs cert lv name (n - e) fp w 0))
          fp (sqTot fs lv name (n - e) 0) name [gen ^ e, gen ^ n, sqz, queries, tabs] [] [] := by
  have hn2 : n < 2 ^ 64 - 1 := hn'
  set m := n - e with hm
  have hdecj : ∀ t < m, ∃ Lj : Layout,
      Within (qwRunL cert (sqDecName lv) (sqDecAt fs lv name m fp t) lv.depth lv.capDepth (w t) ++ Lj)
        (sqDecAt fs lv name m fp t) (fs (sqDecName lv)) ∧
      DisjL (qwRunL cert (sqDecName lv) (sqDecAt fs lv name m fp t) lv.depth lv.capDepth (w t) ++ Lj) ∧
      ∀ rd, LowDef k rd →
        MemL rd (qwRunL cert (sqDecName lv) (sqDecAt fs lv name m fp t) lv.depth lv.capDepth (w t) ++
          Lj ++ Lin) →
        RelAtInPE coreProgram fs cert rd (ExactAt coreProgram rd) Rd
          (RegionL (qwRunL cert (sqDecName lv) (sqDecAt fs lv name m fp t) lv.depth lv.capDepth (w t)))
          (sqDecAt fs lv name m fp t) (fs (sqDecName lv)) (sqDecName lv)
          [w t, queries * (gen ^ (e + t)) ^ (128 / lv.depth), tabs] [] [] := fun t ht =>
    hdec _ _ _ Lin Rd _ (hregd t ht) fun rd hl hmm =>
      ⟨(hdmem rd hl hmm).1, fun i hi => (hdmem rd hl hmm).2 t ht i hi⟩
  classical
  let Lj : ℕ → Layout := fun t => if h : t < m then Classical.choose (hdecj t h) else []
  have hLj : ∀ t (h : t < m), Lj t = Classical.choose (hdecj t h) := fun t h => by simp [Lj, h]
  let Lown : Layout := ((List.range m).map Lj).flatten
  have hdec0 : ∀ t < m, fp + m * fs name ≤ sqDecAt fs lv name m fp t := fun t _ => by unfold sqDecAt; omega
  have hrunle : ∀ t < m, fp + (t + 1) * fs name ≤ fp + m * fs name := fun t ht =>
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hWS : Within (sqStRuns fs cert name fp S0 m 0) fp (sqTot fs lv name m 0) := fun q hq => by
    simp only [sqStRuns, Nat.sub_zero, Nat.zero_add, List.mem_map, List.mem_range] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    have h1 := sqRunT_frame (fs := fs) (cert := cert) (name := name) (fp := fp) (t' := t) hfit le_rfl
      (by omega)
    have h2 := sqRunT_frame (fs := fs) (cert := cert) (name := name) (fp := fp) (t' := t) hfit
      (i := sqRunT fs cert name fp t + 12) (by omega) (by omega)
    have := hrunle t ht
    simp only [cellsList, List.length_cons, List.length_nil]
    unfold sqTot
    rw [Nat.sub_zero]
    omega
  have hWR : Within (sqRuns fs cert lv name m fp w 0 ++ Lown) fp (sqTot fs lv name m 0) := by
    rw [within_append]
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · simp only [sqRuns, List.mem_flatten, List.mem_map, List.mem_range] at hq
      obtain ⟨_, ⟨t, ht, rfl⟩, hq⟩ := hq
      simp only [Nat.zero_add] at hq
      have hw := (Classical.choose_spec (hdecj t (by omega))).1 q (List.mem_append_left _ hq)
      have := sqDecAt_le fs lv name fp (m := m) (t := t) (by omega)
      have : fp ≤ sqDecAt fs lv name m fp t := by unfold sqDecAt; omega
      omega
    · simp only [Lown, List.mem_flatten, List.mem_map, List.mem_range] at hq
      obtain ⟨_, ⟨t, ht, rfl⟩, hq⟩ := hq
      rw [hLj t ht] at hq
      have hw := (Classical.choose_spec (hdecj t ht)).1 q (List.mem_append_right _ hq)
      have := sqDecAt_le fs lv name fp (m := m) (t := t) ht
      have : fp ≤ sqDecAt fs lv name m fp t := by unfold sqDecAt; omega
      omega
  have hDR : DisjL (sqRuns fs cert lv name m fp w 0 ++ Lown) := by
    have e1 : sqRuns fs cert lv name m fp w 0 =
        ((List.range m).map fun t =>
          qwRunL cert (sqDecName lv) (sqDecAt fs lv name m fp t) lv.depth lv.capDepth (w t)).flatten := by
      simp [sqRuns]
    rw [e1]
    refine os_disj_windows _ Lj (fun t => sqDecAt fs lv name m fp t) (fun _ => fs (sqDecName lv))
      (fun t ht => ?_) (fun t ht => ?_) (fun i hi j hj hij => ?_)
    · rw [hLj t ht]; exact (Classical.choose_spec (hdecj t ht)).2.1
    · rw [hLj t ht]; exact (Classical.choose_spec (hdecj t ht)).1
    · unfold sqDecAt
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · left
        have : (i + 1) * fs (sqDecName lv) ≤ j * fs (sqDecName lv) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        omega
      · right
        have : (j + 1) * fs (sqDecName lv) ≤ i * fs (sqDecName lv) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        omega
  -- every word of the decoders' layouts lies at or past the loop's frames
  have hhi : ∀ q ∈ sqRuns fs cert lv name m fp w 0 ++ Lown, fp + m * fs name ≤ q.1 := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [sqRuns, List.mem_flatten, List.mem_map, List.mem_range] at hq
      obtain ⟨_, ⟨t, ht, rfl⟩, hq⟩ := hq
      simp only [Nat.zero_add] at hq
      have := (Classical.choose_spec (hdecj t (by omega))).1 q (List.mem_append_left _ hq)
      have := hdec0 t (by omega)
      omega
    · simp only [Lown, List.mem_flatten, List.mem_map, List.mem_range] at hq
      obtain ⟨_, ⟨t, ht, rfl⟩, hq⟩ := hq
      rw [hLj t ht] at hq
      have := (Classical.choose_spec (hdecj t ht)).1 q (List.mem_append_right _ hq)
      have := hdec0 t ht
      omega
  have hDS : DisjL (sqStRuns fs cert name fp S0 m 0) := by
    unfold DisjL sqStRuns
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := m - 0)).imp_of_mem fun {a c} _ _ hac => Or.inl ?_
    have ha := sqRunT_frame (fs := fs) (cert := cert) (name := name) (fp := fp) (t' := 0 + a) hfit
      (i := sqRunT fs cert name fp (0 + a) + 12) (by omega) (by omega)
    have hc := sqRunT_frame (fs := fs) (cert := cert) (name := name) (fp := fp) (t' := 0 + c) hfit
      (i := sqRunT fs cert name fp (0 + c)) le_rfl (by omega)
    have hle : fp + (0 + a + 1) * fs name ≤ fp + (0 + c) * fs name :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    simp only [cellsList, List.length_cons, List.length_nil]
    omega
  refine ⟨Lown, ?_, ?_, fun rd hlow hL => ?_⟩
  · rw [List.append_assoc, within_append]
    exact ⟨hWS, hWR⟩
  · rw [List.append_assoc]
    unfold DisjL
    rw [List.pairwise_append]
    refine ⟨hDS, hDR, fun x hx y hy => Or.inl ?_⟩
    have := hhi y hy
    simp only [sqStRuns, Nat.sub_zero, Nat.zero_add, List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h3 := sqRunT_frame (fs := fs) (cert := cert) (name := name) (fp := fp) (t' := t) hfit
      (i := sqRunT fs cert name fp t + 12) (by omega) (by omega)
    have := hrunle t ht
    simp only [cellsList, List.length_cons, List.length_nil]
    omega
  obtain ⟨h12, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨h1, hO⟩ := Main.memL_append.mp h12
  obtain ⟨hS, hR⟩ := Main.memL_append.mp h1
  obtain ⟨hp0, hd⟩ := hmem rd hlow hLin
  -- iteration `t`'s output run holds the squeeze state `t + 1`
  have hrun : ∀ t < m, ReadsAt rd (ofK (addressOfIndex (sqRunT fs cert name fp t)))
      (cellsList (sqStates S0 (t + 1))) := fun t ht =>
    hS (sqRunT fs cert name fp t, cellsList (sqStates S0 (t + 1))) (by
      simp only [sqStRuns, Nat.sub_zero, Nat.zero_add, List.mem_map, List.mem_range]
      exact ⟨t, ht, rfl⟩)
  have hptr : ∀ t < m, PtrAt rd (sqPtr fs cert name fp p0 t) (sqStates S0 t) := by
    intro t ht
    cases t with
    | zero => exact hp0
    | succ s => exact sq_ptrAt_of_reads (hrun s (by omega))
  have hrel : ∀ t (ht : t < m), RelAtInPE coreProgram fs cert rd (Q rd) Rd
      (RegionL (qwRunL cert (sqDecName lv) (sqDecAt fs lv name m fp t) lv.depth lv.capDepth (w t)))
      (sqDecAt fs lv name m fp t) (fs (sqDecName lv)) (sqDecName lv)
      [w t, queries * (gen ^ (e + t)) ^ (128 / lv.depth), tabs] [] [] := fun t ht => by
    refine RelAtInPE.qmonoIn ((Classical.choose_spec (hdecj t ht)).2.2 rd hlow
      (Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨?_, ?_⟩, hLin⟩))
      fun t hn hv hP hE => hQd rd t _ _ hn hv hP hE
    · intro q hq
      exact hR q (by
        simp only [sqRuns, List.mem_flatten, List.mem_map, List.mem_range]
        exact ⟨_, ⟨t, ht, by simp⟩, hq⟩)
    · intro q hq
      rw [← hLj t ht] at hq
      exact hO q (by
        simp only [Lown, List.mem_flatten, List.mem_map, List.mem_range]
        exact ⟨_, ⟨t, ht, rfl⟩, hq⟩)
  have hKj : ∀ j, IsInK (gen ^ j * gen + gen ^ n) := fun j =>
    isInK_add (by rw [gen_pow_mul_gen]; exact gen_pow_isInK _) (gen_pow_isInK _)
  -- iteration `t`'s region: the caller's, and the run of the iteration before it
  let Rg : ℕ → ℕ → Prop := fun t i => RegionL Lin i ∨
    ∃ s, t = s + 1 ∧ sqRunT fs cert name fp s ≤ i ∧ i < sqRunT fs cert name fp s + 13
  -- the data from iteration `t` on: its decoders' runs and its output runs
  let Dg : ℕ → ℕ → Prop := fun t i => RegionL (sqRuns fs cert lv name m fp w t) i ∨
    RegionL (sqStRuns fs cert name fp S0 m t) i
  have hregt : ∀ t < m, ∀ o, 8 ≤ o → o < 13 → ∃ i,
      (sqPtr fs cert name fp p0 t).limb 0 * Common.Parameters.addressOfIndex o =
        Common.Parameters.addressOfIndex i ∧ Rg t i := by
    intro t ht o h1 h2
    cases t with
    | zero =>
      obtain ⟨i, hi, hR⟩ := hreg0 o h1 h2
      exact ⟨i, hi, Or.inl hR⟩
    | succ s =>
      refine ⟨sqRunT fs cert name fp s + o, Main.addr_ofK _ _, Or.inr ⟨s, rfl, by omega, by omega⟩⟩
  have hstep : ∀ s t, t + s + 1 = m →
      RelAtInCPE coreProgram fs cert rd (Q rd) (Rg t) (Dg t)
        (fp + t * fs name) (sqDecAt fs lv name m fp t) ((m - t) * fs name + fs (Memory.tailKey name))
        ((m - t) * fs (sqDecName lv)) name [gen ^ (e + t), gen ^ n, sqz, queries, tabs] [] [] := by
    intro s
    induction s with
    | zero =>
      intro t ht
      obtain ⟨hr0, hn0⟩ := hd t (by omega)
      have h0 : gen ^ (e + t) * gen + gen ^ n = 0 := by
        rw [gen_pow_add_eq_zero_iff]; congr 1; omega
      have := sqLoop_iterE fs cert hfind hp hb hlp hit (hw t (by omega)) (R := Rg t) (Rt := fun _ => False)
        (Dt := fun _ => False) (N := gen ^ n) (sqz := sqz) (queries := queries) (tabs := tabs)
        (Q rd) (fun σ => hQ rd t σ (by omega)) (fp + t * fs name) (sqDecAt fs lv name m fp t)
        (Bt := fs (Memory.tailKey name)) (m := 0) hr0 (hptr t (by omega)) hn0
        (sq_stateAt_of_reads (hrun t (by omega))) rfl
        (hrel t (by omega)) (fun i hi => Or.inl (hRd i hi)) (hKj (e + t))
        (fun _ h => h.elim) (by rw [ite_eq_right (not_not.mpr h0)]; exact ⟨rfl, rfl⟩)
        (fun t' ht' => let ⟨i, hi, hR⟩ := hreg (e + t) (by omega) (by omega) t' ht'; ⟨i, hi, Or.inl hR⟩)
        (hregt t (by omega))
      rw [show (m - t) * fs name + fs (Memory.tailKey name) = fs name + fs (Memory.tailKey name) by
          rw [show m - t = 1 by omega]; ring,
        show (m - t) * fs (sqDecName lv) = fs (sqDecName lv) + 0 by rw [show m - t = 1 by omega]; ring]
      refine RelAtInCT.dmono' this fun i hi => ?_
      rcases hi with hi | hi
      · obtain ⟨t', h1, h2, hi'⟩ := regionL_sqRuns.mp hi
        have ht' : t' = t := by omega
        rw [ht'] at hi'
        exact Or.inl hi'
      · obtain ⟨t', h1, h2, h3, h4⟩ := regionL_sqStRuns.mp hi
        have ht' : t' = t := by omega
        rw [ht'] at h3 h4
        exact Or.inr (Or.inl ⟨h3, h4⟩)
    | succ s ih =>
      intro t ht
      obtain ⟨hr0, hn0⟩ := hd t (by omega)
      have hne : gen ^ (e + t) * gen + gen ^ n ≠ 0 := by
        rw [ne_eq, gen_pow_add_eq_zero_iff]
        intro he
        have := gen_pow_inj (by omega) (by omega) he
        omega
      have ht' := ih (t + 1) (by omega)
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, ← Nat.add_assoc, sqDecAt_succ] at ht'
      have := sqLoop_iterE fs cert hfind hp hb hlp hit (hw t (by omega)) (R := Rg t) (Rt := Rg (t + 1))
        (Dt := Dg (t + 1))
        (N := gen ^ n) (sqz := sqz) (queries := queries) (tabs := tabs)
        (Q rd) (fun σ => hQ rd t σ (by omega)) (fp + t * fs name)
        (sqDecAt fs lv name m fp t) (Bt := (m - (t + 1)) * fs name + fs (Memory.tailKey name))
        (m := (m - (t + 1)) * fs (sqDecName lv))
        hr0 (hptr t (by omega)) hn0 (sq_stateAt_of_reads (hrun t (by omega))) rfl
        (hrel t (by omega)) (fun i hi => Or.inl (hRd i hi)) (hKj (e + t))
        (fun i hi => by
          rcases hi with hi | ⟨s', hs', h1, h2⟩
          · exact Or.inl (Or.inl hi)
          · have hs : s' = t := by omega
            rw [hs] at h1 h2
            exact Or.inr ⟨h1, h2⟩)
        (by
          split
          · rw [gen_pow_mul_gen]; exact ht'
          · next h => exact absurd hne h)
        (fun t' ht'' => let ⟨i, hi, hR⟩ := hreg (e + t) (by omega) (by omega) t' ht''; ⟨i, hi, Or.inl hR⟩)
        (hregt t (by omega))
      rw [show (m - t) * fs name + fs (Memory.tailKey name) =
          fs name + ((m - (t + 1)) * fs name + fs (Memory.tailKey name)) by
          rw [show m - t = m - (t + 1) + 1 by omega]; ring,
        show (m - t) * fs (sqDecName lv) = fs (sqDecName lv) + (m - (t + 1)) * fs (sqDecName lv) by
          rw [show m - t = m - (t + 1) + 1 by omega]; ring]
      refine RelAtInCT.dmono' this fun i hi => ?_
      rcases hi with hi | hi
      · obtain ⟨t', h1, h2, hi'⟩ := regionL_sqRuns.mp hi
        rcases Nat.eq_or_lt_of_le h1 with h1 | h1
        · rw [← h1] at hi'
          exact Or.inl hi'
        · exact Or.inr (Or.inr ⟨hne, Or.inl (regionL_sqRuns.mpr ⟨t', by omega, h2, hi'⟩)⟩)
      · obtain ⟨t', h1, h2, h3, h4⟩ := regionL_sqStRuns.mp hi
        rcases Nat.eq_or_lt_of_le h1 with h1 | h1
        · rw [← h1] at h3 h4
          exact Or.inr (Or.inl ⟨h3, h4⟩)
        · exact Or.inr (Or.inr ⟨hne, Or.inr (regionL_sqStRuns.mpr ⟨t', by omega, h2, h3, h4⟩)⟩)
  have := hstep (m - 1) 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at this
  have h := (show sqDecAt fs lv name m fp 0 = fp + (m * fs name + fs (Memory.tailKey name)) by
    unfold sqDecAt; ring) ▸ this
  rw [show sqTot fs lv name m 0 = (m * fs name + fs (Memory.tailKey name)) + m * fs (sqDecName lv) by
    unfold sqTot; simp]
  have hRg0 : Rg 0 = RegionL Lin := funext fun i => propext ⟨fun h => h.elim id fun ⟨_, h, _⟩ => by omega,
    Or.inl⟩
  rw [hRg0] at h
  refine RelAtInCPE.relAtInPE (RelAtInCT.dmono' h fun i hi => ?_)
  obtain ⟨q, hq, h1, h2⟩ := hi
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inr ⟨q, hq, h1, h2⟩
  · exact Or.inl ⟨q, hq, h1, h2⟩

end
end LeanVM.Guest.Functions
