/-
  LeanVM.Guest.B1.Place.LpPlain

  `level_positions`' reads but its token loads: in its records and window table, or in its callees' data, which
  holds none of its token cells.
-/

module

public import LeanVM.Guest.B1.Place.LpKSpec
public import LeanVM.Guest.B1.Common.PlainKid
public import LeanVM.Guest.Memory.RetokPlain
import LeanVM.Guest.Memory.RetokWin
import LeanVM.Guest.Memory.GuestHints
import LeanVM.Guest.Memory.HintsLocal
import LeanVM.Guest.B1.Bits.QueryWindowsData
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.CoreIds
import LeanVM.Guest.B1.Place.OsKids

/-!
# `level_positions`' plain reads

`stmtNoPlain`: a straight statement reading the memory only by a token load (`plainAddrs_nil_of`); `level_positions`
and its loop read nothing else (`lpPlain_ok`, by the kernel). `PlainNode X`: an instance's reads but its token loads
lie in `X` or in its own `HeapBuf`s and runs; `plain_of_every`: a tree of such instances reads in `X` or its data.
A decoder's tree placed loading from `R ⊆ X` is one (`dec_every`: it calls nothing).

`LpPlain S d t`: placed anywhere, the tree's token stores are its squeeze run's rows `1 .. S` from the run's cell,
and placed within a window shorter than the order of `g` its reads but its token loads lie in the words its
decoders read of its records and window table (`lpCellsV` of its arguments `2` and `3`) or in its data off its token
cells. `lp_plain`: `level_positions`' tree of `LpNQ` nodes, each `PlainNode`, accessing its rows, is `LpPlain`: its
callees' data lies past its run (`kidPos_regions`), apart from the rows within the window (`gpow_eq_win`).
`lpRuns_ge`: the words it claims (its decoders' runs) lie past its run; `LpPlain.claim_off`: no word past its run
within the window is a token cell.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.B1.Whir LeanVM.Protocol LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Statements reading nothing plain -/

/-- **A straight statement reading the memory only by a token load**: a token load, a `HeapBuf` hint, a call, or an
atom of no memory word. -/
def stmtNoPlain (tkf : V → Bool) : Stmt → Bool
  | .atom (.load d _ _) => tkf d
  | .atom (.hint (.alloc ..)) => true
  | .atom (.hint (.allocDyn ..)) => true
  | .atom (.hint _) => false
  | .atom (.frameAddr ..) => false
  | .atom _ => true
  | .call .. => true
  | .callIf .. => true
  | _ => false

/-- **Such statements' events read nothing but by token loads.** -/
theorem plainAddrs_nil_of {tkf : V → Bool} {σ : Val} {l : List Stmt} (h : l.all (stmtNoPlain tkf) = true) :
    ∀ e ∈ l.flatMap (Main.slEvs σ), e.plainAddrs tkf σ = [] := by
  intro e he
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp he
  have hn := List.all_eq_true.mp h s hs
  cases s with
  | atom a =>
    simp only [Main.slEvs, List.mem_singleton] at he
    subst he
    cases a with
    | load d p off => simp only [stmtNoPlain] at hn; simp [Ev.plainAddrs, hn]
    | hint x => cases x <;> first | rfl | simp [stmtNoPlain] at hn
    | frameAddr => simp [stmtNoPlain] at hn
    | _ => rfl
  | call f args rets =>
    simp only [Main.slEvs, List.mem_singleton] at he
    subst he
    rfl
  | callIf c f args =>
    simp only [Main.slEvs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rfl
    · split <;> rfl
  | _ => simp [Main.slEvs] at he

/-- **`level_positions`, its loop, its decoders**: the bodies read nothing but by token loads, the decoders pass the
heap hint check. -/
theorem lpPlain_ok : lpTable.all (fun e => (lpBodyA e.2.2.1 e.2.2.2 e.2.1).all (stmtNoPlain (guestTk e.1)) &&
    (sqLoopPre (lpLvP e.2.2.1 e.2.2.2) e.2.1).all (stmtNoPlain (guestTk e.2.1)) &&
    !hintsX.contains (dqwName e.2.2.1 e.2.2.2) && dqwName e.2.2.1 e.2.2.2 != fn_idx% «main») = true := by
  decide +kernel

theorem lpPlain_facts {e : FnId × FnId × ℕ × ℕ} (he : e ∈ lpTable) :
    (lpBodyA e.2.2.1 e.2.2.2 e.2.1).all (stmtNoPlain (guestTk e.1)) = true ∧
    (sqLoopPre (lpLvP e.2.2.1 e.2.2.2) e.2.1).all (stmtNoPlain (guestTk e.2.1)) = true ∧
    HintsS (dqwName e.2.2.1 e.2.2.2) := by
  have h := List.all_eq_true.mp lpPlain_ok e he
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1.1, h.1.1.2, not_mem_hintsX h.1.2, h.2⟩

/-! ## Instances reading in a region or their own data -/

/-- **An instance's reads but its token loads lie in `X` or in its own data** (its `HeapBuf`s, its runs). -/
def PlainNode (X : ℕ → Prop) (f : FnId) (σ : Val) : Prop :=
  ∀ e ∈ (Memory.Tree.node f σ [] []).events coreProgram, ∀ A ∈ e.plainAddrs (guestTk f) σ,
    (∃ i, A = addressOfIndex i ∧ X i) ∨
      ownBufAddrs σ (allocs σ ((Memory.Tree.node f σ [] []).events coreProgram))
        ((Memory.Tree.node f σ [] []).events coreProgram) A ∨
      ownRunAddrs σ ((Memory.Tree.node f σ [] []).events coreProgram) A

/-- **A straight body reading nothing but by token loads**: every instance is `PlainNode`. -/
theorem plainNode_of_body {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {pre : List Stmt}
    {r : List V} (hb : fn.body = pre ⧺ [.ret r]) (hst : pre.all Main.Stmt.straight = true)
    (hn : pre.all (stmtNoPlain (guestTk f)) = true) (X : ℕ → Prop) (σ : Val) : PlainNode X f σ := by
  intro e he A hA
  rw [Memory.events_node hf (by rw [hb]; exact Main.walk_straight σ r pre hst)] at he
  rw [plainAddrs_nil_of hn e he] at hA
  exact (List.not_mem_nil hA).elim

/-- **A tree of `PlainNode` instances reads in `X` or its data.** -/
theorem plain_of_every {X : ℕ → Prop} : ∀ t : Tree, t.BufsOk coreProgram → t.Every (PlainNode X) →
    ∀ A ∈ t.plainAddrs coreProgram guestTk, (∃ i, A = addressOfIndex i ∧ X i) ∨ t.DataAddrs coreProgram A := by
  refine Memory.Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro hb hE A hA
    have hb' := hb
    rw [Tree.BufsOk] at hb'
    rw [Tree.every_node] at hE
    rcases mem_plainAddrs_node.mp hA with ⟨e, he, hAe⟩ | ⟨k, hk, hAk⟩
    · rcases hE.1 e he A hAe with h | h | h
      · exact Or.inl h
      · have he0 : (Memory.Tree.node f σ bufs kids).events coreProgram =
            (Memory.Tree.node f σ [] []).events coreProgram := rfl
        have hbe : bufs = allocs σ ((Memory.Tree.node f σ [] []).events coreProgram) := hb'.1
        refine Or.inr (Or.inl (bufAddrs_node.mpr (Or.inl ?_)))
        rw [he0, hbe]
        exact h
      · exact Or.inr (Or.inr (runAddrs_node.mpr (Or.inl h)))
    · exact (ih k hk (bufsOkKids_mem hb'.2 k hk) (Tree.everyKids_mem hE.2 k hk) A hAk).imp_right
        (dataAddrs_kid hk)
  · intro _ _ A hA
    rw [plainAddrs_phantom] at hA
    exact (List.not_mem_nil hA).elim

/-- **A decoder's tree placed loading from `R`** has every instance `PlainNode X`, `R ⊆ X`: it calls nothing, so its
reads lie in `R` or its own data. -/
theorem dec_every {fs : FnId → ℕ} {cert : FnId → V → ℕ} {e : FnId × FnId × ℕ × ℕ} (he : e ∈ lpTable)
    {X R : ℕ → Prop} (hRX : ∀ i, R i → X i) {t : Tree} (hn : t.name = dqwName e.2.2.1 e.2.2.2)
    (hP : t.PlacedIn coreProgram fs cert R) : t.Every (PlainNode X) := by
  obtain ⟨p, rd, args, rets, -, hv, hb, hp, hl⟩ := hP
  have hS : HintsS t.name := hn ▸ (lpPlain_facts he).2.2
  have hloc := plainLoc_of t R p hp hl
    (hintsIn_of_hintsQ t R R p hl (fun _ h => Or.inr h) (hintsQ_of_closed coreProgram_hintsClosed R t p hv hb hp hS))
    (plainShapedAll guestTk rd t args rets hv)
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
  simp only [Tree.name] at hn
  subst hn
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := id hv
  obtain ⟨fn', hf', -, hbody⟩ := queryWindows_data _ (lpTable_facts e he).2
  have hfb : fn.body = qwBody e.2.2.1 e.2.2.2 := by
    rw [hf', Option.some.injEq] at hf
    rw [← hf]
    exact hbody
  rw [hfb, qwBody_eq, Main.walk_straight σ [] _ (qwPre_straight _ _), Out.ret.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  have hcalls : calls ((qwPre e.2.2.1 e.2.2.2).flatMap (Main.slEvs σ)) = [] :=
    List.filterMap_eq_nil_iff.mpr fun e he ↦ by
      obtain ⟨a, -, rfl⟩ := qw_ev_mem he
      rfl
  rw [hcalls] at hkv
  obtain rfl : kids = [] := by
    match kids, hkv with
    | [], _ => rfl
    | _ :: _, h => exact h.elim
  have hb' := hb
  rw [Tree.BufsOk] at hb'
  rw [Tree.every_node]
  refine ⟨fun e' he' A hA => ?_, by rw [Tree.EveryKids]; trivial⟩
  obtain ⟨i, rfl, hi⟩ := hloc _ (mem_plainAddrs_node.mpr (Or.inl ⟨e', he', hA⟩))
  rcases hi with hi | hi
  · rw [data_node] at hi
    rcases hi with hi | hi
    · rcases ownData_addrs (placed_node.mp hp).1 hi with h | h
      · have hbe : bufs = allocs σ ((Memory.Tree.node (dqwName e.2.2.1 e.2.2.2) σ [] []).events coreProgram) :=
          hb'.1
        refine Or.inr (Or.inl ?_)
        rw [← hbe]
        exact h
      · exact Or.inr (Or.inr h)
    · simp [Tree.DataKids] at hi
  · exact Or.inl ⟨i, rfl, hRX i hi⟩

/-! ## The tree -/

/-- **`level_positions`' plain reads**: placed anywhere, its token stores are its squeeze run's rows `1 .. S` from the
run's cell; placed within a window shorter than the order of `g`, its reads but its token loads lie in the words its
decoders read of its records and window table, its arguments `2` and `3` (`lpCellsV`), or in its data off its token
cells. -/
def LpPlain (S d : ℕ) (t : Tree) : Prop :=
  (∀ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (p : ℕ × ℕ), t.Placed coreProgram fs cert p →
      ∀ A, (true, A) ∈ t.accs coreProgram guestTk → ∃ r, 1 ≤ r ∧ r ≤ S ∧ A = addressOfIndex (p.2 + r)) ∧
    ∀ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (p : ℕ × ℕ), t.Placed coreProgram fs cert p →
      p.1 + t.block fs coreProgram.loop ≤ p.2 → t.total fs ≤ 2 ^ 64 - 1 + t.block fs coreProgram.loop →
      t.Every (RunsFitAt coreProgram fs cert) →
      t.PlainIn coreProgram guestTk (lpCellsV (t.val (.n 2)) (t.val (.n 3)) S d)

/-- **`level_positions`' tree is `LpPlain`**: a valid tree of the entry `e` on `S` squeezes, its words' buffers, every
node `LpNQ` and `PlainNode` of the words its decoders read, accessing only its rows. -/
theorem lp_plain {e : FnId × FnId × ℕ × ℕ} (he : e ∈ lpTable) {S sqzE : ℕ} {S0 : KeccakState}
    {qv tabs w0 t0 : E} (hS1 : 1 ≤ S) (hS : S ≤ 64) {rd : Reader} {t : Tree} {rets : List E}
    (hv : t.Valid coreProgram rd [w0, t0, qv, tabs, gen ^ S] rets) (hb : t.BufsOk coreProgram)
    (hn : t.name = e.1)
    (hE : t.Every (LpNQ e S sqzE S0 (qv * gen ^ (lpLvP e.2.2.1 e.2.2.2).posOff) tabs rd))
    (hX : t.Every (PlainNode (lpCellsV qv tabs S e.2.2.1)))
    (hrows : ∀ a ∈ t.accs coreProgram guestTk, ∃ i, 1 ≤ i ∧ i ≤ S ∧ a.2 = lpRow sqzE i) :
    LpPlain S e.2.2.1 t := by
  obtain ⟨⟨fn0, hf0, hp0, hb0⟩, -⟩ := lpTable_ok e he
  have hst := lpBodyA_straight e.2.2.1 e.2.2.2 e.2.1
  have hbody : fn0.body = lpBodyA e.2.2.1 e.2.2.2 e.2.1 ⧺ [.ret [.n 13]] := hb0.trans (lpBody_split _ _ _)
  have hnl : coreProgram.loop e.1 = false := lp_notLoop hf0 hb0
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids => ?_
  simp only [Tree.name] at hn
  subst f
  have hE0 := hE
  rw [Tree.every_node] at hE0
  obtain ⟨h6, h7, -, -, -⟩ := hE0.1.2.2 rfl
  have hX0 := hX
  rw [Tree.every_node] at hX0
  obtain ⟨fn, hf, hpar, es, vs, hw, -, -, -⟩ := id hv
  rw [hf0, Option.some.injEq] at hf
  subst hf
  have hw' := hw
  rw [hbody, Main.walk_straight σ _ _ hst, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  rw [hp0] at hpar
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.cons.injEq] at hpar
  obtain ⟨-, -, h2, h3, -, -⟩ := hpar
  have hev : (Memory.Tree.node e.1 σ bufs kids).events coreProgram =
      (lpBodyA e.2.2.1 e.2.2.2 e.2.1).flatMap (Main.slEvs σ) := Memory.events_node hf0 hw
  have hb' := hb
  rw [Tree.BufsOk] at hb'
  have hb1 : bufs = [S + 1] := by
    have h := hb'.1
    rw [hev, (Main.straight_parts σ _ hst).2.1, lpBodyA_allocs] at h
    simpa [h6, logG_gen_pow (show S + 1 < 2 ^ 64 - 1 by omega)] using h
  -- the rows from the run's cell
  have hrow : ∀ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (p : ℕ × ℕ),
      (Memory.Tree.node e.1 σ bufs kids).Placed coreProgram fs cert p → ∀ r, lpRow sqzE r = addressOfIndex (p.2 + r) := by
    intro fs cert p hp r
    have hn' := (placed_node.mp hp).1.1
    rw [hev, (Main.straight_parts σ _ hst).1, lpBodyA_allocs, hb1] at hn'
    simp only [List.map_cons, List.map_nil, bases, List.cons.injEq, and_true, h7] at hn'
    calc lpRow sqzE r = (ofK (addressOfIndex sqzE)).limb 0 * addressOfIndex r := (addr_gpow _ _).symm
      _ = (ofK (addressOfIndex p.2)).limb 0 * addressOfIndex r := by rw [hn']
      _ = addressOfIndex (p.2 + r) := addr_gpow _ _
  have htok : ∀ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (p : ℕ × ℕ),
      (Memory.Tree.node e.1 σ bufs kids).Placed coreProgram fs cert p →
      ∀ A, (true, A) ∈ (Memory.Tree.node e.1 σ bufs kids).accs coreProgram guestTk →
        ∃ r, 1 ≤ r ∧ r ≤ S ∧ A = addressOfIndex (p.2 + r) := by
    intro fs cert p hp A hA
    obtain ⟨i, h1, h2, h3⟩ := hrows _ hA
    exact ⟨i, h1, h2, by rw [← hrow fs cert p hp i]; exact h3⟩
  refine ⟨htok, fun fs cert p hp hpb htot hfit => ?_⟩
  intro A hA
  rcases mem_plainAddrs_node.mp hA with ⟨e', he', hAe⟩ | ⟨k, hk, hAk⟩
  · rw [hev] at he'
    rw [plainAddrs_nil_of (lpPlain_facts he).1 e' he'] at hAe
    exact (List.not_mem_nil hAe).elim
  rcases plain_of_every k (bufsOkKids_mem hb'.2 k hk) (Tree.everyKids_mem hX0.2 k hk) A hAk with
    ⟨i, rfl, hi⟩ | hd
  · refine Or.inl ⟨i, rfl, ?_⟩
    show lpCellsV (σ (.n 2)) (σ (.n 3)) S e.2.2.1 i
    rw [h2, h3]
    exact hi
  refine Or.inr ⟨dataAddrs_kid hk hd, fun hT => ?_⟩
  obtain ⟨r, hr1, hr2, rfl⟩ := htok fs cert p hp _ hT
  -- the callee's data: past the run, within the window
  have hp' := placed_node.mp hp
  have hlen := length_kidPos (fs := fs) (lp := coreProgram.loop) p e.1 bufs (kids.map (Tree.sz fs coreProgram.loop))
  rw [List.length_map] at hlen
  obtain ⟨q, hx⟩ := exists_zip_of_mem (l2 := kidPos fs coreProgram.loop p e.1 bufs
    (kids.map (Tree.sz fs coreProgram.loop))) (by omega) hk
  have hxz : (k.sz fs coreProgram.loop, q) ∈ (kids.map (Tree.sz fs coreProgram.loop)).zip
      (kidPos fs coreProgram.loop p e.1 bufs (kids.map (Tree.sz fs coreProgram.loop))) := by
    rw [List.zip_map_left]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
  have hpb' : p.1 + nodeBlock fs coreProgram.loop e.1 (kids.map (Tree.sz fs coreProgram.loop)) ≤ p.2 := by
    rw [← block_node]; exact hpb
  obtain ⟨hq1, hreg⟩ := kidPos_regions (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := coreProgram.loop) kids)
    hpb' _ hxz
  have hfit' := hfit
  rw [Tree.every_node] at hfit'
  obtain ⟨i, hAi, hi⟩ := dataAddrs_reg (placedKids_zip hp'.2 _ hx) (bufsOkKids_mem hb'.2 k hk) hq1
    (Tree.everyKids_mem hfit'.2 k hk) hd
  obtain ⟨hin, hnf, hnb⟩ := hreg i hi
  rw [hb1] at hnb
  rw [total_node, block_node, nodeBlock, hnl, hb1] at htot
  rw [sum_map_sz, hb1] at hin
  simp only [InReg, nodeBlock, hnl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hin htot
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hnb htot hin
  have h64 : (64 : ℕ) < 2 ^ 64 - 1 := by norm_num
  have hiw : p.2 ≤ i ∧ i < p.2 + (2 ^ 64 - 1) := by
    clear hAi hd hA hAk
    generalize (2 : ℕ) ^ 64 - 1 = B at htot h64 ⊢
    omega
  have hwin := gpow_eq_win (a := p.2) hAi ⟨by omega, by omega⟩ hiw
  omega

/-! ## The claimed words -/

/-- **The decoders' runs lie past the squeeze run**, `level_positions` entered at `fp`. -/
theorem lpRuns_ge {fs : FnId → ℕ} {cert : FnId → V → ℕ} {name loop : FnId} {S d cd : ℕ} {w : ℕ → E} {fp i : ℕ}
    (h : Main.RegionL (lpRuns fs cert name loop S d cd w fp) i) : fp + fs name + S < i := by
  unfold lpRuns sqGroupRuns at h
  rcases os_regionL_append h with h | h
  · obtain ⟨q, hq, h1, -⟩ := h
    simp only [qwRunL, List.mem_singleton] at hq
    subst hq
    simp only [lpKidsAt] at h1
    omega
  · obtain ⟨t', -, -, q, hq, h1, -⟩ := regionL_sqRuns.mp h
    simp only [qwRunL, List.mem_singleton] at hq
    subst hq
    simp only [sqDecAt, lpKidsAt] at h1
    omega

/-- **No word past the squeeze run within the window is a token cell.** -/
theorem LpPlain.claim_off {S d : ℕ} {t : Tree} (h : LpPlain S d t) {fs : FnId → ℕ} {cert : FnId → V → ℕ}
    {p : ℕ × ℕ} (hp : t.Placed coreProgram fs cert p) {i : ℕ} (hi1 : p.2 + S < i) (hi2 : i < p.2 + (2 ^ 64 - 1)) :
    (true, addressOfIndex i) ∉ t.accs coreProgram guestTk := fun hT => by
  obtain ⟨r, -, hr2, hr⟩ := h.1 fs cert p hp _ hT
  have := gpow_eq_win (a := p.2) hr ⟨by omega, hi2⟩ ⟨by omega, by omega⟩
  omega

end
end LeanVM.Guest.B1
