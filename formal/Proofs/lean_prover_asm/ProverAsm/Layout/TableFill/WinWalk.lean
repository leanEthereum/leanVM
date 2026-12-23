module

public import ProverAsm.Layout.TableFill.Win
public import Elf.X64.Sym.Cfg.Rt

/-!
# The windows' checks, by a checker

A fill's windows' checks (`WinSite`): after window `j`'s test (`1 ≤ j < n`), the cut `cw j ne` (`ne` for a nonempty
window); after the last, `cJ`. Each cut's walk ends at the next window's cuts, at the checks' end, or at a stop call
(the `assert_eq!`'s, `stops`), or at a panic site that `TableFillPre` makes unreachable (`panics`, the leaf's conditions
contradicting it: a nonempty window's length not the height, the column count not `n`). `WinSite.leafOk` checks a leaf: a stop call with RSP 8 into the frame, or an edge to the
next cut with the ghosts `σW` (window `j`'s tag and address, the next window's length), its frame covered, the leaf's
conditions saying what the next cut's test is. `WinSite.chain`: from `cw 1 ne` the run reaches a stop or `cJ` with every
window tested, when each walk's leaves pass `leafOk` (`WinSite.Walks`).
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout

@[expose] public section

/-- **A fill's windows' checks**: its frame (`O`), its windows' count, their ghosts, the cut after window `j`'s test
(`cw j ne`), the checks' end (`cJ`), the ghosts an empty window `j` leaves (`σE j`, its address's), the stop calls; the
head (`head`), the ghosts its edges give besides the windows' (`xH`); the panic sites the entry's facts refute
(`panics`). -/
structure WinSite where
  O : Offs
  n : Nat
  G : Gh
  cw : Nat → Bool → Cut2
  cJ : Cut2
  σE : Nat → List (Nat × Sym)
  stops : List Nat
  head : Cut2
  xH : List (Nat × Sym)
  panics : List Nat := []

namespace WinSite

variable (W : WinSite)

/-- The edge's ghosts from window `j`'s cut: the next window's length (`nx` some), window `j`'s tag and address. -/
def σW (j : Nat) (ne : Bool) (nx : Option Bool) : List (Nat × Sym) :=
  (if nx.isSome then [(W.G.l + (j + 1), .load 2 (16 * (j + 1) + 8) 8)] else []) ++
    [(W.G.t + j, .lit (if ne then 1 else 0))] ++ (if ne then [(W.G.a + j, .load 2 (16 * j) 8)] else W.σE j)

/-- The head's edge's ghosts: window `1`'s length, window `0`'s tag and address, the height, `xH`. -/
def σHd (ne : Bool) : List (Nat × Sym) :=
  [(W.G.l + 1, .load 2 24 8), (W.G.t, .lit (if ne then 1 else 0))] ++
    (if ne then [(W.G.a, .load 2 0 8)] else W.σE 0) ++ [(W.G.h, .load 1 88 8)] ++ W.xH

/-- The cut at directive `i` after window `j`'s: the next window's (with its test) or the checks' end. -/
def target (j i : Nat) : Option (Cut2 × Option Bool) :=
  if j + 1 = W.n then (if i == W.cJ.i then some (W.cJ, none) else none)
  else if i == (W.cw (j + 1) true).i then some (W.cw (j + 1) true, some true)
  else if i == (W.cw (j + 1) false).i then some (W.cw (j + 1) false, some false) else none

/-- The leaf's conditions say `b` is `v`. -/
def condOk (cs : List (SBool × Bool)) (b : SBool) (v : Bool) : Bool :=
  cs.contains (b, v) || cs.contains (.not b, !v)

/-- **A leaf of window `j`'s walk**: at a panic site, window `j` nonempty and its length not the height (no run gets
there: `TableFillPre`'s windows are empty or of the height); a stop call, RSP 8 into the frame; or an edge to the
next cut. -/
def leafOk (j : Nat) (ne : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => if W.panics.contains i then ne && condOk lf.conds (cmpH W.G j) false else
    if W.stops.contains i then lf.S.reg .rsp == some (.ptr 0 8) else
    match W.target j i with
    | some (B, nx) =>
      let σ := W.σW j ne nx
      edgeOk2 σ (W.cw j ne) B 11 lf.S [(0, 0, W.O.fsz)] &&
        ((W.cw j ne).dirty ++ [(0, 0, W.O.fsz)]).all (covered σ [] (W.cw j ne) B) &&
        (!ne || condOk lf.conds (cmpH W.G j) true) &&
        (match nx with
          | some ne' => condOk lf.conds (cmpZ (j + 1)) !ne'
          | none => true)
    | none => false
  | _ => false

/-- Window `0`'s length is the height. -/
def cmpH0 : SBool := .cmp .eq .W64 (.load 2 8 8) (.load 1 88 8)

/-- The table's trace rows above the height (region `8`'s word, the context's at `88`): neither below nor equal. -/
def rowsGt : SBool :=
  (SBool.cmp .ult .W64 (.load 8 0 8) (.load 1 88 8)).not.and (SBool.cmp .eq .W64 (.load 8 0 8) (.load 1 88 8)).not

/-- **A leaf of the head's walk**: at a panic site, the column count (RCX at the entry, ghost `2`) not `n`, window
`0` nonempty and its length not the height, or the trace's rows above the height (no run gets there); a stop call; or
an edge to window `1`'s cut, window `0` empty or not (`ne`) as the leaf's conditions say. -/
def headLeafOk (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => if W.panics.contains i then
      condOk lf.conds (.cmp .eq .W64 (.var 2) (.lit W.n)) false ||
        (condOk lf.conds (cmpZ 0) false && condOk lf.conds cmpH0 false) || condOk lf.conds rowsGt true else
    if W.stops.contains i then lf.S.reg .rsp == some (.ptr 0 8) else
    [false, true].any fun ne => [false, true].any fun ne' =>
      let B := W.cw 1 ne'
      let σ := W.σHd ne
      i == B.i && edgeOk2 σ W.head B 11 lf.S [(0, 0, W.O.fsz)] &&
        (W.head.dirty ++ [(0, 0, W.O.fsz)]).all (covered σ [] W.head B) &&
        condOk lf.conds (cmpZ 0) !ne && (!ne || condOk lf.conds cmpH0 true) && condOk lf.conds (cmpZ 1) !ne'
  | _ => false

/-- A cut of the windows' checks: the head's regions and aliases, the frame dirty, no bounds. -/
def shapeOk (B : Cut2) : Bool :=
  B.rs == rsH W.O && B.aliases == aliasH W.O && B.dirty == [(0, 0, W.O.fsz)] && B.bounds == []

/-- **The site's static checks**: the cuts' shapes, the empty windows' ghosts. -/
def Ok : Bool :=
  decide (0 < W.O.fsz) && (List.range' 1 (W.n - 1)).all (fun j => W.shapeOk (W.cw j true) && W.shapeOk (W.cw j false)) &&
    W.shapeOk W.cJ && (List.range W.n).all (fun j => (W.σE j).all (·.1 == W.G.a + j)) && W.shapeOk W.head &&
    decide (1 < W.n) && decide (W.xH.map (·.1)).Nodup && W.xH.all (fun q => decide (26 ≤ q.1) && q.1 != W.G.h &&
      (List.range (W.n + 1)).all fun j => q.1 != W.G.t + j && q.1 != W.G.a + j && q.1 != W.G.l + j)

/-- **The site's walks**: from each window's cut, a walk whose leaves pass `leafOk`. -/
def Walks (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) : Prop :=
  ∀ j, 1 ≤ j → j < W.n → ∀ ne, (match run code jt cuts (W.cw j ne).i (W.cw j ne).S with
    | some lv => lv.all (W.leafOk j ne)
    | none => false) = true

/-- **The head's walk**: its leaves pass `headLeafOk`. -/
def HeadWalk (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) : Prop :=
  (match run code jt cuts W.head.i W.head.S with
    | some lv => lv.all W.headLeafOk
    | none => false) = true

end WinSite

/-- **The padding row shorter than `n`**: a leaf's conditions say its length (the context's word at `16`) is some
`j < n`, the padding row's `panic_bounds_check`'s condition. -/
def padShort (n : Nat) (cs : List (SBool × Bool)) : Bool :=
  (List.range n).any fun j => cs.contains (.cmp .eq .W64 (.load 1 16 8) (.lit j), true)

/-- Directive `d`'s walk from `stopS` ends, every leaf a call of a stop entry returning to `d + 1`. -/
def stopOk (code : List Directive) (jt : List (Nat × Nat)) (d : Nat) : Bool :=
  match run code jt [] d stopS with
  | some lv => lv.all fun lf => match lf.stop with
    | .call l r => stopEntries.contains l && r == d + 1
    | _ => false
  | none => false

/-- **A stop call's site**: from a state at a site whose walk `stopOk` accepts, its 8 bytes below RSP data memory,
the run is at a stop. -/
theorem stop_site [Host] {k : Nat} {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k) {d : Nat}
    (hok : stopOk code jt d = true) {st : MachineState} (hpc : st.pc = Host.addrOf (k + d))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  unfold stopOk at hok
  split at hok
  · rename_i lv hw
    refine stop_call (d' := d + 1) hp hw (fun lf hlf => ?_) hpc h8 hmap
    have hl := List.all_eq_true.mp hok lf hlf
    cases hs : lf.stop with
    | call l r =>
      rw [hs] at hl
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hl
      exact ⟨l, hl.1, by rw [hl.2]⟩
    | _ => rw [hs] at hl; cases hl
  · cases hok

/-- The first entry of a key. -/
theorem lookup_app_cons {β : Type} : ∀ (l : List (Nat × β)) (x : Nat × β) (r : List (Nat × β)), (∀ q ∈ l, q.1 ≠ x.1) →
    (l ++ x :: r).lookup x.1 = some x.2
  | [], x, r, _ => by simp [List.lookup]
  | q :: l, x, r, hl => by
    have h1 := hl q List.mem_cons_self
    simp only [List.cons_append, List.lookup, show (x.1 == q.1) = false from by simpa using h1.symm]
    exact lookup_app_cons l x r fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')

/-- A key absent from `l`. -/
theorem lookup_append_right {β : Type} {l r : List (Nat × β)} {x : Nat} (h : ∀ p ∈ l, p.1 ≠ x) :
    (l ++ r).lookup x = r.lookup x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h1 := h p List.mem_cons_self
    simp only [List.cons_append, List.lookup, show (x == p.1) = false from by simpa using fun e => h1 e.symm]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A key's entry in a list with distinct keys. -/
theorem lookup_of_mem {β : Type} {l : List (Nat × β)} (hnd : (l.map (·.1)).Nodup) {x : Nat × β} (hx : x ∈ l) :
    l.lookup x.1 = some x.2 := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hx
  refine lookup_app_cons l1 x l2 fun q hq e => ?_
  rw [List.map_append, List.map_cons] at hnd
  exact List.disjoint_of_nodup_append hnd (List.mem_map_of_mem hq) (e ▸ List.mem_cons_self)

theorem allOf_mem {α : Type} {P : α → Prop} : ∀ {l : List α} {a : α}, AllOf P l → a ∈ l → P a
  | _ :: _, _, h, .head _ => h.1
  | _ :: _, _, h, .tail _ hm => allOf_mem h.2 hm

theorem condOk_eval [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} (hc : CondsOk env cs) {b : SBool} {v : Bool}
    (h : WinSite.condOk cs b v = true) : b.eval env = v := by
  simp only [WinSite.condOk, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact allOf_mem (P := fun p : SBool × Bool => p.1.eval env = p.2) hc h
  · have := allOf_mem (P := fun p : SBool × Bool => p.1.eval env = p.2) hc h
    simp only [SBool.eval] at this
    cases v <;> simpa using this

theorem and_self64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

/-- Facts that only the windows' ghosts and the frame's bytes change. -/
def XStable (O : Offs) (c : Call) (G : Gh) (X : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g g' d d', (∀ i, (∀ j ≤ c.n, i ≠ G.t + j ∧ i ≠ G.a + j ∧ i ≠ G.l + j) → g' i = g i) → FrameStep O c d d' →
    X g d → X g' d'

section
variable [Host] {k : Nat} {c : Call} (he : Entry c) {W : WinSite} (hS : W.O.fsz ≤ c.S)
include he hS

omit he hS in
/-- **A leaf at a stop call** of a fill's cut whose first region is the frame: the run is at a stop. -/
theorem fill_stop {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) A P g st)
    (hA0 : A.rs[0]? = some (17, W.O.fsz + 8)) (hf0 : 0 < W.O.fsz) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat}
    (hs : ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st)
    (hpc : st'.pc = Host.addrOf (k + d)) : Eventually (step1 Host.exe) AtStop st' := by
  have h0 : (A.envAt k g st.data).regions[0]? = some (g 17, W.O.fsz + 8) := by
    change (A.regions g)[0]? = _
    rw [Cut.regions_get, hA0]
    rfl
  exact hA.stop_leaf h0 (by omega) hm hrsp hs hpc

omit hS in
/-- **No run reaches a panic leaf of window `j`'s walk**: its conditions say window `j` is nonempty and its length not
the height, which `TableFillPre`'s windows (empty or of the height) contradict. -/
theorem win_panic (hn : W.n = c.n) {j : Nat} {ne : Bool} (hjn : j < W.n) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) (W.cw j ne) (fun g d => WinsP W.G c j (some ne) g ∧ P g d)
      g st) {cs : List (SBool × Bool)} (hcs : CondsOk ((W.cw j ne).envAt k g st.data) cs)
    (h : (ne && WinSite.condOk cs (cmpH W.G j) false) = true) : False := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨rfl, hc⟩ := h
  have hv := condOk_eval hcs hc
  obtain ⟨hgh, -, hnx⟩ := hA.p.1
  obtain ⟨hl, hne⟩ := hnx true rfl
  have hjl : j < c.a.windows.length := by rw [he.winLen, ← hn]; exact hjn
  have hw : c.win j = c.a.windows[j] := by simp [Call.win, hjl]
  have hlen : (c.win j).2 = c.a.height := by
    rw [hw]; exact (he.winsH _ (List.getElem_mem hjl)).resolve_left (by rw [← hw]; exact hne.mp rfl)
  have hh64 := (he.ctxAt.2.2.2.2.2.2 : UsizeAt c.m0.dmem (off c.ctx 88) c.a.height).1
  change CmpOp.apply .eq .W64 (g (W.G.l + j)) (g W.G.h) = false at hv
  rw [hl, hgh, hlen, ProverX64V3Clmul.Trace.eq_apply hh64 hh64] at hv
  simp at hv

/-- **No run reaches a panic leaf of the head's walk**: its conditions say the column count is not `n`, window `0`
is nonempty and its length not the height, or the trace's rows are above the height, which `TableFillPre`
contradicts. -/
theorem head_panic (hn : W.n = c.n) (h1 : 0 < W.n) (hrows : W.O.rowsLen = traceRowsOff c.kind + 24)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) W.head P g st)
    (hAr : W.head.rs = rsH W.O) (hAa : W.head.aliases = aliasH W.O)
    (hAd : ∀ q ∈ W.head.dirty, q = (0, 0, W.O.fsz) ∨ q = (10, 0, 8)) {cs : List (SBool × Bool)}
    (hcs : CondsOk (W.head.envAt k g st.data) cs)
    (h : (WinSite.condOk cs (.cmp .eq .W64 (.var 2) (.lit W.n)) false ||
      (WinSite.condOk cs (cmpZ 0) false && WinSite.condOk cs WinSite.cmpH0 false) ||
        WinSite.condOk cs WinSite.rowsGt true) = true) : False := by
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  have hht : (W.head.envAt k g st.data).load 1 88 8 = BitVec.ofNat 64 c.a.height :=
    ctx_word he hS hA hAr hAa hAd (by decide) he.ctxAt.2.2.2.2.2.2
  have hh64 := (he.ctxAt.2.2.2.2.2.2 : UsizeAt c.m0.dmem (off c.ctx 88) c.a.height).1
  rcases h with (hc | ⟨hz, hc⟩) | hr
  rotate_right
  · have hv := condOk_eval hcs hr
    have hrw := rowsCount_word he hS hA hAr hAa hAd hrows
    have hle := he.rowsLe
    change (!CmpOp.apply .ult .W64 ((W.head.envAt k g st.data).load 8 0 8) ((W.head.envAt k g st.data).load 1 88 8) &&
      !CmpOp.apply .eq .W64 ((W.head.envAt k g st.data).load 8 0 8) ((W.head.envAt k g st.data).load 1 88 8)) =
        true at hv
    rw [hrw, hht, ProverX64V3Clmul.Trace.ult_apply (by omega) hh64,
      ProverX64V3Clmul.Trace.eq_apply (by omega) hh64] at hv
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
    omega
  · have hv := condOk_eval hcs hc
    have hg2 : g 2 = BitVec.ofNat 64 c.n := by
      have h2 : g 2 = reg c.m0 .rcx := hA.fixed.regs .rcx
      rw [h2, ← he.rcx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hn64 : c.n < 2 ^ 64 := he.rcx ▸ BitVec.isLt _
    change CmpOp.apply .eq .W64 (g 2) (BitVec.ofNat 64 W.n) = false at hv
    rw [hg2, hn, ProverX64V3Clmul.Trace.eq_apply hn64 hn64] at hv
    simp at hv
  · have hvz := condOk_eval hcs hz
    have hvc := condOk_eval hcs hc
    have hc0 : 0 < c.n := hn ▸ h1
    have hw01 := (win_at he (j := 0) hc0).2
    have hw0 := wsl_word he hS hA hAr hAa hAd (o := 8) (by omega) hw01
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((W.head.envAt k g st.data).load 2 8 8)
      ((W.head.envAt k g st.data).load 2 8 8)) (BitVec.ofNat 64 0) = false at hvz
    change CmpOp.apply .eq .W64 ((W.head.envAt k g st.data).load 2 8 8)
      ((W.head.envAt k g st.data).load 1 88 8) = false at hvc
    rw [hw0, and_self64, ProverX64V3Clmul.Trace.eq_apply hw01.1 (by decide)] at hvz
    rw [hw0, hht, ProverX64V3Clmul.Trace.eq_apply hw01.1 hh64] at hvc
    have hjl : 0 < c.a.windows.length := by rw [he.winLen]; exact hc0
    have hw : c.win 0 = c.a.windows[0] := by simp [Call.win, hjl]
    rcases he.winsH _ (List.getElem_mem hjl) with h0 | h0 <;> rw [← hw] at h0 <;> simp_all

omit hS in
/-- **No run reaches the padding row's `panic_bounds_check`**: at a cut with the head's regions and aliases, its
leaf's conditions say the padding row is shorter than its `n` words, which `TableFillPre`'s padding row contradicts. -/
theorem pad_panic {O : Offs} (hO : O.fsz ≤ c.S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hAr : A.rs = rsH O)
    (hAa : A.aliases = aliasH O) (hAd : ∀ q ∈ A.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8)) {n : Nat}
    (hpad : c.kind.padding.size = n) {cs : List (SBool × Bool)} (hcs : CondsOk (A.envAt k g st.data) cs)
    (h : padShort n cs = true) : False := by
  obtain ⟨j, hj, hc⟩ := List.any_eq_true.mp h
  rw [List.mem_range] at hj
  have hv := mem_of_allOf hcs (List.contains_iff_mem.mp hc)
  obtain ⟨⟨pp, ⟨-, -, -, hlen, -⟩, -⟩, -⟩ := he.ctxAt
  have hl16 := ctx_word he hO hA hAr hAa hAd (by decide) hlen
  rw [hpad] at hl16
  have hn : n < 2 ^ 64 := hpad ▸ hlen.1
  change CmpOp.apply .eq .W64 ((A.envAt k g st.data).load 1 16 8) (BitVec.ofNat 64 j) = true at hv
  rw [hl16, ProverX64V3Clmul.Trace.eq_apply hn (by omega)] at hv
  simp only [decide_eq_true_eq] at hv
  omega

/-- **A step of the windows' checks**: from window `j`'s cut, the run reaches a stop, the next window's cut or, after
the last, the checks' end, every window up to the next tested. -/
theorem WinSite.step (hW : W.Ok = true) (hn : W.n = c.n) (hG : W.G.Ok c.n) {code : List Directive}
    {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (hws : W.Walks code jt cuts)
    (hs : ∀ d ∈ W.stops, ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XStable W.O c W.G X) {j : Nat} {ne : Bool} (hj1 : 1 ≤ j) (hjn : j < W.n)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) (W.cw j ne) (fun g d => WinsP W.G c j (some ne) g ∧ X g d)
      g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      (∃ ne' g', j + 1 < W.n ∧ At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) (W.cw (j + 1) ne')
        (fun g d => WinsP W.G c (j + 1) (some ne') g ∧ X g d) g' st') ∨
      (j + 1 = W.n ∧ ∃ g', At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) W.cJ
        (fun g d => WinsP W.G c W.n none g ∧ X g d) g' st')) st := by
  have hok := hws j hj1 hjn ne
  simp only [WinSite.Ok, Bool.and_eq_true, List.all_eq_true, List.mem_range', List.mem_range] at hW
  obtain ⟨⟨⟨⟨⟨⟨⟨hf0, hcw⟩, hcJ⟩, hσE⟩, -⟩, -⟩, -⟩, -⟩ := hW
  rw [decide_eq_true_eq] at hf0
  have shape : ∀ {B : Cut2}, W.shapeOk B = true →
      B.rs = rsH W.O ∧ B.aliases = aliasH W.O ∧ B.dirty = [(0, 0, W.O.fsz)] ∧ B.bounds = [] := fun h => by
    simp only [WinSite.shapeOk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hAs : W.shapeOk (W.cw j ne) = true := by
    have := hcw j ⟨j - 1, by omega, by omega⟩
    cases ne
    · exact this.2
    · exact this.1
  obtain ⟨hAr, hAa, hAd, -⟩ := shape hAs
  split at hok
  · rename_i lv hr
    refine hA.walk hp hr (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' hh => ?_)
    · have h := List.all_eq_true.mp hok lf hlf
      unfold WinSite.leafOk at h
      rcases lf with ⟨cs, S, stop⟩
      cases stop <;> simp_all [Stop.RetOk]
    · obtain ⟨hm, hcs, hpc⟩ := hh
      have h := List.all_eq_true.mp hok lf hlf
      rcases lf with ⟨cs, S, stop⟩
      unfold WinSite.leafOk at h
      cases stop with
      | «at» i =>
        dsimp only at h hpc
        split at h
        · exact (win_panic he hn hjn hA hcs h).elim
        split at h
        · rename_i hst
          exact (fill_stop hA (by rw [hAr]; rfl) hf0 hm (by simpa using h) (hs i (by simpa using hst)) hpc).mono
            fun _ h => .inl h
        · split at h
          · rename_i B nx htg
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨⟨hed, hcov⟩, hcH⟩, hcZ⟩ := h
            -- the target and its test
            have hB : B.i = i ∧ W.shapeOk B = true ∧ ((j + 1 < W.n ∧ ∃ ne', nx = some ne' ∧ B = W.cw (j + 1) ne') ∨
                (j + 1 = W.n ∧ nx = none ∧ B = W.cJ)) := by
              unfold WinSite.target at htg
              split at htg
              · split at htg
                · rename_i h1 h2
                  cases htg
                  exact ⟨(beq_iff_eq.mp h2).symm, hcJ, .inr ⟨h1, rfl, rfl⟩⟩
                · cases htg
              · rename_i h1
                have hlt : j + 1 < W.n := by omega
                split at htg
                · rename_i h2; cases htg
                  exact ⟨(beq_iff_eq.mp h2).symm, (hcw (j + 1) ⟨j, by omega, by omega⟩).1,
                    .inl ⟨hlt, true, rfl, rfl⟩⟩
                · split at htg
                  · rename_i h3; cases htg
                    exact ⟨(beq_iff_eq.mp h3).symm, (hcw (j + 1) ⟨j, by omega, by omega⟩).2,
                      .inl ⟨hlt, false, rfl, rfl⟩⟩
                  · cases htg
            obtain ⟨hBi, hBs, hBt⟩ := hB
            obtain ⟨hBr, hBa, -, hBb⟩ := shape hBs
            have hσ : ∀ q ∈ W.σW j ne nx, q.1 = W.G.t + j ∨ q.1 = W.G.a + j ∨ q.1 = W.G.l + (j + 1) := by
              intro q hq
              simp only [WinSite.σW, List.mem_append, List.mem_singleton] at hq
              rcases hq with (hq | rfl) | hq
              · split at hq
                · rw [List.mem_singleton] at hq; subst hq; exact .inr (.inr rfl)
                · cases hq
              · exact .inl rfl
              · split at hq
                · rw [List.mem_singleton] at hq; subst hq; exact .inr (.inl rfl)
                · exact .inr (.inl (beq_iff_eq.mp (hσE j hjn q hq)))
            have hd := hG.2.2.2.2
            have ht : (W.σW j ne nx).lookup (W.G.t + j) = some (.lit (if ne then 1 else 0)) := by
              have := lookup_app_cons (if nx.isSome then [(W.G.l + (j + 1), Sym.load 2 (16 * (j + 1) + 8) 8)] else [])
                (W.G.t + j, Sym.lit (if ne then 1 else 0)) (if ne then [(W.G.a + j, Sym.load 2 (16 * j) 8)] else W.σE j)
                (fun q hq => by
                  split at hq
                  · rw [List.mem_singleton] at hq; subst hq
                    have := (hd j (by omega) (j + 1) (by omega)).2.1; exact fun e => this e.symm
                  · cases hq)
              simpa [WinSite.σW] using this
            have ha : ne = true → (W.σW j ne nx).lookup (W.G.a + j) = some (.load 2 (16 * j) 8) := by
              intro hne; subst hne
              have := lookup_app_cons ((if nx.isSome then [(W.G.l + (j + 1), Sym.load 2 (16 * (j + 1) + 8) 8)]
                else []) ++ [(W.G.t + j, Sym.lit 1)]) (W.G.a + j, Sym.load 2 (16 * j) 8) []
                (fun q hq => by
                  simp only [List.mem_append, List.mem_singleton] at hq
                  rcases hq with hq | rfl
                  · split at hq
                    · rw [List.mem_singleton] at hq; subst hq
                      exact fun e => (hd j (by omega) (j + 1) (by omega)).2.2.1 e.symm
                    · cases hq
                  · exact fun e => (hd j (by omega) j (by omega)).1 e)
              simpa [WinSite.σW] using this
            have hl : ∀ ne', nx = some ne' →
                (W.σW j ne nx).lookup (W.G.l + (j + 1)) = some (.load 2 (16 * (j + 1) + 8) 8) := by
              intro ne' hn; subst hn
              simp [WinSite.σW]
            have hcz : ∀ ne', nx = some ne' → (cmpZ (j + 1)).eval (W.cw j ne |>.envAt k g st.data) = !ne' := by
              intro ne' hn; subst hn
              exact condOk_eval hcs hcZ
            have hc : ne = true → (cmpH W.G j).eval (W.cw j ne |>.envAt k g st.data) = true := by
              intro hne; subst hne
              exact condOk_eval hcs (by simpa using hcH)
            have hX' : ∀ g' : Nat → BitVec 64, (∀ i, (∀ q ∈ W.σW j ne nx, q.1 ≠ i) → g' i = g i) →
                FrameStep W.O c st.data st'.data → X g' st'.data :=
              fun g' h' hfs => hX g g' _ _ (fun i hi => h' i fun q hq e => by
                obtain ⟨a1, a2, a3⟩ := hi j (by omega)
                have b3 := (hi (j + 1) (by omega)).2.2
                rcases hσ q hq with h | h | h <;> omega) hfs hA.p.2
            have hpc' : st'.pc = Host.addrOf (k + B.i) := by rw [hBi]; exact hpc
            rcases hBt with ⟨hlt, ne', rfl, rfl⟩ | ⟨heq, rfl, rfl⟩
            · exact .done _ (.inr (.inl ⟨ne', _, hlt, win_edge he hS hG (by omega)
                (fun _ _ => by rw [← hn]; exact hlt) hA hAr hAa hAd hBr hBa hBb hm hpc' hσ hed hcov ht ha hl hc
                hcz hX'⟩))
            · refine .done _ (.inr (.inr ⟨heq, gOf (W.σW j ne none) ((W.cw j ne).envAt k g st.data), ?_⟩))
              rw [← heq]
              exact (win_edge he hS hG (by omega)
                (fun _ h => by cases h) hA hAr hAa hAd hBr hBa hBb hm hpc' hσ hed hcov ht ha hl hc hcz hX')
          · cases h
      | _ => cases h
  · cases hok

/-- **The windows' checks**: from window `j`'s cut, the run reaches a stop or the checks' end, every window tested. -/
theorem WinSite.chain (hW : W.Ok = true) (hn : W.n = c.n) (hG : W.G.Ok c.n) {code : List Directive}
    {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (hws : W.Walks code jt cuts)
    (hs : ∀ d ∈ W.stops, ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XStable W.O c W.G X) :
    ∀ d j ne g st, W.n = j + d → 1 ≤ j → j < W.n →
      At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) (W.cw j ne) (fun g d => WinsP W.G c j (some ne) g ∧ X g d)
        g st →
      Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False)
        W.cJ (fun g d => WinsP W.G c W.n none g ∧ X g d) g' st') st
  | d, j, ne, g, st, hd, hj1, hjn, hA => by
    refine Eventually.bind (W.step he hS hW hn hG hp hws hs hX hj1 hjn hA) fun st' h => ?_
    rcases h with h | ⟨ne', g', hlt, h⟩ | ⟨-, g', h⟩
    · exact .done _ (.inl h)
    · exact WinSite.chain hW hn hG hp hws hs hX (d - 1) (j + 1) ne' g' st' (by omega) (by omega) hlt h
    · exact .done _ (.inr ⟨g', h⟩)
  termination_by d => d

/-- **The head's step**: from the head, the run reaches a stop or window `1`'s cut, window `0` tested; the facts `X` of
the head's other ghosts (`xH`) from the caller, at their values in the head's environment. -/
theorem WinSite.headStep (hW : W.Ok = true) (hn : W.n = c.n) (hG : W.G.Ok c.n)
    (hrows : W.O.rowsLen = traceRowsOff c.kind + 24) {code : List Directive}
    {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (hhw : W.HeadWalk code jt cuts)
    (hs : ∀ d ∈ W.stops, ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st)
    {X : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 W.O.fsz (Out W.O c) (fun _ _ => False) W.head P g st)
    (hX : ∀ (g' : Nat → BitVec 64) (d : MachineData), (∀ q ∈ W.xH, g' q.1 = q.2.eval (W.head.envAt k g st.data)) →
      FrameStep W.O c st.data d → X g' d) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ ne' g', At2 k c.m0 W.O.fsz (Out W.O c)
      (fun _ _ => False) (W.cw 1 ne') (fun g d => WinsP W.G c 1 (some ne') g ∧ X g d) g' st') st := by
  have hW' := hW
  simp only [WinSite.Ok, Bool.and_eq_true, List.all_eq_true, List.mem_range', List.mem_range,
    decide_eq_true_eq] at hW'
  obtain ⟨⟨⟨⟨⟨⟨⟨hf0, hcw⟩, -⟩, hσE⟩, hhd⟩, hn1⟩, hnd⟩, hxH⟩ := hW'
  have shape : ∀ {B : Cut2}, W.shapeOk B = true →
      B.rs = rsH W.O ∧ B.aliases = aliasH W.O ∧ B.dirty = [(0, 0, W.O.fsz)] ∧ B.bounds = [] := fun h => by
    simp only [WinSite.shapeOk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  obtain ⟨hAr, hAa, hAd, -⟩ := shape hhd
  have hAd' : ∀ q ∈ W.head.dirty, q = (0, 0, W.O.fsz) ∨ q = (10, 0, 8) := fun q hq => by
    rw [hAd, List.mem_singleton] at hq; exact .inl hq
  have hd := hG.2.2.2.2
  obtain ⟨g1, g2, g3, g4, -⟩ := hG
  have hxk : ∀ q ∈ W.xH, 26 ≤ q.1 ∧ q.1 ≠ W.G.h ∧ ∀ j ≤ W.n, q.1 ≠ W.G.t + j ∧ q.1 ≠ W.G.a + j ∧ q.1 ≠ W.G.l + j :=
    fun q hq => by
      have h := hxH q hq
      simp only [bne_iff_ne, ne_eq] at h
      exact ⟨h.1.1, h.1.2, fun j hj => ⟨(h.2 j (by omega)).1.1, (h.2 j (by omega)).1.2, (h.2 j (by omega)).2⟩⟩
  -- the edge's ghosts
  have hσ26 : ∀ ne, ∀ q ∈ W.σHd ne, 26 ≤ q.1 := fun ne q hq => by
    simp only [WinSite.σHd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (((rfl | rfl) | hq) | rfl) | hq
    · show 26 ≤ W.G.l + 1; omega
    · exact g1
    · split at hq
      · rw [List.mem_singleton] at hq; subst hq; exact g2
      · rw [beq_iff_eq.mp (hσE 0 (by omega) q hq)]; simpa using g2
    · exact g4
    · exact (hxk q hq).1
  have hwin : ∀ {j}, j < c.n → UsizeAt c.m0.dmem (off c.wsl (16 * j)) (c.win j).1.toNat ∧
      UsizeAt c.m0.dmem (off c.wsl (16 * j + 8)) (c.win j).2 := fun hj => win_at he hj
  have hht : (W.head.envAt k g st.data).load 1 88 8 = BitVec.ofNat 64 c.a.height :=
    ctx_word he hS hA hAr hAa hAd' (by decide) he.ctxAt.2.2.2.2.2.2
  obtain ⟨hw00, hw01⟩ := hwin (j := 0) (by omega)
  obtain ⟨-, hw11⟩ := hwin (j := 1) (by omega)
  have hadr : (W.head.envAt k g st.data).load 2 0 8 = (c.win 0).1 := by
    rw [wsl_word he hS hA hAr hAa hAd' (by omega) hw00, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hw0 := wsl_word he hS hA hAr hAa hAd' (o := 8) (by omega) hw01
  have hw1 := wsl_word he hS hA hAr hAa hAd' (o := 24) (by omega) hw11
  have hh64 := (he.ctxAt.2.2.2.2.2.2 : UsizeAt c.m0.dmem (off c.ctx 88) c.a.height).1
  unfold WinSite.HeadWalk at hhw
  split at hhw
  · rename_i lv hr
    refine hA.walk hp hr (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' hh => ?_)
    · have h := List.all_eq_true.mp hhw lf hlf
      unfold WinSite.headLeafOk at h
      rcases lf with ⟨cs, S, stop⟩
      cases stop <;> simp_all [Stop.RetOk]
    · obtain ⟨hm, hcs, hpc⟩ := hh
      have h := List.all_eq_true.mp hhw lf hlf
      rcases lf with ⟨cs, S, stop⟩
      unfold WinSite.headLeafOk at h
      cases stop with
      | «at» i =>
        dsimp only at h hpc
        split at h
        · exact (head_panic he hS hn (by omega) hrows hA hAr hAa hAd' hcs h).elim
        split at h
        · rename_i hst
          exact (fill_stop hA (by rw [hAr]; rfl) (by omega) hm (by simpa using h) (hs i (by simpa using hst))
            hpc).mono fun _ h => .inl h
        · obtain ⟨ne, -, h⟩ := List.any_eq_true.mp h
          obtain ⟨ne', -, h⟩ := List.any_eq_true.mp h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨⟨hi, hed⟩, hcov⟩, hz0⟩, hc⟩, hz1⟩ := h
          have hBs : W.shapeOk (W.cw 1 ne') = true := by
            have := hcw 1 ⟨0, by omega, rfl⟩
            cases ne'
            · exact this.2
            · exact this.1
          obtain ⟨hBr, hBa, -, hBb⟩ := shape hBs
          let env := W.head.envAt k g st.data
          have hA0 : ∀ q ∈ (if ne then [(W.G.a, Sym.load 2 0 8)] else W.σE 0), q.1 = W.G.a := fun q hq => by
            split at hq
            · rw [List.mem_singleton] at hq; subst hq; rfl
            · simpa using beq_iff_eq.mp (hσE 0 (by omega) q hq)
          have d0 := hd 0 (by omega) 1 (by omega)
          have d1 := hd 0 (by omega) 0 (by omega)
          have d2 := hd 1 (by omega) 1 (by omega)
          simp only [Nat.add_zero] at d0 d1 d2
          have lh : (W.σHd ne).lookup W.G.h = some (.load 1 88 8) := by
            have := lookup_app_cons ([(W.G.l + 1, Sym.load 2 24 8), (W.G.t, Sym.lit (if ne then 1 else 0))] ++
              (if ne then [(W.G.a, Sym.load 2 0 8)] else W.σE 0)) (W.G.h, Sym.load 1 88 8) W.xH (fun q hq => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with (rfl | rfl) | hq
                · exact fun e => d2.2.2.2.2.2 e.symm
                · exact fun e => d1.2.2.2.1 e.symm
                · rw [hA0 q hq]; exact fun e => d1.2.2.2.2.1 e.symm)
            simpa [WinSite.σHd] using this
          have lt : (W.σHd ne).lookup W.G.t = some (.lit (if ne then 1 else 0)) := by
            have := lookup_app_cons [(W.G.l + 1, Sym.load 2 24 8)] (W.G.t, Sym.lit (if ne then 1 else 0))
              ((if ne then [(W.G.a, Sym.load 2 0 8)] else W.σE 0) ++ (W.G.h, Sym.load 1 88 8) :: W.xH)
              (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact fun e => d0.2.1 e.symm)
            simpa [WinSite.σHd] using this
          have la : ne = true → (W.σHd ne).lookup W.G.a = some (.load 2 0 8) := fun hne => by
            subst hne
            have := lookup_app_cons [(W.G.l + 1, Sym.load 2 24 8), (W.G.t, Sym.lit 1)] (W.G.a, Sym.load 2 0 8)
              ((W.G.h, Sym.load 1 88 8) :: W.xH) (fun q hq => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl
                · exact fun e => d0.2.2.1 e.symm
                · exact fun e => d1.1 e)
            simpa [WinSite.σHd] using this
          have ll : (W.σHd ne).lookup (W.G.l + 1) = some (.load 2 24 8) := by
            simp [WinSite.σHd]
          have lx : ∀ q ∈ W.xH, (W.σHd ne).lookup q.1 = some q.2 := fun q hq => by
            obtain ⟨-, x1, x2⟩ := hxk q hq
            have hpre : ∀ p ∈ [(W.G.l + 1, Sym.load 2 24 8), (W.G.t, Sym.lit (if ne then 1 else 0))] ++
                (if ne then [(W.G.a, Sym.load 2 0 8)] else W.σE 0) ++ [(W.G.h, Sym.load 1 88 8)], p.1 ≠ q.1 :=
              fun p hp e => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with ((rfl | rfl) | hp) | rfl
                · exact (x2 1 (by omega)).2.2 e.symm
                · exact (x2 0 (by omega)).1 (by simpa using e.symm)
                · exact (x2 0 (by omega)).2.1 (by rw [← e, hA0 p hp]; simp)
                · exact x1 e.symm
            show (_ ++ W.xH).lookup q.1 = _
            rw [lookup_append_right hpre]
            exact lookup_of_mem (by simpa using hnd) hq
          have gv : ∀ {j : Nat} {e : Sym}, (W.σHd ne).lookup j = some e → gOf (W.σHd ne) env j = e.eval env :=
            fun h => by show (sv _ _).eval env = _; rw [sv, h]; rfl
          refine .done _ (.inr ⟨ne', _, head_edge he hS hA hAr hAa hBr hBa hBb hm (by rw [← hi]; exact hpc) (hσ26 ne)
            hed hcov fun hfs => ⟨wins_first lh hht lt la hadr hw0 hw01.1 hh64 (condOk_eval hcs hz0) ?_ ll hw1 hw11.1
              (condOk_eval hcs hz1), hX _ _ (fun q hq => gv (lx q hq)) hfs⟩⟩)
          intro hne
          subst hne
          exact condOk_eval (b := WinSite.cmpH0) hcs (by simpa using hc)
      | _ => cases h
  · cases hhw

end

end

end ProverAsm.Layout.TableFill
