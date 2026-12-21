/-
  LeanVM.Guest.B1.Tables.VtC.Lift

  `verify_tables` for `completeAt_flatDem`: its body's kernel facts, its three frame runs, its callees as
  `KidDem`s (the pure ones of its prefix at one valuation, the three tail rounds, the rounds loop and
  `eq_prefix_chain_rev`) and their bounds.
-/

module

public import LeanVM.Guest.B1.Common.Demands
public import LeanVM.Guest.B1.Tables.VtC.ADefs
public import LeanVM.Guest.B1.Tables.VtC.Calls
public import LeanVM.Guest.B1.Tables.VtC.Flat
public import LeanVM.Guest.B1.Tables.Kids.PlainRoundAt
public import LeanVM.Guest.B1.Tables.Kids.Loop10C
public import LeanVM.Guest.Memory.LiftPure
public import LeanVM.Guest.B1.Common.RunsInj
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# `verify_tables`, placed with demands

`verify_tables` is flat (`vt_flat`), no loop, its body `vtPre ⧺ [ret vtRets]` (`vt_body`). It keeps three
runs of thirteen cells in its frame (`vt_addrs`): the bytecode share's last state at `bfs0@1~4` (cells from
the certificate's cell of `nxt[0]@2`), which the first tail round absorbs from; the table sumcheck's first
state at `s61.i0:fs_store.s1#0` (from `nxt[0]@3`), the rounds loop's first record's state; and the state it returns, at
`s87.i1:fs_ptr.s1#0` (from `nxt[0]@54`). `vtLret`, `vtLfr`: those runs at a frame pointer; they fit the frame
(`Lift.RunsFit`) and lie apart when the certificate places them so (`VtRunsApart`).

Its `128` calls: the `123` before `bfs0@1` (`vtPreA`) call functions placing nothing, the last
five (`vtPreB`) are the three `plain_round`s, `verify_tables_loop0` (entered iff `0 < n`) and
`eq_prefix_chain_rev`. `VtKidsIn`: the data the callees take; `VtKidsIn.kids`: the prefix's calls at the
valuation `σS fp` reading `LinP fp` (`pureKidD`), then the five others (`otrK`, `loopK`, `epcK`), whose words
follow the frame pointers before them: round `k + 1` absorbs from the run round `k` returns, at its frame
pointer plus the certificate's cell of `.n 19`; the loop's records name the runs of its frames.
`vt_tailDem`: the five complete with an empty demand within their bounds.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr loopOut)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## Kernel facts of the body -/

theorem vt_find : coreProgram.find? fn_idx% «verify_tables» = some fn% «verify_tables» :=
  coreProgram_find?_at (j := idx% «verify_tables») rfl

theorem vt_body : (fn% «verify_tables»).body = vtPre ⧺ [.ret vtRets] := by
  obtain ⟨fn, hf, -, hb⟩ := vtFound
  rw [vt_find] at hf
  rw [Option.some.inj hf]
  exact hb

theorem vt_paramsL : (fn% «verify_tables»).params = (List.range 17).map V.n := by
  obtain ⟨fn, hf, hp, -⟩ := vtFound
  rw [vt_find] at hf
  rw [Option.some.inj hf]
  exact hp

theorem vt_flat : vtPre.all Stmt.flat = true := by decide +kernel

theorem vt_not_loop : coreProgram.loop fn_idx% «verify_tables» = false := by decide +kernel

theorem vt_noLoadIte : vtPre.all noLoadIte = true := by decide +kernel

/-- **`verify_tables`' three `frameAddr`s.** -/
theorem vt_addrs : vtPre.filterMap Main.Stmt.addrS = [(.n (val% «verify_tables» "bfs0@1~4"),
    .n (val% «verify_tables» "nxt[0]@2")), (.n (val% «verify_tables» "s61.i0:fs_store.s1#0"),
    .n (val% «verify_tables» "nxt[0]@3")), (.n vtPtr, .n vtLastOut)] := by
  decide +kernel

/-! ## The frame runs -/

/-- A run's first cell, `verify_tables` framed at `fp`: the certificate's cell of `.n r`. -/
def vtRunAt (cert : FnId → V → ℕ) (r fp : ℕ) : ℕ := fp + cert fn_idx% «verify_tables» (.n r)

/-- **The certificate places `verify_tables`' three runs of thirteen cells apart.** -/
def VtRunsApart (cert : FnId → V → ℕ) : Prop :=
  (cert fn_idx% «verify_tables» (.n (val% «verify_tables» "nxt[0]@2")) + 13 ≤ cert fn_idx% «verify_tables» (.n
  (val% «verify_tables» "nxt[0]@3")) ∨
      cert fn_idx% «verify_tables» (.n (val% «verify_tables» "nxt[0]@3")) + 13 ≤ cert fn_idx% «verify_tables» (.n
      (val% «verify_tables» "nxt[0]@2"))) ∧
    (cert fn_idx% «verify_tables» (.n (val% «verify_tables» "nxt[0]@2")) + 13 ≤ cert fn_idx% «verify_tables»
    (.n vtLastOut) ∨
      cert fn_idx% «verify_tables» (.n vtLastOut) + 13 ≤ cert fn_idx% «verify_tables» (.n
      (val% «verify_tables» "nxt[0]@2"))) ∧
    (cert fn_idx% «verify_tables» (.n (val% «verify_tables» "nxt[0]@3")) + 13 ≤ cert fn_idx% «verify_tables»
    (.n vtLastOut) ∨
      cert fn_idx% «verify_tables» (.n vtLastOut) + 13 ≤ cert fn_idx% «verify_tables» (.n
      (val% «verify_tables» "nxt[0]@3")))

/-- The returned run: the final state `S'`. -/
def vtLret (cert : FnId → V → ℕ) (S' : KeccakState) (fp : ℕ) : Main.Layout := [(vtRunAt cert vtLastOut fp, cellsList S')]

/-- The two other runs: the first tail round's state `S1`, the table sumcheck's first state `S2`. -/
def vtLfr (cert : FnId → V → ℕ) (S1 S2 : KeccakState) (fp : ℕ) : Main.Layout :=
  [(vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp, cellsList S1),
  (vtRunAt cert (val% «verify_tables» "nxt[0]@3") fp, cellsList S2)]

private theorem vt_mem_pos {s : Stmt} {n : ℕ} (h : stmtsEqb [s] ((vtPre.drop n).take 1) = true) : s ∈ vtPre := by
  have e := stmtsEqb_sound h
  have : s ∈ (vtPre.drop n).take 1 := by rw [← e]; simp
  exact List.mem_of_mem_drop (List.mem_of_mem_take this)

private theorem vt_runBcState : stmtsEqb [.atom (.frameAddr (.n (val% «verify_tables» "bfs0@1~4")) (.n
    (val% «verify_tables» "nxt[0]@2") :: (List.range 12).map fun i ↦ .n ((val% «verify_tables» "nxt[1]@2") + i)))]
    ((vtPre.drop (pos% «verify_tables» "bfs0@1~4")).take 1) = true := by rw [vtPre_drop]; decide +kernel

private theorem vt_runZcState : stmtsEqb [.atom (.frameAddr (.n (val% «verify_tables» "s61.i0:fs_store.s1#0")) (.n
    (val% «verify_tables» "nxt[0]@3") :: (List.range 12).map fun i ↦ .n ((val% «verify_tables» "nxt[1]@3") + i)))]
    ((vtPre.drop (pos% «verify_tables» "s61.i0:fs_store.s1#0")).take 1) = true := by rw [vtPre_drop]; decide +kernel

private theorem vt_runRet : stmtsEqb [.atom (.frameAddr (.n vtPtr) (.n vtLastOut :: (List.range 12).map fun i ↦ .n
    ((val% «verify_tables» "nxt[1]@54") + i)))]
    ((vtPre.drop vtPtrAt).take 1) = true := by rw [vtPre_drop]; decide +kernel

private theorem vt_runAtom {p r : V} {rs : List V} {n : ℕ}
    (h : stmtsEqb [.atom (.frameAddr p (r :: rs))] ((vtPre.drop n).take 1) = true) :
    Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms (fn% «verify_tables»).body := by
  rw [vt_body]
  exact Lift.mem_blockAtoms (List.mem_append_left _ (vt_mem_pos h))

private theorem vt_runFit (hfit : Lift.RunsFit fs cert) {p r : V} {rs : List V} {n : ℕ}
    (h : stmtsEqb [.atom (.frameAddr p (r :: rs))] ((vtPre.drop n).take 1) = true) :
    cert fn_idx% «verify_tables» r + (rs.length + 1) ≤ fs fn_idx% «verify_tables» :=
  hfit _ _ vt_find p r rs (vt_runAtom h)

/-- **Cells holding one value each place `verify_tables`' three runs apart**: their values are disjoint. -/
theorem vtRunsApart_of_inj (h : RunsInj cert) : VtRunsApart cert := by
  have a1 := vt_runAtom vt_runBcState
  have a2 := vt_runAtom vt_runZcState
  have a3 := vt_runAtom vt_runRet
  have hl : ∀ k k', (V.n k :: (List.range 12).map fun i ↦ V.n (k' + i)).length = 13 := by simp
  exact ⟨h.apart vt_find a1 a2 (hl _ _) (hl _ _) (by decide) (by decide),
    h.apart vt_find a1 a3 (hl _ _) (hl _ _) (by decide) (by decide),
    h.apart vt_find a2 a3 (hl _ _) (hl _ _) (by decide) (by decide)⟩

private theorem vt_run_mem (σ : Val) {p r : V} {rs : List V} {n : ℕ}
    (h : stmtsEqb [.atom (.frameAddr p (r :: rs))] ((vtPre.drop n).take 1) = true) :
    (r, rs.length + 1) ∈ runs (vtPre.flatMap (flEvs σ)) := by
  simp only [runs, List.mem_filterMap, List.mem_flatMap]
  exact ⟨.atom (.frameAddr p (r :: rs)), ⟨_, vt_mem_pos h, by simp [flEvs, slEvs]⟩, rfl⟩

/-- **The runs fit the frame.** -/
theorem vtL_within (hfit : Lift.RunsFit fs cert) (S' S1 S2 : KeccakState) (fp : ℕ) :
    Within (vtLret cert S' fp ++ vtLfr cert S1 S2 fp) fp (fs fn_idx% «verify_tables») := by
  have h1 := vt_runFit hfit vt_runBcState
  have h2 := vt_runFit hfit vt_runZcState
  have h3 := vt_runFit hfit vt_runRet
  simp only [List.length_map, List.length_range] at h1 h2 h3
  intro q hq
  simp only [vtLret, vtLfr, vtRunAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp only [cellsList, List.length_cons, List.length_nil] <;> omega

/-- **The runs lie apart.** -/
theorem vtL_disj (h : VtRunsApart cert) (S' S1 S2 : KeccakState) (fp : ℕ) :
    DisjL (vtLret cert S' fp ++ vtLfr cert S1 S2 fp) := by
  simp only [DisjL, vtLret, vtLfr, vtRunAt, cellsList, List.cons_append, List.nil_append, List.length_cons,
    List.length_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, IsEmpty.forall_iff, implies_true, and_true]
  obtain ⟨h12, h13, h23⟩ := h
  omega

/-- **The runs' cells lie in the path's runs**, on any valuation. -/
theorem vtL_runs (σ : Val) (S' S1 S2 : KeccakState) (fp : ℕ) : ∀ i, RegionL (vtLret cert S' fp ++ vtLfr cert S1 S2 fp) i →
    ∃ q ∈ runs (vtPre.flatMap (flEvs σ)),
      fp + cert fn_idx% «verify_tables» q.1 ≤ i ∧ i < fp + cert fn_idx% «verify_tables» q.1 + q.2 := by
  rintro i ⟨q, hq, h1, h2⟩
  simp only [vtLret, vtLfr, vtRunAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl
  · refine ⟨_, vt_run_mem σ vt_runRet, ?_, ?_⟩ <;>
      simp only [cellsList, List.length_cons, List.length_nil, List.length_map, List.length_range] at h1 h2 ⊢ <;> omega
  · refine ⟨_, vt_run_mem σ vt_runBcState, ?_, ?_⟩ <;>
      simp only [cellsList, List.length_cons, List.length_nil, List.length_map, List.length_range] at h1 h2 ⊢ <;> omega
  · refine ⟨_, vt_run_mem σ vt_runZcState, ?_, ?_⟩ <;>
      simp only [cellsList, List.length_cons, List.length_nil, List.length_map, List.length_range] at h1 h2 ⊢ <;> omega

/-- **The `frameAddr`s point at their runs** when the three pointers do. -/
theorem vt_addrs_of {σ : Val} {fp : ℕ}
    (h : σ (.n (val% «verify_tables» "bfs0@1~4")) = ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp) ∧ σ (.n
    (val% «verify_tables» "s61.i0:fs_store.s1#0")) = ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@3") fp) ∧
      σ (.n vtPtr) = ptr (vtRunAt cert vtLastOut fp)) :
    ∀ q ∈ vtPre.filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert fn_idx% «verify_tables» q.2)) := by
  rw [vt_addrs]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl)
  exacts [h.1, h.2.1, h.2.2]

/-! ## The callees -/

/-- `verify_tables`' statements before its first tail round. -/
noncomputable def vtPreA : List Stmt := vtPre.take (pos% «verify_tables» "bfs0@1")

/-- Its statements from the first tail round on. -/
noncomputable def vtPreB : List Stmt := vtPre.drop (pos% «verify_tables» "bfs0@1")

theorem vt_calls_split (σ : Val) : flatCalls vtPre σ = flatCalls vtPreA σ ++ flatCalls vtPreB σ := by
  simp only [flatCalls, vtPreA, vtPreB, ← List.map_append, ← List.filterMap_append, List.take_append_drop]

/-- A statement other than a conditional call. -/
def notCallIfB : Stmt → Bool
  | .callIf .. => false
  | _ => true

/-- The prefix's `123` calls, none conditional. -/
theorem vtPreA_calls : (vtPreA.filter callB).length = 123 ∧ vtPreA.all notCallIfB = true := by
  rw [vtPreA]; decide +kernel

/-- **A call of the prefix at the valuation `σ`**, reading `L`: its arguments and returns `σ`'s, no
returned layout, no demand. -/
noncomputable def pureKidD (σ : Val) (L : Main.Layout) (c : Call) : KidDem :=
  ⟨c.f, c.taken, fun _ ↦ c.args.map σ, fun _ ↦ L,
    fun _ rets Lout Ldem ↦ (rets = c.rets.map σ ∧ Lout = []) ∧ Ldem = []⟩

/-- **The data `verify_tables`' callees take**, framed at `fp` where it varies: the prefix's valuation `σS` and
words `LinP`; the tail rounds' first state `S1`, claim `cl1`, cursor `cur1` and words `ws` (`c0`, `c2` per
round); the loop's first state `S0`, claim `cl0`, words `xs` at `bcur`, round count `n`, records `rb`,
`rk` table `bk` and products `bp`; `eq_prefix_chain_rev`'s output `peq`, the `chi` pointer, `zeta1` at `z1` and its
words `LE`. -/
structure VtKidsIn where
  σS : ℕ → Val
  LinP : ℕ → Main.Layout
  S1 : KeccakState
  cl1 : E
  cur1 : ℕ
  ws : List E
  S0 : KeccakState
  cl0 : E
  xs : List E
  n : ℕ
  bcur : ℕ
  rb : ℕ → ℕ
  bk : ℕ → ℕ
  bp : ℕ → ℕ
  peq : ℕ → ℕ
  chi : E
  z1 : ℕ → ℕ
  LE : ℕ → Main.Layout

namespace VtKidsIn

variable (D : VtKidsIn)

/-- Round `k`'s words `c0`, `c2`. -/
def c0 (k : ℕ) : E := D.ws.getD (2 * k) 0

def c2 (k : ℕ) : E := D.ws.getD (2 * k + 1) 0

/-- The state and the claim before tail round `k`. -/
noncomputable def tailSC : ℕ → KeccakState × E
  | 0 => (D.S1, D.cl1)
  | k + 1 =>
    let s := ((⟨(tailSC k).1, []⟩ : Fs).absorbAll [D.c0 k, D.c2 k] dsObserve).squeeze
    (s.2.state, D.c0 k + s.1 * ((tailSC k).2 + (1 + s.1) * D.c2 k))

/-- Round `k`'s squeeze. -/
noncomputable def tailSq (k : ℕ) : E × Fs :=
  ((⟨(D.tailSC k).1, []⟩ : Fs).absorbAll [D.c0 k, D.c2 k] dsObserve).squeeze

/-- The run round `k` absorbs from: the bytecode share's at `fp` first, then the one the round before returns,
the previous frame pointer the last of `pre`. -/
def tailFs (cert : FnId → V → ℕ) (fp : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp
  | _ + 1, pre => pre.getLastD 0 + cert fn_idx% «plain_round» (.n 31)

/-- **Tail round `k`.** -/
noncomputable def otrK (cert : FnId → V → ℕ) (fp k : ℕ) : KidDem :=
  ⟨fn_idx% «plain_round», true,
    fun pre ↦ [ptr (tailFs cert fp k pre), ptr (D.cur1 + 2 * k), (D.tailSC k).2],
    fun ps ↦ [(tailFs cert fp k ps.dropLast, cellsList (D.tailSC k).1), (D.cur1 + 2 * k, [D.c0 k, D.c2 k])],
    fun ps rets L Ld ↦ PlainRoundOutAt cert (D.tailSq k) (ptr (D.cur1 + 2 * k)) (D.tailSC k).2 (D.c0 k) (D.c2 k)
      (ps.getLastD 0) rets L ∧ Ld = []⟩

/-- **The rounds loop**, entered iff `0 < n`, its first record's state the run of `.n 2420`. -/
noncomputable def loopK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) : KidDem :=
  ⟨fn_idx% «verify_tables_loop0», decide (0 < D.n),
    fun _ ↦ [1, gen ^ D.n, ptr (D.rb fp), ptr (D.bk fp), ptr (D.bp fp)],
    fun ps ↦ l10Lin fs cert D.S0 D.cl0 D.xs D.n (D.rb fp) D.bcur (D.bk fp) (D.bp fp) 0 (vtRunAt cert
    (val% «verify_tables» "nxt[0]@3") fp)
      (ps.getLastD 0),
    fun ps rets L Ld ↦ (rets = [] ∧
      L = loopOut fs cert fn_idx% «verify_tables_loop0» 52 (fun k ↦ (zcRec D.S0 D.cl0 D.xs k).1) D.n 0
        (ps.getLastD 0)) ∧ Ld = []⟩

/-- **`eq_prefix_chain_rev`.** -/
noncomputable def epcK (fp : ℕ) : KidDem :=
  ⟨fn_idx% «eq_prefix_chain_rev», true, fun _ ↦ [ptr (D.peq fp), D.chi, ptr (D.bk fp), ptr (D.z1 fp), gen ^ D.n],
    fun _ ↦ D.LE fp, fun _ rets L Ld ↦ (rets = [] ∧ L = []) ∧ Ld = []⟩

/-- **`verify_tables`' callees framed at `fp`.** -/
noncomputable def kids (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) : List KidDem :=
  (flatCalls vtPreA (D.σS fp)).map (pureKidD (D.σS fp) (D.LinP fp)) ++
    [D.otrK cert fp 0, D.otrK cert fp 1, D.otrK cert fp 2, D.loopK fs cert fp, D.epcK fp]

end VtKidsIn

/-! ## Callees with demands, composed -/

theorem CompleteAtDem.mono_bound {κ : ℕ} {f : FnId} {Lin : ℕ → Main.Layout} {args : List E}
    {Out : ℕ → List E → Main.Layout → Main.Layout → Prop} {T : Reader → Tree → Prop} {B B' : ℕ}
    (h : CompleteAtDem fs cert κ f Lin args Out T B) (hB : B ≤ B') : CompleteAtDem fs cert κ f Lin args Out T B' :=
  fun fp ↦ let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp
    ⟨n, Lown, rets, Lout, Ldem, hn.trans hB, ho, hw, hd, hr⟩

theorem drop_succ_tail {α : Type} (l : List α) (n : ℕ) : l.drop (n + 1) = l.tail.drop n := by
  cases l <;> simp

theorem kidsDem_append {κ : ℕ} {T : Reader → Tree → Prop} : ∀ (ks1 ks2 : List KidDem) (Bs : List ℕ),
    KidsDem fs cert κ T ks1 Bs → KidsDem fs cert κ T ks2 (Bs.drop ks1.length) →
    KidsDem fs cert κ T (ks1 ++ ks2) Bs
  | [], _, _, _, h2 => h2
  | _ :: ks1, ks2, Bs, ⟨h, h1⟩, h2 => ⟨h, kidsDem_append ks1 ks2 Bs.tail h1 (by rw [List.length_cons, drop_succ_tail] at h2; exact h2)⟩

theorem kidsDBound_append : ∀ (ks1 ks2 : List KidDem) (Bs : List ℕ),
    kidsDBound fs (ks1 ++ ks2) Bs = kidsDBound fs ks1 Bs + kidsDBound fs ks2 (Bs.drop ks1.length)
  | [], _, _ => by simp [kidsDBound]
  | _ :: ks1, ks2, Bs => by
    simp only [List.cons_append, kidsDBound, kidsDBound_append ks1 ks2 Bs.tail, List.length_cons]
    rw [drop_succ_tail]
    omega

/-- Entered callees take at most their bounds. -/
theorem kidsDBound_taken : ∀ (ks : List KidDem) (Bs : List ℕ), (∀ k ∈ ks, k.taken = true) →
    kidsDBound fs ks Bs ≤ (Bs.take ks.length).sum
  | [], _, _ => by simp [kidsDBound]
  | k :: ks, Bs, h => by
    have := kidsDBound_taken ks Bs.tail fun k hk ↦ h k (List.mem_cons_of_mem _ hk)
    cases Bs <;> simp_all [kidsDBound]

end
end LeanVM.Guest.B1.Tables
