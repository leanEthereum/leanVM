/-
  LeanVM.Guest.B2C.B2

  B2's completeness: the compiled guest runs on the honest memory from `main`'s entry to the final
  registers, and a halting run executes at most the tree's instructions of each opcode.
-/

module

public import LeanVM.Guest.B2C.CplSpec
public import LeanVM.Guest.B2C.CplOk
import LeanVM.Guest.B2C.Table
import LeanVM.Guest.Memory.GuestMainFree
import all LeanVM.Guest.Data.Functions
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.JumpTable
import LeanVM.Guest.SoundFacts
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Common.FieldLaws

/-!
# B2's completeness

From each function's completeness check (`CplRun`) and what the honest memory's frames hold
(`FrameHolds`), by induction on the words a subtree allocates: every instance that runs
runs from its entry at its frame to its return registers (`main`: to the final registers), within
its subtree's weight at `pathMax · op`, leaving its returns after its arguments (`inst_runs`).
The callees' runs (`KidsRun`) are the induction's, each callee an instance at its callee frame
(`honest_kid`), never `main` (`calls_ne_main`). With the jump table's prologue
(`runC_jumpTables`, `jtSets`'s `SET`s), `b2_complete` and `b2_count` are `End`'s `b2` and
`count`. The memory is any that covers the honest writes (`Covers`: `b2_completeL`, `b2_countL`),
the honest memory itself or its extension by the hints' heap words (`Memory.honestX`).
-/

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.End (mainEntry JumpTables)

@[expose] public section

/-- **What B2's completeness rests on**: each function's completeness check, traced (`CplOk.runT`),
and the frames of any memory covering the honest writes. -/
structure B2Hyps : Prop where
  run : ∀ j, 1 ≤ j → j < nFns → CplRunT j
  frame : ∀ hdr (rd : Reader) (T : Memory.Tree), T.name = fn_idx% «main» →
    HonestAt coreProgram fs H C hdr T cert rd [] [] → ∀ {κ : ℕ} (L : MemoryImage κ),
      Covers coreProgram fs H C hdr T L → ∀ I ∈ honestInsts coreProgram fs H hdr T,
      ∀ f σ bufs kids, I.t = .node f σ bufs kids → ∀ j, idxOf f = some j → ∀ es vs,
        walk σ (coreOf j).body = .ret es vs →
          FrameHolds L j I.fp σ es vs I.kidFps I.hdr

/-- Each function's completeness gives its run. -/
theorem cplRun_of_ok (hok : ∀ j, 1 ≤ j → j < nFns → CplOk j) : ∀ j, 1 ≤ j → j < nFns → CplRun j :=
  fun j h1 h2 => (hok j h1 h2).run

/-! ## Functions and their callees -/

set_option maxRecDepth 100000 in
/-- **No path calls `main`.** -/
theorem calls_ne_main {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {σ : Val}
    {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) {c : Memory.Call} (hc : c ∈ calls es) :
    c.f ≠ fn_idx% «main» := by
  have hcc := walk_callees (σ := σ) fn.body (c := c) (by rw [hw]; exact hc)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
  have h := mainFree_all j (by rw [coreProgram_length] at hj; exact hj)
  unfold mainFreeJ at h
  rw [List.getElem?_eq_getElem hj] at h
  simpa using List.all_eq_true.mp h c.f hcc

private theorem idxOf_main : idxOf fn_idx% «main» = some 1 := by decide +kernel

theorem idx_one_iff {f : FnId} {j : ℕ} (hj : idxOf f = some j) : j = 1 ↔ f = fn_idx% «main» := by
  constructor
  · rintro rfl
    obtain ⟨i, hi1, hi, hn, -⟩ := fn_of_idx hj
    obtain rfl : i = 0 := by omega
    subst hn
    exact (by decide +kernel : ∀ h : 0 < coreProgram.length, (coreProgram[0]'h).id = fn_idx% «main») hi
  · rintro rfl
    rw [idxOf_main] at hj
    exact (Option.some.inj hj).symm

theorem entryOf_of {f : FnId} {j : ℕ} (hj : idxOf f = some j) : entryOf f = (fnOf j).entryPc := by
  unfold entryOf
  rw [hj]

theorem entryOf_main : entryOf fn_idx% «main» = mainEntry := by
  rw [entryOf_of idxOf_main]
  rfl

private theorem idxOf_of_find {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) :
    ∃ j, idxOf f = some j := by
  cases hj : idxOf f with
  | none =>
    rw [find?_none hj] at hf
    cases hf
  | some j => exact ⟨j, rfl⟩

/-- The callees of the frames set up: one per call, of its function, valid when entered. -/
theorem kidsValid_get {P : Core.Program} {rd : Reader} {σ : Val} : ∀ {cs : List Memory.Call} {ks : List Memory.Tree},
    Tree.KidsValid P rd σ cs ks → ks.length = cs.length ∧ ∀ (i : ℕ) (c : Memory.Call), cs[i]? = some c →
      ∃ k, ks[i]? = some k ∧ k.name = c.f ∧ (c.taken = true → k.Valid P rd (c.args.map σ) (c.rets.map σ))
  | [], [], _ => ⟨rfl, fun i c h => by simp at h⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | c :: cs, k :: ks, ⟨hn, hk, h⟩ => by
    obtain ⟨hl, ih⟩ := kidsValid_get h
    refine ⟨by simp [hl], fun i c' hc => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      refine ⟨k, rfl, hn, fun ht => ?_⟩
      simp only [ht, ↓reduceIte] at hk
      exact hk
    | succ i =>
      simp only [List.getElem?_cons_succ] at hc ⊢
      exact ih i c' hc

theorem total_lt_of_kid {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Memory.Tree} {i : ℕ} {k : Memory.Tree}
    (hk : kids[i]? = some k) : k.total fs < (Memory.Tree.node f σ bufs kids).total fs := by
  rw [total_node, totalKids_eq_sum]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Tree.total fs) (List.mem_of_getElem? hk))
  have := two_le_fs f
  omega

theorem weightVKids_eq_sumB (ω : FnId → Val → ℕ) : ∀ ks : List Tree,
    weightVKids ω ks = (ks.map (weightV ω)).sum
  | [] => by rw [weightVKids]; rfl
  | k :: ks => by rw [weightVKids, weightVKids_eq_sumB ω ks, List.map_cons, List.sum_cons]

theorem sum_range_getD {α : Type} (g : α → ℕ) : ∀ ks : List α,
    ((List.range ks.length).map fun i => ((ks[i]?).map g).getD 0).sum = (ks.map g).sum
  | [] => rfl
  | k :: ks => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons,
      List.map_cons, List.sum_cons, ← sum_range_getD g ks]
    simp [Function.comp_def]

private theorem ite_intro_pos {p : Prop} [Decidable p] {a b : Prop} (hp : p) (ha : a) :
    if p then a else b := by
  split
  · exact ha
  · contradiction

private theorem ite_intro_neg {p : Prop} [Decidable p] {a b : Prop} (hp : ¬p) (hb : b) :
    if p then a else b := by
  split
  · contradiction
  · exact hb

private theorem ite_elim_pos {p : Prop} [Decidable p] {a b : Prop} (hp : p) (h : if p then a else b) : a := by
  split at h
  · exact h
  · contradiction

private theorem ite_elim_neg {p : Prop} [Decidable p] {a b : Prop} (hp : ¬p) (h : if p then a else b) : b := by
  split at h
  · contradiction
  · exact h

/-! ## The prologue -/

/-- **The jump table's prologue, traced**: `__jump_tables`' `SET`s from `(g^0, 1)` to `main`'s
entry, each at the frame `1`, no `KECCAK`. -/
theorem runT_jumpTables {κ : ℕ} {L : MemoryImage κ} (h : JumpTables L) :
    RunT guestProgram L (fun r ↦ ∃ i < Data.f0.instructionCount, r = ⟨addressOfIndex i, 1⟩) []
      ⟨addressOfIndex 0, 1⟩ ⟨addressOfIndex mainEntry, 1⟩ jtSets := by
  have hwalk : ∀ i ≤ Data.f0.instructionCount, RunT guestProgram L
      (fun r ↦ ∃ i < Data.f0.instructionCount, r = ⟨addressOfIndex i, 1⟩) [] ⟨addressOfIndex 0, 1⟩
      ⟨addressOfIndex i, 1⟩
      (fun op => if op = .setConstant then i else 0) := by
    intro i
    induction i with
    | zero =>
      intro _
      have e : (fun op : Opcode => if op = .setConstant then 0 else 0) = 0 := by
        funext op; split <;> rfl
      rw [e]
      exact RunT.refl _
    | succ i ih =>
      intro hi
      obtain ⟨o, k0, k1, hins, hq⟩ := End.f0_instr (show i < Data.f0.instructionCount by omega)
      have hf := End.f0_fetch (show i < Data.f0.instructionCount by omega)
      rw [hins] at hf
      have hH : Holds L i 1 (.set o k0 k1) := by
        show L.read (1 * addressOfIndex o) = some (OffsetInstruction.immediateWord k0 k1)
        rw [End.gpow_mul_one]
        exact h _ hq
      have := (ih (by omega)).trans (runT_fallThrough hf (End.f0_pc_lt (by omega)) rfl hH ⟨i, by omega, rfl⟩ .nil)
      have e : (fun op : Opcode => if op = .setConstant then i + 1 else 0) =
          (fun op : Opcode => if op = .setConstant then i else 0) +
            (fun op ↦ if op = (OffsetInstruction.set o k0 k1).toLeanIsaInstruction.opcode
                then 1 else 0) := by
        funext op
        by_cases hop : op = .setConstant <;> simp [hop, OffsetInstruction.toLeanIsaInstruction,
            LeanIsaInstruction.opcode]
      rw [e]
      exact this
  have := hwalk _ le_rfl
  have e : (fun op : Opcode
      => if op = .setConstant then Data.f0.instructionCount else 0) = jtSets := by
    funext op
    unfold jtSets
    rfl
  rw [e] at this
  exact this

/-! ## The instances' positions -/

section Pos

variable {lp : FnId → Bool} {H' : Inst → ℕ → E × E}

private theorem instsKids_kidPos : ∀ (ks : List Tree) (ps : List (ℕ × ℕ)) (I : Inst) (j i : ℕ) {k : Tree}
    {p : ℕ × ℕ}, ks[i]? = some k → ps[i]? = some p →
    ∃ J ∈ Tree.instsKids fs lp H' I j ps ks, J.t = k ∧ J.fp = p.1 ∧ J.cur = p.2
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, h => by simp at h
  | k' :: ks, p' :: ps, I, j, 0, k, p, h, h' => by
      obtain rfl : k' = k := by simpa using h
      obtain rfl : p' = p := by simpa using h'
      obtain ⟨J, rest, he, ht, hfp, hcur, -⟩ := head_insts (fs := fs) (lp := lp) (H := H') k' p' (H' I j)
      refine ⟨J, ?_, ht, hfp, hcur⟩
      rw [instsKids_cons, he]; exact List.mem_append_left _ List.mem_cons_self
  | k' :: ks, p' :: ps, I, j, i + 1, k, p, h, h' => by
      obtain ⟨J, hJ, h⟩ := instsKids_kidPos ks ps I (j + 1) i (by simpa using h) (by simpa using h')
      refine ⟨J, ?_, h⟩
      rw [instsKids_cons]
      exact List.mem_append_right _ hJ

mutual
/-- **A callee's instance at its position**: the `i`-th callee of an instance is an instance at the
`i`-th position `kidPos` gives, its frame and its first word of callee regions. -/
theorem insts_kidPos : ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E), ∀ I ∈ t.insts fs lp H' p hdr,
    ∀ (i : ℕ) (k : Tree) (q : ℕ × ℕ), I.t.kids[i]? = some k →
      (kidPos fs lp (I.fp, I.cur) I.t.name I.t.bufs (I.t.kids.map (Tree.sz fs lp)))[i]? = some q →
      ∃ J ∈ t.insts fs lp H' p hdr, J.t = k ∧ J.fp = q.1 ∧ J.cur = q.2
  | .node f σ bufs kids, p, hdr, I, hI, i, k, q, hk, hq => by
      rw [insts_node, List.mem_cons] at hI
      rcases hI with rfl | hI
      · obtain ⟨J, hJ, h⟩ := instsKids_kidPos (lp := lp) (H' := H') kids _ _ 0 i hk hq
        exact ⟨J, by rw [insts_node]; exact List.mem_cons_of_mem _ hJ, h⟩
      · obtain ⟨J, hJ, h⟩ := instsKids_kidPos' kids _ _ 0 I hI i k q hk hq
        exact ⟨J, by rw [insts_node]; exact List.mem_cons_of_mem _ hJ, h⟩
  | .phantom f σ, p, hdr, I, hI, i, k, q, hk, _ => by
      rw [insts_phantom, List.mem_singleton] at hI
      subst hI
      simp [Tree.kids] at hk

/-- `insts_kidPos` for the callees. -/
theorem instsKids_kidPos' : ∀ (ks : List Tree) (ps : List (ℕ × ℕ)) (I : Inst) (j : ℕ),
    ∀ J ∈ Tree.instsKids fs lp H' I j ps ks, ∀ (i : ℕ) (k : Tree) (q : ℕ × ℕ), J.t.kids[i]? = some k →
      (kidPos fs lp (J.fp, J.cur) J.t.name J.t.bufs (J.t.kids.map (Tree.sz fs lp)))[i]? = some q →
      ∃ J' ∈ Tree.instsKids fs lp H' I j ps ks, J'.t = k ∧ J'.fp = q.1 ∧ J'.cur = q.2
  | [], _, _, _, J, hJ, _, _, _, _, _ => by rw [instsKids_nil] at hJ; exact (List.not_mem_nil hJ).elim
  | _ :: _, [], _, _, J, hJ, _, _, _, _, _ => by
      rw [instsKids_nil_left] at hJ; exact (List.not_mem_nil hJ).elim
  | k' :: ks, p :: ps, I, j, J, hJ, i, k, q, hk, hq => by
      rw [instsKids_cons, List.mem_append] at hJ
      rw [instsKids_cons]
      rcases hJ with hJ | hJ
      · obtain ⟨J', hJ', h⟩ := insts_kidPos k' _ _ J hJ i k q hk hq
        exact ⟨J', List.mem_append_left _ hJ', h⟩
      · obtain ⟨J', hJ', h⟩ := instsKids_kidPos' ks ps I (j + 1) J hJ i k q hk hq
        exact ⟨J', List.mem_append_right _ hJ', h⟩
end

end Pos

/-! ## The `KECCAK` occurrences of a tree -/

mutual
/-- **The `KECCAK` atom occurrences of the subtree `t` placed at `p`**, in event order, an entered
call's callee's at its call event, a phantom's none; the callees at their positions (`kidPos`). -/
noncomputable def treeOccs (p : ℕ × ℕ) : Tree → List KOcc
  | .node f σ bufs kids => evOccs f p.1 σ
      (fun i ↦ (kidsOccs (kidPos fs coreProgram.loop p f bufs (kids.map (Tree.sz fs coreProgram.loop))) kids).getD i [])
      0 ((Memory.Tree.node f σ bufs kids).events coreProgram)
  | .phantom .. => []

/-- `treeOccs` of callees at their positions. -/
noncomputable def kidsOccs : List (ℕ × ℕ) → List Tree → List (List KOcc)
  | p :: ps, k :: ks => treeOccs p k :: kidsOccs ps ks
  | _, _ => []
end

theorem kidsOccs_getD : ∀ {ps : List (ℕ × ℕ)} {ks : List Tree} {i : ℕ} {q : ℕ × ℕ} {k : Tree},
    ks[i]? = some k → ps[i]? = some q → (kidsOccs ps ks).getD i [] = treeOccs q k
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | p :: ps, k' :: ks, 0, q, k, h, h' => by
      obtain rfl : k' = k := by simpa using h
      obtain rfl : p = q := by simpa using h'
      simp [kidsOccs]
  | p :: ps, k' :: ks, i + 1, q, k, h, h' => by
      simp only [kidsOccs, List.getD_cons_succ]
      exact kidsOccs_getD (by simpa using h) (by simpa using h')

/-- **A step of an instance's code**: at the frame of a node instance, an offset of its function's
code. -/
def InstStep (hdr : E × E) (T : Tree) (r : Registers K) : Prop :=
  ∃ I ∈ honestInsts coreProgram fs H hdr T, ∃ f σ bufs kids, I.t = .node f σ bufs kids ∧ ∃ j, idxOf f = some j ∧
    ∃ p < (fnOf j).code.length, r = ⟨addressOfIndex ((fnOf j).entryPc + p), addressOfIndex I.fp⟩

/-- **A step of the guest's run on an honest tree's memory**: a `SET` of the jump table's prologue, at
the frame `1`, or a step of an instance's code (`InstStep`). -/
def TraceStep (hdr : E × E) (T : Tree) (r : Registers K) : Prop :=
  (∃ i < Data.f0.instructionCount, r = ⟨addressOfIndex i, 1⟩) ∨ InstStep hdr T r

/-- **The jump table's prologue, counted**: `__jump_tables`' `SET`s from `(g^0, 1)` to `main`'s
entry. -/
theorem runC_jumpTables {κ : ℕ} {L : MemoryImage κ} (h : JumpTables L) :
    RunC guestProgram L ⟨addressOfIndex 0, 1⟩ ⟨addressOfIndex mainEntry, 1⟩ jtSets :=
  (runT_jumpTables h).runC

/-! ## The instances -/

/-- What an instance's run gives: its return registers (`main`: the final ones), a counted run
there from its entry at its frame within its subtree's weight, and its returns after its
arguments. -/
def InstRuns {κ : ℕ} (L : MemoryImage κ) (I : Inst) (args rets : List E) : Prop :=
  ∃ (r : Registers K) (c : Opcode → ℕ),
    (if I.t.name = fn_idx% «main» then r = Registers.final guestProgram else retRegs L (addressOfIndex I.fp) = some r) ∧
    RunC guestProgram L ⟨addressOfIndex (entryOf I.t.name), addressOfIndex I.fp⟩ r c ∧ (∀ op, c op ≤ weightV (fun f σ ↦ pathCountN f σ op) I.t) ∧
    ∀ k (hk : k < rets.length), L.read (addressOfIndex (I.fp + (2 + args.length + k))) = some
        rets[k]

/-- `InstRuns`, traced by `P`: the run's `KECCAK` steps its subtree's occurrences (`treeOccs`). -/
def InstRunsT {κ : ℕ} (L : MemoryImage κ) (P : Registers K → Prop) (I : Inst) (args rets : List E) : Prop :=
  ∃ (r : Registers K) (c : Opcode → ℕ),
    (if I.t.name = fn_idx% «main» then r = Registers.final guestProgram else retRegs L (addressOfIndex I.fp) = some r) ∧
    RunT guestProgram L P ((treeOccs (I.fp, I.cur) I.t).map (KOcc.At L))
      ⟨addressOfIndex (entryOf I.t.name), addressOfIndex I.fp⟩ r c ∧
    (∀ op, c op ≤ weightV (fun f σ ↦ pathCountN f σ op) I.t) ∧
    ∀ k (hk : k < rets.length), L.read (addressOfIndex (I.fp + (2 + args.length + k))) = some rets[k]

section Insts

variable (h : B2Hyps) {hdr : E × E} {rd : Reader} {T : Memory.Tree} (hname : T.name = fn_idx% «main»)
  (hH : HonestAt coreProgram fs H C hdr T cert rd [] []) {L : MemoryImage (logMem (T.total fs))}
  (hL : Covers coreProgram fs H C hdr T L)
include h hname hH hL

/-- **Every instance that runs runs, traced**: its steps those of instances' code (`InstStep`), its
`KECCAK` steps its subtree's occurrences (`treeOccs`), by induction on the words its subtree
allocates. -/
theorem inst_runsT : ∀ n, ∀ I ∈ honestInsts coreProgram fs H hdr T, I.t.total fs < n →
    (I.t.name = fn_idx% «main» → I.fp = 0) → ∀ args rets,
      I.t.Valid coreProgram { rd with read := L.read } args rets → InstRunsT L (InstStep hdr T) I args rets
  | 0, _, _, hn, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, I, hI, hn, hm, args, rets, hv => by
    rcases hti : I.t with ⟨f, σ, bufs, kids⟩ | ⟨f, σ⟩
    · rw [hti] at hv
      obtain ⟨fn, hf, hpar, es, vs, hw, hrets, hev, hk⟩ := hv
      obtain ⟨j, hj⟩ := idxOf_of_find hf
      obtain ⟨i, rfl, hi, hn', hfind, hcore, -, -, h1, hlt⟩ := fn_of_idx hj
      obtain rfl : fn = coreProgram[i] := Option.some.inj (hf.symm.trans hfind)
      obtain rfl : i + 1 = f := (idxOf_eq_some hj).1
      have hw' : walk σ (coreOf (i + 1)).body = .ret es vs := by rw [hcore]; exact hw
      have hF := h.frame hdr rd T hname hH L hL I hI (i + 1) σ bufs kids hti (i + 1) hj es vs hw'
      have hkv := kidsValid_get hk
      have hkids : I.t.kids = kids := by rw [hti]; rfl
      set ps := kidPos fs coreProgram.loop (I.fp, I.cur) (i + 1) bufs (kids.map (Tree.sz fs coreProgram.loop))
        with hps
      have hpsl : ps.length = kids.length := by rw [hps, length_kidPos, List.length_map]
      have hkfp : I.kidFps = ps.map Prod.fst := by rw [honest_kidFps hI, hti]; rfl
      set Dk : ℕ → List KOcc := fun i' ↦ (kidsOccs ps kids).getD i' [] with hDk
      have hex : ∀ i' : ℕ, ∃ ci : Opcode → ℕ, (∀ (c : Memory.Call) (kfp : ℕ), (calls es)[i']? = some c →
          I.kidFps[i']? = some kfp → c.taken = true → (∃ r, retRegs L (addressOfIndex kfp) =
              some r ∧ RunT guestProgram L (InstStep hdr T) ((Dk i').map (KOcc.At L))
                ⟨addressOfIndex (entryOf c.f), addressOfIndex kfp⟩ r ci) ∧
            ∀ k (hk : k < c.rets.length),
              L.read (addressOfIndex (kfp + (2 + c.args.length + k))) = some (σ c.rets[k])) ∧
          ∀ op, ci op ≤ ((kids[i']?).map (weightV (fun f σ ↦ pathCountN f σ op))).getD 0 := by
        intro i'
        cases hc : (calls es)[i']? with
        | none => exact ⟨0, fun c _ h' => absurd h' (by simp), fun _ => Nat.zero_le _⟩
        | some c =>
          obtain ⟨k, hk', hkn, hkval⟩ := hkv.2 i' c hc
          by_cases htk : c.taken = true
          · obtain ⟨q, hq⟩ : ∃ q, ps[i']? = some q := by
              have : i' < ps.length := by rw [hpsl]; exact (List.getElem?_eq_some_iff.mp hk').1
              exact ⟨_, List.getElem?_eq_getElem this⟩
            obtain ⟨J, hJ, hJt, hJfp, hJcur⟩ := insts_kidPos T _ hdr I hI i' k q (by rw [hkids]; exact hk')
              (by rw [hti]; exact hq)
            have hlt' : J.t.total fs < n := by
              have := total_lt_of_kid (f := i + 1) (σ := σ) (bufs := bufs) hk'
              rw [hti] at hn
              rw [hJt]
              omega
            have hne : c.f ≠ fn_idx% «main» := calls_ne_main hfind hw (List.mem_of_getElem? hc)
            have hJn : J.t.name = c.f := by rw [hJt, hkn]
            obtain ⟨r, ci, hr, hrun, hle, hrets'⟩ := inst_runsT n J hJ hlt'
              (fun hm' => absurd (hJn ▸ hm') hne) _ _ (hJt ▸ hkval htk)
            have hJfp' : I.kidFps[i']? = some J.fp := by rw [hkfp, List.getElem?_map, hq, hJfp]; rfl
            have hDk' : Dk i' = treeOccs (J.fp, J.cur) J.t := by
              rw [hJt, hJfp, hJcur]; exact kidsOccs_getD hk' hq
            refine ⟨ci, fun c' kfp hc' hkfp' _ => ?_, fun op => ?_⟩
            · obtain rfl : c' = c := (Option.some.inj hc').symm
              obtain rfl : kfp = J.fp := Option.some.inj (hkfp'.symm.trans hJfp')
              rw [hJn] at hr hrun
              simp only [hne, ↓reduceIte] at hr
              refine ⟨⟨r, hr, by rw [hDk']; exact hrun⟩, fun k' hk'' => ?_⟩
              have := hrets' k' (by simpa using hk'')
              simpa using this
            · rw [hk']
              simpa [hJt] using hle op
          · refine ⟨0, fun c' kfp hc' _ ht' => ?_, fun _ => Nat.zero_le _⟩
            obtain rfl : c' = c := (Option.some.inj hc').symm
            exact absurd ht' htk
      choose cf hcf using hex
      set ck := (List.range (calls es).length).map cf with hck
      have hK : KidsRunT L (InstStep hdr T) (fun i' ↦ (Dk i').map (KOcc.At L)) σ es I.kidFps ck := by
        refine ⟨by simp [hck], fun i' c kfp hc hkfp ht => ?_⟩
        have hi' : i' < (calls es).length := (List.getElem?_eq_some_iff.mp hc).1
        have hget : ck.getD i' 0 = cf i' := by simp [hck, hi']
        rw [hget]
        exact (hcf i').1 c kfp hc hkfp ht
      have hjt : JumpTables L := jumpTables_cover hH.toHonest hL hname
      have hκ : logMem (T.total fs) ≤ 32 := hH.toHonest.logMem_le.trans (by decide)
      have hmain : i + 1 = 1 → I.fp = 0 := fun h1' =>
        hm (by rw [hti]; exact (idx_one_iff hj).mp h1')
      obtain ⟨r, c, hr, hrun, hle, hrets'⟩ := h.run (i + 1) (by omega) hlt L hκ (End.jtHolds_of hjt) hjt
        I.fp hmain σ es vs hw' (fun e he ↦ (hev e he).toFree) I.kidFps I.hdr hF ck hK
        fun p hp ↦ ⟨I, hI, i + 1, σ, bufs, kids, hti, i + 1, hj, p, hp, rfl⟩
      have hev' : (Memory.Tree.node (i + 1) σ bufs kids).events coreProgram = es := by
        simp only [Tree.events, Tree.name, Tree.val, hfind, hw]
      refine ⟨r, c, ?_, ?_, fun op => ?_, fun k hk' => ?_⟩
      · have key := idx_one_iff hj
        rw [hti]
        simp only [Tree.name]
        by_cases hfm : i + 1 = fn_idx% «main»
        · exact ite_intro_pos hfm (ite_elim_pos (key.mpr hfm) hr)
        · exact ite_intro_neg hfm (ite_elim_neg (fun h1' => hfm (key.mp h1')) hr)
      · rw [hti]
        simp only [Tree.name]
        rw [entryOf_of hj, treeOccs, hev', evOccs_map]
        exact hrun
      · rw [hti, weightV, weightVKids_eq_sumB, ← sum_range_getD _ kids, hkv.1]
        have hs : (ck.map (· op)).sum ≤
            ((List.range (calls es).length).map fun i' =>
              ((kids[i']?).map (weightV (fun f σ ↦ pathCountN f σ op))).getD 0).sum := by
          rw [hck, List.map_map]
          exact List.sum_le_sum fun i' _ => (hcf i').2 op
        have := hle op
        have hpc : pathCountN (i + 1) σ op = pathCount (i + 1) σ op := by unfold pathCountN; rw [hj]
        rw [hpc]
        omega
      · subst hrets hpar
        have hk'' : k < vs.length := by simpa using hk'
        have := hrets' k hk''
        rw [hcore] at this
        simpa using this
    · rw [hti] at hv
      exact hv.elim

/-- **Every instance that runs runs** (`inst_runsT`, untraced). -/
theorem inst_runs : ∀ n, ∀ I ∈ honestInsts coreProgram fs H hdr T, I.t.total fs < n →
    (I.t.name = fn_idx% «main» → I.fp = 0) → ∀ args rets,
      I.t.Valid coreProgram { rd with read := L.read } args rets → InstRuns L I args rets :=
  fun n I hI hn hm args rets hv ↦
    let ⟨r, c, h1, h2, h3, h4⟩ := inst_runsT h hname hH hL n I hI hn hm args rets hv
    ⟨r, c, h1, h2.runC, h3, h4⟩

/-- **`main` runs, traced**: from its entry at frame `1` to the final registers, its `KECCAK` steps the
tree's occurrences. -/
theorem main_runT : ∃ c : Opcode → ℕ, RunT guestProgram L (InstStep hdr T)
    ((treeOccs (0, T.block fs coreProgram.loop) T).map (KOcc.At L)) ⟨addressOfIndex mainEntry, 1⟩
      (Registers.final guestProgram) c := by
  obtain ⟨I, rest, he, hIt, hfp, hcur, -⟩ :=
    head_insts (fs := fs) (lp := coreProgram.loop) (H := H) T (0, T.block fs coreProgram.loop) hdr
  have hI : I ∈ honestInsts coreProgram fs H hdr T := by rw [honestInsts, he]; exact List.mem_cons_self
  have hfp0 : I.fp = 0 := hfp
  have hv : I.t.Valid coreProgram { rd with read := L.read } [] [] := by rw [hIt]; exact hL.valid hH.toHonest
  obtain ⟨r, c, hr, hrun, -, -⟩ := inst_runsT h hname hH hL _ I hI (Nat.lt_succ_self _) (fun _ => hfp0) [] [] hv
  rw [hIt] at hr hrun
  rw [hname] at hr hrun
  simp only [↓reduceIte] at hr
  subst hr
  rw [entryOf_main, hfp0, hcur, show (addressOfIndex 0 : K) = 1 by rw [addressOfIndex, pow_zero]] at hrun
  exact ⟨c, hrun⟩

end Insts

/-! ## B2 -/

/-- `main` runs from its entry at frame `1` to the final registers, within the tree's weight. -/
theorem main_runC (h : B2Hyps) {hdr : E × E} {rd : Reader} {T : Memory.Tree} (hname : T.name = fn_idx% «main»)
    (hH : HonestAt coreProgram fs H C hdr T cert rd [] []) {L : MemoryImage (logMem (T.total fs))}
    (hL : Covers coreProgram fs H C hdr T L) :
    ∃ c : Opcode → ℕ, RunC guestProgram L ⟨addressOfIndex mainEntry, 1⟩ (Registers.final guestProgram) c ∧
      ∀ op, c op ≤ weightV (fun f σ ↦ pathCountN f σ op) T := by
  obtain ⟨I, hI, hIt, hfp, -⟩ := root_inst (P := coreProgram) (fs := fs) (H := H) (hdr := hdr) (T := T)
  have hv : I.t.Valid coreProgram { rd with read := L.read } [] [] := by
    rw [hIt]; exact hL.valid hH.toHonest
  obtain ⟨r, c, hr, hrun, hle, -⟩ := inst_runs h hname hH hL _ I hI (Nat.lt_succ_self _) (fun _ => hfp) [] [] hv
  rw [hIt] at hr hrun hle
  rw [hname] at hr hrun
  simp only [↓reduceIte] at hr
  subst hr
  rw [entryOf_main, hfp, show (addressOfIndex 0 : K) = 1 by rw [addressOfIndex, pow_zero]] at hrun
  exact ⟨c, hrun, hle⟩

/-- **B2 on a covering memory**: on any memory covering the honest writes, `main` runs from its
entry to the final registers. -/
theorem b2_completeL (h : B2Hyps) : ∀ hdr (rd : Reader) (T : Memory.Tree), T.name = fn_idx% «main» →
    HonestAt coreProgram fs H C hdr T cert rd [] [] → ∀ L : MemoryImage (logMem (T.total fs)),
      Covers coreProgram fs H C hdr T L →
        Reach guestProgram L ⟨addressOfIndex mainEntry, 1⟩ (Registers.final guestProgram) := by
  intro hdr rd T hname hH L hL
  obtain ⟨c, hc, -⟩ := main_runC h hname hH hL
  exact hc.reach

/-- **B2 on a covering memory, counted**: a halting run executes at most `cnt T op` instructions
of each opcode. -/
theorem b2_countL (h : B2Hyps) : ∀ hdr (rd : Reader) (T : Memory.Tree), T.name = fn_idx% «main» →
    HonestAt coreProgram fs H C hdr T cert rd [] [] → ∀ L : MemoryImage (logMem (T.total fs)),
      Covers coreProgram fs H C hdr T L → ∀ n {rows : List (Registers K × Vector UInt8 18)},
        run guestProgram L n Registers.initial = some (Registers.final guestProgram) →
          ∀ op, (⟨_, L, n, rows⟩ : Execution guestProgram).opcodeCount op ≤ cnt T op := by
  intro hdr rd T hname hH L hL n rows hn op
  obtain ⟨c, hc, hle⟩ := main_runC h hname hH hL
  have hpro := runC_jumpTables (jumpTables_cover hH.toHonest hL hname)
  rw [show (⟨addressOfIndex 0, 1⟩ : Registers K) = Registers.initial
      by rw [addressOfIndex, pow_zero]; rfl] at hpro
  rw [count_eq_of_runC (hpro.trans hc) hn op, Pi.add_apply]
  have := hle op
  unfold cnt
  omega

/-- **B2**: on the honest memory, `main` runs from its entry to the final registers (`End`'s
`b2`). -/
theorem b2_complete (h : B2Hyps) : ∀ hdr (rd : Reader) (T : Memory.Tree), T.name = fn_idx% «main» →
    HonestAt coreProgram fs H C hdr T cert rd [] [] →
      Reach guestProgram (honest coreProgram fs H C hdr T) ⟨addressOfIndex mainEntry, 1⟩ (Registers.final guestProgram) :=
  fun hdr rd T hname hH => b2_completeL h hdr rd T hname hH _ hH.toHonest.covers

/-- **B2, counted**: a halting run on the honest memory executes at most `cnt T op` instructions
of each opcode (`End`'s `count`). -/
theorem b2_count (h : B2Hyps) : ∀ hdr (rd : Reader) (T : Memory.Tree), T.name = fn_idx% «main» →
    HonestAt coreProgram fs H C hdr T cert rd [] [] → ∀ n {rows : List (Registers K × Vector UInt8 18)},
      run guestProgram (honest coreProgram fs H C hdr T) n Registers.initial = some (Registers.final guestProgram) →
        ∀ op, (⟨_, honest coreProgram fs H C hdr T, n, rows⟩ : Execution guestProgram).opcodeCount op ≤ cnt T op :=
  fun hdr rd T hname hH => b2_countL h hdr rd T hname hH _ hH.toHonest.covers


/-- **B2's trace**: on a memory covering an honest tree's writes, a run from the initial registers
halting after `n` steps takes only prologue `SET`s and steps of instances' code (`TraceStep`), and its
`KECCAK` steps are, in order, the tree's `KECCAK` atom occurrences (`treeOccs`), each at its
instruction with its values' words at their cells (`KOcc.At`). -/
theorem b2_trace (h : B2Hyps) {hdr : E × E} {rd : Reader} {T : Memory.Tree} (hname : T.name = fn_idx% «main»)
    (hH : HonestAt coreProgram fs H C hdr T cert rd [] []) {L : MemoryImage (logMem (T.total fs))}
    (hL : Covers coreProgram fs H C hdr T L) {n : ℕ}
    (hn : run guestProgram L n Registers.initial = some (Registers.final guestProgram)) :
    (∀ k < n, ∀ r, run guestProgram L k Registers.initial = some r → TraceStep hdr T r) ∧
    List.Forall₂ (KOcc.At L) (treeOccs (0, T.block fs coreProgram.loop) T)
      (keccakStepsInRun guestProgram L n Registers.initial) := by
  obtain ⟨c, hc⟩ := main_runT h hname hH hL
  have hpro := runT_jumpTables (jumpTables_cover hH.toHonest hL hname)
  rw [show (⟨addressOfIndex 0, 1⟩ : Registers K) = Registers.initial
      by rw [addressOfIndex, pow_zero]; rfl] at hpro
  obtain ⟨m, hm, -, hP, hD⟩ := (hpro.mono (P' := TraceStep hdr T) fun r hr ↦ Or.inl hr).trans
    (hc.mono fun r hr ↦ Or.inr hr)
  obtain rfl := run_final_unique hn hm
  have hD' : List.Forall₂ (fun d r ↦ d r) ((treeOccs (0, T.block fs coreProgram.loop) T).map (KOcc.At L))
    (keccakStepsInRun guestProgram L n Registers.initial) := hD
  exact ⟨hP, (List.forall₂_map_left_iff (R := fun d r ↦ d r) (f := KOcc.At L)).mp hD'⟩


/-! ## The occurrences and the instances -/

theorem kidsValid_each {P : Core.Program} {rd : Reader} {σ : Val} : ∀ {cs : List Memory.Call} {ks : List Tree},
    Tree.KidsValid P rd σ cs ks → ∀ (i : ℕ) (k : Tree), ks[i]? = some k →
      (∃ a r, k.Valid P rd a r) ∨ ∃ f σ', k = .phantom f σ'
  | [], [], _, i, k, h => by simp at h
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | c :: cs, k' :: ks, ⟨_, hk, _⟩, 0, k, hi => by
      obtain rfl : k' = k := by simpa using hi
      split at hk
      · exact Or.inl ⟨_, _, hk⟩
      · exact Or.inr hk.1
  | _ :: _, _ :: _, ⟨_, _, h⟩, i + 1, k, hi => kidsValid_each h i k (by simpa using hi)

theorem kidsValid_taken {P : Core.Program} {rd : Reader} {σ : Val} : ∀ {cs : List Memory.Call} {ks : List Tree},
    Tree.KidsValid P rd σ cs ks → ∀ {i : ℕ} {k : Tree} {a r : List E}, ks[i]? = some k → k.Valid P rd a r →
      ∃ c, cs[i]? = some c ∧ c.taken = true
  | [], [], _, i, k, _, _, h, _ => by simp at h
  | [], _ :: _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _, _ => h.elim
  | c :: cs, k' :: ks, ⟨_, hk, _⟩, 0, k, a, r, hi, hv => by
      obtain rfl : k' = k := by simpa using hi
      refine ⟨c, rfl, ?_⟩
      cases ht : c.taken
      · simp only [ht] at hk
        obtain ⟨⟨f, σ', rfl⟩, -⟩ := hk
        exact hv.elim
      · rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩, i + 1, k, a, r, hi, hv => kidsValid_taken h (by simpa using hi) hv

theorem mem_getD_nil {α : Type} {xs : List (List α)} {i : ℕ} {x : α} (h : x ∈ xs.getD i []) : ∃ l ∈ xs, x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hx : xs[i]? with
  | none => rw [hx] at h; simp at h
  | some l => rw [hx] at h; exact ⟨l, List.mem_of_getElem? hx, h⟩

section Occs

variable {H' : Inst → ℕ → E × E}

mutual
/-- An occurrence of a subtree is a `KECCAK` atom of a node instance's events. -/
theorem mem_treeOccs_gen : ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E) {o : KOcc}, o ∈ treeOccs p t →
    ∃ I ∈ t.insts fs coreProgram.loop H' p hdr, ∃ bufs kids, I.t = .node o.j o.σ bufs kids ∧ I.fp = o.fp ∧
      Ev.atom (.keccak o.msgs o.tok o.outs o.imm o.flags) ∈ I.t.events coreProgram
  | .node f σ bufs kids, p, hdr, o, ho => by
      rw [treeOccs] at ho
      rcases mem_evOccs _ _ ho with ⟨h1, h2, h3, h4⟩ | ⟨i, hi⟩
      · refine ⟨_, by rw [insts_node]; exact List.mem_cons_self, bufs, kids, by rw [h1, h3], h2.symm, h4⟩
      · obtain ⟨l, hl, hol⟩ := mem_getD_nil hi
        obtain ⟨J, hJ, h⟩ := mem_kidsOccs_gen _ kids _ 0 hl hol
        exact ⟨J, by rw [insts_node]; exact List.mem_cons_of_mem _ hJ, h⟩
  | .phantom _ _, p, hdr, o, ho => by simp [treeOccs] at ho

/-- `mem_treeOccs_gen` for the callees. -/
theorem mem_kidsOccs_gen : ∀ (ps : List (ℕ × ℕ)) (ks : List Tree) (I : Inst) (j : ℕ) {l : List KOcc} {o : KOcc},
    l ∈ kidsOccs ps ks → o ∈ l → ∃ J ∈ Tree.instsKids fs coreProgram.loop H' I j ps ks, ∃ bufs kids,
      J.t = .node o.j o.σ bufs kids ∧ J.fp = o.fp ∧
        Ev.atom (.keccak o.msgs o.tok o.outs o.imm o.flags) ∈ J.t.events coreProgram
  | p :: ps, k :: ks, I, j, l, o, hl, ho => by
      rw [kidsOccs, List.mem_cons] at hl
      rw [instsKids_cons]
      rcases hl with rfl | hl
      · obtain ⟨J, hJ, h⟩ := mem_treeOccs_gen k p (H' I j) ho
        exact ⟨J, List.mem_append_left _ hJ, h⟩
      · obtain ⟨J, hJ, h⟩ := mem_kidsOccs_gen ps ks I (j + 1) hl ho
        exact ⟨J, List.mem_append_right _ hJ, h⟩
  | [], _, _, _, _, _, hl, _ => by simp [kidsOccs] at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp [kidsOccs] at hl
end

mutual
/-- A `KECCAK` atom of a node instance of a valid subtree is an occurrence. -/
theorem treeOccs_mem_gen {rd : Reader} : ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E) {args rets : List E},
    t.Valid coreProgram rd args rets → ∀ I ∈ t.insts fs coreProgram.loop H' p hdr, ∀ f σ bufs kids,
      I.t = .node f σ bufs kids → ∀ msgs tok outs imm flags,
        Ev.atom (.keccak msgs tok outs imm flags) ∈ I.t.events coreProgram →
          (⟨f, I.fp, σ, msgs, tok, outs, imm, flags⟩ : KOcc) ∈ treeOccs p t
  | .node f0 σ0 bufs0 kids0, p, hdr, args, rets, hv, I, hI, f, σ, bufs, kids, hIt, msgs, tok, outs, imm, flags, ha => by
      obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
      have hev : (Memory.Tree.node f0 σ0 bufs0 kids0).events coreProgram = es := by
        simp only [Tree.events, Tree.name, Tree.val, hf, hw]
      rw [treeOccs, hev]
      rw [insts_node, List.mem_cons] at hI
      rcases hI with rfl | hI
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := Memory.Tree.node.inj hIt
        rw [hIt, hev] at ha
        exact evOccs_mem_atom _ _ ha
      · obtain ⟨i, k, q, hki, hqi, ⟨a', r', hkv⟩, ho⟩ :=
          treeOccs_mem_kids _ _ _ _ (kidsValid_each hk) I hI f σ bufs kids hIt msgs tok outs imm flags ha
        obtain ⟨c, hc, htk⟩ := kidsValid_taken hk hki hkv
        refine evOccs_mem_kid 0 es i c hc htk ?_
        rw [Nat.zero_add, kidsOccs_getD hki hqi]
        exact ho
  | .phantom _ _, _, _, _, _, hv, _, _, _, _, _, _, _, _, _, _, _, _, _ => hv.elim

/-- `treeOccs_mem_gen` for the callees. -/
theorem treeOccs_mem_kids {rd : Reader} : ∀ (ks : List Tree) (ps : List (ℕ × ℕ)) (I0 : Inst) (j : ℕ),
    (∀ (i : ℕ) (k : Tree), ks[i]? = some k → (∃ a r, k.Valid coreProgram rd a r) ∨ ∃ f σ, k = .phantom f σ) →
    ∀ I ∈ Tree.instsKids fs coreProgram.loop H' I0 j ps ks, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
      ∀ msgs tok outs imm flags, Ev.atom (.keccak msgs tok outs imm flags) ∈ I.t.events coreProgram →
        ∃ (i : ℕ) (k : Tree) (q : ℕ × ℕ), ks[i]? = some k ∧ ps[i]? = some q ∧ (∃ a r, k.Valid coreProgram rd a r) ∧
          (⟨f, I.fp, σ, msgs, tok, outs, imm, flags⟩ : KOcc) ∈ treeOccs q k
  | k :: ks, q :: ps, I0, j, hks, I, hI, f, σ, bufs, kids, hIt, msgs, tok, outs, imm, flags, ha => by
      rw [instsKids_cons, List.mem_append] at hI
      rcases hI with hI | hI
      · rcases hks 0 k rfl with ⟨a, r, hkv⟩ | ⟨f', σ', rfl⟩
        · exact ⟨0, k, q, rfl, rfl, ⟨a, r, hkv⟩,
            treeOccs_mem_gen k q _ hkv I hI f σ bufs kids hIt msgs tok outs imm flags ha⟩
        · rw [insts_phantom, List.mem_singleton] at hI
          subst hI
          cases hIt
      · obtain ⟨i, k', q', h1, h2, h3, h4⟩ := treeOccs_mem_kids ks ps I0 (j + 1) (fun i k h ↦ hks (i + 1) k h)
          I hI f σ bufs kids hIt msgs tok outs imm flags ha
        exact ⟨i + 1, k', q', h1, h2, h3, h4⟩
  | [], _, _, _, _, I, hI, _, _, _, _, _, _, _, _, _, _, _ => by rw [instsKids_nil] at hI; cases hI
  | _ :: _, [], _, _, _, I, hI, _, _, _, _, _, _, _, _, _, _, _ => by rw [instsKids_nil_left] at hI; cases hI
end

end Occs

/-- **An occurrence is a `KECCAK` atom of a node instance's events.** -/
theorem mem_treeOccs {hdr : E × E} {T : Memory.Tree} {o : KOcc}
    (ho : o ∈ treeOccs (0, T.block fs coreProgram.loop) T) :
    ∃ I ∈ honestInsts coreProgram fs H hdr T, ∃ bufs kids, I.t = .node o.j o.σ bufs kids ∧ I.fp = o.fp ∧
      Ev.atom (.keccak o.msgs o.tok o.outs o.imm o.flags) ∈ I.t.events coreProgram :=
  mem_treeOccs_gen T _ hdr ho

/-- **Every `KECCAK` atom of every node instance of a valid tree is an occurrence.** -/
theorem treeOccs_mem {hdr : E × E} {T : Memory.Tree} {rd : Reader} (hv : T.Valid coreProgram rd [] []) :
    ∀ I ∈ honestInsts coreProgram fs H hdr T, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
      ∀ msgs tok outs imm flags, Ev.atom (.keccak msgs tok outs imm flags) ∈ I.t.events coreProgram →
        (⟨f, I.fp, σ, msgs, tok, outs, imm, flags⟩ : KOcc) ∈ treeOccs (0, T.block fs coreProgram.loop) T :=
  treeOccs_mem_gen T _ hdr hv

end
end LeanVM.Guest.B2C
