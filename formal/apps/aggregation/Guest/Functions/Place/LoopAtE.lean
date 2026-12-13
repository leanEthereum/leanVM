/-
  Guest.Functions.Place.LoopAtE

  A loop of atoms and the function that calls it, placed with their pops by trees of exactly given words.
-/

module

public import Guest.Functions.Digest.LoopAtP
public import Guest.Functions.Place.HelperAtP
public import Guest.Functions.Whir.CFinEval
public import Guest.Functions.Whir.Loops
import Guest.Functions.Da.LoopsComplete
import Guest.StmtsAppend
import Guest.Functions.Da.AtBase
import Guest.Functions.Da.LevelsComplete
import Guest.Memory.GuestWf
import Guest.Functions.Digest.Range
import Guest.Value.FieldBits
import Mathlib.Tactic.NormNum

/-!
# Loops of atoms, exactly

* `loopA_completeAtEP`: a loop of atoms from the counter `g^k`, by a tree of exactly one frame per iteration and
  the tail of the call not entered at the end (`loopA_completeAtLR`, `CompleteAtLR.toEP`);
* `loopShapeF_of_body`: a loop helper's shape read off its body, a flat block then the tail call; `loopStep_chk`:
  the checks of the next counter and the test, for a block that defines no sum or product from value `e` on, then
  the step `osLoopTailA e`; `SsaP.plain`, `SsaP.addOf_none`, `SsaP.mulOf_none`, `SsaP.loads`: what a pure block in
  order gives them;
* `guardedCall_completeAtEP`: a function that is atoms reading no memory, then a guarded call of a loop helper, by
  exactly its frame and the loop's words, the tail's alone when the call is not entered.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Main (Layout MemL RegionL memL_append spliceS)
open LeanVM.Guest.Functions.Da (SlOk slEvs_holds)
open LeanVM.Guest.Functions.Digest LeanVM.Guest.Functions.Whir
open Common.Parameters

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-! ## The loop -/

/-- A loop helper complete from an iteration on by a tree of exactly `B` words popping `ps`. -/
theorem CompleteAtLR.toEP {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {ps : List Pop} {B : ℕ}
    (h : CompleteAtLR fs cert k f Lin args Out (fun rd t ↦ t.pops coreProgram rd = ps) (· = B)) :
    CompleteAtEP fs cert k f Lin args Out B (fun _ ↦ ps) := fun fp ↦ by
  obtain ⟨Bl, hB⟩ := h
  obtain ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := hB fp (fp + Bl) le_rfl
  have hn : Bl + n = B := hn
  subst hn
  exact ⟨Lown, rets, Lout, ho, hw.mono (by omega) (by omega), hd,
    fun rd hl hm ↦ (hr rd hl hm).relAtInT⟩

/-- **A loop of atoms is complete, placed, with its pops, by a tree of exactly its frames' words**: one frame per
iteration from `g^k` on, and the tail of the call not entered at the end. -/
theorem loopA_completeAtEP {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hok : loopShapeF fn f = true) (hA : (loopPre fn).all isAtomS = true)
    (hU : (atomsIn (loopPre fn)).all atomUnplaced = true) {κ : ℕ} {Lin : Layout} {N : E}
    {rest : List E} {m : ℕ} (hN : N = gen ^ m) (hm : m < 2 ^ 34) {bp : ℕ → List Pop}
    (hblk : ∀ k < m, LoopBlockInP κ fn Lin k N rest (bp k)) :
    ∀ k < m, CompleteAtEP fs cert κ f Lin (gen ^ k :: N :: rest) (Returns [])
      ((m - k) * fs f + fs (tailKey f)) (fun _ ↦ (List.range' k (m - k)).flatMap bp) := by
  intro k hk
  obtain ⟨t, rfl⟩ : ∃ t, m = k + 1 + t := ⟨m - k - 1, by omega⟩
  rw [show k + 1 + t - k = t + 1 by omega]
  exact (loopA_completeAtLR fs cert hf hok hA hU hN hm hblk t k rfl).toEP

/-- The atoms of a block that holds, hold. -/
theorem allOk_atoms {C : CallRel} {rd : Reader} {σ : Val} {ss : List Stmt} (h : AllOk C rd σ ss) :
    ∀ a ∈ atomsIn ss, a.Holds rd σ := fun a ha ↦ by
  obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.mp ha
  cases s <;> simp only [reduceCtorEq, Option.some.injEq] at hsa
  subst hsa
  exact h _ hs

/-! ## The loop's shape -/

/-- A loop helper's shape from its body: a flat block, then the tail call on the next counter `x·g` under the test
`x·g + N`. -/
theorem loopShapeF_of_body {fn : Fn} {f : FnId} {pre : List Stmt} {c p : V} {args : List V}
    (hb : fn.body = pre ⧺ [.callIf c f args, .ret []]) (hpre : pre.all Digest.Stmt.flat = true)
    (h2 : 2 ≤ fn.params.length) (hpar : fn.params = (List.range fn.params.length).map V.n)
    (hlen : args.length = fn.params.length) (htl : args.tail = fn.params.tail)
    (hg : genMulOk (atomsIn pre) (args.headD default) (V.n 0) = true)
    (hc : addOf (atomsIn pre) c = some (p, V.n 1))
    (hp : genMulOk (atomsIn pre) p (V.n 0) = true) : loopShapeF fn f = true := by
  unfold loopShapeF
  rw [hb, Da.splitLoopF_append pre hpre]
  simp only [hc, hg, hp, hlen, htl, h2, ← hpar, beq_self_eq_true, decide_true, Bool.and_self]

theorem atomsIn_cons_atom (a : Atom) (ss : List Stmt) : atomsIn (.atom a :: ss) = a :: atomsIn ss := rfl

theorem atomsIn_append (a b : List Stmt) : atomsIn (a ++ b) = atomsIn a ++ atomsIn b :=
  List.filterMap_append

theorem addOf_append (as bs : List Atom) (x : V) : addOf (as ++ bs) x = (addOf as x).or (addOf bs x) := by
  unfold addOf
  exact List.findSome?_append

theorem mulOf_append (as bs : List Atom) (x : V) : mulOf (as ++ bs) x = (mulOf as x).or (mulOf bs x) := by
  unfold mulOf
  exact List.findSome?_append

/-- The step of a loop helper from value `e`: the next counter, the test, and their constant `g`. -/
theorem osLoopTailA_step (e : ℕ) :
    mulOf (atomsIn (osLoopTailA e)) (.n (e + 4)) = some (.n 0, .n (e + 3)) ∧
      mulOf (atomsIn (osLoopTailA e)) (.n (e + 1)) = some (.n 0, .n e) ∧
      addOf (atomsIn (osLoopTailA e)) (.n (e + 2)) = some (.n (e + 1), .n 1) ∧
      (atomsIn (osLoopTailA e)).any (isConstAt (.n (e + 3)) 2 0) = true ∧
      (atomsIn (osLoopTailA e)).any (isConstAt (.n e) 2 0) = true := by
  have hg : gw 1 = word 2 0 := by rw [Whir.gw_eq (by decide), pow_one, word_gen]
  have he : eEqb (word 2 0) (word 2 0) = true := by simp [eEqb]
  simp [osLoopTailA, atomsIn, mulOf, addOf, isConstAt, hg, he]

/-- **A block that defines no sum or product from value `e` on, then the step from `e`, has a loop helper's
step**: the next counter `x·g` at `e + 4`, the test `x·g + N` at `e + 2`. -/
theorem loopStep_chk {B : List Stmt} {e : ℕ} (hadd : ∀ x, e ≤ x → addOf (atomsIn B) (.n x) = none)
    (hmul : ∀ x, e ≤ x → mulOf (atomsIn B) (.n x) = none) :
    genMulOk (atomsIn (B ++ osLoopTailA e)) (.n (e + 4)) (.n 0) = true ∧
      addOf (atomsIn (B ++ osLoopTailA e)) (.n (e + 2)) = some (.n (e + 1), .n 1) ∧
      genMulOk (atomsIn (B ++ osLoopTailA e)) (.n (e + 1)) (.n 0) = true := by
  obtain ⟨m4, m1, a2, c3, c0⟩ := osLoopTailA_step e
  have hm : ∀ x, e ≤ x → mulOf (atomsIn (B ++ osLoopTailA e)) (.n x) =
      mulOf (atomsIn (osLoopTailA e)) (.n x) := fun x hx ↦ by
    rw [atomsIn_append, mulOf_append, hmul x hx, Option.none_or]
  refine ⟨?_, ?_, ?_⟩
  · rw [genMulOk, hm _ (by omega), m4]
    simp [atomsIn_append, c3]
  · rw [atomsIn_append, addOf_append, hadd _ (by omega), Option.none_or]
    exact a2
  · rw [genMulOk, hm _ (by omega), m1]
    simp [atomsIn_append, c0]

/-! ## Pure blocks in order -/

/-- A pure block in order is flat atoms that place and pop nothing. -/
theorem Whir.SsaP.plain {w w' : ℕ} {ss : List Stmt} (h : SsaP w ss w') :
    ss.all isAtomS = true ∧ ss.all Digest.Stmt.flat = true ∧
      (atomsIn ss).all atomUnplaced = true ∧ ss.filterMap Main.Stmt.popS = [] := by
  induction h <;> simp_all [isAtomS, Digest.Stmt.flat, atomsIn, atomUnplaced, Main.Stmt.popS]

/-- A pure block in order defines no sum past its watermark. -/
theorem Whir.SsaP.addOf_none {w w' : ℕ} {ss : List Stmt} (h : SsaP w ss w') {x : ℕ} (hx : w' ≤ x) :
    addOf (atomsIn ss) (.n x) = none := by
  induction h with
  | nil => rfl
  | const _ _ ih => exact ih hx
  | @add w w' d a b ss _ _ _ hs ih =>
    have hd : V.n d ≠ V.n x := fun h ↦ by
      have e : d = x := congrArg V.idx h
      have := hs.le
      omega
    have := ih hx
    simp only [atomsIn_cons_atom, addOf, List.findSome?_cons, hd, ↓reduceIte] at this ⊢
    exact this
  | mul _ _ _ _ ih => exact ih hx
  | copy _ _ _ ih => exact ih hx
  | load _ _ _ ih => exact ih hx

/-- A pure block in order defines no product past its watermark. -/
theorem Whir.SsaP.mulOf_none {w w' : ℕ} {ss : List Stmt} (h : SsaP w ss w') {x : ℕ} (hx : w' ≤ x) :
    mulOf (atomsIn ss) (.n x) = none := by
  induction h with
  | nil => rfl
  | const _ _ ih => exact ih hx
  | add _ _ _ _ ih => exact ih hx
  | @mul w w' d a b ss _ _ _ hs ih =>
    have hd : V.n d ≠ V.n x := fun h ↦ by
      have e : d = x := congrArg V.idx h
      have := hs.le
      omega
    have := ih hx
    simp only [atomsIn_cons_atom, mulOf, List.findSome?_cons, hd, ↓reduceIte] at this ⊢
    exact this
  | copy _ _ _ ih => exact ih hx
  | load _ _ _ ih => exact ih hx

/-- The loads of a pure block in order: each through a value `.n p`, at an entry of `loadsOf`. -/
theorem Whir.SsaP.loads {w w' : ℕ} {ss : List Stmt} (h : SsaP w ss w') :
    ∀ q ∈ ss.filterMap Stmt.loadS, q.1 = V.n q.1.idx ∧ (q.1.idx, q.2) ∈ loadsOf ss := by
  induction h with
  | nil => intro q hq; cases hq
  | const _ _ ih => exact ih
  | add _ _ _ _ ih => exact ih
  | mul _ _ _ _ ih => exact ih
  | copy _ _ _ ih => exact ih
  | @load w w' d p off ss _ _ _ ih =>
    intro q hq
    have hq' : q ∈ (V.n p, off) :: ss.filterMap Stmt.loadS := hq
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact ⟨rfl, List.mem_cons_self⟩
    · exact ⟨(ih q hq').1, List.mem_cons_of_mem _ (ih q hq').2⟩

/-! ## The function that calls the loop -/

/-- A loop's bound `g^R`, `R < 2^34`, is met at the counter `1` exactly when `R = 0`. -/
theorem one_add_gen_pow_eq_zero {R : ℕ} (hR : R < 2 ^ 34) : (1 : E) + gen ^ R = 0 ↔ R = 0 :=
  ⟨fun h ↦ gen_pow_inj' hR (by norm_num) (by rw [pow_zero]; exact (e_add_eq_zero_iff.mp h).symm),
    fun h ↦ by rw [h, pow_zero]; exact e_add_eq_zero_iff.mpr rfl⟩

/-- **A function that is atoms reading no memory, then a guarded call of a loop helper, is complete, placed, with
the loop's pops**: by a tree of exactly its frame and the loop's `m` words, the tail's alone when the call is not
entered. -/
theorem guardedCall_completeAtEP {name loop : FnId} {fn : Fn} (hfind : coreProgram.find? name = some fn)
    (hne : loop ≠ name) {pre : List Stmt} {c : V} {cargs : List V}
    (hbody : fn.body = pre ++ [.callIf c loop cargs] ++ [.ret []]) (hA : pre.all isAtomS = true)
    (hallocs : pre.filterMap Main.Stmt.allocSz = []) (haddrs : pre.filterMap Main.Stmt.addrS = [])
    (hcallS : pre.filterMap Main.Stmt.callS = []) (hloads : pre.filterMap Stmt.loadS = [])
    (hpops : pre.filterMap Main.Stmt.popS = []) {κ : ℕ} {Lin : Layout} {args : List E} {σ : Val}
    (hp : fn.params.map σ = args) (hat : ∀ rd, ∀ a ∈ atomsIn pre, a.Holds rd σ) (hK : IsInK (σ c))
    {m : ℕ} {ps : List Pop}
    (hloop : σ c ≠ 0 → CompleteAtEP fs cert κ loop Lin (cargs.map σ) (Returns []) m (fun _ ↦ ps))
    (hskip : σ c = 0 → m = fs (tailKey loop) ∧ ps = []) :
    CompleteAtEP fs cert κ name Lin args (Returns []) (fs name + m) (fun _ ↦ ps) := by
  have hnl : coreProgram.loop name = false := by
    rw [Program.loop_of_find? hfind, Fn.loop, hbody]
    simp [Program.id_of_find? hfind, hne]
  refine CompleteAtEP.of_eq fun fp ↦ ?_
  -- the loop's tree, or the tail of the call not entered
  obtain ⟨Lk, hwk, hdk, hk⟩ : ∃ Lk : Layout, Within Lk (fp + fs name) m ∧ DisjL Lk ∧
      ∀ rd, LowDef κ rd → MemL rd (Lk ++ Lin) →
        if decide (σ c ≠ 0) = true then
          RelAtInP coreProgram fs cert rd (RegionL Lin) (RegionL []) (fp + fs name) m loop
            (cargs.map σ) [] ps
        else m = fs (tailKey loop) ∧ ps = [] := by
    by_cases h0 : σ c = 0
    · refine ⟨[], fun q hq ↦ by simp at hq, disj_nil, fun rd _ _ ↦ ?_⟩
      rw [ite_eq_right (by simp [h0])]
      exact hskip h0
    · obtain ⟨Lown, rets, Lout, ⟨rfl, rfl⟩, hw, hd, hrel⟩ := hloop h0 (fp + fs name)
      refine ⟨Lown, by simpa using hw, by simpa using hd, fun rd hlow hm ↦ ?_⟩
      rw [ite_eq_left (decide_eq_true h0)]
      exact hrel rd hlow (by simpa using hm)
  refine ⟨fs name + m, Lk, [], [], ⟨rfl, rfl⟩, hwk.mono (by omega) (by omega), hdk, rfl,
    fun rd hlow hmm ↦ ?_⟩
  obtain ⟨hLk, hLin⟩ := memL_append.mp (show MemL rd (Lk ++ Lin) from hmm)
  have hstr : (pre ++ [Stmt.callIf c loop cargs]).all Main.Stmt.straight = true := by
    rw [List.all_append, isAtomS_straight hA]
    rfl
  have hw := Main.walk_straight σ [] _ hstr
  rw [← hbody] at hw
  obtain ⟨hpd, hpa, hpad, hpc⟩ := Main.straight_parts σ _ hstr
  have hal : allocs σ ((pre ++ [Stmt.callIf c loop cargs]).flatMap (Main.slEvs σ)) = [] := by
    rw [hpa, List.filterMap_append, hallocs]
    rfl
  have hcalls : calls ((pre ++ [Stmt.callIf c loop cargs]).flatMap (Main.slEvs σ)) =
      [⟨loop, cargs, [], decide (σ c ≠ 0)⟩] := by
    rw [hpc, List.filterMap_append, hcallS]
    rfl
  have hev : ∀ e ∈ (pre ++ [Stmt.callIf c loop cargs]).flatMap (Main.slEvs σ), e.Holds rd σ := by
    refine slEvs_holds fun s hs ↦ ?_
    rcases List.mem_append.mp hs with hs | hs
    · have := List.all_eq_true.mp hA s hs
      cases s <;> simp only [isAtomS, Bool.false_eq_true] at this
      exact hat rd _ (Da.mem_atomsIn hs)
    · rw [List.mem_singleton] at hs
      subst hs
      exact hK
  have h := relAtInP_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (R := RegionL Lin) (D := RegionL []) (Dk := fun _ ↦ False) (fp := fp) (N := m + 0)
    (args := args) (pss := [ps]) (ps := ps) coreProgram_wf hfind (Or.inl hnl) hp hw rfl hev
    (by rw [hal, hpd, List.filterMap_append, hallocs]; rfl)
    (fun q hq ↦ by
      rw [hpad, List.filterMap_append, haddrs] at hq
      simp [Main.Stmt.addrS] at hq)
    (by
      rw [hcalls, hal]
      exact ⟨m, 0, RegionL Lin, RegionL [], rfl, fun i hi ↦ Or.inl (Or.inl hi),
        hk rd hlow (memL_append.mpr ⟨hLk, hLin⟩), rfl, fun i hi ↦ hi.elim⟩)
    (fun A hA' ↦ by
      rw [loadAddrs_straight σ _ hstr, List.filterMap_append, hloads] at hA'
      simp [Stmt.loadS] at hA')
    (fun i hi ↦ by obtain ⟨q, hq, -⟩ := hi; simp at hq)
    (by
      rw [Main.splice_straight _ hstr, List.filterMap_append, hpops]
      simp [Main.Stmt.popS, spliceS])
  rw [hal] at h
  simpa using h

end
end LeanVM.Guest.Functions
