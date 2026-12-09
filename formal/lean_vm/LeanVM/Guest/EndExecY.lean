/-
  LeanVM.Guest.EndExecY

  The witness streams' track: the executor's cursor is the tree track's entries done, stream by
  stream; each witness hint pops the next entry of its stream, the reference's words at its
  destination.

  The executor's stream cursor: what each hint and instruction does to it, and the guest's streams
  by name.
-/

module

public import LeanVM.Guest.EndExecYAdv
public import LeanVM.Guest.EndExecPro
public import LeanVM.Guest.EndExecXTrace
public import LeanVM.Guest.Mode.Hints
import LeanVM.Guest.Mode.HintsCtx
import Clean.Circuit.Basic
import LeanVM.Prover.ExecuteHint
import LeanVM.Prover.ExecuteKeccak
public import LeanVM.Guest.Executor

/-!
# The stream cursor

`popsOn S h`: hint `h` pops an entry of stream `S` (a witness hint on `S`, or a `KECCAK`'s hinted value).
`hints_cursor`: the hints at a pc move each stream's cursor by the entries they pop of it;
`runOp_cursor`: an instruction keeps the cursor. `streams_guest`: on the guest's advice, the
executor's stream `S` is the honest pushes on `S`, in order, wherever there is one.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover.Exec

@[expose] public section

/-- **Hint `h` pops an entry of stream `S`**: a witness hint's or a `KECCAK`'s hinted value's. -/
def popsOn (S : String) : Hint → Bool
  | .witnessStack n .. | .witnessHeap n .. | .keccakFree n => n == S
  | _ => false

/-! ## The primitives keep the cursor -/

theorem cur_withMem {s s' : St} {f : Mem → Except Fault Mem} (h : s.withMem f = .ok s') :
    s'.cursor = s.cursor := by
  obtain ⟨m, -, rfl⟩ := St.withMem_ok h
  rfl

theorem cur_logOr {s s' : St} {x : K} {b k : ℕ} {f : Fault} (h : s.logOr x b f = .ok (k, s')) :
    s'.cursor = s.cursor := by
  unfold St.logOr at h
  rw [St.log_eq] at h
  split at h
  · rename_i k' s1 hp
    simp only [pure_ok, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    rfl
  · simp at h

theorem cur_allocate {s s' : St} {ptr size : ℕ} (h : allocate s ptr size = .ok s') :
    s'.cursor = s.cursor := by
  unfold allocate at h
  rw [bind_ok] at h
  obtain ⟨cell, -, h⟩ := h
  dsimp only at h
  split at h
  · cases h
  · rw [bind_ok] at h
    obtain ⟨s1, h1, h⟩ := h
    simp only [pure_ok] at h
    subst h
    have := cur_withMem h1
    exact this

theorem cur_heapBase {s s' : St} {c b : ℕ} {what : String} (h : heapBase s c what = .ok (b, s')) :
    s'.cursor = s.cursor := by
  unfold heapBase at h
  rw [bind_ok] at h
  obtain ⟨p, -, h⟩ := h
  exact cur_logOr h

theorem cur_bitsBase {s s' : St} {d : BitsDest} {len : ℕ} {what : String} {b : ℕ}
    (h : bitsBase s d len what = .ok (b, s')) : s'.cursor = s.cursor := by
  unfold bitsBase at h
  split at h
  · simp only [bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨c, -, -, rfl⟩ := h
    rfl
  · simp only [bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨c, -, ⟨b', s1⟩, h1, c2, -, -, rfl⟩ := h
    exact cur_heapBase h1

theorem cur_pop {C : Ctx} {s s' : St} {name : String} {len : ℕ} {v : List E}
    (h : pop C s name len = .ok (v, s')) :
    s'.cursor = s.cursor.insert name (s.cursor.getD name 0 + 1) := by
  unfold pop at h
  split at h
  · dsimp only at h
    split at h
    · split_ifs at h
      · cases h
      · simp only [pure_ok, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        rfl
    · simp at h
  · simp at h

theorem getD_insert_succ (c : Std.HashMap String ℕ) (name S : String) :
    (c.insert name (c.getD name 0 + 1)).getD S 0 = c.getD S 0 + if name == S then 1 else 0 := by
  rw [Std.HashMap.getD_insert]
  split_ifs with h
  · rw [beq_iff_eq] at h; subst h; rfl
  · rfl

/-! ## A hint, an instruction -/

/-- **A hint moves stream `S`'s cursor by the entry it pops of it.** -/
theorem runHint_cursor {C : Ctx} {s s' : St} {hint : Hint} (h : runHint C s hint = .ok s') (S : String) :
    s'.cursor.getD S 0 = s.cursor.getD S 0 + if popsOn S hint then 1 else 0 := by
  have keep : s'.cursor = s.cursor → s'.cursor.getD S 0 = s.cursor.getD S 0 + 0 := fun e ↦ by rw [e]; rfl
  cases hint with
  | frameAddress offset =>
    simp only [runHint, bind_ok, pure_ok] at h
    obtain ⟨c, -, rfl⟩ := h
    rfl
  | alloc ptr size => exact keep (cur_allocate h)
  | allocDyn ptr size =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, sz, -, ⟨n, s1⟩, h1, h⟩ := h
    exact keep ((cur_allocate h).trans (cur_logOr h1))
  | allocArm ptr sel sizes =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, x, -, ⟨k, s1⟩, h1, h⟩ := h
    split at h
    · exact keep ((cur_allocate h).trans (cur_logOr h1))
    · simp at h
  | cellAddress ptr cell =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, p, -, h⟩ := h
    exact keep (cur_withMem h)
  | allocFrames ptr size stop startInverse tail =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, sp, -, h⟩ := h
    split_ifs at h
    · simp [bind_ok] at h
    · rw [bind_ok] at h
      obtain ⟨⟨n, s1⟩, h1, h⟩ := h
      exact keep ((cur_allocate h).trans (cur_logOr h1))
  | witnessStack name base len =>
    simp only [runHint, bind_ok] at h
    obtain ⟨bs, -, ⟨v, s1⟩, h1, h⟩ := h
    rw [cur_withMem h, cur_pop h1, getD_insert_succ]
    rfl
  | witnessHeap name ptr lo len =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, ⟨b, s1⟩, h1, bl, -, ⟨v, s2⟩, h2, h⟩ := h
    rw [cur_withMem h, cur_pop h2, cur_heapBase h1, getD_insert_succ]
    rfl
  | log2Ceil bits dst nbits floor =>
    simp only [runHint, bind_ok] at h
    obtain ⟨⟨b, s1⟩, h1, d, -, h⟩ := h
    exact keep ((cur_withMem h).trans (cur_bitsBase h1))
  | keccakFree name =>
    simp only [runHint, bind_ok, pure_ok] at h
    obtain ⟨⟨v, s1⟩, h1, rfl⟩ := h
    rw [show ({ s1 with free := some (v.getD 0 0, v.getD 1 0) } : St).cursor = s1.cursor from rfl, cur_pop h1,
      getD_insert_succ]
    rfl
  | bitDecompose value bits nbits =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, ⟨b, s1⟩, h1, h⟩ := h
    exact keep ((cur_withMem h).trans (cur_bitsBase h1))
  | bitDecomposeExp value bits nbits =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, n, -, ⟨b, s1⟩, h1, h⟩ := h
    exact keep ((cur_withMem h).trans (cur_bitsBase h1))
  | windowsExp value dest pos start width count =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, ⟨b, s1⟩, h1, h⟩ := h
    exact keep ((cur_withMem h).trans (cur_bitsBase h1))
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, n, -, h⟩ := h
    split at h
    · simp only [bind_ok] at h
      obtain ⟨st, -, ⟨b, s1⟩, h1, h⟩ := h
      exact keep ((cur_withMem h).trans (cur_bitsBase h1))
    · simp only [bind_ok] at h
      obtain ⟨c', -, st, -, ⟨b, s1⟩, h1, h⟩ := h
      exact keep ((cur_withMem h).trans (cur_bitsBase h1))
  | fieldLimbs value base len =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, b, -, h⟩ := h
    exact keep (cur_withMem h)
  | inverse value dst =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, d, -, h⟩ := h
    exact keep (cur_withMem h)

/-- **The hints at a pc move stream `S`'s cursor by the entries they pop of it.** -/
theorem hints_cursor {C : Ctx} (S : String) :
    ∀ (l : List Hint) (s s' : St), l.foldlM (runHint C) s = .ok s' →
      s'.cursor.getD S 0 = s.cursor.getD S 0 + (l.filter (popsOn S)).length
  | [], s, s', h => by
    simp only [List.foldlM_nil, pure_ok] at h; subst h; rfl
  | x :: l, s, s', h => by
    rw [List.foldlM_cons, bind_ok] at h
    obtain ⟨s1, h1, h⟩ := h
    rw [hints_cursor S l s1 s' h, runHint_cursor h1 S, List.filter_cons]
    by_cases hp : popsOn S x = true
    · rw [ite_eq_left hp, ite_eq_left hp, List.length_cons]; omega
    · rw [ite_eq_right hp, ite_eq_right hp]; omega

/-- **An instruction keeps the cursor.** -/
theorem runOp_cursor {C : Ctx} {s s' : St} {op : Op} (e : runOp C s op = .ok s') : s'.cursor = s.cursor := by
  cases op with
  | xor a b c =>
    simp only [runOp, bind_ok, pure_ok] at e
    obtain ⟨_, -, _, -, _, -, s1, h1, rfl⟩ := e
    have := cur_withMem h1
    exact this
  | mul a b c =>
    simp only [runOp, bind_ok, pure_ok] at e
    obtain ⟨_, -, _, -, _, -, s1, h1, rfl⟩ := e
    have := cur_withMem h1
    exact this
  | set o k =>
    simp only [runOp, bind_ok, pure_ok] at e
    obtain ⟨_, -, s1, h1, rfl⟩ := e
    have := cur_withMem h1
    exact this
  | deref o1 o2 o3 mode =>
    simp only [runOp, bind_ok] at e
    obtain ⟨_, -, p, -, e⟩ := e
    split_ifs at e
    · exact absurd e (by intro h; cases h)
    obtain ⟨⟨a2, s1⟩, h1, e⟩ := bind_ok.mp e
    simp only [bind_ok, pure_ok] at e
    obtain ⟨_, -, s2, h2, rfl⟩ := e
    have := cur_withMem h2
    obtain ⟨D, rfl⟩ := St.derefCell_dl h1
    exact this
  | jump c d f =>
    simp only [runOp, bind_ok] at e
    obtain ⟨_, -, _, -, _, -, _, -, vc, -, _, -, vd, -, _, -, vf, -, s1, h1, e⟩ := e
    split_ifs at e
    · simp only [pure_ok] at e; subst e; have := cur_withMem h1; exact this
    · rw [bind_ok] at e
      obtain ⟨⟨pc, s2⟩, h2, e⟩ := e
      rw [bind_ok] at e
      obtain ⟨⟨fp, s3⟩, h3, e⟩ := e
      simp only [pure_ok] at e
      subst e
      exact (cur_logOr h3).trans ((cur_logOr h2).trans (cur_withMem h1))
  | keccak ins tok out imm flags =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := keccak_ok e
    rfl

/-! ## The guest's streams -/

theorem names_spec : ∀ (ps : List (String × List E)) (ns : List String), ns.Nodup →
    (ps.foldl (fun ns p ↦ if ns.contains p.1 then ns else ns ++ [p.1]) ns).Nodup ∧
      ∀ S, S ∈ ps.foldl (fun ns p ↦ if ns.contains p.1 then ns else ns ++ [p.1]) ns ↔ S ∈ ns ∨ ∃ p ∈ ps, p.1 = S
  | [], ns, h => ⟨h, fun S ↦ by simp⟩
  | p :: ps, ns, h => by
    rw [List.foldl_cons]
    split_ifs with hc
    · obtain ⟨h1, h2⟩ := names_spec ps ns h
      refine ⟨h1, fun S ↦ ?_⟩
      rw [h2]
      have hc' : p.1 ∈ ns := by simpa using hc
      constructor
      · rintro (h | ⟨q, hq, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      · rintro (h | ⟨q, hq, rfl⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact Or.inl hc'
          · exact Or.inr ⟨q, hq, rfl⟩
    · have hn : (ns ++ [p.1]).Nodup :=
        List.nodup_append.mpr ⟨h, List.nodup_singleton _, fun a ha b hb ↦ by
          rw [List.mem_singleton] at hb; subst hb; rintro rfl; exact hc (by simpa using ha)⟩
      obtain ⟨h1, h2⟩ := names_spec ps (ns ++ [p.1]) hn
      refine ⟨h1, fun S ↦ ?_⟩
      rw [h2, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | rfl) | ⟨q, hq, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, List.mem_cons_self, rfl⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      · rintro (h | ⟨q, hq, rfl⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨q, hq, rfl⟩

/-- **A stream of grouped pushes**: on a stream some push is on, the pushes on it, in order. -/
theorem streams_group {adv : Advice} {C : Ctx} {prog : LeanIsaProgram} (hC : Ctx.of prog adv = .ok C)
    {ps : List (String × List E)} (hs : adv.streams = Hints.group ps) {S : String} (hS : ∃ p ∈ ps, p.1 = S) :
    C.streams[S]? = some ((ps.filter (·.1 == S)).map (·.2)).toArray := by
  simp only [Ctx.of, bind_ok, pure_ok] at hC
  obtain ⟨ops, -, rfl⟩ := hC
  rw [hs, Hints.group]
  obtain ⟨hnd, hmem⟩ := names_spec ps [] List.nodup_nil
  generalize ps.foldl (fun ns p ↦ if ns.contains p.1 then ns else ns ++ [p.1]) [] = ns at hnd hmem
  refine Std.HashMap.getElem?_ofList_of_mem (k := S) (beq_self_eq_true S) ?_ ?_
  · rw [List.map_map, List.pairwise_map]
    refine hnd.imp fun {a b} hab ↦ ?_
    simpa using hab
  · rw [List.map_map, List.mem_map]
    exact ⟨S, (hmem S).mpr (Or.inr hS), rfl⟩

/-- **The guest's streams**: stream `S`, wherever some honest push is on it, is the honest pushes on
`S`, in order. -/
theorem streams_guest {iv s w} {C : Ctx}
    (hC : Ctx.of guestProgram (honestAdvice iv s w) = .ok C) {S : String}
    (hS : ∃ p ∈ Hints.honestPushes bytecodeShape iv s w, p.1 = S) :
    C.streams[S]? = some (((Hints.honestPushes bytecodeShape iv s w).filter (·.1 == S)).map (·.2)).toArray :=
  streams_group hC rfl hS

end

end LeanVM.Guest.EndExec

/-!
# The witness streams' track

`YCur A r s`: in the prologue every cursor is `0`; past it, on the reference run, a state of the
tree track at the state's pc and frame (`RefTrack`) whose entries done agree with the cursor on every
stream (`CurOk`). `initY_cur`: it holds initially. `keepY_cur`: each step keeps it,
by the step rule with its entries (`Bridge.stepD_of`): the hints at a pc move the cursor by the
entries they pop (`hints_cursor`), the flow ones compiling the atoms the track moves past one for one
(`count_pairs`). `hintWitness_cur`: a
witness hint, the `j`-th flow hint of its pc, compiles the `j`-th flow atom the track moves past;
the track past the atoms before it pops that atom's entry next (`TrackOk.witness_next`), which the
honest pushes put at the cursor (`Ref.Ok.pops`, `streams_guest`); its words are the reference's at
the destination, a stack run's at the frame's cells, a heap run's the reference's own words there
(`Ref.Ok.hintWords`).

What it rests on beyond the tracks' premises: the alignment's advice is the executor's hints
(`AdvAl`), each witness atom's destination cells hold its values in the reference, a heap pointer a
power below `maxCells` (`WitCells`), and the honest pushes read the bytecode only through its length
(`PushShape`).
-/

/-!
## The step rule with its entries

`stepD_of` is `Bridge.stepRule_at` without the move's kind, saying which entries the step pops: every
move past the atoms the offset's hints consume (`atPc_step`) is followed only by moves that pop
nothing, so the new state's entries done are the old ones and those atoms'. The hint track's cursor
(`EndExecY`) reads it.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Check (getF)

public section

variable {P : Core.Program} {rd : Reader} {Is : List Inst}
variable {prog : LeanIsaProgram} {κ : ℕ} {img : MemoryImage κ} {A : FnId → FnAl} {T : Tree}

/-- **The step rule with the entries it pops**: from a state of the track at `(pc, fp)`, its top
frame's jumps' cells read, a step to registers short of the final ones lands at registers of a
state of the track, reached by moves, whose entries done are the old ones and those of the atoms
the offset's hints consume, the flow ones compiling the flow hints at `pc` one for one. -/
theorem stepD_of (hP : ProgAl prog P A)
    (hIs : ∀ I ∈ Is, ∀ (i : ℕ) (k : Tree), I.t.kids[i]? = some k → ∃ J ∈ Is, J.t = k ∧ I.kidFps[i]? = some J.fp)
    {pc fp : ℕ} {done : List Pop} {e : Ent} {st : List Ent} {r' : Registers K}
    (h : RefOk P rd Is T (memOf img) (entOf A) (alOf A) pc fp (done, e :: st)) (hc : JumpCells img A e pc)
    (hstep : step prog img (regs pc fp) = some r') (hne' : r' ≠ Registers.final prog) :
    ∃ as : List Atom, List.Forall₂ (Pairs (A e.I.t.name).X) (as.filter flowAtom)
        ((((A e.I.t.name).d.2.2.lookup pc).getD []).filter isaFlowHint) ∧
      ∃ pc' fp' s', r' = regs pc' fp' ∧ Relation.ReflTransGen (Move P rd Is) (done, e :: st) s' ∧
        RefOk P rd Is T (memOf img) (entOf A) (alOf A) pc' fp' s' ∧
        s'.1 = done ++ as.flatMap (fun a ↦ a.pops rd e.σ) := by
  obtain ⟨as, hpair, pc', fp', s', hr, hm, hs', hd, -⟩ := stepRule_at hP hIs h hc hstep hne'
  exact ⟨as, hpair, pc', fp', s', hr, hm, hs', hd⟩

end

end LeanVM.Guest.Bridge

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Memory
open LeanVM.Guest.Core hiding Hint
open LeanVM.Guest.Bridge hiding St
open LeanVM.Guest.End (mainEntry)
open LeanVM.Prover.Exec

@[expose] public section

/-! ## What the track rests on -/

/-- **The alignment's advice is the executor's hints**, at each offset of each function's code. -/
def AdvAl (A : FnId → FnAl) : Prop :=
  ∀ f fn, coreProgram.find? f = some fn → ∀ off ins, (A f).code[off]? = some ins →
    (((A f).d.2.2.lookup ((A f).X.entry + off)).getD []) = Mode.hintsAt Data.adviceHints ((A f).X.entry + off)

/-- **A witness destination in the reference**: a stack run's values at their cells below
`maxCells`, a heap run's pointer at its cell, a power below `maxCells`. -/
def WitDest (loc : ℕ → ℕ) (M : ℕ → E) (fp : ℕ) (σ : Val) : Dest → Prop
  | .stack vs => ∀ v ∈ vs, fp + loc v.idx < maxCells ∧ M (fp + loc v.idx) = σ v
  | .heap p _ _ => ∃ b < maxCells, σ p = ofK (Parameters.g ^ b) ∧ fp + loc p.idx < maxCells ∧ M (fp + loc p.idx) = σ p

/-- **The witness atoms' destinations in the reference**, at each frame of the tree track. -/
def WitCells (A : FnId → FnAl) : Prop :=
  ∀ r : Ref, r.Ok → ∀ pc fp done e st, RefTrack A r pc fp (done, e :: st) → ∀ es vs,
    walk e.σ e.fn.body = .ret es vs → ∀ S d, Ev.atom (.hint (.witness S d)) ∈ es →
      WitDest (A e.I.t.name).X.locAt (refMem r.img) e.I.fp e.σ d

/-- **The honest pushes read the bytecode only through its length.** -/
def PushShape : Prop :=
  ∀ iv s w, Hints.honestPushes End.bytecode iv s w = Hints.honestPushes bytecodeShape iv s w

/-! ## The track -/

/-- The entries done agree with the cursor on every stream. -/
def CurOk (s : St) (done : List Pop) : Prop :=
  ∀ S, s.cursor.getD S 0 = (done.filter (·.1 == S)).length

/-- **The witness streams' track**: in the prologue every cursor `0`; past it, on the reference run,
a state of the tree track at the state's pc and frame whose entries done are the cursor's. -/
def YCur (A : FnId → FnAl) (r : Ref) (s : St) : Prop :=
  (s.steps < proLen → ∀ S, s.cursor.getD S 0 = 0) ∧
    (proLen ≤ s.steps → s.steps < r.n → ∃ done st, RefTrack A r s.pc s.fp (done, st) ∧ CurOk s done)

end

public section

/-! ## Counting entries -/

/-- **A compiled hint pops what its atom pops**, of each stream. -/
theorem count_pair {loc : ℕ → ℕ} {hc : Core.Hint} {h : Hint} (hcp : compiles loc hc h = true) (rd : Reader)
    (σ : Val) (S : String) :
    ((hc.pops rd σ).filter (·.1 == S)).length = if popsOn S h then 1 else 0 := by
  cases hc with
  | witness s d =>
    cases d <;> cases h <;> simp only [compiles, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hcp
    · obtain ⟨⟨rfl, -⟩, -⟩ := hcp
      simp only [Core.Hint.pops, popsOn, List.filter_cons, List.filter_nil]
      split <;> simp_all
    · obtain ⟨⟨⟨rfl, -⟩, -⟩, -⟩ := hcp
      simp only [Core.Hint.pops, popsOn, List.filter_cons, List.filter_nil]
      split <;> simp_all
  | keccakFree s =>
    cases h <;> simp only [compiles, beq_iff_eq, Bool.false_eq_true] at hcp
    subst hcp
    simp only [Core.Hint.pops, popsOn, List.filter_cons, List.filter_nil]
    split <;> simp_all
  | _ => cases h <;> simp_all [compiles, popsOn, Core.Hint.pops]

/-- **Atoms paired with hints pop what the hints pop**, of each stream. -/
theorem count_pairs {X : AlignCtx} (rd : Reader) (σ : Val) (S : String) :
    ∀ {as : List Atom} {hs : List Hint}, List.Forall₂ (Pairs X) as hs →
      ((as.flatMap (fun a ↦ a.pops rd σ)).filter (·.1 == S)).length = (hs.filter (popsOn S)).length
  | [], [], .nil => rfl
  | a :: as, h :: hs, .cons hp hr => by
    obtain ⟨hc, rfl, hcp⟩ := hp
    rw [List.flatMap_cons, List.filter_append, List.length_append, count_pairs rd σ S hr, Atom.pops,
      count_pair hcp, List.filter_cons]
    split <;> simp_all; omega

/-- Atoms that are no flow atoms pop nothing. -/
theorem flatMap_flow (rd : Reader) (σ : Val) : ∀ as : List Atom,
    as.flatMap (fun a ↦ a.pops rd σ) = (as.filter flowAtom).flatMap (fun a ↦ a.pops rd σ)
  | [] => rfl
  | a :: as => by
    rw [List.flatMap_cons, List.filter_cons, flatMap_flow rd σ as]
    cases hf : flowAtom a
    · rw [flowAtom_pops hf, List.nil_append]; rfl
    · rfl

/-- The hints that are no flow hints pop no stream. -/
theorem filter_flow {S : String} :
    ∀ {l : List Hint}, (l.filter (popsOn S)).length = ((l.filter isaFlowHint).filter (popsOn S)).length
  | [] => rfl
  | h :: l => by
    have ih := filter_flow (S := S) (l := l)
    have key : isaFlowHint h = false → popsOn S h = false := fun hf ↦ by
      cases h <;> simp_all [isaFlowHint, popsOn]
    by_cases hf : isaFlowHint h = true
    · rw [List.filter_cons_of_pos hf, List.filter_cons, List.filter_cons]
      split <;> simp [ih]
    · rw [List.filter_cons_of_neg hf, List.filter_cons_of_neg (by simp [key (by simpa using hf)]), ih]

theorem foldl_set_size : ∀ (l : List (ℕ × List Hint)) (a : Array (List Hint)),
    (l.foldl (fun hs (p : ℕ × List Hint) ↦ hs.setIfInBounds p.1 p.2) a).size = a.size
  | [], _ => rfl
  | p :: l, a => by rw [List.foldl_cons, foldl_set_size l, Array.size_setIfInBounds]

/-- **The executor's hints at a pc are the advice's.** -/
theorem hints_adv {adv : Advice} {C : Ctx} (hC : Ctx.of guestProgram adv = .ok C) (ha : adv.hints = Data.adviceHints)
    (pc : ℕ) : ∀ h ∈ (C.hints[pc]?).getD [], advHintOk h = true := by
  intro h hh
  by_cases hpc : pc < 2 ^ guestProgram.logSize
  · rw [Mode.ctx_hints hC (ha ▸ Mode.adviceHints_incr) hpc, ha] at hh
    unfold Mode.hintsAt at hh
    split at hh
    · rename_i p hp
      exact List.all_eq_true.mp (List.all_eq_true.mp adviceHints_ok p (List.mem_of_find?_eq_some hp)) h hh
    · cases hh
  · have hsz : C.hints.size = 2 ^ guestProgram.logSize := by
      simp only [Ctx.of, bind_ok, pure_ok] at hC
      obtain ⟨ops, -, rfl⟩ := hC
      exact (foldl_set_size _ _).trans (Array.size_replicate ..)
    rw [Array.getElem?_eq_none (by omega)] at hh
    cases hh

end

end LeanVM.Guest.EndExec
