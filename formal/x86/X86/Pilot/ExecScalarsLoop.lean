module

public import X86.Pilot.ExecScalarsCuts

/-!
# `cpu::execute::execute_scalars`: the loop from its steps

`hints` (the hints of a turn, by `Sym.loop` over the hints left), `turn` (a turn, from the head to the next head or
the end, the model's fuel one less), `loop` (by `Sym.loop` over the fuel, `MAX_STEPS - steps`), and `spec`: the
contract (`Post`, the `Execution` at the result's slot the model's final state) from the steps of `ExecScalarsCuts`,
the entry's (`SetupOk`) and the end's (`FinOk`).
-/

namespace X86.Pilot.ExecScalarsLoop

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ExecPages
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts

@[expose] public section

/-! ## `Except` -/

theorem bind_ok {ε α β : Type} {e : Except ε α} {f : α → Except ε β} {y : β} (h : (e >>= f) = .ok y) :
    ∃ x, e = .ok x ∧ f x = .ok y := by
  cases e with
  | error x => cases h
  | ok x => exact ⟨x, rfl, h⟩

theorem mapError_ok {ε ε' α : Type} {e : Except ε α} {g : ε → ε'} {y : α} (h : e.mapError g = .ok y) :
    e = .ok y := by
  cases e with
  | error x => cases h
  | ok x => cases h; rfl

/-! ## The model -/

section
variable {S : Sem}

theorem hintsW_cons {fp : Nat} {h : BitVec 64} {hs : List (BitVec 64)} {x xf : MemW × S.G × AdvW}
    (e : hintsW S fp (h :: hs) x.1 x.2.1 x.2.2 = .ok xf) :
    ∃ x', S.hint h fp x.1 x.2.1 x.2.2 = .ok x' ∧ hintsW S fp hs x'.1 x'.2.1 x'.2.2 = .ok xf := by
  obtain ⟨⟨m', g', a'⟩, h1, h2⟩ := bind_ok e
  exact ⟨(m', g', a'), h1, h2⟩

theorem afterRow_steps (s : StW S.G) (r : ArmR S) : (afterRow s r).steps = s.steps + 1 := by
  obtain ⟨_, _, _, _, _, _⟩ := r
  rfl

/-- A turn of the model, taken apart: the hints' result, the arm's result. -/
theorem iter_ok {C : Ctx} {s s1 : StW S.G} (h : iter S C s = .ok s1) :
    ∃ xf r, hintsW S s.fp (C.hints s.pc) s.mem s.g s.adv = .ok xf ∧
      opStep S C s.pc s.fp xf.1 (S.grow xf.2.1 (max (s.pc + 2) s.fp)) (C.op s.pc) = .ok r ∧
      s1 = afterRow (preStep s xf) r := by
  obtain ⟨⟨m', g', a'⟩, h1, h2⟩ := bind_ok h
  obtain ⟨s2, h3, h4⟩ := bind_ok h2
  have h3 := mapError_ok h3
  obtain ⟨⟨t, cs, mm, gg, pc', fp'⟩, h5, h6⟩ := bind_ok h3
  refine ⟨(m', g', a'), (t, cs, mm, gg, pc', fp'), mapError_ok h1, h5, ?_⟩
  cases h6
  cases h4
  rfl

theorem loopW_halt {C : Ctx} {n : Nat} {s sF : StW S.G} (hh : halts S C s) (h : loopW S C n s = .ok sF) :
    sF = s := by
  rw [loopW.eq_def] at h
  simp only [hh, ↓reduceIte] at h
  cases h
  rfl

/-- A turn of the loop that succeeds: past both checks, its fuel nonzero, the next state's run the same. -/
theorem loopW_turn {C : Ctx} {n : Nat} {s sF : StW S.G} (hh : ¬halts S C s) (h : loopW S C n s = .ok sF) :
    ¬C.nops - 1 < s.pc ∧ ∃ n' s1, n = n' + 1 ∧ iter S C s = .ok s1 ∧ loopW S C n' s1 = .ok sF := by
  rw [loopW.eq_def] at h
  simp only [hh, ↓reduceIte] at h
  by_cases hp : C.nops - 1 < s.pc
  · simp only [hp, ↓reduceIte] at h
    cases h
  · simp only [hp, ↓reduceIte] at h
    refine ⟨hp, ?_⟩
    cases n with
    | zero => cases h
    | succ n =>
      obtain ⟨s1, h1, h2⟩ := bind_ok h
      exact ⟨n, s1, rfl, h1, h2⟩

end

/-! ## The machine -/

variable [AllocModel] [XHostV] {S : Sem} {GR : GRep S}

/-- **The hints of a turn**: from hint `i`'s call, the hints left succeeding, to the hints done. -/
theorem hints {k : Nat} (hi : HintOk GR k) {m : MachineData} {s : StW S.G} {xf : MemW × S.G × AdvW} :
    ∀ {i : Nat} {x : MemW × S.G × AdvW} {st : MachineState}, HintAt GR k m s i x st →
      hintsW S s.fp (((ctx m).hints s.pc).drop i) x.1 x.2.1 x.2.2 = .ok xf →
      Eventually stepX (At44 GR k m s xf) st := by
  intro i x st hH he
  refine Sym.loop (Q := At44 GR k m s xf)
    (fun n st => ∃ i x, n = ((ctx m).hints s.pc).length - i ∧ HintAt GR k m s i x st ∧
      hintsW S s.fp (((ctx m).hints s.pc).drop i) x.1 x.2.1 x.2.2 = .ok xf)
    (fun n st ⟨i, x, hn, hH, he⟩ => ?_) ⟨i, x, rfl, hH, he⟩
  have hlt := hH.lt
  rw [List.drop_eq_getElem_cons hlt] at he
  obtain ⟨x', h1, h2⟩ := hintsW_cons he
  have hg : ((ctx m).hints s.pc).getD i 0 = ((ctx m).hints s.pc)[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [← hg] at h1
  refine Eventually.mono (hi m s i x x' st hH h1) fun st' h' => ?_
  rcases h' with ⟨hl, h'⟩ | ⟨hl, h'⟩
  · exact .inr ⟨_, by omega, i + 1, x', rfl, h', h2⟩
  · rw [hl, List.drop_length] at h2
    cases h2
    exact .inl h'

/-- An opcode's step from its arm, by its kind. -/
def OpsOk (k : Nat) : Prop :=
  XorOk GR k ∧ MulOk GR k ∧ SetOk GR k ∧ DerefOk GR k ∧ JumpOk GR k ∧ KeccakOk GR k

theorem ops {k : Nat} (ho : OpsOk (GR := GR) k) : OpStepOk GR k fun _ => True := by
  intro m s r st _ ha hr
  obtain ⟨hx, hm, hs, hd, hj, hk⟩ := ho
  rcases e : (ctx m).op s.pc with
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, v⟩ | ⟨a, b, c, md⟩ | ⟨a, b, c⟩ | ⟨ra⟩
  · exact hx m s r st ⟨a, b, c, e⟩ ha hr
  · exact hm m s r st ⟨a, b, c, e⟩ ha hr
  · exact hs m s r st ⟨a, v, e⟩ ha hr
  · exact hd m s r st ⟨a, b, c, md, e⟩ ha hr
  · exact hj m s r st ⟨a, b, c, e⟩ ha hr
  · exact hk m s r st ⟨ra, e⟩ ha hr

/-- **A turn**: from the head, the model's run succeeding, to the next head or the end, the fuel one less. -/
theorem turn {k : Nat} (hh : HeadOk GR k) (hi : HintOk GR k) (hf : FetchOk GR k) (ho : OpsOk (GR := GR) k)
    (hr : RowOk GR k) {m : MachineData} (hj : JtOk m) {n : Nat} {s sF : StW S.G} {st : MachineState}
    (hH : Head GR k m s st) (hn : n + s.steps = maxSteps) (hl : loopW S (ctx m) n s = .ok sF) :
    Eventually stepX (fun st' => ∃ n' s', n' < n ∧ n' + s'.steps = maxSteps ∧ HeadOrDone GR k m s' st' ∧
      loopW S (ctx m) n' s' = .ok sF) st := by
  obtain ⟨hp, n', s1, rfl, h1, h2⟩ := loopW_turn hH.nh hl
  obtain ⟨xf, r, he, hop, rfl⟩ := iter_ok h1
  have hlt : s.pc < (ctx m).nops := by have := hH.bd.pos; omega
  have hA : ∀ st1, At44 GR k m s xf st1 → Eventually stepX (fun st' => ∃ n'' s', n'' < n' + 1 ∧
      n'' + s'.steps = maxSteps ∧ HeadOrDone GR k m s' st' ∧ loopW S (ctx m) n'' s' = .ok sF) st1 :=
    fun st1 h44 => Eventually.bind (hf m s xf st1 hj h44 hlt) fun st2 hArm =>
      Eventually.bind (ops ho m (preStep s xf) r st2 trivial hArm hop) fun st3 hRow =>
        Eventually.mono (hr m (preStep s xf) r st3 hRow (show s.steps < maxSteps by omega)) fun st4 h4 =>
          ⟨n', _, by omega, by rw [afterRow_steps]; exact (by omega : n' + (s.steps + 1) = maxSteps), h4, h2⟩
  refine Eventually.bind (hh m s st hH hp (by omega)) fun st1 hb => ?_
  rcases hb with ⟨_, hb1⟩ | ⟨he0, hb1⟩
  · exact Eventually.bind (hints hi hb1 (by rw [List.drop_zero]; exact he)) hA
  · rw [he0] at he
    cases he
    exact hA st1 hb1

/-- **The loop**: from the head or the end, the model's run succeeding with `sF`, to the end at `sF`. -/
theorem loop {k : Nat} (hh : HeadOk GR k) (hi : HintOk GR k) (hf : FetchOk GR k) (ho : OpsOk (GR := GR) k)
    (hr : RowOk GR k) {m : MachineData} (hj : JtOk m) {n : Nat} {s sF : StW S.G} {st : MachineState}
    (hH : HeadOrDone GR k m s st) (hn : n + s.steps = maxSteps) (hl : loopW S (ctx m) n s = .ok sF) :
    Eventually stepX (DoneAt GR k m sF) st := by
  rcases hH with ⟨hh0, hD⟩ | hH
  · rw [loopW_halt hh0 hl]
    exact .done _ hD
  refine Sym.loop (Q := DoneAt GR k m sF)
    (fun n st => ∃ s, n + s.steps = maxSteps ∧ Head GR k m s st ∧ loopW S (ctx m) n s = .ok sF)
    (fun n st ⟨s, hn, hH, hl⟩ => ?_) ⟨s, hn, hH, hl⟩
  refine Eventually.mono (turn hh hi hf ho hr hj hH hn hl) fun st' ⟨n', s', hlt, hn', h', hl'⟩ => ?_
  rcases h' with ⟨hh', hD⟩ | hH'
  · rw [loopW_halt hh' hl']
    exact .inl hD
  · exact .inr ⟨n', hlt, s', hn', hH', hl'⟩

/-! ## The contract -/

/-- `usize::next_power_of_two`: `1` up to `1`, else `2^(log2(n - 1) + 1)`. -/
def npow2 (n : Nat) : Nat := if n ≤ 1 then 1 else 2 ^ ((n - 1).log2 + 1)

/-- **The `Execution` at `o`** is the model's final state `s`: its pages' cells, the image's length (`used`'s next
power of two), `unwritten_reads`, the trace (its counts one more than every access count), the cycles, `used`; the
pages and vectors owned. `Result`'s `Err` has `-1` in the word at 0. -/
structure ExecAt (C : Ctx) (s : StW S.G) (d : DataMem) (o : BitVec 64) : Prop where
  ok : word d o ≠ BitVec.ofNat 64 (2 ^ 64 - 1)
  pages : PagesAt d o
  cells : ∀ c, (if c / 65536 < lenAt d o then cellOf d (cellAddr d o c) else .unw) = s.mem.cell c
  len : (word d (at' o 24)).toNat = npow2 s.mem.used
  unreadV : VecAt d (at' o 32) 4
  unread : u32s d (ptrAt d (at' o 32)) (lenAt d (at' o 32)) = s.mem.unread
  rowsV : ∀ t < 6, VecAt d (at' o (56 + 24 * t)) 4
  bcV : VecAt d (at' o 200) 4
  trace : trOf d (at' o 56) = s.tr
  counts : (word d (at' o 224)).toNat = countsOf S C s
  cycles : (word d (at' o 232)).toNat = s.steps
  used : (word d (at' o 240)).toNat = s.mem.used

/-- The blocks the `Execution` at `o` owns: the page array, the pages, `unwritten_reads`, the six rows, the bytecode
counts. -/
def outBlocks (d : DataMem) (o : BitVec 64) : List (BitVec 64 × Nat) :=
  vblk d o 24 :: (List.range (lenAt d o)).map (fun j => (pptr d o j, 1572864)) ++
    vblk d (at' o 32) 4 :: (List.range 6).map (fun t => vblk d (at' o (56 + 24 * t)) 4) ++ [vblk d (at' o 200) 4]

variable (S) in
/-- **The postcondition**: callee-saved registers and data memory kept, memory changed only in the stack window, the
result's 248 bytes, the allocator's registry and bytes that were not data memory; the `Execution` the model's final
state, its blocks bytes that were not data memory at the entry (so outside the caller's stack and blocks). -/
def Post (m m' : MachineData) : Prop :=
  Saved m m' ∧ SameOutside m.dmem m'.dmem (fun q => InRange (Wn m) nWn q ∨ InRange (outP m) 248 q ∨
    InRange base size q ∨ m.dmem.get? q = none) ∧ ∃ sF, runW S (ctx m) (piOf m) = .ok sF ∧
    ExecAt (ctx m) sF m'.dmem (outP m) ∧
    ∀ b ∈ outBlocks m'.dmem (outP m), ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none

/-- **The entry**: under the precondition `BP`, to the first head, or the end if the first state halts. -/
def SetupOk (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, BP m → ∀ s0, initW S (ctx m) (piOf m) = .ok s0 →
    Eventually stepX (HeadOrDone GR k m s0) ⟨m, Host.addrOf k⟩

/-- **The end**: the `Execution` built, the frees, the return. -/
def FinOk (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, BP m → ∀ sF st, runW S (ctx m) (piOf m) = .ok sF → DoneAt GR k m sF st →
    Eventually stepX (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post S m st'.data) st

omit [AllocModel] [XHostV] in
theorem initW_steps {C : Ctx} {pi : W2 × W2} {s0 : StW S.G} (h : initW S C pi = .ok s0) : s0.steps = 0 := by
  unfold initW at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨m1, -, h1⟩ := bind_ok h
  obtain ⟨m2, -, h2⟩ := bind_ok h1
  cases h2
  rfl

/-- **`execute_scalars`' contract** from its steps: a run the model says succeeds returns `Ok` with the model's
`Execution`. -/
theorem spec {k : Nat} {BP : MachineData → Prop} (hj : ∀ m, BP m → JtOk m) (hs : SetupOk (GR := GR) k BP)
    (hh : HeadOk GR k) (hi : HintOk GR k) (hf : FetchOk GR k) (ho : OpsOk (GR := GR) k) (hr : RowOk GR k)
    (hfin : FinOk (GR := GR) k BP) :
    Spec (Host.addrOf k) (fun m => BP m ∧ ∃ sF, runW S (ctx m) (piOf m) = .ok sF) (Post S) := by
  intro m ⟨hbp, sF, hrun⟩
  obtain ⟨s0, h0, hl⟩ := bind_ok hrun
  exact Eventually.bind (hs m hbp s0 h0) fun st1 h1 =>
    Eventually.bind (loop hh hi hf ho hr (hj m hbp) h1 (by rw [initW_steps h0]; rfl) hl) fun st2 h2 =>
      hfin m hbp sF st2 hrun h2

end

end X86.Pilot.ExecScalarsLoop
