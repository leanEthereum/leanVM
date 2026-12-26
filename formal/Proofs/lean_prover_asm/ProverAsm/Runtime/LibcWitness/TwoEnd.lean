module

public import ProverAsm.Runtime.LibcWitness.TwoOnce

/-!
# Two claims with interleaved allocations and one `Once`

The job `pairJob` on `Two.lean`'s dispatch from the setup's end, with `T = 2` and two tasks. A claim calls `malloc(64)`, stores the pointer in its
first task's word, and calls `Once::call` on the shared word, whose closure calls `malloc(64)` and stores the pointer in the shared
value.

- `pair_safe`: the job is `Safe` at each legal place of the claims' stacks, for each allocator and each `Once::call` that meet
  the contracts. The end says: the `Once` word is COMPLETE; each claim's word and the shared value hold null or a block that the dispatch
  allocated and that is live; no block is in two of these words.
- `two_overlap`: a run of the pool's machine, each segment a run of this host's instructions, in this order: worker 0 allocates and opens
  the `Once` (RUNNING); it allocates in the closure; worker 1 allocates, and at `Once::call` it finds the word RUNNING, held by worker 0;
  worker 0 publishes; worker 1 goes on from COMPLETE; both return. Three blocks, each apart from the others.

**What this does not show.** The witness host runs one worker. "`drain` returns" is a theorem on the host's code; "two claims interleave"
is a theorem on the pool's machine. No theorem joins the two: that join is the assumption that `DrainSpecMachine` states.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

variable [End] [Plc]

/-! ## The host's runs -/

omit [End] [Plc] in
/-- An effect with a must-post has an outcome that meets it, and that meets each other must-post. -/
theorem all_may {P : MachineState → Prop} {e : Effects} (h : e.All P) : ∃ s, P s ∧ ∀ Q : MachineState → Prop, e.All Q → Q s := by
  induction e with
  | done a => exact ⟨a, h, fun _ h ↦ h⟩
  | @undefined α inst _ ih =>
    obtain ⟨s, h1, h2⟩ := ih (Kraken.NondetSupportingType.from_hash 0) (h _)
    exact ⟨s, h1, fun Q hQ ↦ h2 Q (hQ _)⟩
  | require_read_access _ _ ih =>
    obtain ⟨s, h1, h2⟩ := ih () h
    exact ⟨s, h1, fun Q hQ ↦ h2 Q hQ⟩
  | require_write_access _ _ ih =>
    obtain ⟨s, h1, h2⟩ := ih () h
    exact ⟨s, h1, fun Q hQ ↦ h2 Q hQ⟩
  | require_exec_access _ _ ih =>
    obtain ⟨s, h1, h2⟩ := ih () h
    exact ⟨s, h1, fun Q hQ ↦ h2 Q hQ⟩
  | _ => exact h.elim

/-- **A run of the host**: each step an outcome that the instruction can have. -/
inductive Runs : MachineState → MachineState → Prop
  | refl (s : MachineState) : Runs s s
  | step {s s' s'' : MachineState} (h : ∀ P, step1 Host.exe s P → P s') (h' : Runs s' s'') : Runs s s''

omit [End] [Plc] in
/-- What a run must reach, some run reaches. -/
theorem runs_of {P : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) P s) : ∃ s', Runs s s' ∧ P s' := by
  induction h with
  | done s h => exact ⟨s, .refl s, h⟩
  | step s mid h _ ih =>
    obtain ⟨s1, h1, h2⟩ := all_may h
    obtain ⟨s2, h3, h4⟩ := ih s1 h1
    exact ⟨s2, .step h2 h3, h4⟩

omit [End] [Plc] in
theorem lift {t t' : MachineState → (MachineState → Prop) → Prop} (ht : ∀ s P, t s P → t' s P) {P : MachineState → Prop} {s : MachineState}
    (h : Eventually t P s) : Eventually t' P s := by
  induction h with
  | done s h => exact .done s h
  | step s mid h _ ih => exact .step s mid (ht _ _ h) ih

/-! ## The job is safe -/

/-- The dispatch's end: the claims tile the tasks, each one's word holds its pointer, the `Once` word is COMPLETE and the shared value holds
the closure's pointer; a pointer is null or a live block that the dispatch allocated, and no block is in two words. The rest is what the next dispatch
needs: the blocks of the setup are live, the new ones are off the program's memory, and memory is as at the entry but for the job's words and the bytes
that the workers have for themselves. -/
def Post (γ : Ghost) (M : DataMem) : Prop := ∃ (cs : List Claim) (p : Nat → BitVec 64), Tiles 2 0 2 cs ∧
  (∀ c ∈ cs, WordAt M (slot c.start) 8 (p c.start).toNat) ∧ WordAt M onceW 4 0 ∧ WordAt M (slot 3) 8 (p 3).toNat ∧
  (∀ a, Ok γ.rt (p a)) ∧ (∀ a b, a ≠ b → p a = p b → p a = 0) ∧ LiveDisjoint γ.rt ∧ SameThreads σ2 γ.rt ∧ (∀ b ∈ σ2.live, b ∈ γ.rt.live) ∧
  (∀ b ∈ γ.rt.live, b ∈ σ2.live ∨ ∀ q, InRange b.1 b.2 q → ¬ Prot q) ∧ (∀ q, Prot q → (M.get? q).isSome ∧ ¬ γ.rt.own q) ∧
  (∀ q, Prot q → ¬ D.Local q → ¬ (0x9000 ≤ q.toNat ∧ q.toNat < 0x9020) → M.get? q = mem.get? q) ∧ ∀ q, D.Id q → M.get? q = mem.get? q

theorem open_of {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) {o : OnceRun} (ho : r.once = some o) : Open r.m0 o := by
  have h8 := (h.run w r hr).2.2.at_
  cases h8 with
  | init o' a b c => obtain rfl := Option.some.inj (ho.symm.trans b); exact c
  | value o' a b c => obtain rfl := Option.some.inj (ho.symm.trans b); exact c
  | entry a b | own a b | back a b | fin a b => rw [ho] at b; cases b

omit [End] [Plc] in
/-- The open call's stack is the claim's. -/
theorem Open.scr {m0 : MachineData} {o : OnceRun} (hO : Open m0 o) (hsp : 512 ≤ (rspOf m0).toNat) (hsp' : (rspOf m0).toNat + 8 ≤ 2 ^ 64) :
    ∀ q, scratchRet o.m (o.S + onceFrame) q → scratch m0 512 q := fun q hq ↦ by
  have ha := (hO.addr hsp).1
  rw [hO.S] at hq
  have := (scr_iff (by unfold onceFrame; omega) (by omega)).1 hq
  unfold onceFrame at this
  exact (scr0_iff hsp hsp').2 (by omega)

/-- A byte of a claim's footprint, by address. -/
theorem foot {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) {q : BitVec 64}
    (hq : (gfp x C w).rd q ∨ (gfp x C w).wr q) : (D.Local q ∧ scratchRet r.m0 512 q) ∨ InRange (slot r.c.start) 8 q ∨
      (0x9040 ≤ q.toNat ∧ q.toNat < 0x9048 ∧ ¬ (gfp x C w).wr q) ∨ (r.once ≠ none ∧ InRange (slot 3) 8 q) := by
  obtain ⟨-, hrc, hR⟩ := h.run w r hr
  have hs2 := h.start_lt hrc
  rcases hq with ⟨r', hr', hq⟩ | ⟨r', hr', hq⟩ <;> obtain rfl := Option.some.inj (hr.symm.trans hr')
  · rcases hq with hq | hq | hq | hq
    · exact .inl ⟨.inl (.inl ⟨_, hR.stk.1, hR.stk.2 q hq⟩), hq⟩
    · exact .inr (.inl hq)
    · have h0 := rg (A := 0x9040) (n := 8) hq (by decide)
      refine .inr (.inr (.inl ⟨h0.1, h0.2, fun ⟨r', hr', hw⟩ ↦ ?_⟩))
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      rcases hw with hw | hw | ⟨-, hw⟩
      · exact low_shared (by omega) (.inl (.inl ⟨_, hR.stk.1, hR.stk.2 q (scr_ret hw)⟩))
      · have := slotR (by omega) hw; omega
      · have := slotR (by omega) hw; omega
    · exact .inr (.inr (.inr hq))
  · rcases hq with hq | hq | hq
    · exact .inl ⟨.inl (.inl ⟨_, hR.stk.1, hR.stk.2 q (scr_ret hq)⟩), scr_ret hq⟩
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inr hq))

theorem foot_once {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) {q : BitVec 64} (hq : InRange onceW 4 q) :
    ¬ (gfp x C w).rd q ∧ ¬ (gfp x C w).wr q := by
  have h0 := onceR hq
  have hs2 := h.start_lt (h.run w r hr).2.1
  have : ¬ ((gfp x C w).rd q ∨ (gfp x C w).wr q) := fun hf ↦ by
    rcases foot h hr hf with ⟨hl, -⟩ | hf | hf | ⟨-, hf⟩
    · exact low_shared (by omega) hl
    · have := slotR (by omega) hf; omega
    · omega
    · have := slotR (by omega) hf; omega
  exact ⟨fun h ↦ this (.inl h), fun h ↦ this (.inr h)⟩

theorem pair_good {x C} (h : GInv x C) : C.Good D (gfp x C) := by
  refine ⟨⟨h.rt, fun w _ b hb ↦ ?_, fun w _ w' _ _ b hb ↦ ?_, fun q hq ↦ ?_⟩, fun w r hr ↦ ⟨fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun o ho v r' hr' q hq ↦ foot_once h hr' (by rwa [(open_of h hr ho).rdi] at hq), fun v r' hv hr' q hq hl ↦ ?_⟩⟩
  · rw [h.tok] at hb; simp [lineTok, lines, scratchEmpty] at hb
  · rw [h.tok] at hb; simp [lineTok, lines, scratchEmpty] at hb
  · rw [h.gone] at hq; exact hq.elim
  · obtain ⟨⟨hw2, hcw⟩, hrc, hR⟩ := h.run w r hr
    have hs2 := h.start_lt hrc
    have hg : ¬ C.gh.gone q := by rw [h.gone]; exact id
    have low : 0x9000 ≤ q.toNat ∧ q.toNat < 0x9100 → (r.st.data.dmem.get? q).isSome ∧ ¬ C.gh.rt.own q ∧ ¬ C.gh.gone q ∧
        ¬ D.Barred q ∧ (D.Local q → D.Stk w q ∨ InRange (D.idAt w) 8 q) := fun hq ↦
      ⟨(view_low h hR.view (by omega)).2.1, (view_low h hR.view (by omega)).2.2, hg, fun hb ↦ by have := barred hb; omega,
        fun hs ↦ by have := loc hs; omega⟩
    rcases foot h hr hq with ⟨hl, hq⟩ | hq | hq | ⟨-, hq⟩
    · have := stkR hR.stk.1 (hR.stk.2 q hq)
      exact ⟨(hR.view q).2 hl, (h.prot q (prot_local hl)).2, hg, fun hb ↦ by have := barred hb; omega, fun _ ↦ .inl (hcw ▸ hR.stk.2 q hq)⟩
    · have := slotR (by omega) hq; exact low (by omega)
    · exact low (by omega)
    · have := slotR (by omega) hq; exact low (by omega)
  · obtain ⟨-, hrc, hR⟩ := h.run w r hr
    have hs2 := h.start_lt hrc
    rcases foot h hr (.inr hq) with ⟨-, hq⟩ | hq | hq | ⟨-, hq⟩
    · exact notFixed (.inr (stkR hR.stk.1 (hR.stk.2 q hq)))
    · have := slotR (by omega) hq; exact notFixed (.inl (by omega))
    · exact notFixed (.inl (by omega))
    · have := slotR (by omega) hq; exact notFixed (.inl (by omega))
  · have hs2 := h.start_lt (h.run w r hr).2.1
    have hs2' := h.start_lt (h.run v r' hr').2.1
    have hd := h.dist w v r r' (Ne.symm hv) hr hr'
    have no : ¬ ((gfp x C v).rd q ∨ (gfp x C v).wr q) := fun hf ↦ by
      rcases foot h hr (.inr hq) with ⟨hl', -⟩ | h1 | ⟨-, -, h1⟩ | ⟨o1, h1⟩
      · exact hl hl'
      · have h1 := slotR (by omega) h1
        rcases foot h hr' hf with ⟨hl', -⟩ | h2 | h2 | ⟨-, h2⟩
        · exact hl hl'
        · have := slotR (by omega) h2; omega
        · omega
        · have := slotR (by omega) h2; omega
      · exact h1 hq
      · have h1 := slotR (by omega) h1
        rcases foot h hr' hf with ⟨hl', -⟩ | h2 | h2 | ⟨o2, -⟩
        · exact hl hl'
        · have := slotR (by omega) h2; omega
        · omega
        · exact hv (h.uniq v w r' r hr' hr o2 o1)
    exact ⟨fun h ↦ no (.inl h), fun h ↦ no (.inr h)⟩

/-- The end of a segment, as `Safe.move` asks. -/
theorem seg_end {x C} (h : GInv x C) {w k : Nat} {r : Running} (hr : C.thr w = some r) {on : Option OnceRun} {st' : MachineState} {γ' : Ghost}
    {p' : Nat → BitVec 64} (S : Seg C x w r k on st' γ' p') : ∃ γ, GhostStep w C.gh γ r.st.data.dmem st'.data.dmem ∧ (∀ q, False → γ.gone q) ∧
      ∀ C', C.Moved D w (some { r with left := k, st := st', once := on }) st'.data.dmem γ C.next C' →
        ∃ x', GInv x' C' ∧ ∀ v, v ≠ w → (∀ q, (gfp x C v).rd q → (gfp x' C' v).rd q) ∧ ∀ q, (gfp x C v).wr q → (gfp x' C' v).wr q :=
  ⟨γ', S.ghost, fun _ h ↦ h.elim, fun _ hC ↦ ⟨_, moved_inv h hr S hC, gfp_grow _ _ hC⟩⟩

/-- The `Once` word is a shared word that no other claim touches. -/
theorem once_word {x C} (h : GInv x C) (w : Nat) : (∀ q, InRange onceW 4 q → C.Shared D q ∧ ¬ C.othWr (gfp x C) w q) ∧
    ∀ q, InRange onceW 4 q → ¬ C.othRd (gfp x C) w q := by
  refine ⟨fun q hq ↦ ⟨?_, fun ⟨v, r, _, hr, hw⟩ ↦ (foot_once h hr hq).2 hw⟩, fun q hq ⟨v, r, _, hr, hw⟩ ↦ (foot_once h hr hq).1 hw⟩
  have h0 := onceR hq
  have hp := h.prot q (prot_low (by omega))
  exact ⟨low_shared (by omega), hp.1, hp.2, by rw [h.gone]; exact id, fun hb ↦ by have := barred hb; omega, notFixed (.inl (by omega))⟩

/-- The word at `Once::call`'s entry is the shared one. -/
theorem asks_word {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) {p d m3} (hA : Asks (C := C) r.m0 r.c.start p d m3) :
    ∀ i < 4, m3.dmem.get? (onceW + BitVec.ofNat 64 i) = C.mem.get? (onceW + BitVec.ofNat 64 i) := fun i hi ↦ hA.same _ fun hz ↦ by
  have hs2 := h.start_lt (h.run w r hr).2.1
  have h0 := onceR (inRange_ofNat (a := onceW) hi (by decide))
  rcases hz with hz | hz
  · exact low_shared (by omega) hz
  · have := slotR (by omega) hz; omega

/-- **`pairJob` is `Safe`**, for each allocator and each `Once::call` that meet the contracts. -/
theorem pair_safe : Safe D Post GInv gfp where
  init C h1 h2 h3 h4 := by
    obtain ⟨Cm, Cg, Cn, Ct⟩ := C
    dsimp only at h1 h2 h3 h4
    subst h1 h2 h3
    obtain rfl : Ct = fun _ ↦ none := funext h4
    exact ⟨_, init_inv⟩
  good _ _ h := pair_good h
  start x C c m0 h hidle hc hn hp hstk _ hv :=
    ⟨5, fun C' hC ↦ ⟨_, start_inv h hidle hc hn hp (fun q hq ↦ by
      unfold Disp.Stk; rw [← hstk]; exact hq) hv hC, gfp_grow _ _ hC⟩⟩
  move x C w r k h hr hl := by
    obtain ⟨⟨hw, -⟩, hrc, hR⟩ := h.run w r hr
    obtain ⟨hsp, hsp', hloc⟩ := hR.addr
    have up : ∀ {P : MachineState → Prop} {s : MachineState}, Eventually (step1In Host.exe (gfp x C w).rd (gfp x C w).wr) P s →
        Eventually (RunStepIn Host.exe D.rt (gfp x C w).rd (gfp x C w).wr) P s := fun h ↦ lift (fun _ _ h ↦ .inl h) h
    have rd : ∀ q, scratchRet r.m0 512 q → (gfp x C w).rd q := fun q hq ↦ ⟨r, hr, .inl hq⟩
    have wr : ∀ q, scratch r.m0 512 q → (gfp x C w).wr q := fun q hq ↦ ⟨r, hr, .inl hq⟩
    obtain ⟨ow, oq⟩ := once_word h w
    -- An allocation ends the segment.
    have alloc : ∀ (k' t : Nat) (on : Option OnceRun) (m1 : MachineData), k' = k → RtPre (wrt 64) 64 C.gh.rt m1 → reg m1 .rdi = 64#64 → m1.df = false →
        (∀ q, scratchRet m1 64 q → scratch r.m0 512 q) → on = r.once →
        (∀ σ' m' al, rspOf m' = rspOf m1 + 8#64 → Allocated (wrt 64) 64 C.gh.rt σ' m1 m' (reg m' .rax) 64 al → m'.df = false →
          Seg C x w r k' on ⟨m', retOf m1⟩ ⟨σ', C.gh.tok, C.gh.gone⟩ (upd x.2 t (reg m' .rax))) →
        RtCallIn (D.rt.at C.gh.rt) (D.tbs w) (gfp x C w).rd (gfp x C w).wr ⟨m1, Kraken.label! "malloc"⟩ fun st' ↦ ∃ γ,
          GhostStep w C.gh γ r.st.data.dmem st'.data.dmem ∧ (∀ q, False → γ.gone q) ∧
          ∀ C', C.Moved D w (some { r with left := k, st := st', once := r.once }) st'.data.dmem γ C.next C' →
            ∃ x', GInv x' C' ∧ ∀ v, v ≠ w → (∀ q, (gfp x C v).rd q → (gfp x' C' v).rd q) ∧ ∀ q, (gfp x C v).wr q → (gfp x' C' v).wr q := by
      rintro _ t _ m1 rfl h2 h3 h4 h5 rfl h6
      have h64 : (reg m1 .rdi).toNat = 64 := by rw [h3]; rfl
      refine .inr (.inr (.inr (.inl ⟨64, C.gh.rt, ⟨Nat.le_refl _, rfl⟩, rfl, h2, by rw [h64]; decide, h4,
        fun q hq ↦ ⟨rd q (scr_ret (h5 q hq)), wr q (h5 q hq)⟩, fun st' ⟨e1, e2, ⟨σ', hA⟩, e4⟩ ↦ ?_⟩)))
      dsimp only at hA
      rw [h64] at hA
      have hS := h6 σ' st'.data _ e2 hA e4
      obtain ⟨sd, spc⟩ := st'
      dsimp only at e1 hS
      subst e1
      exact seg_end h hr hS
    have hk : k = 4 ∨ k = 3 ∨ (k = 2 ∨ k = 1) ∨ k = 0 := by
      have h8 := hR.at_
      cases h8 with
      | entry a | own a | init _ a | value _ a | back a | fin a => omega
    rcases hk with rfl | rfl | hk | rfl
    · obtain ⟨ho, m1, h1, h2, h3, h4, h5, -, h6⟩ := seg_own h hr hl
      exact up (h1 _ _ _ wr (.inr (.inr (.inr (.inr (.inr (.inl (alloc 4 _ none m1 rfl h2 h3 h4 h5 ho.symm h6))))))))
    · -- At `Once::call`: the word has one of three states.
      obtain ⟨ho, m3, hA, h1⟩ := seg_ask h hr hl
      have hz := asks_word h hr hA
      have hrdi := hA.rdi
      refine up (h1 _ _ _ (fun q hq ↦ ⟨rd q (scr_ret hq), wr q hq⟩) (fun q hq ↦ ⟨r, hr, .inr (.inl hq)⟩) (.inr ?_))
      rcases h.once with ⟨t1, -⟩ | ⟨t1, v, r1, t2, t3⟩ | ⟨t1, -⟩
      · have hw3 := t1.of_agree hz
        obtain ⟨hpre, hscr⟩ := once_pre h hr hA (.inl hw3)
        refine .inr (.inr (.inr (.inr (.inr (.inl ⟨ho, by dsimp only; rw [hrdi]; exact ow, by dsimp only; rw [hrdi]; exact oq, 128, C.gh.rt, Host.addrOf initAt, rfl, ⟨rfl, hpre⟩,
          by dsimp only; rw [hrdi]; exact hw3, fun q hq ↦ ?_, fun q hq ↦ wr q (hscr q (scratch_scratchRet hq)), fun m1 hcb hr1 ↦ ?_⟩)))))
        · rcases hq with hq | hq
          · dsimp only at hq
            rw [hA.rdx] at hq
            exact ⟨r, hr, .inr (.inr (.inl hq))⟩
          · exact rd q (scr_ret (hscr q hq))
        · dsimp only at hr1
          rw [hrdi] at hr1
          exact seg_end h hr (seg_open h hr ho hA t1 hcb hr1).1
      · -- RUNNING: the claim waits for the one that has the call open.
        have hvw : v ≠ w := fun e ↦ by
          rw [e, hr] at t2
          obtain rfl := Option.some.inj t2
          exact t3 ho
        obtain ⟨o, ho1⟩ := Option.ne_none_iff_exists'.1 t3
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ho, by dsimp only; rw [hrdi]; exact ⟨v, r1, o, hvw, t2, ho1, (open_of h t2 ho1).rdi⟩,
          by dsimp only; rw [hrdi]; exact ow, rfl, by dsimp only; rw [hrdi]; exact t1.imp (·.of_agree hz) (·.of_agree hz)⟩)))))))
      · have hw0 := t1.of_agree hz
        obtain ⟨hpre, hscr⟩ := once_pre h hr hA (.inr hw0)
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by dsimp only; rw [hrdi]; exact ow, 128, C.gh.rt, Host.addrOf initAt, rfl, ⟨rfl, hpre⟩,
          by dsimp only; rw [hrdi]; exact hw0, fun q hq ↦ ?_, fun q hq ↦ wr q (hscr q (scratch_scratchRet hq)),
          fun st' ⟨e1, e2, e3, e4, e5, e6, _⟩ ↦ ?_⟩)))))))
        · rcases hq with hq | hq
          · dsimp only at hq
            rw [hA.rdx] at hq
            exact ⟨r, hr, .inr (.inr (.inl hq))⟩
          · exact rd q (scr_ret (hscr q hq))
        · rw [ho]
          exact seg_end h hr (seg_done h hr ho hA t1 e1 e2 e3 e4 e5 e6).1
    · cases ho : r.once with
      | none =>
        refine .done _ (.inr (.inl ?_))
        have S := (seg_cut h hr hl (by omega) ho (by omega)).1
        exact seg_end h hr S
      | some o =>
        have hO := open_of h hr ho
        rcases hk with rfl | rfl
        · obtain ⟨m1, h1, h2, h3, h4, h5, -, h6⟩ := seg_value h hr hl ho
          have ha := alloc 2 _ (some o) m1 rfl h2 h3 h4 h5 ho.symm h6
          rw [ho] at ha
          exact up (h1 _ _ _ wr (.inr (.inr (.inr (.inr (.inr (.inl ha)))))))
        · obtain ⟨m2, hP, hb, h1⟩ := seg_init h hr hl ho
          have hscr := hO.scr hsp hsp'
          have hrun := open_running h hr (by rw [ho]; simp)
          have hm2 : ∀ i < 4, m2.dmem.get? (onceW + BitVec.ofNat 64 i) = C.mem.get? (onceW + BitVec.ofNat 64 i) := fun i hi ↦
            hP.same _ fun hz ↦ by
              have h0 := onceR (inRange_ofNat (a := onceW) hi (by decide))
              rcases hz with hz | hz
              · exact low_shared (by omega) hz
              · have := slotR (by omega) hz; omega
          refine up (h1 _ _ _ (fun q hq ↦ rd q (scr_ret hq)) (fun q hq ↦ ⟨r, hr, .inr (.inr ⟨by rw [ho]; simp, hq⟩)⟩) (.inr ?_))
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, rfl, by rw [hO.rdi]; exact ow, by rw [hO.rdi]; exact oq, rfl, hP.rsp, hP.saved, hP.df, hP.frame,
            by rw [hO.rdi]; exact hrun.imp (·.of_agree hm2) (·.of_agree hm2), fun q hq ↦ rd q (scr_ret (hscr q hq)),
            fun q hq ↦ wr q (hscr q (scratch_scratchRet hq)), fun st' e1 e2 e3 e4 e5 _ e6 e7 ↦ ?_⟩))))))
          rw [hO.rdi] at e6 e7
          rw [hO.S] at e7
          exact seg_end h hr (seg_publish h hr hl ho hP hb e1 e2 e3 e4 e5 e6 e7).1
    · obtain ⟨ho, m3, h1, S, -⟩ := seg_ret h hr hl
      refine up (h1 _ _ _ rd (.inr (.inl ?_)))
      rw [ho]
      exact seg_end h hr S
  ret x C w r h hr hl := by
    obtain ⟨⟨hw, -⟩, -, hR⟩ := h.run w r hr
    have h8 : r.once = none ∧ r.st.pc = retOf r.m0 ∧ rspOf r.st.data = rspOf r.m0 + 8#64 ∧
        (∀ g, calleeSaved g = true → r.st.data.regs.get64 g = r.m0.regs.get64 g) ∧ r.st.data.df = false := by
      have h8 := hR.at_
      cases h8 with
      | fin a b c d e f => exact ⟨b, c, d, e, f⟩
      | entry a | own a | init _ a | value _ a | back a => omega
    obtain ⟨ho, r1, r2, r3, r4⟩ := h8
    refine ⟨⟨ho, r1, r2, r3, r4, scratchEmpty, ?_, by rw [h.tok]; rfl⟩, fun C' hC ↦ ⟨x, ret_inv h hr hl ho hC, gfp_grow _ _ hC⟩⟩
    refine scratchAt_same (tls2 w hw).1 fun q hq ↦ ?_
    have hc := cellR hw hq
    have hp : Prot q := ⟨mem_some (by omega), fun h ↦ by have := own2 h; omega⟩
    have hl' : ¬ D.Local q := fun h ↦ by have := loc h; omega
    exact (((hR.view q).1 hl').trans (h.same q hp hl' (by omega))).trans (mem_eq hl')
  fin x C h hidle hn M hv hid := by
    have low : ∀ (b : BitVec 64) (n : Nat), b.toNat + n ≤ 0x10000000 → n ≤ 8 → ∀ i < n,
        M.get? (b + BitVec.ofNat 64 i) = C.mem.get? (b + BitVec.ofNat 64 i) := fun b n hb hn i hi ↦
      (hv _).1 (low_shared (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    have ht := h.til.tiles h.stop hn
    have hO : WordAt C.mem onceW 4 0 ∧ WordAt C.mem (slot 3) 8 (x.2 3).toNat := by
      rcases h.once with ⟨-, -, -, t⟩ | ⟨-, v, r, t, -⟩ | ⟨t1, t2, -⟩
      · obtain ⟨cs, p⟩ := x
        cases cs with
        | nil => unfold Tiles at ht; omega
        | cons c cs => obtain ⟨v, r, t, -⟩ := t c List.mem_cons_self; rw [hidle v] at t; cases t
      · rw [hidle v] at t; cases t
      · exact ⟨t1, t2⟩
    refine ⟨x.1, x.2, ht, fun c hc ↦ ?_, hO.1.of_agree (low _ _ (by decide) (by decide)), hO.2.of_agree (low _ _ (by decide) (by decide)), h.ok, h.inj, h.rt.2.1.2.1,
      h.thr, h.live, h.fresh, fun q hq ↦ ⟨?_, (h.prot q hq).2⟩, fun q hq hl hz ↦ ((hv q).1 hl).trans (h.same q hq hl hz), hid⟩
    rotate_left
    · by_cases hl : D.Local q
      · exact (hv q).2 hl
      · rw [(hv q).1 hl]; exact (h.prot q hq).1
    rcases h.done c hc with hd | ⟨v, r, h1, -⟩
    · refine hd.of_agree (low _ _ ?_ (by decide))
      have := h.start_lt hc
      rw [slot, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · rw [hidle v] at h1; cases h1

/-! ## The host's runs of the segments -/

/-- `malloc(64)` on the host, from a claim's call: with room it gives a block. -/
theorem host_malloc {x C} (h : GInv x C) {m1 : MachineData} (h2 : RtPre (wrt 64) 64 C.gh.rt m1) (h3 : reg m1 .rdi = 64#64) (h4 : m1.df = false)
    (h6 : SameOutside C.mem m1.dmem D.Local) {b : Nat} (hb : HeapInv C.gh.rt C.mem b) (hroom : b + 64 ≤ 0x1fffffe0) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m1 ∧ rspOf st'.data = rspOf m1 + 8#64 ∧ st'.data.df = false ∧ reg st'.data .rax ≠ 0 ∧
      ∃ σ', Allocated (wrt 64) 64 C.gh.rt σ' m1 st'.data (reg st'.data .rax) 64 (MallocAligned 64) ∧ HeapInv σ' st'.data.dmem (bumpNext b 64))
      ⟨m1, Kraken.label! "malloc"⟩ := by
  have hb1 : HeapInv C.gh.rt m1.dmem b := hb.frame fun q hq ↦ h6 q fun hl ↦ (h.prot q (prot_local hl)).2 hq
  have h64 : (reg m1 .rdi).toNat = 64 := by rw [h3]; rfl
  obtain ⟨k, hp⟩ := host_libc
  refine (malloc_room (B := 64) (S := 64) hp host_dfKept C.gh.rt m1 ⟨h2, by rw [h64]; decide, h4⟩).mono
    fun st' ⟨e1, e2, ⟨⟨σ', hA, hR⟩, _⟩, e4⟩ ↦ ?_
  rw [h64] at hA hR
  exact ⟨e1, e2, e4, (hR b hb1 hroom).1, σ', hA, (hR b hb1 hroom).2 (by decide)⟩

omit [End] [Plc] in
theorem to1 {P : MachineState → Prop} {s : MachineState} (h : Eventually (step1In Host.exe (fun _ ↦ True) (fun _ ↦ True)) P s) :
    Eventually (step1 Host.exe) P s := lift (fun _ _ h ↦ allIn_all h) h

/-- A segment that does not touch the `Once` leaves its word. -/
theorem seg_word {x C} {w k : Nat} {r : Running} {st' : MachineState} {γ' : Ghost} {p' : Nat → BitVec 64} {wd : Nat}
    (S : Seg C x w r k r.once st' γ' p') (hw : WordAt C.mem onceW 4 wd) : WordAt st'.data.dmem onceW 4 wd := by
  rcases S.once with ⟨-, t, -⟩ | ⟨t1, t2, -⟩ | ⟨t1, t2, -⟩
  · exact hw.of_agree fun i hi ↦ t _ (.inl (inRange_ofNat hi (by decide)))
  · exact absurd t1 t2
  · exact absurd t2 t1

/-- **The claim's own allocation on the host.** -/
theorem host_own {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 5) {b : Nat}
    (hb : HeapInv C.gh.rt C.mem b) (hroom : b + 64 ≤ 0x1fffffe0) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ γ' v, v ≠ 0 ∧ Seg C x w r 4 r.once st' γ' (upd x.2 r.c.start v) ∧
      HeapInv γ'.rt st'.data.dmem (bumpNext b 64)) r.st := by
  obtain ⟨ho, m1, h1, h2, h3, h4, -, h6, h7⟩ := seg_own h hr hl
  refine (to1 (h1 _ _ (fun st ↦ st = ⟨m1, Kraken.label! "malloc"⟩) (fun _ _ ↦ trivial) rfl)).bind ?_
  rintro _ rfl
  refine (host_malloc h h2 h3 h4 h6 hb hroom).mono fun ⟨sd, spc⟩ ⟨e1, e2, e3, e4, σ', hA, hI⟩ ↦ ?_
  dsimp only at e1 e2 e3 e4 hA hI
  subst e1
  exact ⟨_, _, e4, by rw [ho]; exact h7 σ' sd _ e2 hA e3, hI⟩

/-- **The closure's allocation on the host.** -/
theorem host_value {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 3) (ho : r.once ≠ none) {b : Nat}
    (hb : HeapInv C.gh.rt C.mem b) (hroom : b + 64 ≤ 0x1fffffe0) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ γ' v, v ≠ 0 ∧ Seg C x w r 2 r.once st' γ' (upd x.2 3 v) ∧
      HeapInv γ'.rt st'.data.dmem (bumpNext b 64)) r.st := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 ho
  obtain ⟨m1, h1, h2, h3, h4, -, h6, h7⟩ := seg_value h hr hl ho
  refine (to1 (h1 _ _ (fun st ↦ st = ⟨m1, Kraken.label! "malloc"⟩) (fun _ _ ↦ trivial) rfl)).bind ?_
  rintro _ rfl
  refine (host_malloc h h2 h3 h4 h6 hb hroom).mono fun ⟨sd, spc⟩ ⟨e1, e2, e3, e4, σ', hA, hI⟩ ↦ ?_
  dsimp only at e1 e2 e3 e4 hA hI
  subst e1
  exact ⟨_, _, e4, by rw [ho]; exact h7 σ' sd _ e2 hA e3, hI⟩

/-- **`Once::call` on the host, the word INCOMPLETE**: to the closure's entry, the word RUNNING. -/
theorem host_open {k : Nat} (hp : NativeRustcX64.Placed libc k) {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 4)
    (hw : WordAt C.mem onceW 4 3) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ o, Opened k o.m o.m1 ∧ Seg C x w r 3 (some o) st' C.gh x.2 ∧
      (∀ q, C.gh.rt.own q → st'.data.dmem.get? q = C.mem.get? q) ∧ WordAt st'.data.dmem onceW 4 1) r.st := by
  obtain ⟨ho, m3, hA, h1⟩ := seg_ask h hr hl
  have hw3 := hw.of_agree (asks_word h hr hA)
  refine (to1 (h1 _ _ (fun st ↦ st = ⟨m3, Kraken.label! onceCallLabel⟩) (fun _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ ↦ trivial) rfl)).bind ?_
  rintro _ rfl
  refine (once_begin hp host_dfKept C.gh.rt (Host.addrOf initAt) m3 (once_pre h hr hA (.inl hw3)).1 (by rw [hA.rdi]; exact hw3)).mono ?_
  rintro _ ⟨m1, rfl, hcb, h1, hO⟩
  rw [hA.rdi] at h1
  have S := seg_open h hr ho hA hw hcb (.inl h1)
  exact ⟨⟨128, m3, m1⟩, hO, S.1, S.2, h1⟩

/-- **`Once::call` on the host, the word COMPLETE.** -/
theorem host_done {k : Nat} (hp : NativeRustcX64.Placed libc k) {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 4)
    (hw : WordAt C.mem onceW 4 0) :
    Eventually (step1 Host.exe) (fun st' ↦ Seg C x w r 3 r.once st' C.gh x.2 ∧ ∀ q, C.gh.rt.own q → st'.data.dmem.get? q = C.mem.get? q) r.st := by
  obtain ⟨ho, m3, hA, h1⟩ := seg_ask h hr hl
  have hw0 := hw.of_agree (asks_word h hr hA)
  refine (to1 (h1 _ _ (fun st ↦ st = ⟨m3, Kraken.label! onceCallLabel⟩) (fun _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ ↦ trivial) rfl)).bind ?_
  rintro _ rfl
  refine ((once_done hp C.gh.rt (Host.addrOf initAt) m3 (once_pre h hr hA (.inr hw0)).1 (by rw [hA.rdi]; exact hw0)).dfKept host_dfKept).mono
    fun st' ⟨⟨e1, e2, e3, e4⟩, e5⟩ ↦ ?_
  rw [ho]
  exact seg_done h hr ho hA hw e1 e2 e4.1 (e5.trans hA.df) (fun q hq ↦ by rw [e3]; exact hq) fun q _ ↦ by rw [e3]

/-- **The closure's end and the publication on the host.** -/
theorem host_publish {k : Nat} (hp : NativeRustcX64.Placed libc k) {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 2)
    {o : OnceRun} (ho : r.once = some o) (hO : Opened k o.m o.m1) :
    Eventually (step1 Host.exe) (fun st' ↦ Seg C x w r 1 none st' C.gh x.2 ∧ (∀ q, C.gh.rt.own q → st'.data.dmem.get? q = C.mem.get? q) ∧
      WordAt st'.data.dmem onceW 4 0) r.st := by
  obtain ⟨m2, hP, hb, h1⟩ := seg_init h hr hl ho
  have hrdi := (open_of h hr ho).rdi
  refine (to1 (h1 _ _ (fun st ↦ st = ⟨m2, retOf o.m1⟩) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) rfl)).bind ?_
  rintro _ rfl
  have hm : Mapped m2.dmem onceW 4 := fun i hi ↦ hP.kept _ (view_low h (h.run w r hr).2.2.view (by
    have := onceR (inRange_ofNat (a := onceW) hi (by decide)); omega)).2.1
  refine (once_end hp hO hP.rsp hP.saved hP.frame (by rw [hrdi]; exact hm)).mono fun st' ⟨e1, e2, e3, e4, e5⟩ ↦ ?_
  rw [hrdi] at e5
  have hw0 : WordAt st'.data.dmem onceW 4 0 := by rw [e5]; exact put4_word _ _ (by decide)
  have S := seg_publish h hr hl ho hP hb e1 e2 e3 (e4.trans hP.df) (by rw [e5]; exact put4_kept _ _ _) hw0 fun q hq ↦ by
    rw [e5]; exact put4_out fun h ↦ hq (.inl h)
  exact ⟨S.1, S.2, hw0⟩

/-- **The claim's return on the host.** -/
theorem host_ret {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 1) :
    Eventually (step1 Host.exe) (fun st' ↦ Seg C x w r 0 r.once st' C.gh x.2 ∧ ∀ q, C.gh.rt.own q → st'.data.dmem.get? q = C.mem.get? q) r.st := by
  obtain ⟨ho, m3, h1, S⟩ := seg_ret h hr hl
  rw [ho]
  exact to1 (h1 _ _ _ (fun _ _ ↦ trivial) S)

/-- The move that a segment's result makes. -/
theorem seg_moved {x C} (h : GInv x C) {w k : Nat} {r : Running} (hr : C.thr w = some r) {on : Option OnceRun} {st' : MachineState} {γ' : Ghost}
    {p' : Nat → BitVec 64} (S : Seg C x w r k on st' γ' p') : ∃ C', C.Moved D w (some { r with left := k, st := st', once := on }) st'.data.dmem γ' C.next C' ∧
      C'.mem = st'.data.dmem ∧ GInv (x.1, p') C' :=
  let ⟨C', hC, hm⟩ := moved_to C w (some { r with left := k, st := st', once := on }) st'.data.dmem γ' C.next
    fun q hq ↦ (S.prot q (prot_local hq)).1
  ⟨C', hC, hm, moved_inv h hr S hC⟩

/-! ## Both claims at the same time, to the end -/

/-- What a segment may do to the `Once` word and to the open call: nothing; open the call on the word INCOMPLETE; or publish. -/
def OnceMove (C : Conf) (r : Running) (on : Option OnceRun) (d : DataMem) : Prop :=
  on = r.once ∨ (r.once = none ∧ on ≠ none ∧ WordAt C.mem onceW 4 3 ∧ OnceRunning d onceW) ∨ (r.once ≠ none ∧ on = none ∧ WordAt d onceW 4 0)

/-- **A step of the pool's machine on this host**: a claim starts at the job's code; a running claim runs one segment, a run of
the host's instructions; a claim that returned ends. `Conf.Moved` joins the memories. -/
inductive MStep : Conf → Conf → Prop
  | start {C C' : Conf} (c : Claim) (m0 : MachineData) (n : Nat) (hidle : C.thr c.worker = none)
      (hc : ClaimOf D.T D.job.tasks c) (hn : c.start = C.next)
      (hp : ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0)
      (hs : rspOf m0 = D.stk c.worker)
      (hi : D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) (hv : D.View C.mem m0.dmem)
      (hC : C.Moved D c.worker (some ⟨c, m0, n, ⟨m0, D.job.entry⟩, none⟩) C.mem C.gh c.stop C') : MStep C C'
  | run {C C' : Conf} (w : Nat) (r : Running) (k : Nat) (on : Option OnceRun) (st' : MachineState) (γ : Ghost) (hr : C.thr w = some r)
      (hl : r.left = k + 1) (hs : Runs r.st st') (hg : GhostStep w C.gh γ r.st.data.dmem st'.data.dmem) (ho : OnceMove C r on st'.data.dmem)
      (hC : C.Moved D w (some { r with left := k, st := st', once := on }) st'.data.dmem γ C.next C') : MStep C C'
  | ret {C C' : Conf} (w : Nat) (r : Running) (hr : C.thr w = some r) (hl : r.left = 0) (ho : r.once = none) (hpc : r.st.pc = retOf r.m0)
      (hC : C.Moved D w none C.mem C.gh C.next C') : MStep C C'

/-- A run of the machine. -/
inductive MRun : Conf → Conf → Prop
  | refl (C : Conf) : MRun C C
  | tail {C C₁ C₂ : Conf} (h : MRun C C₁) (h' : MStep C₁ C₂) : MRun C C₂

/-- The trampoline's registers for worker `w`, task `w`, at its worker's place. -/
def ent (w : Bool) : MachineData where
  regs := { rsp := .ofBitVec (stk w.toNat), rdi := 0x9000, rsi := .ofNat w.toNat, rdx := .ofNat (w.toNat + 1) }

/-- A worker's own view at a claim's start: the shared memory, and the worker's number in both `WORKER_ID` words that it could read it from. -/
noncomputable def vw (C : Conf) (w : Bool) : DataMem := put (put (merge D.Local mem C.mem) 0x30000080#64 (BitVec.ofNat 64 w.toNat)) 0x10000410#64 (BitVec.ofNat 64 w.toNat)

/-- Each worker's claim: the segments that it has still to run, and whether it has a call of `Once::call` open; `none` at rest. -/
def stat (C : Conf) (w : Nat) : Option (Nat × Bool) := (C.thr w).map fun r ↦ (r.left, r.once.isSome)

/-- Worker `w`'s claim comes to `Once::call`'s entry and finds the word RUNNING, held by another running claim: it waits. -/
def Waits (C : Conf) (w : Nat) : Prop := ∃ r m3, C.thr w = some r ∧ r.once = none ∧ Runs r.st ⟨m3, Kraken.label! onceCallLabel⟩ ∧
  reg m3 .rdi = onceW ∧ OnceRunning m3.dmem onceW ∧ C.held w onceW

theorem stat_moved {C C' : Conf} {w : Nat} {o : Option Running} {d : DataMem} {γ : Ghost} {n : Nat}
    (h : C.Moved D w o d γ n C') : stat C' = fun v ↦ if v = w then o.map (fun r ↦ (r.left, r.once.isSome)) else stat C v := by
  obtain ⟨-, -, -, h1, h2⟩ := h
  funext v
  unfold stat
  by_cases hv : v = w
  · rw [ite_eq_left hv, hv, h1]
  · rw [ite_eq_right hv]
    cases e : C.thr v with
    | none => rw [(h2 v hv).1 e]
    | some r =>
      obtain ⟨M, hM, -⟩ := (h2 v hv).2 r e
      rw [hM]; rfl

/-- What a run from `C₀` keeps: the invariant, the heap's bump value `b`, the `Once` word `wd`, and for an open call what its end needs. -/
structure Reach (k : Nat) (C₀ : Conf) (cs : List Claim) (p : Nat → BitVec 64) (b wd : Nat) (f : Nat → Option (Nat × Bool)) (C : Conf) : Prop where
  run : MRun C₀ C
  st : stat C = f
  inv : GInv (cs, p) C
  heap : HeapInv C.gh.rt C.mem b
  word : WordAt C.mem onceW 4 wd
  /-- The claims' first tasks are the workers' numbers. -/
  own : ∀ w r, C.thr w = some r → r.c.start = w
  opn : ∀ w r o, C.thr w = some r → r.once = some o → Opened k o.m o.m1

theorem all_moved {C C' : Conf} {w : Nat} {o : Option Running} {d : DataMem} {γ : Ghost} {n : Nat} (h : C.Moved D w o d γ n C') {P : Nat → Claim → Option OnceRun → Prop}
    (ho : ∀ w r, C.thr w = some r → P w r.c r.once) (hw : ∀ r, o = some r → P w r.c r.once) : ∀ w r, C'.thr w = some r → P w r.c r.once := by
  obtain ⟨-, -, -, h1, h2⟩ := h
  intro v r hr
  by_cases hv : v = w
  · subst hv; exact hw r (h1.symm.trans hr)
  · cases e : C.thr v with
    | none => rw [(h2 v hv).1 e] at hr; cases hr
    | some r0 =>
      obtain ⟨M, hM, -⟩ := (h2 v hv).2 r0 e
      obtain rfl := Option.some.inj (hM.symm.trans hr)
      exact ho v r0 e

theorem heap_view {x C'} (h : GInv x C') {σ : RtState} {d : DataMem} {b : Nat} (hσ : C'.gh.rt = σ) (hv : D.View d C'.mem) (hb : HeapInv σ d b) :
    HeapInv C'.gh.rt C'.mem b := by
  subst hσ
  exact hb.frame fun q hq ↦ (hv q).1 fun hl ↦ (h.prot q (prot_local hl)).2 hq

theorem word_view {C' : Conf} {d : DataMem} {wd : Nat} (hv : D.View d C'.mem) (hw : WordAt d onceW 4 wd) : WordAt C'.mem onceW 4 wd :=
  hw.of_agree fun _ hi ↦ (hv _).1 (low_shared (by have := onceR (inRange_ofNat (a := onceW) hi (by decide)); omega))

section
variable {k : Nat} {C₀ C : Conf} {cs : List Claim} {p : Nat → BitVec 64} {b wd : Nat} {f : Nat → Option (Nat × Bool)}

/-- Worker `w`, at rest, takes task `w`. -/
theorem reach_start (w : Bool) (h : Reach k C₀ cs p b wd f C) (hn : C.next = w.toNat) (hf : f w.toNat = none) :
    ∃ C', Reach k C₀ (cs ++ [⟨w.toNat, w.toNat + 1, w.toNat⟩]) p b wd (fun v ↦ if v = w.toNat then some (5, false) else f v) C' ∧
      C'.next = w.toNat + 1 := by
  obtain ⟨hrun, rfl, hI, hb, hwd, ho, hop⟩ := h
  have hidle : C.thr w.toNat = none := Option.map_eq_none_iff.1 hf
  let c : Claim := ⟨w.toNat, w.toNat + 1, w.toNat⟩
  let M := vw C w
  let m0 : MachineData := { ent w with dmem := M }
  obtain ⟨p1, p2, p3⟩ := Plc.ok.room w.toNat (by cases w <;> decide)
  have hw2 : w.toNat < 2 := by cases w <;> decide
  have hsl : ∀ q, scratchRet m0 512 q → D.Stk w.toNat q := fun q hq ↦ hq
  have hL1 : ∀ q, InRange 0x30000080#64 8 q → D.Local q := fun q hq ↦ .inr (.inl (.inl (by
    show InRange widCell 8 q
    rw [widCell_eq]; exact hq)))
  have hL2 : ∀ q, InRange 0x10000410#64 8 q → D.Local q := fun q hq ↦ .inr (.inl (.inr ⟨idsOk2, 1, (by decide : 1 < 2), by
    show InRange (tbE 1 + addrOf workerIdDtpoffLabel) 8 q
    rw [host_wid, show tbE 1 + 0x80#64 = 0x10000410#64 by decide]; exact hq⟩))
  have hv : D.View C.mem M := fun q ↦ ⟨fun hq ↦ (put_out fun h ↦ hq (hL2 q h)).trans ((put_out fun h ↦ hq (hL1 q h)).trans (merge_out hq)), fun hq ↦
    put_kept _ _ _ q (put_kept _ _ _ q (by rw [merge_in hq]; exact (loc_ok hq).1))⟩
  have hc : ClaimOf 2 2 c := ⟨Nat.lt_succ_self _, by cases w <;> decide, hw2⟩
  have hn2 : (BitVec.ofNat 64 w.toNat).toNat = w.toNat := by cases w <;> decide
  have hi1 : WordAt M 0x10000410#64 8 w.toNat := by
    have := put_word (put (merge D.Local mem C.mem) 0x30000080#64 (BitVec.ofNat 64 w.toNat)) 0x10000410#64 (BitVec.ofNat 64 w.toNat)
    rwa [hn2] at this
  have hi0 : WordAt M 0x30000080#64 8 w.toNat := by
    have := put_skip (A := 0x30000080) (B := 0x10000410) (x := BitVec.ofNat 64 w.toNat) (put_word (merge D.Local mem C.mem) 0x30000080#64 (BitVec.ofNat 64 w.toNat)) (by decide)
      (by decide) (by decide)
    rwa [hn2] at this
  have hp : ClaimPre 512 job widCell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 := by
    refine ⟨rfl, show (reg (ent w) .rsi).toNat = w.toNat by cases w <;> rfl,
      show (reg (ent w) .rdx).toNat = w.toNat + 1 by cases w <;> rfl, ⟨p1, p2, fun i hi ↦ (hv _).2 (.inl (.inl ⟨_, hw2, hsl _ (inRange_ofNat hi (by decide))⟩))⟩,
      p3, fun _ _ ↦ id, ?_, trivial, trivial, rfl⟩
    rw [widCell_eq]
    exact hi0
  have hidw : D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker := fun _ ↦ by
    show WordAt M (tbE w.toNat + addrOf workerIdDtpoffLabel) 8 w.toNat
    rw [host_wid]
    cases w
    · rw [show tbE false.toNat + 0x80#64 = 0x30000080#64 by decide]; exact hi0
    · rw [show tbE true.toNat + 0x80#64 = 0x10000410#64 by decide]; exact hi1
  obtain ⟨C', hC, -⟩ := moved_to C w.toNat (some ⟨c, m0, 5, ⟨m0, job.entry⟩, none⟩) C.mem C.gh c.stop fun q hq ↦ (hI.prot q (prot_local hq)).1
  have hI' := start_inv hI (c := c) hidle hc hn.symm hp hsl hv hC
  refine ⟨C', ⟨.tail hrun (.start c m0 5 hidle hc hn.symm hp rfl hidw hv hC), stat_moved hC, hI', heap_view hI' (by rw [hC.1]) hC.2.2.1 hb,
    word_view hC.2.2.1 hwd, all_moved hC (P := fun w c _ ↦ c.start = w) ho fun r e ↦ ?_,
    fun v r o e1 e2 ↦ all_moved hC (P := fun _ _ on ↦ ∀ o, on = some o → Opened k o.m o.m1) (fun w r h o ho ↦ hop w r o h ho) (fun r e o ho ↦ ?_) v r e1 o e2⟩, hC.2.1⟩
  · obtain rfl := Option.some.inj e; rfl
  · obtain rfl := Option.some.inj e; cases ho

/-- A segment of worker `w`'s claim. -/
theorem reach_seg (h : Reach k C₀ cs p b wd f C) {w n : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = n + 1) {on : Option OnceRun}
    {st' : MachineState} {γ' : Ghost} {p' : Nat → BitVec 64} {b' wd' : Nat} (hR : Runs r.st st') (S : Seg C (cs, p) w r n on st' γ' p')
    (hb : HeapInv γ'.rt st'.data.dmem b') (hw : WordAt st'.data.dmem onceW 4 wd') (hO : ∀ o, on = some o → Opened k o.m o.m1) :
    ∃ C', Reach k C₀ cs p' b' wd' (fun v ↦ if v = w then some (n, on.isSome) else f v) C' ∧ C'.next = C.next := by
  obtain ⟨hrun, rfl, hI, -, -, ho, hop⟩ := h
  obtain ⟨C', hC, -, hI'⟩ := seg_moved hI hr S
  have hm : OnceMove C r on st'.data.dmem := S.once.imp And.left (Or.imp id fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
  exact ⟨C', ⟨.tail hrun (.run w r n on st' γ' hr hl hR S.ghost hm hC), stat_moved hC, hI', heap_view hI' (by rw [hC.1]) hC.2.2.1 hb,
    word_view hC.2.2.1 hw, all_moved hC (P := fun w c _ ↦ c.start = w) ho fun r' e ↦ by obtain rfl := Option.some.inj e; exact ho w r hr,
    fun v r' o e1 e2 ↦ all_moved hC (P := fun _ _ on ↦ ∀ o, on = some o → Opened k o.m o.m1) (fun w r h o ho ↦ hop w r o h ho)
      (fun r' e o ho ↦ by obtain rfl := Option.some.inj e; exact hO o ho) v r' e1 o e2⟩, hC.2.1⟩

theorem reach_thr (h : Reach k C₀ cs p b wd f C) {w n : Nat} {o : Bool} (hf : f w = some (n, o)) :
    ∃ r, C.thr w = some r ∧ r.left = n ∧ r.once.isSome = o ∧ r.c.start = w := by
  rw [← h.st] at hf
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 hf
  exact ⟨r, hr, (Prod.mk.inj e).1, (Prod.mk.inj e).2, h.own w r hr⟩

omit [End] [Plc] in
theorem none_of {r : Running} (h : r.once.isSome = false) : r.once = none := by
  cases e : r.once with
  | none => rfl
  | some o => rw [e] at h; cases h

/-- Worker `w`'s own allocation. -/
theorem reach_own (h : Reach k C₀ cs p b wd f C) {w : Nat} (hf : f w = some (5, false)) (hroom : b + 64 ≤ 0x1fffffe0) :
    ∃ C' v, v ≠ 0 ∧ Reach k C₀ cs (upd p w v) (bumpNext b 64) wd (fun u ↦ if u = w then some (4, false) else f u) C' ∧ C'.next = C.next := by
  obtain ⟨r, hr, hl, hon, hw⟩ := reach_thr h hf
  obtain ⟨st', hR, γ', v, hv, S, hb⟩ := runs_of (host_own h.inv hr hl h.heap hroom)
  obtain ⟨C', h', hn⟩ := reach_seg h hr hl hR S hb (seg_word S h.word) fun o ho ↦ h.opn w r o hr ho
  rw [hon, show r.c.start = w from hw] at h'
  exact ⟨C', v, hv, h', hn⟩

/-- Worker `w` opens the `Once`. -/
theorem reach_open (hp : NativeRustcX64.Placed libc k) (h : Reach k C₀ cs p b 3 f C) {w : Nat} (hf : f w = some (4, false)) :
    ∃ C', Reach k C₀ cs p b 1 (fun u ↦ if u = w then some (3, true) else f u) C' ∧ C'.next = C.next := by
  obtain ⟨r, hr, hl, -, -⟩ := reach_thr h hf
  obtain ⟨st', hR, o, hO, S, ho, hw⟩ := runs_of (host_open hp h.inv hr hl h.word)
  exact reach_seg h hr hl hR S (h.heap.frame ho) hw fun o' e ↦ by obtain rfl := Option.some.inj e; exact hO

/-- Worker `w`'s closure allocates. -/
theorem reach_value (h : Reach k C₀ cs p b wd f C) {w : Nat} (hf : f w = some (3, true)) (hroom : b + 64 ≤ 0x1fffffe0) :
    ∃ C' v, v ≠ 0 ∧ Reach k C₀ cs (upd p 3 v) (bumpNext b 64) wd (fun u ↦ if u = w then some (2, true) else f u) C' ∧ C'.next = C.next := by
  obtain ⟨r, hr, hl, hon, -⟩ := reach_thr h hf
  obtain ⟨st', hR, γ', v, hv, S, hb⟩ := runs_of (host_value h.inv hr hl (fun e ↦ by rw [e] at hon; cases hon) h.heap hroom)
  obtain ⟨C', h', hn⟩ := reach_seg h hr hl hR S hb (seg_word S h.word) fun o ho ↦ h.opn w r o hr ho
  rw [hon] at h'
  exact ⟨C', v, hv, h', hn⟩

/-- Worker `w` publishes. -/
theorem reach_publish (hp : NativeRustcX64.Placed libc k) (h : Reach k C₀ cs p b wd f C) {w : Nat} (hf : f w = some (2, true)) :
    ∃ C', Reach k C₀ cs p b 0 (fun u ↦ if u = w then some (1, false) else f u) C' ∧ C'.next = C.next := by
  obtain ⟨r, hr, hl, hon, -⟩ := reach_thr h hf
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hon
  obtain ⟨st', hR, S, hq, hw⟩ := runs_of (host_publish hp h.inv hr hl ho (h.opn w r o hr ho))
  exact reach_seg h hr hl hR S (h.heap.frame hq) hw fun o' e ↦ nomatch e

/-- Worker `w` finds the word COMPLETE. -/
theorem reach_done (hp : NativeRustcX64.Placed libc k) (h : Reach k C₀ cs p b 0 f C) {w : Nat} (hf : f w = some (4, false)) :
    ∃ C', Reach k C₀ cs p b 0 (fun u ↦ if u = w then some (3, false) else f u) C' ∧ C'.next = C.next := by
  obtain ⟨r, hr, hl, hon, -⟩ := reach_thr h hf
  obtain ⟨st', hR, S, hq⟩ := runs_of (host_done hp h.inv hr hl h.word)
  have := reach_seg h hr hl hR S (h.heap.frame hq) (seg_word S h.word) fun o ho ↦ h.opn w r o hr ho
  rwa [hon] at this

/-- A cut of worker `w`'s claim. -/
theorem reach_cut (h : Reach k C₀ cs p b wd f C) {w n : Nat} (hn : 1 ≤ n ∧ n ≤ 2) (hf : f w = some (n + 1, false)) :
    ∃ C', Reach k C₀ cs p b wd (fun u ↦ if u = w then some (n, false) else f u) C' ∧ C'.next = C.next := by
  obtain ⟨r, hr, hl, hon, -⟩ := reach_thr h hf
  have ho := none_of hon
  obtain ⟨S, hq⟩ := seg_cut h.inv hr hl (by omega) ho (by omega)
  exact reach_seg h hr hl (.refl _) S (h.heap.frame hq) (by rw [← ho] at S; exact seg_word S h.word) fun o' e ↦ nomatch e

/-- Worker `w`'s claim returns. -/
theorem reach_back (h : Reach k C₀ cs p b wd f C) {w : Nat} (hf : f w = some (1, false)) :
    ∃ C', Reach k C₀ cs p b wd (fun u ↦ if u = w then some (0, false) else f u) C' ∧ C'.next = C.next := by
  obtain ⟨r, hr, hl, hon, -⟩ := reach_thr h hf
  obtain ⟨st', hR, S, hq⟩ := runs_of (host_ret h.inv hr hl)
  have := reach_seg h hr hl hR S (h.heap.frame hq) (seg_word S h.word) fun o ho ↦ h.opn w r o hr ho
  rwa [hon] at this

/-- A claim that returned ends. -/
theorem reach_ret (h : Reach k C₀ cs p b wd f C) {w : Nat} (hf : f w = some (0, false)) :
    ∃ C', Reach k C₀ cs p b wd (fun u ↦ if u = w then none else f u) C' ∧ C'.next = C.next := by
  obtain ⟨r, hr, hl, hon, -⟩ := reach_thr h hf
  have ho := none_of hon
  obtain ⟨hrun, rfl, hI, hb, hwd, hown, hop⟩ := h
  obtain ⟨C', hC, -⟩ := moved_to C w none C.mem C.gh C.next fun q hq ↦ (hI.prot q (prot_local hq)).1
  have hI' := ret_inv hI hr hl ho hC
  have hpc : r.st.pc = retOf r.m0 := by
    have h8 := (hI.run w r hr).2.2.at_
    cases h8 with
    | fin a b c => exact c
    | entry a | own a | init _ a | value _ a | back a => omega
  exact ⟨C', ⟨.tail hrun (.ret w r hr hl ho hpc hC), stat_moved hC, hI', heap_view hI' (by rw [hC.1]) hC.2.2.1 hb, word_view hC.2.2.1 hwd,
    all_moved hC (P := fun w c _ ↦ c.start = w) hown fun r e ↦ (nomatch e),
    fun v r' o e1 e2 ↦ all_moved hC (P := fun _ _ on ↦ ∀ o, on = some o → Opened k o.m o.m1) (fun w r h o ho ↦ hop w r o h ho)
      (fun r' e ↦ (nomatch e)) v r' e1 o e2⟩, hC.2.1⟩

/-- Worker `w` waits while another worker's call is open. -/
theorem reach_waits (h : Reach k C₀ cs p b wd f C) {w v n : Nat} (hf : f w = some (4, false)) (hv : f v = some (n, true)) : Waits C w := by
  obtain ⟨r, hr, hl, hon, -⟩ := reach_thr h hf
  obtain ⟨r1, hr1, -, hon1, -⟩ := reach_thr h hv
  obtain ⟨o, ho1⟩ := Option.isSome_iff_exists.1 hon1
  obtain ⟨ho, m3, hA, h1⟩ := seg_ask h.inv hr hl
  obtain ⟨_, hR, rfl⟩ := runs_of (to1 (h1 _ _ (fun st ↦ st = ⟨m3, Kraken.label! onceCallLabel⟩) (fun _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ ↦ trivial) rfl))
  have hz := asks_word h.inv hr hA
  exact ⟨r, m3, hr, ho, hR, hA.rdi, (open_running h.inv hr1 (by rw [ho1]; simp)).imp (·.of_agree hz) (·.of_agree hz),
    v, r1, o, fun e ↦ (by rw [e, hf] at hv; cases hv), hr1, ho1, (open_of h.inv hr1 ho1).rdi⟩

end

/-- The machine's state at `drain`'s entry. -/
def C₀ : Conf := ⟨mem, ⟨σ2, fun w ↦ lineTok (lines w), fun _ ↦ False⟩, 0, fun _ ↦ none⟩

theorem MRun.trans {A B C : Conf} (h : MRun A B) (h' : MRun B C) : MRun A C := by
  induction h' with
  | refl => exact h
  | tail _ h2 ih => exact .tail ih h2

/-- **Two claims with interleaved allocations, to the dispatch's end.** The machine runs from `drain`'s entry

- to `C₂`: both claims are at their first instruction;
- to `C₃`: worker 0 has allocated and opened the `Once` (RUNNING); it is at the closure's entry; worker 1 is still at its first instruction;
- to `C₄`: worker 0 has allocated again, in the closure, and then worker 1 has allocated; worker 1 finds the word RUNNING and waits;
- to `C₅`: worker 0 has published, and worker 1 has gone on from the word COMPLETE;
- to `C₆`: both claims are over, both tasks are done.

The three words hold three blocks of 64 bytes, live and apart from each other. -/
theorem two_overlap : ∃ C₂ C₃ C₄ C₅ C₆, ∃ b₀ b₁ v : BitVec 64, MRun C₀ C₂ ∧ MRun C₂ C₃ ∧ MRun C₃ C₄ ∧ MRun C₄ C₅ ∧ MRun C₅ C₆ ∧
    (stat C₂ 0 = some (5, false) ∧ stat C₂ 1 = some (5, false)) ∧
    (stat C₃ 0 = some (3, true) ∧ stat C₃ 1 = some (5, false) ∧ WordAt C₃.mem onceW 4 1) ∧
    (stat C₄ 0 = some (2, true) ∧ stat C₄ 1 = some (4, false) ∧ Waits C₄ 1) ∧
    (stat C₅ 0 = some (1, false) ∧ stat C₅ 1 = some (3, false) ∧ WordAt C₅.mem onceW 4 0) ∧
    ((∀ w, C₆.thr w = none) ∧ C₆.next = 2) ∧
    (b₀ ≠ 0 ∧ b₁ ≠ 0 ∧ v ≠ 0) ∧ ((b₀, 64) ∈ C₆.gh.rt.live ∧ (b₁, 64) ∈ C₆.gh.rt.live ∧ (v, 64) ∈ C₆.gh.rt.live) ∧
    (Apart b₀ 64 b₁ 64 ∧ Apart b₀ 64 v 64 ∧ Apart b₁ 64 v 64) ∧
    WordAt C₆.mem 0x9000#64 8 b₀.toNat ∧ WordAt C₆.mem 0x9008#64 8 b₁.toNat ∧ WordAt C₆.mem 0x9018#64 8 v.toNat := by
  obtain ⟨k, hp⟩ := host_libc
  have h0 : Reach k C₀ [] (fun _ ↦ 0) 0x100004C0 3 (fun _ ↦ none) C₀ := ⟨.refl _, rfl, init_inv, heapInv2,
    once_mem, (fun _ _ h ↦ nomatch h), fun _ _ _ h ↦ nomatch h⟩
  obtain ⟨A1, h1, n1⟩ := reach_start false h0 rfl rfl
  obtain ⟨C2, h2, n2⟩ := reach_start true h1 n1 rfl
  -- The run goes on from `C₂`, from `C₃`, and so on.
  have re : ∀ {A B : Conf} {cs p b wd f}, Reach k A cs p b wd f B → Reach k B cs p b wd f B := fun h ↦
    ⟨.refl _, h.st, h.inv, h.heap, h.word, h.own, h.opn⟩
  obtain ⟨A2, b0, hb0, h3, n3⟩ := reach_own (w := 0) (re h2) rfl (by decide)
  obtain ⟨C3, h4, n4⟩ := reach_open (w := 0) hp h3 rfl
  obtain ⟨A3, v, hv0, h5, n5⟩ := reach_value (w := 0) (re h4) rfl (by decide)
  obtain ⟨C4, b1, hb1, h6, n6⟩ := reach_own (w := 1) h5 rfl (by decide)
  have hwait := reach_waits (w := 1) (v := 0) h6 rfl rfl
  obtain ⟨A4, h7, n7⟩ := reach_publish (w := 0) hp (re h6) rfl
  obtain ⟨C5, h8, n8⟩ := reach_done (w := 1) hp h7 rfl
  obtain ⟨A5, h9, n9⟩ := reach_cut (w := 1) (n := 2) (re h8) (by decide) rfl
  obtain ⟨A6, h10, n10⟩ := reach_cut (w := 1) (n := 1) h9 (by decide) rfl
  obtain ⟨A7, h11, n11⟩ := reach_back (w := 1) h10 rfl
  obtain ⟨A8, h12, n12⟩ := reach_back (w := 0) h11 rfl
  obtain ⟨A9, h13, n13⟩ := reach_ret (w := 1) h12 rfl
  obtain ⟨C6, h14, n14⟩ := reach_ret (w := 0) h13 rfl
  have hid : ∀ w, C6.thr w = none := fun w ↦ Option.map_eq_none_iff.1 (by
    show stat C6 w = none
    rw [h14.st]
    match w with
    | 0 => rfl
    | 1 => rfl
    | w + 2 => rfl)
  let p := upd (upd (upd (fun _ ↦ 0) 0 b0) 3 v) 1 b1
  have p0 : p 0 = b0 := by show upd _ _ _ _ = _; rw [upd_ne (by decide), upd_ne (by decide), upd_at]
  have p1 : p 1 = b1 := upd_at _ _ _
  have p3 : p 3 = v := by show upd _ _ _ _ = _; rw [upd_ne (by decide), upd_at]
  have hI : GInv ([⟨0, 1, 0⟩, ⟨1, 2, 1⟩], p) C6 := h14.inv
  have ok : ∀ a, p a ≠ 0 → (p a, 64) ∈ C6.gh.rt.live := fun a ha ↦ ((hI.ok a).resolve_left ha).1
  have ap : ∀ a c, a ≠ c → p a ≠ 0 → p c ≠ 0 → Apart (p a) 64 (p c) 64 := fun a c hac ha hc ↦
    apart_of_mem hI.rt.2.1.2.1 (ok a ha) (ok c hc) fun e ↦ ha (hI.inj a c hac (Prod.mk.inj e).1)
  have hw : ∀ c ∈ [(⟨0, 1, 0⟩ : Claim), ⟨1, 2, 1⟩], WordAt C6.mem (slot c.start) 8 (p c.start).toNat := fun c hc ↦
    (hI.done c hc).resolve_right fun ⟨w, r, h, _⟩ ↦ by rw [hid w] at h; cases h
  have hv3 : WordAt C6.mem (slot 3) 8 (p 3).toNat := by
    rcases hI.once with ⟨t, -⟩ | ⟨t, -⟩ | ⟨-, t, -⟩
    · exact (word_ne t h14.word (by decide)).elim
    · exact (running_ne t h14.word (.inl rfl)).elim
    · exact t
  have q0 : p 0 ≠ 0 := by rw [p0]; exact hb0
  have q1 : p 1 ≠ 0 := by rw [p1]; exact hb1
  have q3 : p 3 ≠ 0 := by rw [p3]; exact hv0
  refine ⟨C2, C3, C4, C5, C6, p 0, p 1, p 3, h2.run, h4.run, h6.run, h8.run, h14.run, ⟨?_, ?_⟩, ⟨?_, ?_, h4.word⟩, ⟨?_, ?_, hwait⟩, ⟨?_, ?_, h8.word⟩,
    ⟨hid, by rw [n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2]; rfl⟩, ⟨q0, q1, q3⟩, ⟨ok 0 q0, ok 1 q1, ok 3 q3⟩,
    ⟨ap 0 1 (by decide) q0 q1, ap 0 3 (by decide) q0 q3, ap 1 3 (by decide) q1 q3⟩, hw ⟨0, 1, 0⟩ (by simp), hw ⟨1, 2, 1⟩ (by simp), hv3⟩
  all_goals first
    | (rw [h2.st]; rfl)
    | (rw [h4.st]; rfl)
    | (rw [h6.st]; rfl)
    | (rw [h8.st]; rfl)

#guard_axioms pair_safe
#guard_axioms two_overlap

end ProverAsm.Runtime.LibcWitness.Two

end
