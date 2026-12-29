module

public import ProverAsm.Runtime.LocalJob
public import ProverAsm.Runtime.Reduce

/-! # Jobs whose claims share their worker's slot

A reduction gives each worker a slot (`drain_into_slots` in `crates/prover/parallel`): the claims of one worker fold into it, one after the
other, and the dispatcher combines the slots after the wait. So two claims of one worker write the same bytes. They do not race, as a worker
runs one claim at a time, in the order of the tasks.

`Slots`: worker `w`'s slot is the bytes `V w`; the heap blocks `H w d` that it holds, which the claim that allocates them leaves to the
later claims of the worker; and `I w ks d`: in memory `d` the slot holds what the worker's claims `ks` left, in this order. `SlotJob`: a
`LocalJob` with such slots. Claims of different workers are apart as there; two claims of one worker may meet in the slot.
At the END there is a tiling `cs` of the tasks with `I w (cs.filter (·.worker == w))` for each worker `w` (`SlotPost`), and `Slots.total`
turns the slots of a commutative reduction into the fold of all tasks' values.

`SlotJob.safe`: such a job is safe on the machine. `LocalJob.safe` is the case without slots. A claim cannot free or regrow a block that
its worker's slot holds from an earlier claim: the machine lets a claim give back only blocks that it holds itself. -/

namespace ProverAsm.Runtime

open NativeRustcX64 LocalJob

@[expose] public section

/-- **The workers' slots** (see the module's docstring). -/
structure Slots where
  V : Nat → BitVec 64 → Prop
  H : Nat → DataMem → List (BitVec 64 × Nat)
  I : Nat → List Claim → DataMem → Prop

namespace Slots

/-- What claim `c`, entered from `m0`, may write but for its stack and its worker's scratch: `W c`, and the blocks in its worker's slot. -/
def Wr (K : Slots) (W : Claim → BitVec 64 → Prop) (m0 : MachineData) (c : Claim) (q : BitVec 64) : Prop :=
  W c q ∨ InWords (K.H c.worker m0.dmem) q

/-- What claim `c` has done at its last boundary: its fact `Q`, no block in the slot but those that were there and those that it kept, and
the slot is one claim further. -/
def Done (K : Slots) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (m0 : MachineData) (c : Claim) (bs : List (BitVec 64 × Nat))
    (M : DataMem) : Prop :=
  Q c bs M ∧ (∀ b ∈ K.H c.worker M, b ∈ K.H c.worker m0.dmem ∨ b ∈ bs) ∧
    ∀ ks, K.I c.worker ks m0.dmem → K.I c.worker (ks ++ [c]) M

/-- No slots. -/
def none : Slots := ⟨fun _ _ ↦ False, fun _ _ ↦ [], fun _ _ _ ↦ True⟩

theorem wr_none (W : Claim → BitVec 64 → Prop) (m0 : MachineData) : none.Wr W m0 = W := by
  funext c q
  simp [Wr, none, InWords]

theorem done_none (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (m0 : MachineData) : none.Done Q m0 = Q := by
  funext c bs M
  simp [Done, none]

end Slots

/-- **The bytes of a job whose claims share nothing but their worker's slot.** `W c` is what claim `c` may write, the slot's bytes included.

- `apart`: of two claims on other ranges, what one writes the other touches only if one worker runs both, and in the slot;
- `mine`: a claim writes no byte of another worker's slot; `slot`: the slots are shared memory that is free for the claims;
- `frame`, `blocks`, `keep`: `Q c` reads the claim's bytes outside the slot and the blocks that it kept outside it; the slot's blocks are read
  from its own bytes; `I w` reads the slot and its blocks;
- `init`: at the entry the slots hold no block and are as after no claim. -/
structure SlotShape [Kraken.Labels] (D : Disp) (K : Slots) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat) : Prop where
  pos : ∀ c, 0 < n c
  apart : ∀ c c', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' → RangesApart c c' → ∀ q, W c q →
    W c' q ∨ R c' q → c.worker = c'.worker ∧ K.V c.worker q
  mine : ∀ c w q, ClaimOf D.T D.job.tasks c → w < D.T → W c q → K.V w q → c.worker = w
  bytes : ∀ c q, ClaimOf D.T D.job.tasks c → R c q ∨ W c q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  slot : ∀ w q, w < D.T → K.V w q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
    ∀ v < D.T, ¬ InRange (scratchCell (D.tbs v) D.off) scratchCellBytes q
  fixed : ∀ c q, ClaimOf D.T D.job.tasks c → W c q → ¬ D.Fixed q
  frame : ∀ c bs d d', ClaimOf D.T D.job.tasks c → Q c bs d →
    (∀ q, (R c q ∨ W c q) ∧ ¬ K.V c.worker q ∨ (∃ b ∈ bs, b ∉ K.H c.worker d ∧ InRange b.1 b.2 q) → d'.get? q = d.get? q) → Q c bs d'
  blocks : ∀ w d d', (∀ q, K.V w q → d'.get? q = d.get? q) → K.H w d' = K.H w d
  keep : ∀ w ks d d', K.I w ks d → (∀ q, K.V w q ∨ InWords (K.H w d) q → d'.get? q = d.get? q) → K.I w ks d'
  init : ∀ w < D.T, K.H w D.mem = [] ∧ K.I w [] D.mem

/-- **A job whose claims share nothing but their worker's slot**, by the boundaries `B c m0 i tk` of claim `c` as in `LocalJob`. `hold`: the blocks
that the slot holds at the claim's entry stay in it, and until the last boundary it gets only blocks in the claim's hands. -/
structure SlotJob [Host] (D : Disp) (U A : Prop) (K : Slots) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) : Prop extends SlotShape D K R W Q n where
  start : ∀ c m0 tk, ClaimOf D.T D.job.tasks c →
    ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 →
    rspOf m0 = D.stk c.worker →
    (D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) →
    (∀ q, (R c q ∨ W c q) ∧ ¬ K.V c.worker q → m0.dmem.get? q = D.mem.get? q) →
    KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem m0.dmem →
    (∃ line, ScratchAt m0.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line) →
    (∃ ks, K.I c.worker ks m0.dmem) →
    B c m0 0 tk ⟨m0, D.job.entry⟩
  hold : ∀ c m0 i tk st, ClaimOf D.T D.job.tasks c → B c m0 i tk st →
    (∀ b ∈ K.H c.worker m0.dmem, b ∈ K.H c.worker st.data.dmem) ∧
      (i < n c → ∀ b ∈ K.H c.worker st.data.dmem, b ∈ K.H c.worker m0.dmem ∨ b ∈ tk)
  stable : ∀ c m0 i tk st M', ClaimOf D.T D.job.tasks c → B c m0 i tk st →
    (∀ b, b ∈ tk ∨ b ∈ K.H c.worker m0.dmem → Mapped M' b.1 b.2) → KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem M' →
    (∀ q, D.Local q ∨ R c q ∨ K.Wr W m0 c q ∨ Scr D.tbs D.off c.worker tk q → M'.get? q = st.data.dmem.get? q) →
    B c m0 i tk ⟨{ st.data with dmem := M' }, st.pc⟩
  walk : ∀ c m0 i γ st, ClaimOf D.T D.job.tasks c → i < n c → B c m0 i (γ.tok c.worker) st →
    GhostOk D.rt D.T γ st.data.dmem → rspOf m0 = D.stk c.worker →
    (∀ q, (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q →
      (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q) →
    (∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) →
    (∀ b ∈ γ.rt.live, b ∉ D.σ.live → ∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.mem q) → SameThreads D.σ γ.rt →
    (¬ U → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ.tok c.worker) →
    (∀ b ∈ K.H c.worker m0.dmem, b ∈ γ.rt.live ∧ b ∉ γ.tok c.worker) →
    (∀ p, InHole p → (D.mem.get? p).isNone → (st.data.dmem.get? p).isNone) →
    Eventually (RunStepIn Host.exe D.rt (jRd D U R (K.Wr W m0) c m0 γ) (jWr D U (K.Wr W m0) c m0 γ))
      (fun st₁ ↦ D.stop st₁ ∨ SegPost D U A (K.Wr W m0) (K.Done Q m0) n B c m0 i γ st (fun _ ↦ False) st₁ ∨
        FreeIn (D.rt.at γ.rt) (jRd D U R (K.Wr W m0) c m0 γ) (jWr D U (K.Wr W m0) c m0 γ) st₁
          (SegPost D U A (K.Wr W m0) (K.Done Q m0) n B c m0 i γ st) ∨
        ReallocIn (D.rt.at γ.rt) (jRd D U R (K.Wr W m0) c m0 γ) (jWr D U (K.Wr W m0) c m0 γ) st₁
          (SegPost D U A (K.Wr W m0) (K.Done Q m0) n B c m0 i γ st) ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D U R (K.Wr W m0) c m0 γ) (jWr D U (K.Wr W m0) c m0 γ) st₁
          (SegPost D U A (K.Wr W m0) (K.Done Q m0) n B c m0 i γ st fun _ ↦ False)) st
  done : ∀ c m0 tk st, ClaimOf D.T D.job.tasks c → B c m0 (n c) tk st →
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false ∧
      ∃ line, ScratchAt st.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line

/-- The slots in memory `M`, after the claims `cs` that kept the blocks `gs`, `e` the memory at the entry: worker `w`'s slot holds what its claims left, in
their order, and its blocks are live blocks that these claims kept. -/
def SlotsAt (D : Disp) (K : Slots) (e : DataMem) (cs : List Claim) (gs : Claim → List (BitVec 64 × Nat)) (γ : Ghost) (M : DataMem) : Prop :=
  ∀ w < D.T, K.I w (cs.filter (·.worker == w)) M ∧ ∀ b ∈ K.H w M, (∃ c ∈ cs, c.worker = w ∧ b ∈ gs c) ∧ b ∈ γ.rt.live ∧
    ∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines e q

/-- `Q`, for the claims of `cs` that kept the blocks `gs`. -/
def Pinned (cs : List Claim) (gs : Claim → List (BitVec 64 × Nat)) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (c : Claim)
    (bs : List (BitVec 64 × Nat)) (M : DataMem) : Prop := Q c bs M ∧ c ∈ cs ∧ bs = gs c

/-- **What a `SlotJob` leaves** at the machine's END: `LocalPost`, and the slots after the same claims (`Tiles.eq_of_subset`). -/
def SlotPost [Kraken.Labels] (D : Disp) (U A : Prop) (K : Slots) (W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (γ : Ghost) (M : DataMem) : Prop :=
  ∃ cs gs, Tiles D.T D.first D.job.tasks cs ∧ SlotsAt D K D.mem cs gs γ M ∧ LocalPost D U A W (Pinned cs gs Q) γ M

/-- `SlotPost` in the real memory when the site's wait is over. -/
def SlotReal [Kraken.Labels] (D : Disp) (U _A : Prop) (K : Slots) (W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (γ : Ghost) (M : DataMem) : Prop :=
  ∃ cs gs, Tiles D.T D.first D.job.tasks cs ∧ SlotsAt D K D.m.dmem cs gs γ M ∧ LocalReal D U W (Pinned cs gs Q) γ M

theorem LocalEnd.mono [Kraken.Labels] {e : MachineData} {X : BitVec 64 → Prop} {D : Disp} {U A : Prop} {W : Claim → BitVec 64 → Prop}
    {Q Q' : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {γ : Ghost} {M : DataMem} (h : LocalEnd e X D U A W Q γ M)
    (hQ : ∀ c bs, Q c bs M → Q' c bs M) : LocalEnd e X D U A W Q' γ M := by
  obtain ⟨cs, gs, l, h1, h2, h3⟩ := h
  exact ⟨cs, gs, l, h1, fun c hc ↦ ⟨hQ _ _ (h2 c hc).1, (h2 c hc).2⟩, h3⟩

theorem Safe.post_mono [Host] {D : Disp} {Post Post' : Ghost → DataMem → Prop} {X : Type} {Inv : X → Conf → Prop}
    {fp : X → Conf → Nat → Foot} (h : Safe D Post Inv fp) (hp : ∀ γ M, Post γ M → Post' γ M) : Safe D Post' Inv fp :=
  ⟨h.init, h.good, h.start, h.move, h.ret, fun x C hI hw hn M hv hid ↦ hp _ _ (h.fin x C hI hw hn M hv hid)⟩

/-! ## The order of the claims -/

/-- The claims of a tiling are in the order of their tasks. -/
theorem Tiles.sorted {T c n : Nat} {cs : List Claim} (h : Tiles T c n cs) : cs.Pairwise (fun a b ↦ a.stop ≤ b.start) := by
  induction cs generalizing c with
  | nil => exact .nil
  | cons k ks ih =>
    obtain ⟨-, -, -, -, ht⟩ := h
    exact .cons (fun k' hk' ↦ ht.start_le k' hk') (ih ht)

/-- Two lists of nonempty claims in the order of their tasks with the same members are one list. -/
theorem sorted_ext : ∀ {l l' : List Claim}, l.Pairwise (fun a b ↦ a.stop ≤ b.start) → l'.Pairwise (fun a b ↦ a.stop ≤ b.start) →
    (∀ x ∈ l, x.start < x.stop) → (∀ x, x ∈ l ↔ x ∈ l') → l = l'
  | [], l', _, _, _, h => (List.eq_nil_iff_forall_not_mem.2 fun x hx ↦ nomatch (h x).2 hx).symm
  | a :: l, [], _, _, _, h => nomatch (h a).1 List.mem_cons_self
  | a :: l, b :: l', h1, h2, h3, h => by
    obtain ⟨a1, a2⟩ := List.pairwise_cons.1 h1
    obtain ⟨b1, b2⟩ := List.pairwise_cons.1 h2
    have ha := h3 a List.mem_cons_self
    have hb := h3 b ((h b).2 List.mem_cons_self)
    have e : a = b := by
      rcases List.mem_cons.1 ((h a).1 List.mem_cons_self) with e | h4
      · exact e
      · rcases List.mem_cons.1 ((h b).2 List.mem_cons_self) with e | h5
        · exact e.symm
        · have := a1 b h5
          have := b1 a h4
          omega
    subst e
    refine congrArg _ (sorted_ext a2 b2 (fun x hx ↦ h3 x (List.mem_cons_of_mem _ hx)) fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)
    · refine (List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx))).resolve_left fun e ↦ ?_
      have := a1 x hx
      rw [e] at this
      omega
    · refine (List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx))).resolve_left fun e ↦ ?_
      have := b1 x hx
      rw [e] at this
      omega

/-- A tiling within another of the same tasks is that tiling. -/
theorem Tiles.eq_of_subset {T n : Nat} : ∀ {c : Nat} {ks cs : List Claim}, Tiles T c n ks → Tiles T c n cs → (∀ x ∈ ks, x ∈ cs) → ks = cs
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, h, h', _ => by
    have : n ≤ _ := h
    obtain ⟨-, h1, h2, -⟩ := h'
    omega
  | _, _ :: _, [], _, _, h => nomatch h _ List.mem_cons_self
  | c, k :: ks, a :: cs, h1, h2, h => by
    obtain ⟨k1, k2, -, -, k3⟩ := h1
    obtain ⟨-, a2, -, -, a3⟩ := h2
    have e : k = a := (List.mem_cons.1 (h k List.mem_cons_self)).resolve_right fun h' ↦ by
      have := a3.start_le k h'
      omega
    subst e
    refine congrArg _ (Tiles.eq_of_subset k3 a3 fun x hx ↦ (List.mem_cons.1 (h x (List.mem_cons_of_mem _ hx))).resolve_left fun e ↦ ?_)
    have := k3.start_le x hx
    rw [e] at this
    omega

/-- A `SlotReal` with one tiling: what each claim and each slot leaves, and the rest of `LocalReal`. -/
theorem SlotReal.out [Kraken.Labels] {D : Disp} {U A : Prop} {K : Slots} {W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {γ : Ghost} {M : DataMem} (h : SlotReal D U A K W Q γ M) :
    ∃ cs gs, Tiles D.T D.first D.job.tasks cs ∧ (∀ c ∈ cs, Q c (gs c) M) ∧ SlotsAt D K D.m.dmem cs gs γ M ∧ LocalReal D U W Q γ M := by
  obtain ⟨cs, gs, h1, h2, h3, h4⟩ := h
  refine ⟨cs, gs, h1, ?_, h2, h3.mono fun _ _ h ↦ h.1, h4⟩
  obtain ⟨ks, gs', _, k1, k2, -⟩ := h3
  obtain rfl := k1.eq_of_subset h1 fun c hc ↦ (k2 c hc).1.2.1
  exact fun c hc ↦ (k2 c hc).1.2.2 ▸ (k2 c hc).1.1

/-! ## Reductions -/

/-- One worker's slot after a run of the claims `cs` is the fold of its own claims' values. -/
theorem reduce_slot {β : Type} (op : β → β → β) (value : Nat → β) (w : Nat) : ∀ (cs : List Claim) (s : Nat → β),
    runClaims (reduceClaim op value) cs s w =
      (cs.filter (·.worker == w)).foldl (fun a c ↦ fold op a ((List.range' c.start (c.stop - c.start)).map value)) (s w)
  | [], _ => rfl
  | c :: cs, s => by
    rw [runClaims, reduce_slot op value w cs]
    by_cases h : c.worker = w
    · simp [reduceClaim, h]
    · simp [reduceClaim, h, Ne.symm h]

/-- **The slots of a commutative reduction combine to the fold of all tasks' values**, whichever worker ran which claim: `v w` is the value in
worker `w`'s slot, the fold of the values of its claims' tasks. -/
theorem Slots.total {β : Type} {op : β → β → β} {e : β} (h : CommOp op e) (value : Nat → β) {T n : Nat} {cs : List Claim}
    (ht : Tiles T 0 n cs) {v : Nat → β}
    (hv : ∀ w < T, v w = (cs.filter (·.worker == w)).foldl (fun a c ↦ fold op a ((List.range' c.start (c.stop - c.start)).map value)) e) :
    combine op e T v = fold op e ((List.range n).map value) := by
  rw [← reduce_deterministic h value ht (.refl cs)]
  unfold combine
  congr 1
  exact List.map_congr_left fun w hw ↦ (hv w (List.mem_range.1 hw)).trans (reduce_slot op value w cs fun _ ↦ e).symm

namespace SlotJob

/-- Every claim of worker `w` that has started has ended. -/
def Idle (D : Disp) (n s : Claim → Nat) (w : Nat) : Prop := ∀ x, ClaimOf D.T D.job.tasks x → x.worker = w → s x ≠ 0 → s x = n x

/-- `ks` are worker `w`'s claims so far, in their order. -/
def Hist (D : Disp) (s : Claim → Nat) (w : Nat) (ks : List Claim) : Prop :=
  ks.Pairwise (fun a b ↦ a.stop ≤ b.start) ∧ ∀ x, x ∈ ks ↔ ClaimOf D.T D.job.tasks x ∧ x.worker = w ∧ s x ≠ 0

/-- `ks` are the claims that `c`'s worker ran before `c`, in their order. -/
def Past (D : Disp) (n s : Claim → Nat) (c : Claim) (ks : List Claim) : Prop :=
  ks.Pairwise (fun a b ↦ a.stop ≤ b.start) ∧ (∀ x, x ∈ ks ↔ ClaimOf D.T D.job.tasks x ∧ x.worker = c.worker ∧ x ≠ c ∧ s x ≠ 0) ∧
    ∀ x ∈ ks, s x = n x ∧ x.stop ≤ c.start

/-- The shared memory and the ghost state after the segments that `s` counts: `L` are the blocks that the claims which
have returned kept, `gs c` those of claim `c`. -/
structure Rep [Kraken.Labels] (D : Disp) (U A : Prop) (K : Slots) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat) (M : DataMem) (γ : Ghost)
    (s : DataMem × (Claim → Nat)) : Prop where
  ghost : GhostOk D.rt D.T γ M
  local_ : ∀ q, D.Local q → (M.get? q).isSome
  gone : ∀ q, γ.gone q → S0 D q
  same : SameOutside D.mem M (fun q ↦ D.Local q ∨ RtMem D.σ D.T D.lines D.mem q ∨
    (∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∨
    ∃ c, ClaimOf D.T D.job.tasks c ∧ s.2 c ≠ 0 ∧ W c q)
  mono : A → Kept D.mem M
  unused : ¬ U → (∀ w < D.T, ∀ b ∈ lineTok (D.lines w), b ∈ γ.tok w) ∧ ∀ w < D.T, ∀ q,
    InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q → M.get? q = D.mem.get? q
  kept : ∃ (L : List (BitVec 64 × Nat)) (gs : Claim → List (BitVec 64 × Nat)),
    Since D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ γ L D.mem M ∧
    (∀ b ∈ L, b ∈ γ.rt.live ∧ (∀ w < D.T, b ∉ γ.tok w) ∧ (b ∉ D.σ.live ∨ ∃ w < D.T, b ∈ lineTok (D.lines w))) ∧
    (∀ b ∈ L, ∃ c, ClaimOf D.T D.job.tasks c ∧ s.2 c = n c ∧ b ∈ gs c) ∧
    (∀ c c', c ≠ c' → ∀ b ∈ gs c, b ∉ gs c') ∧
    (∀ c, ∀ b ∈ gs c, b ∈ L) ∧
    (∀ c, ClaimOf D.T D.job.tasks c → s.2 c = n c → Q c (gs c) M) ∧
    ∀ w < D.T, (∀ b ∈ K.H w M, b ∈ γ.tok w ∨ ∃ c, c.worker = w ∧ b ∈ gs c) ∧
      (Idle D n s.2 w → (∀ b ∈ K.H w M, ∃ c, c.worker = w ∧ b ∈ gs c) ∧ ∃ ks, Hist D s.2 w ks ∧ K.I w ks M)

section
variable [Host] {D : Disp} {U A : Prop} {K : Slots} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
  {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
  {M : DataMem} {γ : Ghost} {s : DataMem × (Claim → Nat)}

theorem Rep.own (h : Rep D U A K R W Q n M γ s) {q : BitVec 64} (ho : γ.rt.own q) : S0 D q := by
  obtain ⟨L, gs, hs, -⟩ := h.kept
  exact hs.own q ho

theorem Rep.tok (h : Rep D U A K R W Q n M γ s) {w : Nat} (hw : w < D.T) {q : BitVec 64} (ho : InWords (γ.tok w) q) :
    S0 D q := by
  obtain ⟨L, gs, hs, -⟩ := h.kept
  obtain ⟨b, hb, hq⟩ := ho
  rcases hs.held w hw b hb with ⟨v, hv, h1⟩ | h1
  · exact .inr (.inr ⟨v, hv, b, h1, hq⟩)
  · exact hs.born b (h.ghost.2.1 w hw b hb) h1 q hq

theorem Rep.mapped (h : Rep D U A K R W Q n M γ s) {q : BitVec 64} (hq : ¬ S0 D q) (hm : (D.mem.get? q).isSome) :
    (M.get? q).isSome := by
  obtain ⟨L, gs, hs, -⟩ := h.kept
  exact hs.kept q hq hm

/-- What was mapped at the entry stays mapped, but for the memory blocks come from. -/
theorem Rep.keptOff (h : Rep D U A K R W Q n M γ s) : KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem M :=
  fun _ hn hm ↦ h.mapped (fun h ↦ hn (src_iff.1 h)) hm

/-- A byte of no block and mapped at the entry is not the runtime's, not freed, in no worker's block, and mapped. -/
theorem Rep.plain (h : Rep D U A K R W Q n M γ s) {q : BitVec 64} (hq : ¬ S0 D q) (hm : (D.mem.get? q).isSome) :
    (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ∀ w < D.T, ¬ InWords (γ.tok w) q :=
  ⟨h.mapped hq hm, fun h1 ↦ hq (h.own h1), fun h1 ↦ hq (h.gone q h1), fun _ hw h1 ↦ hq (h.tok hw h1)⟩

/-- A byte of a live block is mapped, not the runtime's and not freed. -/
theorem live_plain {rt : Runtime} {T : Nat} (h : GhostOk rt T γ M) {b : BitVec 64 × Nat} (hl : b ∈ γ.rt.live) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q := by
  refine ⟨mapped_at (h.1.2.1.2.2 b hl).1 hq, fun ho ↦ ?_, fun hg ↦ h.2.2.2 q hg ⟨b, hl, hq⟩⟩
  have := h.1.2.1.1 b hl (q - b.1).toNat hq
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  exact this ho

omit [Host] in
/-- A block that a claim kept comes from where blocks come from. -/
theorem since_src {L : List (BitVec 64 × Nat)} (h : Since D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ γ L D.mem M)
    {b : BitVec 64 × Nat} (hl : b ∈ γ.rt.live) (hn : b ∉ D.σ.live ∨ ∃ w < D.T, b ∈ lineTok (D.lines w)) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : S0 D q := by
  rcases hn with hn | ⟨w, hw, hn⟩
  · exact h.born b hl hn q hq
  · exact .inr (.inr ⟨w, hw, b, hn, hq⟩)

/-- **A block in worker `w`'s slot**: live, in no other worker's hands or slot, and made of memory that blocks come from. -/
theorem Rep.slot (h : Rep D U A K R W Q n M γ s) {w : Nat} (hw : w < D.T) {b : BitVec 64 × Nat} (hb : b ∈ K.H w M) :
    b ∈ γ.rt.live ∧ (∀ v < D.T, v ≠ w → b ∉ γ.tok v) ∧ (∀ v < D.T, v ≠ w → b ∉ K.H v M) ∧
      ∀ q, InRange b.1 b.2 q → S0 D q := by
  obtain ⟨L, gs, h1, h2, -, h3, h4, -, h5⟩ := h.kept
  rcases (h5 w hw).1 b hb with hb | ⟨c, rfl, hbc⟩
  · refine ⟨h.ghost.2.1 w hw b hb, fun v hv hne ↦ h.ghost.2.2.1 w hw v hv (Ne.symm hne) b hb, fun v hv hne hb' ↦ ?_,
      fun q hq ↦ h.tok hw ⟨b, hb, hq⟩⟩
    rcases (h5 v hv).1 b hb' with hb' | ⟨c, -, hb'⟩
    · exact h.ghost.2.2.1 w hw v hv (Ne.symm hne) b hb hb'
    · exact (h2 b (h4 c b hb')).2.1 w hw hb
  · obtain ⟨a1, a2, a3⟩ := h2 b (h4 c b hbc)
    refine ⟨a1, fun v hv _ ↦ a2 v hv, fun v hv hne hb' ↦ ?_, fun q hq ↦ since_src h1 a1 a3 hq⟩
    rcases (h5 v hv).1 b hb' with hbt | ⟨c', rfl, hbc'⟩
    · exact a2 v hv hbt
    · exact h3 c c' (fun e ↦ hne (congrArg Claim.worker e).symm) b hbc hbc'

theorem Rep.view (E : EntryOk D) (J : SlotShape D K R W Q n) (h : Rep D U A K R W Q n M γ s) {M' : DataMem}
    (hv : D.View M M') : Rep D U A K R W Q n M' γ s ∧
      ∀ w < D.T, AtRest D.tbs D.off γ M w → AtRest D.tbs D.off γ M' w := by
  have hsome := view_isSome hv h.local_
  have hg : GhostOk D.rt D.T γ M' := by
    refine ghostOk_congr h.ghost (fun q hq ↦ (hv q).1 fun hl ↦ E.loc_src hl (h.own hq)) (fun q hq ↦ by rw [hsome]; exact hq)
      fun l hl i hi ↦ (hv _).1 fun hl' ↦ (E.loc _ hl').1.2.1 l hl i hi (by simp [InRange])
  refine ⟨⟨hg, fun q hq ↦ (hv q).2 hq, h.gone, fun q hq ↦ ?_, fun ha p hp ↦ (hsome p).trans (h.mono ha p hp), fun hu ↦ ⟨(h.unused hu).1, fun w hw q hq ↦
    ((hv q).1 (E.cell_loc hw hq)).trans ((h.unused hu).2 w hw q hq)⟩, ?_⟩, fun w hw ⟨line, h1, h2⟩ ↦ ⟨line, ?_, h2⟩⟩
  · rw [(hv q).1 fun hl ↦ hq (.inl hl)]; exact h.same q hq
  · obtain ⟨L, gs, h1, h2, h3, h4, h5, h6, h7⟩ := h.kept
    refine ⟨L, gs, h1.view hsome, h2, h3, h4, h5, fun c hc hn ↦ J.frame c _ _ _ hc (h6 c hc hn) fun q hq ↦ (hv q).1 fun hl ↦ ?_,
      fun w hw ↦ ?_⟩
    · rcases hq with ⟨hq, -⟩ | ⟨b, hb, -, hq⟩
      · exact (J.bytes c q hc hq).1 hl
      · obtain ⟨a1, -, a2⟩ := h2 b (h5 c b hb)
        exact E.loc_src hl (since_src h1 a1 a2 hq)
    · have hV : ∀ q, K.V w q → M'.get? q = M.get? q := fun q hq ↦ (hv q).1 (J.slot w q hw hq).1
      rw [J.blocks w _ _ hV]
      refine ⟨(h7 w hw).1, fun hi ↦ ⟨((h7 w hw).2 hi).1, ?_⟩⟩
      obtain ⟨-, ks, k1, k2⟩ := (h7 w hw).2 hi
      refine ⟨ks, k1, J.keep w ks _ _ k2 fun q hq ↦ hq.elim (hV q) fun ⟨b, hb, hq⟩ ↦ (hv q).1 fun hl ↦ ?_⟩
      exact E.loc_src hl ((h.slot hw hb).2.2.2 q hq)
  · exact scratchAt_congr h1 (fun q hq ↦ (hv q).1 (E.cell_loc hw hq))
      (mapped_line h2 fun b hb ↦ (hg.1.2.1.2.2 b (hg.2.1 w hw b hb)).1)

/-- What claim `c`, entered from `m0`, knows of the blocks in its worker's slot: they are live and in nobody's hands. -/
def Held (D : Disp) (K : Slots) (c : Claim) (m0 : MachineData) (γ : Ghost) : Prop :=
  ∀ b ∈ K.H c.worker m0.dmem, b ∈ γ.rt.live ∧ ∀ v < D.T, b ∉ γ.tok v

/-- Claim `c` at its boundary `i`. -/
def At (D : Disp) (U A : Prop) (K : Slots) (R W : Claim → BitVec 64 → Prop) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop)
    (c : Claim) (m0 : MachineData) (i : Nat) (γ : Ghost) (on : Option OnceRun) (st : MachineState)
    (s : DataMem × (Claim → Nat)) : Prop :=
  on = none ∧ ClaimOf D.T D.job.tasks c ∧ i ≤ n c ∧ s.2 c = i ∧
    rspOf m0 = D.stk c.worker ∧
    (∀ c', s.2 c' ≠ 0 → c' = c ∨ RangesApart c c') ∧ Held D K c m0 γ ∧ (∃ ks, Past D n s.2 c ks ∧ K.I c.worker ks m0.dmem) ∧
    B c m0 i (γ.tok c.worker) st ∧ Rep D U A K R W Q n st.data.dmem γ s

omit [Host] in
/-- A segment of worker `w` leaves the blocks that nobody holds. -/
theorem Held.step {c : Claim} {m0 : MachineData} {w : Nat} {γ' : Ghost} {d d' : DataMem} (h : Held D K c m0 γ) (hw : w < D.T)
    (hs : GhostStep w γ γ' d d') : Held D K c m0 γ' := by
  intro b hb
  obtain ⟨h1, h2⟩ := h b hb
  refine ⟨(hs.2.2.1 b h1).resolve_right (h2 w hw), fun v hv h3 ↦ ?_⟩
  by_cases e : v = w
  · subst e
    exact (hs.2.2.2.2.2.1 b h3).elim (h2 v hv) fun h4 ↦ h4 h1
  · rw [hs.2.1 v e] at h3; exact h2 v hv h3

omit [Host] in
/-- The claims before `c` are as they were when no claim of `c`'s worker but `c` took a step. -/
theorem Past.congr {s s' : Claim → Nat} {c : Claim} {ks : List Claim} (h : Past D n s c ks)
    (hs : ∀ x, x.worker = c.worker → x ≠ c → s' x = s x) : Past D n s' c ks := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun x ↦ (h2 x).trans ⟨fun ⟨a1, a2, a3, a4⟩ ↦ ⟨a1, a2, a3, by rwa [hs x a2 a3]⟩, fun ⟨a1, a2, a3, a4⟩ ↦
    ⟨a1, a2, a3, by rwa [hs x a2 a3] at a4⟩⟩, fun x hx ↦ ?_⟩
  obtain ⟨-, a2, a3, -⟩ := (h2 x).1 hx
  rw [hs x a2 a3]
  exact h3 x hx

/-- The blocks in the slot at the claim's entry are made of memory that blocks come from. -/
theorem held_src (h : Rep D U A K R W Q n M γ s) {c : Claim} {m0 : MachineData}
    (hc : ClaimOf D.T D.job.tasks c) (hH : ∀ b ∈ K.H c.worker m0.dmem, b ∈ K.H c.worker M) {q : BitVec 64}
    (hq : InWords (K.H c.worker m0.dmem) q) : S0 D q := by
  obtain ⟨b, hb, hq⟩ := hq
  exact (h.slot hc.2.2 (hH b hb)).2.2.2 q hq

/-- Outside its footprint, the runtime's memory and the unmapped, nothing that another party needs is touched. -/
theorem jWr_off (h : Rep D U A K R W Q n M γ s) {c : Claim} {m0 : MachineData}
    (hc : ClaimOf D.T D.job.tasks c) (hm : rspOf m0 = D.stk c.worker) (hH : ∀ b ∈ K.H c.worker m0.dmem, b ∈ K.H c.worker M)
    {q : BitVec 64} (hl : ¬ D.Local q) (hs : ¬ S0 D q) (hW : ¬ W c q)
    (hC : ¬ InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q) : ¬ jWr D U (K.Wr W m0) c m0 γ q := by
  intro h1
  rcases jWr_cases h1 with (h1 | h1) | h1 | ⟨-, h1⟩ | h1
  · exact hW h1
  · exact hs (held_src h hc hH h1)
  · exact hl (scratch_local hm hc h1)
  · exact hC h1
  · exact hs (h.tok hc.2.2 h1)

/-- **A claim's segment leaves the live blocks that are neither in its hands nor in its slot at its entry.** -/
theorem blk_same (E : EntryOk D) (J : SlotShape D K R W Q n) (h : Rep D U A K R W Q n M γ s) {c : Claim} {m0 : MachineData}
    {d' : DataMem} (hc : ClaimOf D.T D.job.tasks c) (hm : rspOf m0 = D.stk c.worker) (hh : Held D K c m0 γ)
    (hsame : SameOutside M d' (fun q ↦ (jWr D U (K.Wr W m0) c m0 γ q ∧ ¬ D.Id q) ∨ γ.rt.own q ∨ (M.get? q).isNone))
    {b : BitVec 64 × Nat} (hl : b ∈ γ.rt.live) (hS : ∀ q, InRange b.1 b.2 q → S0 D q) (ht : b ∉ γ.tok c.worker)
    (hn : b ∉ K.H c.worker m0.dmem) {q : BitVec 64} (hq : InRange b.1 b.2 q) : d'.get? q = M.get? q := by
  have hw := hc.2.2
  obtain ⟨p1, p2, -⟩ := live_plain h.ghost hl hq
  refine hsame q ?_
  rintro (⟨h1, -⟩ | h1 | h1)
  · rcases jWr_cases h1 with (h1 | ⟨b', h1, h2⟩) | h1 | ⟨-, h1⟩ | ⟨b', h1, h2⟩
    · exact (J.bytes c q hc (.inr h1)).2.2.1 (src_iff.1 (hS q hq))
    · exact hn (live_eq h.ghost hl (hh b' h1).1 hq h2 ▸ h1)
    · exact E.loc_src (scratch_local hm hc h1) (hS q hq)
    · exact E.cell_src hw h1 (hS q hq)
    · exact ht (live_eq h.ghost hl (h.ghost.2.1 _ hw b' h1) hq h2 ▸ h1)
  · exact p2 h1
  · rw [← Option.not_isSome, p1] at h1; cases h1

/-- **One segment keeps `Rep`.** -/
theorem Rep.step (E : EntryOk D) (J : SlotShape D K R W Q n) {c : Claim} {m0 : MachineData} {i : Nat}
    {d' : DataMem} {γ' : Ghost} {bs : List (BitVec 64 × Nat)} (h : Rep D U A K R W Q n M γ s)
    (hc : ClaimOf D.T D.job.tasks c) (hi : i < n c) (hsi : s.2 c = i)
    (hm : rspOf m0 = D.stk c.worker)
    (hap : ∀ c', s.2 c' ≠ 0 → c' = c ∨ RangesApart c c')
    (hh : Held D K c m0 γ) (hH : ∀ b ∈ K.H c.worker m0.dmem, b ∈ K.H c.worker M)
    (hH' : i + 1 < n c → ∀ b ∈ K.H c.worker d', b ∈ K.H c.worker m0.dmem ∨ b ∈ γ'.tok c.worker)
    (hks : ∃ ks, Past D n s.2 c ks ∧ K.I c.worker ks m0.dmem)
    (hg : GhostOk D.rt D.T γ' d') (hgs : GhostStep c.worker γ γ' M d')
    (huse : ¬ U → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ'.tok c.worker) (hmono : A → Kept M d')
    (hgone : ∀ q, γ'.gone q → γ.gone q ∨ InWords (γ.tok c.worker) q)
    (hnew : ∀ b ∈ γ'.rt.live, b ∉ γ.rt.live ∨ b ∈ γ.tok c.worker → b ∈ bs ∨ b ∈ γ'.tok c.worker)
    (hbs : ∀ b ∈ bs, b ∈ γ'.rt.live ∧ b ∉ γ'.tok c.worker ∧ (b ∉ γ.rt.live ∨ b ∈ γ.tok c.worker))
    (hhole : ∀ p, InHole p → (M.get? p).isNone → (d'.get? p).isNone)
    (hsame : SameOutside M d' (fun q ↦ (jWr D U (K.Wr W m0) c m0 γ q ∧ ¬ D.Id q) ∨ γ.rt.own q ∨ (M.get? q).isNone))
    (hQ : if i + 1 = n c then K.Done Q m0 c bs d' else bs = []) :
    Rep D U A K R W Q n d' γ' (runSteps ([tick].map (liftStep c)) s) := by
  have hw := hc.2.2
  have same : ∀ q, ¬ D.Local q → ¬ S0 D q → (D.mem.get? q).isSome → ¬ W c q →
      ¬ InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q → d'.get? q = M.get? q := by
    intro q h1 h2 h3 h4 h5
    have hp := h.plain h2 h3
    refine hsame q ?_
    rintro (h6 | h6 | h6)
    · exact jWr_off h hc hm hH h1 h2 h4 h5 h6.1
    · exact hp.2.1 h6
    · rw [← Option.not_isSome, hp.1] at h6; cases h6
  have hs2 : ∀ c', s.2 c' ≠ 0 → (runSteps ([tick].map (liftStep c)) s).2 c' ≠ 0 := by
    intro c' h1
    rw [run_tick]; split <;> omega
  constructor
  case ghost => exact hg
  case local_ =>
    intro q hq
    have hp := h.plain (E.loc_src hq) (E.loc q hq).2
    exact hgs.1 q (fun h1 ↦ h1.elim hp.2.1 (hp.2.2.2 _ hw)) (h.local_ q hq)
  case gone => exact fun q hq ↦ (hgone q hq).elim (h.gone q) (h.tok hw)
  case same =>
    intro q hq
    simp only [not_or, not_exists, not_and] at hq
    obtain ⟨h1, h2, h3, h4⟩ := hq
    have h2' : ¬ S0 D q := fun h5 ↦ h2 (src_iff.1 h5)
    have h5 : (D.mem.get? q).isSome := by
      cases e : (D.mem.get? q).isSome with
      | true => rfl
      | false => exact absurd (.inr (.inl (by rw [← Option.not_isSome, e]; rfl))) h2
    rw [same q h1 h2' h5 (h4 c hc (by rw [run_tick, ite_eq_left rfl]; omega)) (h3 _ hw)]
    refine h.same q ?_
    rintro (h6 | h6 | ⟨w, h6, h7⟩ | ⟨c', h6, h7, h8⟩)
    · exact h1 h6
    · exact h2 h6
    · exact h3 w h6 h7
    · exact h4 c' h6 (hs2 c' h7) h8
  case mono => exact fun ha p hp ↦ hmono ha p (h.mono ha p hp)
  case unused =>
    intro hu
    obtain ⟨u1, u2⟩ := h.unused hu
    refine ⟨fun w hwT ↦ ?_, fun w hwT q hq ↦ (hsame q ?_).trans (u2 w hwT q hq)⟩
    · by_cases e : w = c.worker
      · rw [e]; exact huse hu
      · rw [hgs.2.1 w e]; exact u1 w hwT
    · have hp := h.plain (E.cell_src hwT hq) (E.cell_mapped hwT hq)
      rintro (⟨(h6 | h6) | h6 | h6, -⟩ | h6 | h6)
      · exact (J.bytes c q hc (.inr h6)).2.2.2.2 w hwT hq
      · exact E.cell_src hwT hq (held_src h hc hH h6)
      · exact E.cell_loc hwT hq (scratch_local hm hc h6)
      · exact h6.elim (fun h7 ↦ hu h7.1) fun ⟨b, hb, _, h7⟩ ↦ E.cell_src hwT hq (h.tok hw ⟨b, hb, h7⟩)
      · exact hp.2.1 h6
      · rw [← Option.not_isSome, hp.1] at h6; cases h6
  case kept =>
    obtain ⟨L, gs, h1, h2, h3, h3', h3'', h4, h5⟩ := h.kept
    have hlen : s.2 c ≠ n c := by omega
    have hfresh : ∀ b ∈ bs, b ∉ L := fun b hb hk ↦
      (hbs b hb).2.2.elim (fun h5 ↦ h5 (h2 b hk).1) ((h2 b hk).2.1 _ hw)
    -- The blocks of the claims that have returned are not claim `c`'s.
    have up : ∀ x b, b ∈ gs x → b ∈ if x = c then bs else gs x := fun x b hb ↦ by
      by_cases e : x = c
      · obtain ⟨y, -, hy, hb'⟩ := h3 b (h3'' x b hb)
        have hne : y ≠ x := fun e' ↦ hlen (by rw [← e, ← e']; exact hy)
        exact absurd hb (h3' y x hne b hb')
      · rw [ite_eq_right e]; exact hb
    have blk : ∀ b, b ∈ γ.rt.live → (∀ q, InRange b.1 b.2 q → S0 D q) → b ∉ γ.tok c.worker → b ∉ K.H c.worker M →
        ∀ q, InRange b.1 b.2 q → d'.get? q = M.get? q := fun b a1 a2 a3 a4 q hq ↦
      blk_same E J h hc hm hh hsame a1 a2 a3 (fun h' ↦ a4 (hH b h')) hq
    refine ⟨L ++ bs, fun c' ↦ if c' = c then bs else gs c', ?_, ?_, ?_, fun a a' hne b hb hb' ↦ ?_, fun a b hb ↦ ?_, ?_, ?_⟩
    · exact h1.step hw h.ghost.2.1 hgs (fun b hb ↦ List.mem_append_left _ hb)
        (fun b hb hb' ↦ (hnew b hb hb').imp (List.mem_append_right _) id) hhole
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨h5, h6, h7⟩ := h2 b hb
        refine ⟨(hgs.2.2.1 b h5).resolve_right (h6 _ hw), fun v hv h8 ↦ ?_, h7⟩
        by_cases e : v = c.worker
        · rw [e] at h8
          exact (hgs.2.2.2.2.2.1 b h8).elim (h6 _ hw) fun h9 ↦ h9 h5
        · rw [hgs.2.1 v e] at h8; exact h6 v hv h8
      · obtain ⟨h5, h6, h7⟩ := hbs b hb
        refine ⟨h5, fun v hv h8 ↦ ?_, ?_⟩
        · by_cases e : v = c.worker
          · exact h6 (e ▸ h8)
          · rw [hgs.2.1 v e] at h8
            exact h7.elim (fun h9 ↦ h9 (h.ghost.2.1 v hv b h8)) fun h9 ↦ h.ghost.2.2.1 _ hw v hv (Ne.symm e) b h9 h8
        · by_cases h8 : b ∈ D.σ.live
          · rcases h7 with h7 | h7
            · exact .inr ((h1.live b h8).resolve_left h7)
            · exact .inr ((h1.held _ hw b h7).resolve_right fun h9 ↦ h9 h8)
          · exact .inl h8
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨c', h5, h6, h7⟩ := h3 b hb
        have hne : c' ≠ c := fun e ↦ hlen (e ▸ h6)
        exact ⟨c', h5, by rw [run_tick, ite_eq_right hne]; exact h6, by simp only [ite_eq_right hne]; exact h7⟩
      · by_cases e : i + 1 = n c
        · exact ⟨c, hc, by rw [run_tick, ite_eq_left rfl, hsi]; exact e, by simp only [ite_true]; exact hb⟩
        · rw [ite_eq_right e] at hQ; rw [hQ] at hb; cases hb
    · by_cases e : a = c <;> by_cases e' : a' = c
      · exact hne (e.trans e'.symm)
      · simp only [ite_eq_left e, ite_eq_right e'] at hb hb'
        exact hfresh b hb (h3'' a' b hb')
      · simp only [ite_eq_right e, ite_eq_left e'] at hb hb'
        exact hfresh b hb' (h3'' a b hb)
      · simp only [ite_eq_right e, ite_eq_right e'] at hb hb'
        exact h3' a a' hne b hb hb'
    · by_cases e : a = c
      · simp only [ite_eq_left e] at hb
        exact List.mem_append_right _ hb
      · simp only [ite_eq_right e] at hb
        exact List.mem_append_left _ (h3'' a b hb)
    · intro c' hc' hn'
      rw [run_tick] at hn'
      by_cases e : c' = c
      · subst e
        rw [ite_eq_left rfl, hsi] at hn'
        rw [ite_eq_left hn'] at hQ
        simp only [ite_true]
        exact hQ.1
      · rw [ite_eq_right e] at hn'
        simp only [ite_eq_right e]
        have hra := (hap c' (by have := J.pos c'; omega)).resolve_left e
        refine J.frame c' _ _ _ hc' (h4 c' hc' hn') fun q hq ↦ ?_
        rcases hq with ⟨hq, hv⟩ | ⟨b, hb, hb', hq⟩
        · obtain ⟨a1, a2, a3, -, a4⟩ := J.bytes c' q hc' hq
          refine same q a1 (fun h7 ↦ a3 (src_iff.1 h7)) a2 (fun h7 ↦ ?_) (a4 _ hw)
          obtain ⟨e1, e2⟩ := J.apart c c' hc hc' hra q h7 hq.symm
          exact hv (e1 ▸ e2)
        · obtain ⟨b1, b2, b3⟩ := h2 b (h3'' c' b hb)
          refine blk b b1 (fun p hp ↦ since_src h1 b1 b3 hp) (b2 _ hw) (fun h7 ↦ ?_) q hq
          -- Such a block in `c`'s slot would be a block of `c`'s worker.
          rcases (h5 _ hw).1 b h7 with h8 | ⟨x, hx, h8⟩
          · exact b2 _ hw h8
          · by_cases e' : x = c'
            · subst e'; exact hb' (hx ▸ h7)
            · exact h3' x c' e' b h8 hb
    · intro w hwT
      by_cases ew : w = c.worker
      · subst ew
        have top : i + 1 = n c → ∀ b ∈ K.H c.worker d', ∃ x : Claim, x.worker = c.worker ∧ b ∈ if x = c then bs else gs x := by
          intro e b hb
          rw [ite_eq_left e] at hQ
          rcases hQ.2.1 b hb with h6 | h6
          · obtain ⟨x, h7, h8⟩ := ((h5 _ hw).1 b (hH b h6)).resolve_left ((hh b h6).2 _ hw)
            exact ⟨x, h7, up x b h8⟩
          · exact ⟨c, rfl, by rw [ite_eq_left rfl]; exact h6⟩
        refine ⟨fun b hb ↦ ?_, fun hid ↦ ?_⟩
        · by_cases e : i + 1 = n c
          · exact .inr (top e b hb)
          · rcases hH' (by omega) b hb with h6 | h6
            · obtain ⟨x, h7, h8⟩ := ((h5 _ hw).1 b (hH b h6)).resolve_left ((hh b h6).2 _ hw)
              exact .inr ⟨x, h7, up x b h8⟩
            · exact .inl h6
        · have e : i + 1 = n c := by
            have h6 := hid c hc rfl
            rw [run_tick, ite_eq_left rfl, hsi] at h6
            exact h6 (Nat.succ_ne_zero i)
          refine ⟨top e, ?_⟩
          rw [ite_eq_left e] at hQ
          obtain ⟨ks, ⟨k1, k2, k3⟩, k4⟩ := hks
          refine ⟨ks ++ [c], ⟨List.pairwise_append.2 ⟨k1, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩, fun x ↦ ?_⟩, hQ.2.2 ks k4⟩
          · rw [List.mem_singleton.1 hb]; exact (k3 a ha).2
          · rw [run_tick, List.mem_append, List.mem_singleton, k2 x]
            by_cases ex : x = c
            · subst ex
              simp [hc]
            · simp [ex]
      · -- Another worker's slot.
        have hV : ∀ q, K.V w q → d'.get? q = M.get? q := fun q hq ↦ by
          obtain ⟨a1, a2, a3, -, a4⟩ := J.slot w q hwT hq
          exact same q a1 (fun h7 ↦ a3 (src_iff.1 h7)) a2 (fun h7 ↦ ew (J.mine c w q hc hwT h7 hq).symm) (a4 _ hw)
        rw [J.blocks w _ _ hV]
        refine ⟨fun b hb ↦ ?_, fun hid ↦ ?_⟩
        · rw [hgs.2.1 w ew]
          exact ((h5 w hwT).1 b hb).imp id fun ⟨x, h6, h7⟩ ↦ ⟨x, h6, up x b h7⟩
        · have run : ∀ x : Claim, x.worker = w → (runSteps ([tick].map (liftStep c)) s).2 x = s.2 x := fun x hx ↦ by
            rw [run_tick, ite_eq_right fun e ↦ ew (hx.symm.trans (congrArg Claim.worker e))]
          obtain ⟨h6, ks, ⟨k1, k2⟩, k3⟩ := (h5 w hwT).2 fun x hx hxw hxs ↦ by
            have := hid x hx hxw
            rw [run x hxw] at this
            exact this hxs
          refine ⟨fun b hb ↦ (h6 b hb).imp fun x ⟨h7, h8⟩ ↦ ⟨h7, up x b h8⟩, ks, ⟨k1, fun x ↦ (k2 x).trans ?_⟩,
            J.keep w ks _ _ k3 fun q hq ↦ hq.elim (hV q) fun ⟨b, hb, hq⟩ ↦ ?_⟩
          · refine and_congr_right fun _ ↦ and_congr_right fun hx ↦ ?_
            rw [run x hx]
          · obtain ⟨b1, b2, b3, b4⟩ := h.slot hwT hb
            exact blk b b1 b4 (b2 _ hw (Ne.symm ew)) (b3 _ hw (Ne.symm ew)) q hq

/-- **What a claim may touch is its to touch**: mapped, not the runtime's, not freed, off the pool's memory, of the dispatch's own memory only its
stack and its worker's number; and it may write nothing that the pool's code reads. -/
theorem Rep.foot (E : EntryOk D) (J : SlotShape D K R W Q n) (hr : Rep D U A K R W Q n M γ s) {c : Claim} {m0 : MachineData}
    (hc : ClaimOf D.T D.job.tasks c) (hstk : rspOf m0 = D.stk c.worker) (hh : Held D K c m0 γ)
    (hH : ∀ b ∈ K.H c.worker m0.dmem, b ∈ K.H c.worker M) {q : BitVec 64} (hq : jRd D U R (K.Wr W m0) c m0 γ q ∨ jWr D U (K.Wr W m0) c m0 γ q) :
    (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧ (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧
      (jWr D U (K.Wr W m0) c m0 γ q → ¬ D.Fixed q) := by
  have loc : ∀ q, D.Local q → (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q := fun q hq ↦
    let hp := hr.plain (E.loc_src hq) (E.loc q hq).2
    ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have wr : jWr D U (K.Wr W m0) c m0 γ q → ¬ D.Fixed q := by
    intro h1 hf
    rcases jWr_cases h1 with (h1 | h1) | h1 | ⟨-, h1⟩ | h1
    · exact J.fixed c q hc h1 hf
    · exact (E.fix q hf).2.1 (src_iff.1 (held_src hr hc hH h1))
    · exact (E.fix q hf).1 (.inl ⟨_, hc.2.2, scratch_stk hstk h1⟩)
    · exact (E.fix q hf).2.2 _ hc.2.2 h1
    · exact (E.fix q hf).2.1 (src_iff.1 (hr.tok hc.2.2 h1))
  have job : R c q ∨ W c q → (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
      (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧ (jWr D U (K.Wr W m0) c m0 γ q → ¬ D.Fixed q) := fun hq ↦ by
    obtain ⟨a1, a2, a3, a4, -⟩ := J.bytes c q hc hq
    have hp := hr.plain (fun h ↦ a3 (src_iff.1 h)) a2
    exact ⟨hp.1, hp.2.1, hp.2.2.1, a4, fun h ↦ absurd h a1, wr⟩
  have blk : ∀ b ∈ γ.rt.live, InRange b.1 b.2 q → S0 D q → (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
      (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧ (jWr D U (K.Wr W m0) c m0 γ q → ¬ D.Fixed q) := fun b hb hq hs ↦
    have ⟨b1, b2, b3⟩ := live_plain hr.ghost hb hq
    ⟨b1, b2, b3, fun h ↦ (E.bar q h).2.2.1 (src_iff.1 hs), fun h ↦ absurd hs (E.loc_src h), wr⟩
  rcases hq with (h1 | h1 | h1) | h1
  · exact job (.inl h1)
  · have hi : D.Id q := .inr ⟨h1.1, _, hc.2.2, h1.2⟩
    obtain ⟨b1, b2, b3⟩ := loc q (.inr (.inl hi))
    exact ⟨b1, b2, b3, fun h ↦ (E.bar q h).2.1 hi, fun _ ↦ .inr h1.2, wr⟩
  all_goals
    rcases jWr_cases h1 with (h1 | ⟨b, h1, h2⟩) | h1 | ⟨-, h1⟩ | ⟨b, h1, h2⟩
    · exact job (.inr h1)
    · exact blk b (hh b h1).1 h2 (held_src hr hc hH ⟨b, h1, h2⟩)
    · have h2 := scratch_stk hstk h1
      have h3 : D.Stacks q := .inl ⟨_, hc.2.2, h2⟩
      obtain ⟨b1, b2, b3⟩ := loc q (.inl h3)
      exact ⟨b1, b2, b3, fun h ↦ (E.bar q h).1 h3, fun _ ↦ .inl h2, wr⟩
    · have hp := hr.plain (E.cell_src hc.2.2 h1) (E.cell_mapped hc.2.2 h1)
      exact ⟨hp.1, hp.2.1, hp.2.2.1, fun h ↦ (E.bar q h).2.2.2 _ hc.2.2 h1,
        fun h ↦ absurd h (E.cell_loc hc.2.2 h1), wr⟩
    · exact blk b (hr.ghost.2.1 _ hc.2.2 b h1) h2 (hr.tok hc.2.2 ⟨b, h1, h2⟩)

/-- **Two claims that run at once are apart**: what one writes the other neither reads nor writes. -/
theorem Rep.apart (E : EntryOk D) (J : SlotShape D K R W Q n) (hr : Rep D U A K R W Q n M γ s) {c c' : Claim} {m0 m0' : MachineData}
    (hne : c.worker ≠ c'.worker) (hra : RangesApart c c') (hc : ClaimOf D.T D.job.tasks c) (hc' : ClaimOf D.T D.job.tasks c')
    (hstk : rspOf m0 = D.stk c.worker) (hstk' : rspOf m0' = D.stk c'.worker) (hh : Held D K c m0 γ) (hh' : Held D K c' m0' γ)
    (hH : ∀ b ∈ K.H c.worker m0.dmem, b ∈ K.H c.worker M) (hH' : ∀ b ∈ K.H c'.worker m0'.dmem, b ∈ K.H c'.worker M) {q : BitVec 64}
    (hq : jWr D U (K.Wr W m0) c m0 γ q) (hl : ¬ D.Local q) : ¬ jRd D U R (K.Wr W m0') c' m0' γ q := by
  have loc : ¬ ((D.idsOk ∧ InRange (D.idAt c'.worker) 8 q) ∨ scratchRet m0' D.S q) := by
    rintro (h | h)
    · exact hl (.inr (.inl (.inr ⟨h.1, _, hc'.2.2, h.2⟩)))
    · exact hl (scratch_local hstk' hc' h)
  rintro h
  -- What the other claim touches: its bytes, its scratch's cell, a block in its slot, or a block in its hands.
  have h : (R c' q ∨ W c' q) ∨ InRange (scratchCell (D.tbs c'.worker) D.off) scratchCellBytes q ∨
      InWords (K.H c'.worker m0'.dmem) q ∨ InWords (γ.tok c'.worker) q := by
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact absurd (.inl h) loc
    · rcases jWr_cases h with (h | h) | h | ⟨-, h⟩ | h
      · exact .inl (.inr h)
      · exact .inr (.inr (.inl h))
      · exact absurd (.inr h) loc
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr h))
  have hsrc' : InWords (K.H c'.worker m0'.dmem) q ∨ InWords (γ.tok c'.worker) q → S0 D q :=
    fun h ↦ h.elim (held_src hr hc' hH') (hr.tok hc'.2.2)
  -- A block of claim `c` is none of the other claim's.
  have blk : ∀ b ∈ γ.rt.live, InRange b.1 b.2 q → S0 D q → b ∉ γ.tok c'.worker → b ∉ K.H c'.worker m0'.dmem → False := by
    intro b hbl hbq hs h1 h2
    rcases h with h | h | ⟨b', h, h'⟩ | ⟨b', h, h'⟩
    · exact (J.bytes c' q hc' h).2.2.1 (src_iff.1 hs)
    · exact E.cell_src hc'.2.2 h hs
    · exact h2 (live_eq hr.ghost hbl (hh' b' h).1 hbq h' ▸ h)
    · exact h1 (live_eq hr.ghost hbl (hr.ghost.2.1 _ hc'.2.2 b' h) hbq h' ▸ h)
  rcases jWr_cases hq with (hq | ⟨b, hq, hbq⟩) | hq | ⟨-, hq⟩ | ⟨b, hq, hbq⟩
  · obtain ⟨-, -, a3, -, a4⟩ := J.bytes c q hc (.inr hq)
    rcases h with h | h | h
    · exact hne (J.apart c c' hc hc' hra q hq h.symm).1
    · exact a4 _ hc'.2.2 h
    · exact a3 (src_iff.1 (hsrc' h))
  · obtain ⟨b1, -, b3, b4⟩ := hr.slot hc.2.2 (hH b hq)
    exact blk b b1 hbq (b4 q hbq) ((hh b hq).2 _ hc'.2.2) fun h ↦ b3 _ hc'.2.2 (Ne.symm hne) (hH' b h)
  · exact hl (scratch_local hstk hc hq)
  · rcases h with h | h | h
    · exact (J.bytes c' q hc' h).2.2.2.2 _ hc.2.2 hq
    · exact E.cell_apart hc.2.2 hc'.2.2 hne hq h
    · exact E.cell_src hc.2.2 hq (hsrc' h)
  · exact blk b (hr.ghost.2.1 _ hc.2.2 b hq) hbq (hr.tok hc.2.2 ⟨b, hq, hbq⟩) (hr.ghost.2.2.1 _ hc.2.2 _ hc'.2.2 hne b hq)
      fun h ↦ (hh' b h).2 _ hc.2.2 hq

/-- **A segment of a claim leaves the scratches of the other workers.** -/
theorem Rep.cell_same (E : EntryOk D) (J : SlotShape D K R W Q n) (hr : Rep D U A K R W Q n M γ s) {c : Claim} {m0 : MachineData}
    {d' : DataMem} (hc : ClaimOf D.T D.job.tasks c) (hstk : rspOf m0 = D.stk c.worker) (hH : ∀ b ∈ K.H c.worker m0.dmem, b ∈ K.H c.worker M)
    (hsame : SameOutside M d' (fun q ↦ (jWr D U (K.Wr W m0) c m0 γ q ∧ ¬ D.Id q) ∨ γ.rt.own q ∨ (M.get? q).isNone))
    {w : Nat} (hwT : w < D.T) (hne : w ≠ c.worker) {q : BitVec 64} (hq : InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) :
    d'.get? q = M.get? q := by
  have hw := hc.2.2
  have hp := hr.plain (E.cell_src hwT hq) (E.cell_mapped hwT hq)
  refine hsame q ?_
  rintro (h6 | h6 | h6)
  · exact jWr_off hr hc hstk hH (E.cell_loc hwT hq) (E.cell_src hwT hq)
      (fun h ↦ (J.bytes c q hc (.inr h)).2.2.2.2 w hwT hq) (E.cell_apart hwT hw hne hq) h6.1
  · exact hp.2.1 h6
  · rw [← Option.not_isSome, hp.1] at h6; cases h6

/-- **A segment of a claim leaves what a claim of another worker needs while it waits.** -/
theorem Rep.same_other (E : EntryOk D) (J : SlotShape D K R W Q n) (hr : Rep D U A K R W Q n M γ s) {c : Claim} {m0 : MachineData}
    {d' : DataMem} (hc : ClaimOf D.T D.job.tasks c) (hstk : rspOf m0 = D.stk c.worker) (hh : Held D K c m0 γ)
    (hH : ∀ b ∈ K.H c.worker m0.dmem, b ∈ K.H c.worker M)
    (hsame : SameOutside M d' (fun q ↦ (jWr D U (K.Wr W m0) c m0 γ q ∧ ¬ D.Id q) ∨ γ.rt.own q ∨ (M.get? q).isNone))
    {c' : Claim} {m0' : MachineData} (hc' : ClaimOf D.T D.job.tasks c') (hne : c.worker ≠ c'.worker) (hra : RangesApart c c')
    (hH' : ∀ b ∈ K.H c'.worker m0'.dmem, b ∈ K.H c'.worker M) {q : BitVec 64}
    (hq : R c' q ∨ K.Wr W m0' c' q ∨ Scr D.tbs D.off c'.worker (γ.tok c'.worker) q) : d'.get? q = M.get? q := by
  have hw := hc.2.2
  have job : R c' q ∨ W c' q → d'.get? q = M.get? q := fun hq ↦ by
    obtain ⟨a1, a2, a3, -, a4⟩ := J.bytes c' q hc' hq
    have hp := hr.plain (fun h ↦ a3 (src_iff.1 h)) a2
    refine hsame q ?_
    rintro (h6 | h6 | h6)
    · exact jWr_off hr hc hstk hH a1 (fun h ↦ a3 (src_iff.1 h))
        (fun h7 ↦ hne (J.apart c c' hc hc' hra q h7 hq.symm).1) (a4 _ hw) h6.1
    · exact hp.2.1 h6
    · rw [← Option.not_isSome, hp.1] at h6; cases h6
  rcases hq with hq | (hq | ⟨b, hb', hq⟩) | hq | ⟨b, hb', hq⟩
  · exact job (.inl hq)
  · exact job (.inr hq)
  · -- The other worker's slot holds the block in this memory too.
    have h6 := hH' b hb'
    obtain ⟨b1, b2, b3, b4⟩ := hr.slot hc'.2.2 h6
    exact blk_same E J hr hc hstk hh hsame b1 b4 (b2 _ hw hne) (fun h ↦ b3 _ hw hne (hH b h)) hq
  · exact hr.cell_same E J hc hstk hH hsame hc'.2.2 (Ne.symm hne) hq
  · exact blk_same E J hr hc hstk hh hsame (hr.ghost.2.1 _ hc'.2.2 b hb') (fun p hp ↦ hr.tok hc'.2.2 ⟨b, hb', hp⟩)
      (hr.ghost.2.2.1 _ hc'.2.2 _ hw (Ne.symm hne) b hb') (fun h ↦ (hh b h).2 _ hc'.2.2 hb') hq

/-- **What the claims leave when all have returned.** -/
theorem Rep.final (E : EntryOk D) (J : SlotShape D K R W Q n) (hr : Rep D U A K R W Q n M γ s) {cs : List Claim}
    (hrest : ∀ w < D.T, AtRest D.tbs D.off γ M w) (hcell : ∀ q, D.Id q → M.get? q = D.mem.get? q) (ht : Tiles D.T D.first D.job.tasks cs)
    (hfin : ∀ c ∈ cs, ClaimOf D.T D.job.tasks c ∧ s.2 c = n c) (hran : ∀ c, s.2 c ≠ 0 → c ∈ cs) :
    ∃ gs, SlotsAt D K D.mem cs gs γ M ∧ LocalPost D U A W (Pinned cs gs Q) γ M := by
  obtain ⟨L, gs, h1, h2, h3, h3', h3'', h4, hK⟩ := hr.kept
  obtain ⟨lines', htok, h5, h6, h7, h8⟩ := end_runtime (m := D.ent) E.tls h1 hr.ghost hrest
  have done : ∀ x, s.2 x = n x → x ∈ cs := fun x hx ↦ hran x (by have := J.pos x; omega)
  refine ⟨gs, fun w hw ↦ ?_, cs, gs, lines', ht, fun c hc ↦ ?_, fun c _ c' _ hne ↦ h3' c c' hne, fun hu ↦ ⟨fun w hw ↦ ?_,
    (hr.unused hu).2⟩, h5, fun b hb h ↦ (h6 b hb h).imp (fun h ↦ ?_) id, h7, h8, hr.mono, fun q hq ↦ ?_⟩
  · obtain ⟨k1, ks, ⟨k2, k3⟩, k4⟩ := (hK w hw).2 fun x _ _ hxs ↦ (hfin x (hran x hxs)).2
    have e : ks = cs.filter (·.worker == w) := by
      refine sorted_ext k2 (ht.sorted.filter _) (fun x hx ↦ ((k3 x).1 hx).1.1) fun x ↦ (k3 x).trans ?_
      simp only [List.mem_filter, beq_iff_eq]
      refine ⟨fun ⟨_, a2, a3⟩ ↦ ⟨hran x a3, a2⟩, fun ⟨a1, a2⟩ ↦ ⟨(hfin x a1).1, a2, ?_⟩⟩
      have := J.pos x
      have := (hfin x a1).2
      omega
    refine ⟨e ▸ k4, fun b hb ↦ ?_⟩
    obtain ⟨c, hc, hbc⟩ := k1 b hb
    obtain ⟨x, -, hx, hbx⟩ := h3 b (h3'' c b hbc)
    have e' : x = c := Classical.byContradiction fun hne ↦ h3' x c hne b hbx hbc
    obtain ⟨a1, -, a3⟩ := h2 b (h3'' c b hbc)
    exact ⟨⟨c, e' ▸ done x hx, hc, hbc⟩, a1, fun q hq ↦ src_iff.1 (since_src h1 a1 a3 hq)⟩
  · refine ⟨⟨h4 c (hfin c hc).1 (hfin c hc).2, hc, rfl⟩, fun b hb ↦ ?_⟩
    obtain ⟨a1, a2, a3⟩ := h2 b (h3'' c b hb)
    exact ⟨a1, fun w hw ↦ htok w hw ▸ a2 w hw, a3⟩
  · have hs := (E.tls w hw).1
    have hs' := (h5.2.1 w hw).1
    have hsame := (hr.unused hu).2 w hw
    have e2 : (lines' w).2 = (D.lines w).2 := hs'.2.1.2.symm.trans (wordAt_congr hs.2.1 fun i hi ↦
      hsame _ (inRange_add (k := 8) (by unfold scratchCellBytes; omega) (by decide))).2
    have e1 : (lines' w).1.toNat = (D.lines w).1.toNat := hs'.2.2.1.2.symm.trans (wordAt_congr hs.2.2.1 fun i hi ↦
      hsame _ (inRange_add (k := 16) (by unfold scratchCellBytes; omega) (by decide))).2
    exact Prod.ext (BitVec.eq_of_toNat_eq e1) e2
  · obtain ⟨c, -, h9, h10⟩ := h3 b h
    exact List.mem_flatMap.2 ⟨c, done c h9, h10⟩
  · by_cases hc : D.Id q
    · exact hcell q hc
    · refine hr.same q ?_
      rintro ((h | h | h) | h | h | ⟨c, -, h9, h10⟩)
      · exact hq (.inl (.inl h))
      · exact hc h
      · exact hq (.inl (.inr h))
      · exact hq (.inr (.inl h))
      · exact hq (.inr (.inr (.inl h)))
      · exact hq (.inr (.inr (.inr ⟨c, hran c h9, h10⟩)))

/-- **Such a job realizes its count of segments.** -/
theorem codeSteps (E : EntryOk D) (J : SlotJob D U A K R W Q n B) :
    CodeSteps D A (fun c ↦ List.replicate (n c) tick) (fun _ ↦ 0) (fun _ ↦ True) (fun _ _ ↦ True) (SlotPost D U A K W Q)
      (Rep D U A K R W Q n)
      (fun c m0 _ γ _ _ q ↦ ClaimOf D.T D.job.tasks c ∧
        (R c q ∨ K.Wr W m0 c q ∨ Scr D.tbs D.off c.worker (γ.tok c.worker) q))
      (fun c m0 _ γ _ ↦ jRd D U R (K.Wr W m0) c m0 γ) (fun c m0 _ γ _ ↦ jWr D U (K.Wr W m0) c m0 γ)
      (fun c ↦ List.replicate (n c) [tick]) (At D U A K R W Q n B) (fun _ _ _ ↦ False)
      (fun c _ _ s ↦ ClaimOf D.T D.job.tasks c ∧ s.2 c = n c) (fun _ _ _ _ ↦ True) := by
  constructor
  case init =>
    have hg : GhostOk D.rt D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ D.mem := by
      refine ⟨E.rt, fun w hw b hb ↦ ?_, fun w hw w' hw' hne b hb hb' ↦ ?_, fun _ h ↦ h.elim⟩
      · obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
        exact (E.tls w hw).2.1 h
      · obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
        obtain ⟨e, -⟩ := mem_lineTok.1 hb'
        have h0 : InRange (lineBlock (D.lines w)).1 (lineBlock (D.lines w)).2 (lineBlock (D.lines w)).1 := by
          simp [InRange, lineBlock, lineBytes]; omega
        exact (E.tls w hw).2.2.1 w' hw' hne _ (.inr h0) (.inr (e ▸ h0))
    refine ⟨hg, fun q hq ↦ (E.loc q hq).2, fun _ h ↦ h.elim, fun _ _ ↦ rfl, fun _ _ h ↦ h, fun _ ↦ ⟨fun _ _ _ h ↦ h, fun _ _ _ _ ↦ rfl⟩, [], fun _ ↦ [],
      Since.refl _ _ _, ?_, ?_, fun _ _ _ _ hb ↦ (nomatch hb), fun _ _ hb ↦ (nomatch hb), ?_, ?_⟩
    · intro b hb; cases hb
    · intro b hb; cases hb
    · intro c _ hn
      have := J.pos c
      exact absurd hn.symm (by show n c ≠ 0; omega)
    · intro w hw
      obtain ⟨h1, h2⟩ := J.init w hw
      rw [h1]
      exact ⟨fun _ hb ↦ (nomatch hb), fun _ ↦ ⟨fun _ hb ↦ (nomatch hb), [], ⟨.nil, fun x ↦ ⟨fun hx ↦ (nomatch hx), fun hx ↦
        absurd rfl hx.2.2⟩⟩, h2⟩⟩
  case ghost => exact fun M γ s h ↦ ⟨h.ghost, h.local_⟩
  case pool => exact fun M M' γ s h hv ↦ h.view E J.toSlotShape hv
  case flat => intro c; simp
  case start =>
    intro c m0 γ s hc _ hcp hstk hid hrep ⟨line, h1, h2⟩ hs _ _ hap
    obtain ⟨L, gs, -, k2, -, -, k3, -, k4⟩ := hrep.kept
    obtain ⟨k5, ks, ⟨k6, k7⟩, k8⟩ := (k4 _ hc.2.2).2 fun x _ hxw hxs ↦ ((hap x hxs).2 hxw).2
    refine ⟨rfl, hc, Nat.zero_le _, hs, hstk, fun c' h ↦ .inr (.inr (hap c' h).1), fun b hb ↦ ?_, ⟨ks, ⟨k6, fun x ↦ (k7 x).trans ?_, fun x hx ↦ ?_⟩, k8⟩,
      J.start c m0 _ hc hcp hstk hid (fun q hq ↦ ?_) hrep.keptOff ⟨line, h1, h2⟩ ⟨ks, k8⟩, hrep⟩
    · obtain ⟨x, -, hx⟩ := k5 b hb
      obtain ⟨a1, a2, -⟩ := k2 b (k3 x b hx)
      exact ⟨a1, a2⟩
    · exact ⟨fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, fun e ↦ a3 (by rw [e]; exact hs), a3⟩, fun ⟨a1, a2, _, a3⟩ ↦ ⟨a1, a2, a3⟩⟩
    · obtain ⟨-, a2, a3⟩ := (k7 x).1 hx
      exact ⟨((hap x a3).2 a2).2, (hap x a3).1⟩
    · obtain ⟨hq, hv⟩ := hq
      obtain ⟨a1, -, a3, -, a4⟩ := J.bytes c q hc hq
      refine hrep.same q ?_
      rintro (h3 | h3 | ⟨w, hw, h3⟩ | ⟨c', h3, h4, h5⟩)
      · exact a1 h3
      · exact a3 h3
      · exact a4 w hw h3
      · obtain ⟨h6, h7⟩ := J.apart c' c h3 hc (.inl (hap c' h4).1) q h5 hq.symm
        exact hv (h6 ▸ h7)
  case rep => exact fun c m0 i γ on st s h ↦ h.2.2.2.2.2.2.2.2.2
  case foot =>
    rintro c m0 i γ on st s q ⟨-, hc, -, -, hstk, -, hh, -, hb, hr⟩ hq
    exact hr.foot E J.toSlotShape hc hstk hh (J.hold c m0 i _ st hc hb).1 hq
  case seg =>
    rintro c m0 i γ on st s held hi ⟨rfl, hc, -, hsi, hstk, hap, hh, ⟨ks, hks, hI⟩, hb, hr⟩ - -
    have hi' : i < n c := by simpa using hi
    have hw := hc.2.2
    have hH := (J.hold c m0 i _ st hc hb).1
    rw [getD_rep hi']
    refine Eventually.monoR (J.walk c m0 i γ st hc hi' hb hr.ghost hstk (fun q hm hn ↦
      let hp := hr.plain (fun h ↦ hn (src_iff.1 h)) hm
      ⟨hp.1, hp.2.1, hp.2.2.1⟩) (fun q hq ↦ src_iff.1 (hr.tok hw hq))
      (let ⟨_, _, hk, _⟩ := hr.kept; fun b hb hn q hq ↦ src_iff.1 (hk.born b hb hn q hq))
      (let ⟨_, _, hk, _⟩ := hr.kept; hk.tls) (fun hu ↦ (hr.unused hu).1 _ hw) (fun b hb ↦ ⟨(hh b hb).1, (hh b hb).2 _ hw⟩)
      (let ⟨_, _, hk, _⟩ := hr.kept; hk.hole)) fun st₁ hs₁ ↦ hs₁.imp id fun hs₁ ↦ ?_
    refine segEnd_of (fun fr st' hG ↦ ?_) hs₁
    obtain ⟨γ', bs, k1, k2, k3, k4, k4', ka, k5, k6, k7, k8, k9, k10⟩ := hG
    have hrep := hr.step E J.toSlotShape hc hi' hsi hstk hap hh hH (J.hold c m0 (i + 1) _ st' hc k1).2 ⟨ks, hks, hI⟩ k2 k3 k4' ka k5 k6 k7 k8 k9 k10
    refine ⟨γ', ⟨rfl, hc, hi', by rw [run_tick, ite_eq_left rfl, hsi], hstk, fun c' h ↦ ?_, hh.step hw k3,
      ⟨ks, hks.congr fun x _ hx ↦ by rw [run_tick, ite_eq_right hx], hI⟩, k1, hrep⟩, k3, trivial, k4, ka,
      fun w hwT hne ⟨line, h1, h2⟩ ↦ ⟨line, ?_, by rw [k3.2.1 w hne]; exact h2⟩, fun c' hra q _ hq ↦ ?_⟩
    · by_cases e : c' = c
      · exact .inl e
      · rw [run_tick, ite_eq_right e] at h; exact hap c' h
    · exact scratchAt_congr h1 (fun q hq ↦ hr.cell_same E J.toSlotShape hc hstk hH k9 hwT hne hq) (mapped_line (γ := γ') (by rw [k3.2.1 w hne]; exact h2)
        fun b hb ↦ (k2.1.2.1.2.2 b (k2.2.1 w hwT b hb)).1)
    · obtain ⟨hne, m0', _, _, st₂, ⟨-, -, -, -, -, -, -, -, hb₂, -⟩, hv, hc', hq⟩ := hq.resolve_right id
      refine hr.same_other E J.toSlotShape hc hstk hh hH k9 hc' hne hra (fun b hb' ↦ ?_) hq
      -- The other worker's slot holds the block in this memory too.
      have h6 := (J.hold _ _ _ _ _ hc' hb₂).1 b hb'
      rwa [J.blocks c'.worker _ _ fun p hp ↦ hv p (J.slot _ p hc'.2.2 hp).1] at h6
  case excl =>
    rintro c c' m0 m0' i i' γ on on' st st' s q ⟨hne, hra⟩ ⟨-, hc, -, -, hstk, -, hh, -, hb, hr⟩ ⟨-, hc', -, -, hstk', -, hh', -, hb', -⟩ hv hq hl
    have hH' : ∀ b ∈ K.H c'.worker m0'.dmem, b ∈ K.H c'.worker st.data.dmem := fun b h ↦ by
      have h6 := (J.hold _ _ _ _ _ hc' hb').1 b h
      rwa [J.blocks c'.worker _ _ fun p hp ↦ hv p (J.slot _ p hc'.2.2 hp).1] at h6
    have key := hr.apart E J.toSlotShape hne hra hc hc' hstk hstk' hh hh' (J.hold _ _ _ _ _ hc hb).1 hH' hq hl
    exact ⟨key, fun h ↦ key (.inr (.inr h))⟩
  case held => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ ↦ nomatch h.1
  case keep =>
    intro c c' m0 i γ γ' on st s s' q _ _ _ ht
    unfold jRd jWr
    rw [ht]
    exact ⟨id, id⟩
  case stable =>
    rintro c c' m0 i γ γ' on st s s' M' ⟨hon, hc, hi, hsi, hstk, hap, hh, ⟨ks, hks, hI⟩, hb, hr⟩ ⟨hc', hra, j, rfl⟩ _ _
      hne hrep hgs _ hsame
    have ht : γ'.tok c.worker = γ.tok c.worker := hgs.2.1 _ hne
    have hcc := ne_of_apart hc.1 hc'.1 hra
    have hrun : ∀ x, x ≠ c' → (runSteps (((List.replicate (n c') [tick]).getD j []).map (liftStep c')) s).2 x = s.2 x := by
      intro x hx
      exact runLift_other hx _ s
    have hh' := hh.step hc'.2.2 hgs
    refine ⟨hon, hc, hi, (hrun c hcc).trans hsi, hstk, fun x hx ↦ ?_, hh',
      ⟨ks, hks.congr fun x hx _ ↦ hrun x fun e ↦ hne (hx.symm.trans (congrArg Claim.worker e)), hI⟩, ?_, hrep⟩
    · by_cases e : x = c'
      · exact .inr (e ▸ hra)
      · exact hap x (by rwa [hrun x e] at hx)
    · rw [ht]
      refine J.stable c m0 i _ st M' hc hb (fun b hb ↦ ?_) hrep.keptOff fun q hq ↦ hsame q (hq.imp id fun h ↦ ⟨hc, h⟩)
      exact (hrep.ghost.1.2.1.2.2 b (hb.elim (fun hb ↦ hrep.ghost.2.1 _ hc.2.2 b (ht ▸ hb)) fun hb ↦ (hh' b hb).1)).1
  case done =>
    rintro c m0 γ on st s ⟨hon, hc, -, hsi, -, -, -, -, hb, -⟩
    rw [List.length_replicate] at hb hsi
    obtain ⟨h1, h2, h3, h4, h5⟩ := J.done c m0 _ st hc hb
    exact ⟨⟨hon, h1, h2, h3, h4, h5⟩, hc, hsi⟩
  case finView => exact fun c M M' γ s _ h _ ↦ h
  case finStable =>
    rintro c c' γ γ' M M' s s' ⟨hc, h1⟩ _ ⟨hc', hra, j, rfl⟩ _ _ _ _
    exact ⟨hc, (runLift_other (ne_of_apart hc.1 hc'.1 hra) _ s).trans h1⟩
  case final => exact fun M γ s cs hr hrest hcell ht hfin hran _ ↦
    let ⟨gs, h⟩ := hr.final E J.toSlotShape hrest hcell ht hfin hran
    ⟨cs, gs, ht, h⟩

/-- **A job whose claims share nothing but their worker's slot is safe on the machine**, with `SlotPost` at its END. -/
theorem safe (E : EntryOk D) (J : SlotJob D U A K R W Q n B) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), Safe D (SlotPost D U A K W Q) Inv fp := by
  exact (codeSteps E J).safe (Pre := fun _ ↦ True)
    ⟨fun _ ↦ True, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩
    trivial (fun _ _ _ ↦ trivial) fun w hw ↦ ⟨D.lines w, (E.tls w hw).1, rfl⟩

end

end SlotJob

namespace LocalJob

variable [Host] {D : Disp} {U A : Prop} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
  {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}

/-- A `LocalJob` is a `SlotJob` without slots. -/
theorem toSlot (J : LocalJob D U A R W Q n B) : SlotJob D U A .none R W Q n B where
  pos := J.pos
  apart c c' hc hc' hra q hq h := (h.elim (J.apart c c' hc hc' hra q hq).1 (J.apart c c' hc hc' hra q hq).2).elim
  mine _ _ _ _ _ _ h := False.elim h
  bytes := J.bytes
  slot _ _ _ h := False.elim h
  fixed := J.fixed
  frame c bs d d' hc hq h := J.frame c bs d d' hc hq fun q hq' ↦ h q (by
    rcases hq' with h | h | ⟨b, hb, h⟩
    · exact .inl ⟨.inl h, id⟩
    · exact .inl ⟨.inr h, id⟩
    · exact .inr ⟨b, hb, List.not_mem_nil, h⟩)
  blocks _ _ _ _ := rfl
  keep _ _ _ _ _ _ := trivial
  init _ _ := ⟨rfl, trivial⟩
  start c m0 tk hc hcp hstk hid hag hk hl _ := J.start c m0 tk hc hcp hstk hid (fun q hq ↦ hag q ⟨hq, id⟩) hk hl
  hold _ _ _ _ _ _ _ := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ _ h ↦ absurd h List.not_mem_nil⟩
  stable c m0 i tk st M' hc hb hm hk hag := J.stable c m0 i tk st M' hc hb (fun b hb ↦ hm b (.inl hb)) hk fun q hq ↦
    hag q (hq.imp id (Or.imp id (Or.imp .inl id)))
  walk c m0 i γ st hc hi hb hg hstk hp ht hn hs hu _ hh := by
    rw [Slots.wr_none, Slots.done_none]
    exact J.walk c m0 i γ st hc hi hb hg hstk hp ht hn hs hu hh
  done := J.done

/-- **A job whose claims share nothing that one of them writes is safe on the machine**, with `LocalPost` at its END. -/
theorem safe (E : EntryOk D) (J : LocalJob D U A R W Q n B) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), Safe D (LocalPost D U A W Q) Inv fp := by
  obtain ⟨X, Inv, fp, h⟩ := J.toSlot.safe E
  exact ⟨X, Inv, fp, h.post_mono fun _ _ ⟨_, _, _, _, h⟩ ↦ h.mono fun _ _ h ↦ h.1⟩

end LocalJob

end

end ProverAsm.Runtime
