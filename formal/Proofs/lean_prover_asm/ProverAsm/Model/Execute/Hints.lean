module

public import ProverAsm.Model.Execute.SimE
public import ProverAsm.Model.Execute.HintArith
import Mathlib.Tactic.SplitIfs

/-!
# The executor's model against the statement: the hints

`runHint_simE`: a hint of the model (`runHint`, `execute.rs:1004-1211`) against the statement's
(`Exec.runHint`), every arm but `print`, which has no statement counterpart. Under `StRelG`, the
two fail alike, with faults of the same code (`SimE`), or both succeed in related states;
`runHint_sim'` and `runHint_sim` forget the faults.

The arms agree step by step: the cell and run checks are the same comparisons (`cellAt_sim`,
`runAt_sim`), the logarithms are `dlogBelow` on both sides (`gLogOr_sim`), the writes are the
same `put`s (`put_simE`, `putFold_sim`), the stream pops are the same entries
(`popStream_sim`), and the values written are equal by `ProverAsm.Model.Execute.HintArith`'s
arithmetic (`wordBit_eq`, `window_eq`).

`runHint_frame`: a hint keeps the `pc`, the frame, the step count and the unwritten reads, and
does not lower `next_free`.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-! ## The hints' bits -/

/-- `word_bit` is bit `j` of `wordNat`. -/
theorem wordBit_eq (v : E) (j : Nat) : wordBit v j = ((Exec.wordNat v).testBit j).toNat :=
  limbBit_eq v j

/-- The word `bit_decompose` writes for bit `j` is the statement's. -/
theorem wordOf_wordBit (v : E) (j : Nat) :
    wordOf (wordBit v j) = Exec.bitWord ((Exec.wordNat v).testBit j) := by
  rw [wordOf, wordBit_eq, ofK_ofLane_toNat]

/-- The word `hint_decompose_bits_exponent` writes for bit `j` is the statement's. -/
theorem wordOf_and_one (n j : Nat) : wordOf (n >>> j &&& 1) = Exec.bitWord (n.testBit j) := by
  rw [wordOf, shiftRight_and_one, ofK_ofLane_toNat]

/-- `windows_exp`'s window `i` is the statement's. -/
theorem window_eq (v : E) (start width i : Nat) :
    window v start width i = (Exec.wordNat v >>> (start + i * width)) % 2 ^ width := by
  rw [window, ← windowFold_eq]
  simp only [wordBit_eq, shiftRight_mod_two]

/-! ## `Sim` without bad states -/

section Sim

variable {ε ε' α β γ δ : Type}

/-- `Sim` where the Rust's success is never in a bad state: the two fail together. -/
abbrev Sim' (R : α → β → Prop) (re : Except ε α) (se : Except ε' β) : Prop :=
  Sim (fun _ ↦ False) R re se

/-- A weaker bad state and relation. -/
theorem Sim.mono {bad bad' : α → Prop} {R R' : α → β → Prop} {re : Except ε α}
    {se : Except ε' β} (h : Sim bad R re se) (hb : ∀ x, bad x → bad' x)
    (hR : ∀ x y, R x y → R' x y) : Sim bad' R' re se := by
  unfold Sim at *
  split at h
  · obtain ⟨x, hx, hr⟩ := h; exact ⟨x, hx, hR _ _ hr⟩
  · obtain h | ⟨x, hx, hb'⟩ := h
    · exact .inl h
    · exact .inr ⟨x, hx, hb _ hb'⟩

/-- Two successes, related. -/
theorem sim_pure {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    Sim' R (pure a : Except ε α) (pure b : Except ε' β) := ⟨a, rfl, h⟩

/-- Two failures. -/
theorem sim_throw {R : α → β → Prop} (e : ε) (e' : ε') :
    Sim' R (throw e : Except ε α) (throw e' : Except ε' β) := .inl ⟨e, rfl⟩

/-- The Rust fails where the statement does. -/
theorem sim_of_error {R : α → β → Prop} {re : Except ε α} {se : Except ε' β}
    (hre : ∃ e, re = .error e) (hse : ∃ e, se = .error e) : Sim' R re se := by
  obtain ⟨e, rfl⟩ := hse
  exact .inl hre

/-- Bind past related results. -/
theorem sim_bind {R : α → β → Prop} {S : γ → δ → Prop} {re : Except ε α} {se : Except ε' β}
    {f : α → Except ε γ} {f' : β → Except ε' δ} (h : Sim' R re se)
    (hf : ∀ a b, R a b → Sim' S (f a) (f' b)) : Sim' S (re >>= f) (se >>= f') := by
  cases se with
  | error e =>
    obtain ⟨e, rfl⟩ | ⟨_, _, ⟨⟩⟩ := h
    exact .inl ⟨e, rfl⟩
  | ok b =>
    obtain ⟨a, rfl, hab⟩ := h
    exact hf a b hab

/-- Bind past two results equal on success. -/
theorem sim_bind_eq {S : γ → δ → Prop} {re : Except ε α} {se : Except ε' α}
    {f : α → Except ε γ} {f' : α → Except ε' δ} (h : Sim' Eq re se)
    (hf : ∀ a, Sim' S (f a) (f' a)) : Sim' S (re >>= f) (se >>= f') :=
  sim_bind h fun a _ hab ↦ hab ▸ hf a

end Sim

/-! ## The checks -/

/-- The run checks agree. -/
theorem runAt_sim {b b' : Nat} (hb : b = b') (o len : Nat) :
    SimE' Eq (runAt b o len) (Exec.runAt b' o len) := by
  subst hb
  unfold runAt Exec.runAt maxCells Exec.maxCells
  split_ifs
  · exact simG_pure rfl
  · exact simE_throw rfl

/-- The cell checks agree, and the cell lies below `maxCells`. -/
theorem cellAt_sim {b b' : Nat} (hb : b = b') (o : Nat) :
    SimE' (fun c c' ↦ c = c' ∧ c < maxCells) (cellAt b o) (Exec.cellAt b' o) := by
  subst hb
  unfold cellAt runAt Exec.cellAt maxCells Exec.maxCells
  split_ifs with h h' h'
  · exact simG_pure ⟨rfl, by omega⟩
  · omega
  · omega
  · exact simE_throw rfl

/-- The checks that a word lies in `K` agree. -/
theorem inK_sim (what : String) (v : E) : SimE' Eq (inK v) (Exec.inK what v) := by
  unfold inK Exec.inK IsInK
  simp only [E.limb, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  split_ifs
  · exact simG_pure rfl
  · exact simE_throw rfl

/-- `windows_exp`'s run, of `pos + count` cells saturated at `2^32 - 1`, starts where one of
`pos + count` does: past `maxCells`, both fail. -/
theorem runAt_min (b o n : Nat) : runAt b o (min n (2 ^ 32 - 1)) = runAt b o n := by
  unfold runAt maxCells
  split_ifs <;> first | rfl | omega

/-! ## The memory -/

variable {T : Type}

/-- `MemRel` does not look at the g-power table. -/
theorem MemRel.setG {m : Mem T} {sm : Exec.Mem} (h : MemRel m sm) (t : T) :
    MemRel { m with g := t } sm :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩

variable {names : Array String} {C : Exec.Ctx}

/-- The writes from a list, one `put` per element, fail together or keep `MemRel`. -/
theorem putFold_sim {ι : Type} (H : MemFacts T) (p : ι → Nat) (q : ι → E) :
    ∀ (l : List ι) {m : Mem T} {sm : Exec.Mem}, MemRel m sm →
      SimE' (fun m' sm' ↦ MemRel m' sm' ∧ m'.g = m.g)
        (l.foldlM (fun m x ↦ m.put (p x) (q x)) m) (l.foldlM (fun sm x ↦ sm.put (p x) (q x)) sm)
  | [], _, _, h => simG_pure ⟨h, rfl⟩
  | x :: l, m, sm, h => by
    simp only [List.foldlM_cons]
    refine simG_bind' (put_simE H h) fun m' sm' ⟨h', hg⟩ ↦ ?_
    exact (putFold_sim H p q l h').mono (fun _ h ↦ h) fun _ _ ⟨h, hg'⟩ ↦ ⟨h, hg' ▸ hg ▸ rfl⟩

/-- A run of writes (`putRun`). -/
theorem putRun_sim (H : MemFacts T) {m : Mem T} {sm : Exec.Mem} (h : MemRel m sm) (b : Nat)
    (vs : List E) :
    SimE' (fun m' sm' ↦ MemRel m' sm' ∧ m'.g = m.g) (putRun m b vs) (Exec.putRun b vs sm) := by
  unfold putRun Exec.putRun
  exact putFold_sim H (fun x : E × Nat ↦ b + x.2) (fun x ↦ x.1) vs.zipIdx h

/-- The writes of `f j` to `b + j` for `j < n` (`putEach`), the statement's run of the same
words. -/
theorem putEach_sim (H : MemFacts T) {m : Mem T} {sm : Exec.Mem} (h : MemRel m sm) (b n : Nat)
    (f : Nat → E) :
    SimE' (fun m' sm' ↦ MemRel m' sm' ∧ m'.g = m.g) (putEach m b n f)
      (Exec.putRun b ((List.range n).map f) sm) := by
  have hz : ((List.range n).map f).zipIdx = (List.range n).map fun j ↦ (f j, j) := by
    apply List.ext_getElem <;> simp
  unfold putEach Exec.putRun
  rw [hz, List.foldlM_map]
  exact putFold_sim H (fun j ↦ b + j) f _ h

/-- `ensure` keeps the g-power table. -/
@[simp] theorem Mem.ensure_g (m : Mem T) (c : Nat) : (m.ensure c).g = m.g := by
  unfold Mem.ensure Mem.grow Mem.reserve; split <;> rfl

/-! ## The state -/

variable [GPowTable T] [LawfulGPowTable T] {m : Mem T} {r : Run} {s : Exec.St}

/-- Cells index the g-power table. -/
theorem maxCells_le_maxIndex : maxCells ≤ maxIndex := Nat.pow_le_pow_right (by decide) (by decide)

/-- The statement's logarithms below `maxCells` are within `Dlog.log_fst`'s bound. -/
theorem exec_maxCells_le : Exec.maxCells ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by decide)

/-- A change of the memory alone (`St.withMem`), by writes that keep the table. -/
theorem withMem_sim (h : StRelG names C m r s) {re : Except Fault (Mem T)}
    {f : Exec.Mem → Except Exec.Fault Exec.Mem}
    (hm : SimE' (fun m' sm' ↦ MemRel m' sm' ∧ m'.g = m.g) re (f s.mem)) :
    SimE' (fun x s' ↦ StRelG names C x.1 x.2 s') (do let m' ← re; pure (m', r)) (s.withMem f) := by
  unfold Exec.St.withMem
  exact simG_bind' hm fun m' sm' ⟨hm', hg⟩ ↦ simG_pure ⟨{ h.1 with mem := hm' }, hg ▸ h.2⟩

/-- A change of the tables alone. -/
theorem StRelG.setTables (h : StRelG names C m r s) {d : Exec.Dlog} (hd : Dlog.Good d) {t : T}
    (ht : LawfulGPowTable.Inv t) : StRelG names C { m with g := t } r { s with dl := d } :=
  ⟨⟨h.1.mem.setG t, hd, h.1.pc, h.1.fp, h.1.nextFree, h.1.steps, h.1.streams, h.1.fpLt,
    h.1.nextFreeLe⟩, ht⟩

/-- The logarithms below `maxCells` agree: both are `dlogBelow`. -/
theorem gLogOr_sim (hg : GInj) (h : StRelG names C m r s) (x : K) (f : Fault) (f' : Exec.Fault)
    (hf : specCode f' = some f.code) :
    SimE' (fun (a : Nat × Mem T) (b : Nat × Exec.St) ↦ a.1 = b.1 ∧ StRelG names C a.2 r b.2)
      (m.gLogOr x maxCells f) (s.logOr x Exec.maxCells f') := by
  have e : (m.gLogBelow x maxCells).1 = (s.log x Exec.maxCells).1 := by
    rw [Mem.gLogBelow_fst h.2 maxCells_le_maxIndex, St.log_fst hg h.1.dl exec_maxCells_le]
    rfl
  have hr : StRelG names C (m.gLogBelow x maxCells).2 r (s.log x Exec.maxCells).2 := by
    rw [Mem.gLogBelow_snd, St.log_snd]
    exact h.setTables (Dlog.good_log h.1.dl exec_maxCells_le)
      (LawfulGPowTable.inv_logBelow h.2 maxCells_le_maxIndex)
  unfold Mem.gLogOr Exec.St.logOr
  revert e hr
  generalize m.gLogBelow x maxCells = p
  generalize s.log x Exec.maxCells = q
  obtain ⟨k, m'⟩ := p
  obtain ⟨k', s'⟩ := q
  rintro (rfl : k = k') hr
  cases k
  · exact simE_throw hf
  · exact simG_pure ⟨rfl, hr⟩

/-- A heap run's base: the logarithm of the same pointer. -/
theorem heapBase_sim (hg : GInj) (H : MemFacts T) (h : StRelG names C m r s) (c : Nat)
    (what : String) :
    SimE' (fun (a : Nat × Mem T) (b : Nat × Exec.St) ↦ a.1 = b.1 ∧ StRelG names C a.2 r b.2)
      (heapBase m c) (Exec.heapBase s c what) := by
  unfold heapBase Exec.heapBase
  rw [H.word h.1.mem]
  exact simG_bind_eq (inK_sim _ _) fun p ↦ gLogOr_sim hg h p _ _ rfl

/-- Where a hint's run starts. -/
theorem bitsBase_sim (hg : GInj) (H : MemFacts T) (h : StRelG names C m r s) (d : Exec.BitsDest)
    (len : Nat) (what : String) :
    SimE' (fun (a : Nat × Mem T) (b : Nat × Exec.St) ↦ a.1 = b.1 ∧ StRelG names C a.2 r b.2)
      (bitsBase m r.fp d len) (Exec.bitsBase s d len what) := by
  unfold bitsBase Exec.bitsBase
  rw [h.1.fp]
  cases d with
  | stack base => exact simG_bind_eq (runAt_sim rfl _ _) fun b ↦ simG_pure ⟨rfl, h⟩
  | heap ptr =>
    refine simG_bind' (cellAt_sim rfl _) ?_
    rintro c _ ⟨rfl, -⟩
    refine simG_bind' (heapBase_sim hg H h c what) ?_
    rintro ⟨b, m'⟩ ⟨b', s'⟩ ⟨(rfl : b = b'), h'⟩
    exact simG_bind_eq (runAt_sim rfl _ _) fun x ↦ simG_pure ⟨rfl, h'⟩

/-- An allocation. -/
theorem allocate_sim (H : MemFacts T) (h : StRelG names C m r s) (ptr size : Nat) :
    SimE' (fun x s' ↦ StRelG names C x.1 x.2 s') (allocate m r ptr size) (Exec.allocate s ptr size) := by
  obtain ⟨pc, fp, nf, steps, streams, bc⟩ := r
  obtain ⟨sm, dl, spc, sfp, snf, cur, ssteps⟩ := s
  obtain ⟨⟨hm, hdl, rfl, rfl, rfl, rfl, hstr, hfp, hnf⟩, hinv⟩ := h
  unfold allocate Exec.allocate
  dsimp only
  refine simG_bind' (cellAt_sim rfl _) ?_
  rintro cell _ ⟨rfl, -⟩
  by_cases hle : nf + size ≤ maxCells
  · have hrun : runAt nf size 0 = pure (nf + size) := by simp [runAt, hle]
    have hlt : ¬ Exec.maxCells < nf + size := by unfold Exec.maxCells; unfold maxCells at hle; omega
    simp only [hrun, hlt, ↓reduceIte, pure_bind]
    dsimp only at hm hdl hstr hfp hnf
    have hnf' : nf + size < maxIndex := Nat.lt_of_le_of_lt hle (by decide)
    have hb : nf < maxIndex := by omega
    -- The table after `grow_to` and `note`, which `ensure` keeps, gives `g^base`.
    have hinv' : LawfulGPowTable.Inv (GPowTable.note (GPowTable.growTo m.g (nf + size)) nf) :=
      LawfulGPowTable.inv_note (LawfulGPowTable.inv_growTo hinv hnf') hb
    have hpow : GPowTable.pow (GPowTable.note (GPowTable.growTo m.g (nf + size)) nf) nf = g ^ nf :=
      LawfulGPowTable.pow_note (LawfulGPowTable.inv_growTo hinv hnf') hb
    have hM0 : MemRel ((m.gGrow (nf + size)).gNote nf) sm := (hm.setG _).setG _
    have hM : MemRel (if nf < nf + size then ((m.gGrow (nf + size)).gNote nf).ensure (nf + size - 1)
        else (m.gGrow (nf + size)).gNote nf) (if nf < nf + size then sm.ensure (nf + size - 1) else sm) := by
      split
      · exact H.ensure hM0
      · exact hM0
    have hMg : (if nf < nf + size then ((m.gGrow (nf + size)).gNote nf).ensure (nf + size - 1)
        else (m.gGrow (nf + size)).gNote nf).g = GPowTable.note (GPowTable.growTo m.g (nf + size)) nf := by
      split <;> simp [Mem.gGrow, Mem.gNote]
    rw [Mem.gPow, hMg, hpow]
    unfold Exec.St.withMem
    simp only [bind_assoc, pure_bind]
    refine simG_bind' (put_simE H hM) fun m' sm' ⟨hm', hg'⟩ ↦ simG_pure ⟨⟨hm', ?_, rfl, rfl, rfl, rfl, hstr, hfp, hle⟩, hg' ▸ hMg ▸ hinv'⟩
    exact Dlog.good_note (Dlog.good_grow hdl (by unfold maxCells at hle; omega)) (by unfold maxCells at hle; omega)
  · have hrun : runAt nf size 0 = throw .outOfMemory := by simp [runAt, hle]
    have hlt : Exec.maxCells < nf + size := by unfold Exec.maxCells; unfold maxCells at hle; omega
    simp only [hrun, hlt, ↓reduceIte]
    exact simG_error ⟨_, rfl, .inr rfl⟩

/-- Distinct streams have distinct names. -/
theorem names_inj (hn : names.toList.Nodup) {i j : Nat} {n : String} (hi : names[i]? = some n)
    (hj : names[j]? = some n) : i = j := by
  rw [← Array.getElem?_toList, List.getElem?_eq_some_iff] at hi hj
  obtain ⟨hi, hi'⟩ := hi
  obtain ⟨hj, hj'⟩ := hj
  exact (hn.getElem_inj_iff).1 (hi'.trans hj'.symm)

/-- A stream's pop: the same entry, the cursor advanced on both sides. -/
theorem popStream_sim (hn : names.toList.Nodup) (h : StRelG names C m r s) {sid : Nat}
    {n : String} (hname : names[sid]? = some n) (len : Nat) :
    SimE' (fun (a : List E × Array Stream) (b : List E × Exec.St) ↦
        a.1 = b.1 ∧ StRelG names C m { r with streams := a.2 } b.2)
      (popStream r.streams sid len) (Exec.pop C s n len) := by
  unfold popStream Exec.pop Stream.pop
  rw [h.1.streams sid n hname]
  dsimp only
  cases hc : C.streams[n]? with
  | none => exact simG_error ⟨_, rfl, .inr rfl⟩
  | some entries =>
    dsimp only
    cases he : entries[s.cursor.getD n 0]? with
    | none => exact simG_error ⟨_, rfl, .inr rfl⟩
    | some e =>
      dsimp only
      by_cases hl : e.length = len
      · simp only [hl, ne_eq, not_true_eq_false, ↓reduceIte, pure_bind]
        refine simG_pure ⟨rfl, { h.1 with streams := ?_ }, h.2⟩
        have hlt : sid < r.streams.size := (Array.getElem?_eq_some_iff.1 (h.1.streams sid n hname)).1
        intro sid' n' hn'
        by_cases hs : sid' = sid
        · subst hs
          obtain rfl : n' = n := Option.some.inj (hn'.symm.trans hname)
          simp [Array.set!_eq_setIfInBounds, hlt, hc]
        · have hne : n ≠ n' := fun e ↦ hs (names_inj hn hn' (e ▸ hname))
          simp [Array.set!_eq_setIfInBounds, Std.HashMap.getD_insert, hne, Ne.symm hs, h.1.streams sid' n' hn']
      · simp only [hl, ne_eq, not_false_eq_true, ↓reduceIte]
        exact simG_error ⟨_, rfl, .inr rfl⟩

/-! ## The hints -/

/-- `expOf` followed by `f`, its match inlined as the model writes it. -/
theorem expOf_bind {α : Type} (what : String) (v : E) (nbits : Nat) (f : Nat → Except Exec.Fault α) :
    Exec.expOf what v nbits >>= f = Exec.inK what v >>= fun x ↦
      match Exec.boundedDlog x nbits with
      | some n => f n
      | none => throw (.notAGPower what x) := by
  unfold Exec.expOf
  rw [bind_assoc]
  congr 1
  funext x
  cases Exec.boundedDlog x nbits <;> rfl

omit [LawfulGPowTable T] in
/-- `windows_exp`'s run length saturated at `2^32 - 1` starts where `pos + count` does. -/
theorem bitsBase_min (fp : Nat) (d : Exec.BitsDest) (n : Nat) :
    bitsBase m fp d (min n (2 ^ 32 - 1)) = bitsBase m fp d n := by
  unfold bitsBase
  cases d <;> simp only [runAt_min]

/-- A hint of the model against the statement's, failing alike. -/
theorem runHint_simE (hg : GInj) (H : MemFacts T) (hn : names.toList.Nodup) {h : RHint}
    {sid : Nat} {h' : Exec.Hint} (hh : HintRel names h sid h') (hs : StRelG names C m r s) :
    SimE' (fun x s' ↦ StRelG names C x.1 x.2 s') (runHint m r h sid) (Exec.runHint C s h') := by
  have hfp : r.fp = s.fp := hs.1.fp
  have hword : ∀ c, m.word c = s.mem.peek c := fun c ↦ H.word hs.1.mem
  cases hh with
  | frameAddress o =>
    simp only [runHint, Exec.runHint]
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro c _ ⟨rfl, hc⟩
    have hc' : c < maxIndex := Nat.lt_of_lt_of_le hc maxCells_le_maxIndex
    exact simG_pure (hs.setTables
      (Dlog.good_note hs.1.dl (Nat.lt_of_lt_of_le hc' (Nat.pow_le_pow_right (by decide) (by decide))))
      (LawfulGPowTable.inv_note hs.2 hc'))
  | allocFrames ptr size stop si tail =>
    simp only [runHint, Exec.runHint]
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro c _ ⟨rfl, -⟩
    rw [hword]
    refine simG_bind_eq (inK_sim _ _) fun x ↦ ?_
    split_ifs with h0
    · exact simG_error ⟨_, rfl, .inr rfl⟩
    refine simG_bind' (gLogOr_sim hg hs _ _ _ rfl) ?_
    rintro ⟨k, m'⟩ ⟨k', s'⟩ ⟨(rfl : k = k'), h'⟩
    dsimp only
    split_ifs with hb
    · exact allocate_sim H h' ptr _
    -- Past `2^32` cells, the statement's allocation runs past `maxCells`.
    have hover : Exec.maxCells < s'.nextFree + (size * k + tail) := by unfold Exec.maxCells; omega
    have hS : Exec.allocate s' ptr (size * k + tail) = .error .outOfMemory := by
      unfold Exec.allocate Exec.cellAt
      split
      · simp only [hover, ↓reduceIte]; rfl
      · rfl
    rw [hS]
    exact simG_error ⟨_, rfl, .inr rfl⟩
  | alloc ptr size => exact allocate_sim H hs ptr size
  | allocDyn ptr size =>
    simp only [runHint, Exec.runHint]
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro c _ ⟨rfl, -⟩
    rw [hword]
    refine simG_bind_eq (inK_sim _ _) fun x ↦ simG_bind' (gLogOr_sim hg hs x _ _ rfl) ?_
    rintro ⟨k, m'⟩ ⟨k', s'⟩ ⟨(rfl : k = k'), h'⟩
    exact allocate_sim H h' ptr k
  | allocArm ptr sel sizes =>
    simp only [runHint, Exec.runHint]
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro c _ ⟨rfl, -⟩
    rw [hword]
    refine simG_bind_eq (inK_sim _ _) fun x ↦ simG_bind' (gLogOr_sim hg hs x _ _ rfl) ?_
    rintro ⟨k, m'⟩ ⟨k', s'⟩ ⟨(rfl : k = k'), h'⟩
    dsimp only
    cases sizes[k]? with
    | none => exact simE_throw rfl
    | some n => exact allocate_sim H h' ptr n
  | cellAddress ptr cell =>
    simp only [runHint, Exec.runHint]
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro c _ ⟨rfl, hc⟩
    have hc' : c < maxIndex := Nat.lt_of_lt_of_le hc maxCells_le_maxIndex
    have hs' : StRelG names C (m.gGrow c) r s :=
      ⟨{ hs.1 with mem := hs.1.mem.setG _ }, LawfulGPowTable.inv_growTo hs.2 hc'⟩
    rw [Mem.gPow, show (m.gGrow c).g = GPowTable.growTo m.g c from rfl,
      LawfulGPowTable.pow_growTo hs.2 hc']
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro p _ ⟨rfl, -⟩
    exact withMem_sim hs' (put_simE H hs'.1.mem)
  | witnessStack n base len _ hname =>
    simp only [runHint, Exec.runHint]
    refine simG_bind_eq (runAt_sim hfp _ _) fun b ↦ simG_bind' (popStream_sim hn hs hname len) ?_
    rintro ⟨vs, st⟩ ⟨vs', s'⟩ ⟨(rfl : vs = vs'), h'⟩
    exact withMem_sim h' (putRun_sim H h'.1.mem b vs)
  | witnessHeap n ptr lo len _ hname =>
    simp only [runHint, Exec.runHint]
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro c _ ⟨rfl, -⟩
    refine simG_bind' (heapBase_sim hg H hs c _) ?_
    rintro ⟨b, m'⟩ ⟨b', s'⟩ ⟨(rfl : b = b'), h'⟩
    refine simG_bind_eq (runAt_sim rfl _ _) fun b ↦ simG_bind' (popStream_sim hn h' hname len) ?_
    rintro ⟨vs, st⟩ ⟨vs', s''⟩ ⟨(rfl : vs = vs'), h''⟩
    exact withMem_sim h'' (putRun_sim H h''.1.mem b vs)
  | log2Ceil bits dst nbits floor =>
    simp only [runHint, Exec.runHint]
    refine simG_bind' (bitsBase_sim hg H hs bits nbits _) ?_
    rintro ⟨b, m'⟩ ⟨b', s'⟩ ⟨(rfl : b = b'), h'⟩
    have hword' : ∀ c, m'.word c = s'.mem.peek c := fun c ↦ H.word h'.1.mem
    dsimp only
    simp only [hword', orFold_eq_addFold]
    refine simG_bind' (cellAt_sim h'.1.fp _) ?_
    rintro d _ ⟨rfl, -⟩
    exact withMem_sim h' (put_simE H h'.1.mem)
  | bitDecompose value bits nbits =>
    simp only [runHint, Exec.runHint]
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro c _ ⟨rfl, -⟩
    refine simG_bind' (bitsBase_sim hg H hs bits nbits _) ?_
    rintro ⟨b, m'⟩ ⟨b', s'⟩ ⟨(rfl : b = b'), h'⟩
    simp only [hword, wordOf_wordBit]
    exact withMem_sim h' (putEach_sim H h'.1.mem _ _ _)
  | bitDecomposeExp value bits nbits =>
    simp only [runHint, Exec.runHint, expOf_bind]
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro c _ ⟨rfl, -⟩
    rw [hword]
    refine simG_bind_eq (inK_sim _ _) fun x ↦ ?_
    cases Exec.boundedDlog x nbits with
    | none => exact simE_throw rfl
    | some n =>
      refine simG_bind' (bitsBase_sim hg H hs bits nbits _) ?_
      rintro ⟨b, m'⟩ ⟨b', s'⟩ ⟨(rfl : b = b'), h'⟩
      simp only [wordOf_and_one]
      exact withMem_sim h' (putEach_sim H h'.1.mem _ _ _)
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    simp only [runHint, Exec.runHint, expOf_bind]
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro c _ ⟨rfl, -⟩
    rw [hword]
    refine simG_bind_eq (inK_sim _ _) fun x ↦ ?_
    cases Exec.boundedDlog x nbits with
    | none => exact simE_throw rfl
    | some n =>
      -- The digits' start: `start`, or the exponent of the word at `startCell`.
      cases startCell with
      | none =>
        simp only [pure_bind]
        refine simG_bind' (bitsBase_sim hg H hs dst ndigits _) ?_
        rintro ⟨b, m'⟩ ⟨b', s'⟩ ⟨(rfl : b = b'), h'⟩
        simp only [and_mask]
        exact withMem_sim h' (putEach_sim H h'.1.mem _ _ _)
      | some c =>
        refine simG_bind' (cellAt_sim hfp _) ?_
        rintro c _ ⟨rfl, -⟩
        rw [hword]
        refine simG_bind_eq (inK_sim _ _) fun y ↦ ?_
        cases Exec.boundedDlog y 7 with
        | none => exact simG_error ⟨_, rfl, .inr rfl⟩
        | some st =>
          dsimp only
          simp only [pure_bind]
          refine simG_bind' (bitsBase_sim hg H hs dst ndigits _) ?_
          rintro ⟨b, m'⟩ ⟨b', s'⟩ ⟨(rfl : b = b'), h'⟩
          simp only [and_mask]
          exact withMem_sim h' (putEach_sim H h'.1.mem _ _ _)
  | windowsExp value dest pos start width count =>
    simp only [runHint, Exec.runHint, bitsBase_min]
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro c _ ⟨rfl, -⟩
    refine simG_bind' (bitsBase_sim hg H hs dest _ _) ?_
    rintro ⟨b, m'⟩ ⟨b', s'⟩ ⟨(rfl : b = b'), h'⟩
    simp only [hword, window_eq]
    exact withMem_sim h' (putEach_sim H h'.1.mem _ _ _)
  | fieldLimbs value base len =>
    simp only [runHint, Exec.runHint]
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro c _ ⟨rfl, -⟩
    refine simG_bind_eq (runAt_sim hfp _ _) fun b ↦ ?_
    simp only [hword]
    exact withMem_sim hs (putEach_sim H hs.1.mem _ _ _)
  | inverse value dst =>
    simp only [runHint, Exec.runHint]
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro c _ ⟨rfl, -⟩
    refine simG_bind' (cellAt_sim hfp _) ?_
    rintro d _ ⟨rfl, -⟩
    rw [hword]
    exact withMem_sim hs (put_simE H hs.1.mem)

/-- A hint of the model against the statement's, failing together. -/
theorem runHint_sim' (hg : GInj) (H : MemFacts T) (hn : names.toList.Nodup) {h : RHint}
    {sid : Nat} {h' : Exec.Hint} (hh : HintRel names h sid h') (hs : StRelG names C m r s) :
    Sim' (fun x s' ↦ StRelG names C x.1 x.2 s') (runHint m r h sid) (Exec.runHint C s h') :=
  (runHint_simE hg H hn hh hs).sim

/-- A hint of the model against the statement's (`print` aside, which `HintRel` excludes): the
statement's success is the model's, in related states; its failure is the model's. -/
theorem runHint_sim (hg : GInj) (H : MemFacts T) (hn : names.toList.Nodup) {h : RHint}
    {sid : Nat} {h' : Exec.Hint} (hh : HintRel names h sid h') (hs : StRelG names C m r s) :
    Sim (fun x ↦ Mem.Bad x.1) (fun x s' ↦ StRelG names C x.1 x.2 s') (runHint m r h sid)
      (Exec.runHint C s h') :=
  (runHint_sim' hg H hn hh hs).mono (fun _ h ↦ h.elim) fun _ _ h ↦ h


/-! ## The model's frame -/

section OkP

variable {ε α β : Type}

/-- Every success of `e` satisfies `P`. -/
def OkP (P : α → Prop) (e : Except ε α) : Prop := ∀ a, e = .ok a → P a

theorem okP_pure {P : α → Prop} {a : α} (h : P a) : OkP P (pure a : Except ε α) := by
  rintro b ⟨⟩; exact h

theorem okP_throw {P : α → Prop} (e : ε) : OkP P (throw e : Except ε α) := by
  rintro b ⟨⟩

theorem okP_any (e : Except ε α) : OkP (fun _ ↦ True) e := fun _ _ ↦ trivial

theorem okP_bind {P : β → Prop} {Q : α → Prop} {x : Except ε α} {f : α → Except ε β}
    (h : OkP Q x) (hf : ∀ a, Q a → OkP P (f a)) : OkP P (x >>= f) := by
  intro b hb
  cases x with
  | error e => cases hb
  | ok a => exact hf a (h a rfl) b hb

theorem OkP.mono {P Q : α → Prop} {e : Except ε α} (h : OkP P e) (hPQ : ∀ a, P a → Q a) :
    OkP Q e := fun a ha ↦ hPQ a (h a ha)

end OkP

section Frame

variable {T : Type} [GPowTable T]

@[simp] theorem Mem.reads_gNote (m : Mem T) (k : Nat) : (m.gNote k).unwrittenReads = m.unwrittenReads :=
  rfl

@[simp] theorem Mem.reads_gGrow (m : Mem T) (k : Nat) : (m.gGrow k).unwrittenReads = m.unwrittenReads :=
  rfl

omit [GPowTable T] in
theorem okP_put (m : Mem T) (c : Nat) (v : E) :
    OkP (fun m' : Mem T ↦ m'.unwrittenReads = m.unwrittenReads) (m.put c v) :=
  fun _ h ↦ Mem.reads_put h

omit [GPowTable T] in
theorem okP_putFold {ι : Type} (p : ι → Nat) (q : ι → E) :
    ∀ (l : List ι) (m : Mem T), OkP (fun m' : Mem T ↦ m'.unwrittenReads = m.unwrittenReads)
      (l.foldlM (fun m x ↦ m.put (p x) (q x)) m)
  | [], _ => okP_pure rfl
  | x :: l, m => by
    simp only [List.foldlM_cons]
    exact okP_bind (okP_put m _ _) fun m' h ↦ (okP_putFold p q l m').mono fun _ h' ↦ h'.trans h

omit [GPowTable T] in
theorem okP_putRun (m : Mem T) (b : Nat) (vs : List E) :
    OkP (fun m' : Mem T ↦ m'.unwrittenReads = m.unwrittenReads) (putRun m b vs) := by
  unfold putRun
  exact okP_putFold (fun x : E × Nat ↦ b + x.2) (fun x ↦ x.1) _ m

omit [GPowTable T] in
theorem okP_putEach (m : Mem T) (b n : Nat) (f : Nat → E) :
    OkP (fun m' : Mem T ↦ m'.unwrittenReads = m.unwrittenReads) (putEach m b n f) := by
  unfold putEach
  exact okP_putFold (fun j ↦ b + j) f _ m

theorem okP_gLogOr (m : Mem T) (x : K) (b : Nat) (f : Fault) :
    OkP (fun y : Nat × Mem T ↦ y.2.unwrittenReads = m.unwrittenReads) (m.gLogOr x b f) := by
  unfold Mem.gLogOr Mem.gLogBelow
  generalize GPowTable.logBelow m.g x b = q
  obtain ⟨k, t⟩ := q
  cases k
  · exact okP_throw _
  · exact okP_pure rfl

theorem okP_heapBase (m : Mem T) (c : Nat) :
    OkP (fun y : Nat × Mem T ↦ y.2.unwrittenReads = m.unwrittenReads) (heapBase m c) := by
  unfold heapBase
  exact okP_bind (okP_any _) fun _ _ ↦ okP_gLogOr m _ _ _

theorem okP_bitsBase (m : Mem T) (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    OkP (fun y : Nat × Mem T ↦ y.2.unwrittenReads = m.unwrittenReads) (bitsBase m fp d len) := by
  unfold bitsBase
  cases d with
  | stack base => exact okP_bind (okP_any _) fun _ _ ↦ okP_pure rfl
  | heap ptr =>
    refine okP_bind (okP_any _) fun c _ ↦ okP_bind (okP_heapBase m c) ?_
    rintro ⟨b, m'⟩ h
    exact okP_bind (okP_any _) fun _ _ ↦ okP_pure h

theorem okP_allocate (m : Mem T) (r : Run) (ptr size : Nat) :
    OkP (fun y : Mem T × Run ↦ y.2.pc = r.pc ∧ y.2.fp = r.fp ∧ y.2.steps = r.steps ∧
      r.nextFree ≤ y.2.nextFree ∧ y.1.unwrittenReads = m.unwrittenReads) (allocate m r ptr size) := by
  unfold allocate
  refine okP_bind (okP_any _) fun c _ ↦ ?_
  intro y hy
  unfold runAt at hy
  dsimp only at hy
  split at hy
  · simp only [pure_bind] at hy
    revert hy
    generalize hp : Mem.put _ c _ = e
    cases e with
    | error => rintro ⟨⟩
    | ok m' =>
      rintro ⟨⟩
      refine ⟨rfl, rfl, rfl, by simp, ?_⟩
      rw [Mem.reads_put hp]
      split <;> simp
  · cases hy

/-- A hint keeps the `pc`, the frame, the step count and the unwritten reads, and does not lower
`next_free`. -/
theorem runHint_frame {m : Mem T} {r : Run} {h : RHint} {sid : Nat} {m' : Mem T} {r' : Run}
    (hr : runHint m r h sid = .ok (m', r')) :
    r'.pc = r.pc ∧ r'.fp = r.fp ∧ r'.steps = r.steps ∧ r.nextFree ≤ r'.nextFree ∧
      m'.unwrittenReads = m.unwrittenReads := by
  revert hr
  suffices OkP (fun y : Mem T × Run ↦ y.2.pc = r.pc ∧ y.2.fp = r.fp ∧ y.2.steps = r.steps ∧
      r.nextFree ≤ y.2.nextFree ∧ y.1.unwrittenReads = m.unwrittenReads) (runHint m r h sid) from
    this (m', r')
  cases h <;> simp only [runHint] <;>
    repeat' (first
      | exact okP_throw _
      | exact (okP_allocate _ _ _ _).mono fun y ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, by simp_all⟩
      | refine okP_bind (okP_put _ _ _) fun _ _ ↦ ?_
      | refine okP_bind (okP_putRun _ _ _) fun _ _ ↦ ?_
      | refine okP_bind (okP_putEach _ _ _ _) fun _ _ ↦ ?_
      | refine okP_bind (okP_gLogOr _ _ _ _) fun ⟨_, _⟩ _ ↦ ?_
      | refine okP_bind (okP_heapBase _ _) fun ⟨_, _⟩ _ ↦ ?_
      | refine okP_bind (okP_bitsBase _ _ _ _) fun ⟨_, _⟩ _ ↦ ?_
      | refine okP_bind (okP_any _) fun ⟨_, _⟩ _ ↦ ?_
      | refine okP_bind (okP_any _) fun _ _ ↦ ?_
      | (refine okP_pure ?_; simp_all)
      | split)

end Frame


end

end ProverAsm.Model.Execute
