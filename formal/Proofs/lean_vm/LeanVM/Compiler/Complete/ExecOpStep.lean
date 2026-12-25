/-
  LeanVM.Compiler.Complete.ExecOpStep

  One instruction of the placed body, tracked (`op_tracked`): its hints fire, the atoms the check
  ties it to pass, it runs on the track.
-/

module

public import LeanVM.Compiler.Complete.ExecFire

/-!
# One instruction, tracked

`stepOp` passes the atoms up to the instruction's core hints and fires its hints
(`Ok.fill_fire_tracked`), then runs the instruction (`opAt`): plainly (`opIn` of no atom), or tied
to the core atom `seek` finds, every core hint passed fired and every `HeapBuf` atom passed paired.
An arm's exit instruction has no hints and runs plainly after the block's last atoms.

What the instruction needs of the track (`opIn_sound`) comes from the check's state, from the
instruction's meaning on the honest memory (`OpSem`: a `SET`'s word, a `DEREF`'s address), from the
jump tables written (a table read's selector in range, `SelIn`), and at a tie from (a): a load of a
value not named before reads an address the steps before it wrote, which the walk's invariant has
on the track (`WInv.written`), and a product solved for a factor not named before has the other
factor nonzero (`Ok.tie_load`, `Ok.tie_solve`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

/-! ## The check's instruction -/

/-- An instruction the check runs keeps its queues and atom. -/
theorem opIn_sameQ {cx : MCx} {cur : Option Atom} {st st' : MSt} {o : LOp}
    (h : opIn cx cur st o = some st') : SameQ st st' := by
  cases o with
  | mulNextFrame => obtain ⟨-, rfl⟩ := need_some h; exact sameQ_refl _
  | setNextFrame => cases h; exact sameQ_refl _
  | set o k =>
      simp only [opIn] at h
      split at h <;> (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
  | xor => obtain ⟨-, rfl⟩ := need_some h; exact sameQ_add _ _
  | mul => obtain ⟨-, rfl⟩ := need_some h; exact ⟨rfl, rfl, rfl, rfl⟩
  | deref o1 o2 o3 m =>
      simp only [opIn] at h
      by_cases h1 : st.has o1 = true
      · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases m with
        | cell => split_ifs at h <;> (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
        | pc => cases h; exact ⟨rfl, rfl, rfl, rfl⟩
        | fp => cases h; exact ⟨rfl, rfl, rfl, rfl⟩
      · simp [h1] at h
  | jump => obtain ⟨-, rfl⟩ := need_some h; exact sameQ_refl _
  | slot => obtain ⟨-, rfl⟩ := need_some h; exact sameQ_add _ _
  | keccak => obtain ⟨-, rfl⟩ := need_some h; exact sameQ_addRun _ _ _

/-- **What `opAt` ran**: no jump table read; the instruction plainly, or tied to the atom `seek`
found, every core hint passed fired and every `HeapBuf` atom passed paired. -/
theorem opAt_cases {cx : MCx} {st st' : MSt} {o : LOp} {cs cs' : List Stmt}
    (h : opAt cx st o cs = some (st', cs')) :
    (∀ x first dst, o ≠ .slot x first dst) ∧
      ((opIn cx none st o = some st' ∧ cs' = cs) ∨
        ∃ p stt, seek cx p st cs = some (stt, cs') ∧ stt.hq = [] ∧
          stt.cq.length ≤ stt.bq.length ∧ opIn cx stt.cur stt o = some st') := by
  have plain : ∀ {o' : LOp}, (opIn cx none st o').map (·, cs) = some (st', cs') →
      opIn cx none st o' = some st' ∧ cs' = cs := by
    intro o' h'
    obtain ⟨s, hs, e⟩ := Option.map_eq_some_iff.mp h'
    cases e
    exact ⟨hs, rfl⟩
  unfold opAt at h
  cases o with
  | slot => simp at h
  | deref o1 o2 o3 m =>
      refine ⟨by simp, ?_⟩
      cases m with
      | cell =>
          simp only at h
          split_ifs at h
          · split at h
            · next stt cst hs =>
                split_ifs at h with htie
                · obtain ⟨s, hs', e⟩ := Option.map_eq_some_iff.mp h
                  cases e
                  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at htie
                  exact Or.inr ⟨_, stt, hs, htie.1, htie.2, hs'⟩
                · exact Or.inl (plain h)
            · exact Or.inl (plain h)
          · exact Or.inl (plain h)
      | pc => exact Or.inl (plain h)
      | fp => exact Or.inl (plain h)
  | mul x y z =>
      refine ⟨by simp, ?_⟩
      simp only at h
      split_ifs at h
      · split at h
        · next stt cst hs =>
            split_ifs at h with htie
            · obtain ⟨s, hs', e⟩ := Option.map_eq_some_iff.mp h
              cases e
              simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at htie
              exact Or.inr ⟨_, stt, hs, htie.1, htie.2, hs'⟩
            · exact Or.inl (plain h)
        · exact Or.inl (plain h)
      · exact Or.inl (plain h)
  | keccak =>
      refine ⟨by simp, ?_⟩
      simp only at h
      split_ifs at h
      · split at h
        · next stt cst hs =>
            split_ifs at h with htie
            · obtain ⟨s, hs', e⟩ := Option.map_eq_some_iff.mp h
              cases e
              simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at htie
              exact Or.inr ⟨_, stt, hs, htie.1, htie.2, hs'⟩
            · exact Or.inl (plain h)
        · exact Or.inl (plain h)
      · exact Or.inl (plain h)
  | mulNextFrame => exact ⟨by simp, Or.inl (plain h)⟩
  | setNextFrame => exact ⟨by simp, Or.inl (plain h)⟩
  | set => exact ⟨by simp, Or.inl (plain h)⟩
  | xor => exact ⟨by simp, Or.inl (plain h)⟩
  | jump => exact ⟨by simp, Or.inl (plain h)⟩

/-- The track after an instruction grows, its bump pointer and cursors kept. -/
theorem opAt_keeps {M : ℕ → E} {fp : ℕ} {a a' : Track} {op : LeanVM.Prover.Exec.Op}
    (h : LeanVM.Prover.Exec.OpAt M fp a op a') :
    LeanVM.Compiler.Grows a a' ∧ a'.next = a.next ∧ a'.cur = a.cur := by
  cases op with
  | xor => obtain ⟨-, -, rfl⟩ := h; exact ⟨LeanVM.Compiler.grows_add _ _, rfl, rfl⟩
  | mul => obtain ⟨-, rfl⟩ := h; exact ⟨LeanVM.Compiler.grows_add _ _, rfl, rfl⟩
  | set => subst h; exact ⟨LeanVM.Compiler.grows_add _ _, rfl, rfl⟩
  | deref o1 o2 o3 m =>
      obtain ⟨-, b, -, -, rfl⟩ := h
      cases m <;> exact ⟨LeanVM.Compiler.grows_add _ _, rfl, rfl⟩
  | jump => obtain ⟨-, -, -, -, rfl⟩ := h; exact ⟨fun _ h => h, rfl, rfl⟩
  | keccak => obtain ⟨-, -, rfl⟩ := h; exact ⟨LeanVM.Compiler.grows_add _ _, rfl, rfl⟩

namespace IW

variable {X : IW}

/-- **The walk's invariant across an instruction**: the check's queues and atom kept, the track
grown, its bump pointer and cursors kept. -/
theorem WInv.sameQ {en : List Ev} {nb nxt : ℕ} {st st' : MSt} {a a' : Track}
    (hI : X.WInv en nb nxt st a) (hs : SameQ st st') (hg : LeanVM.Compiler.Grows a a')
    (hn : a'.next = a.next) (hc : a'.cur = a.cur) (hm : MInv X.M X.fp st' a') :
    X.WInv en nb nxt st' a' where
  minv := hm
  names v c hv hvc := by
    have hv' : X.Named en st nb v := by
      unfold Named at hv ⊢
      rwa [doneEv_cur hs.2.1] at hv
    exact hg _ (hI.names v c hv' hvc)
  written x b hx hxb hb := by
    have e : X.dsteps en st' nb = X.dsteps en st nb := by
      unfold dsteps; rw [doneEv_cur hs.2.1]
    rw [e] at hx
    exact hg _ (hI.written x b hx hxb hb)
  next := by rw [hn]; exact hI.next
  cur s := by rw [hc]; exact hI.cur s
  bufs := by rw [hs.2.2.1, hs.2.2.2]; exact hI.bufs
  hq := by rw [hs.1]; exact hI.hq
  tables s h ht := hg _ (hI.tables s h ht)
  pfx := hI.pfx
  last c h := hI.last c (hs.2.1 ▸ h)

/-! ## The honest memory at the instruction -/

/-- A read of the honest memory is at a cell within the memory, the reference's word. -/
theorem Ok.read_at (hX : X.Ok) {x : K} {v : E} (h : X.L.read x = some v) :
    ∃ b < X.U, x = g ^ b ∧ X.M b = v := by
  have h28 := hX.log28
  have hU := hX.U28
  obtain ⟨i, rfl, -⟩ := (MemoryImage.read_eq_some_iff (by omega) X.L).mp h
  have hi : (i : ℕ) < X.U := i.isLt
  exact ⟨i, hi, rfl, (hX.read (by unfold maxCells at hU; omega) h).2⟩

/-- The executor's instruction at `pos` decodes the program's. -/
theorem Ok.opOf (hX : X.Ok) {pos : ℕ} {o : LOp} (ho : (blockOps X.pf.fn.body 0)[pos]? = some o)
    {op : LeanVM.Prover.Exec.Op} (hop : X.C.ops[X.pc0 + pos]? = some op) :
    LeanVM.Prover.Exec.OpOf (X.Γ.R o).toLeanIsaInstruction op := by
  obtain ⟨-, -, hf, hlt⟩ := hX.code ho
  have hlt' : X.pc0 + pos < 2 ^ X.prog.logSize := by omega
  have hc : X.pc0 + pos < X.C.ops.size := by rw [hX.opsSize]; exact hlt'
  have hs := hX.spec _ hlt' hc
  rw [Option.some.inj ((X.prog.fetch_gpow ⟨_, hlt'⟩).symm.trans hf)] at hs
  rwa [Option.some.inj ((Array.getElem?_eq_getElem hc).symm.trans hop)] at hs

/-- A `DEREF`'s address, through the executor's offsets, is a cell of the memory. -/
theorem Ok.deref_addr (hX : X.Ok) {pc o1 o2 o1' o2' o3' : ℕ} {m : DerefMode}
    (hh : Holds X.L pc (addressOfIndex X.fp) (.deref o1' o2' o3' m))
    (e1 : g ^ o1 = addressOfIndex o1') (e2 : g ^ o2 = addressOfIndex o2') (ho1 : o1 < 2 ^ 28) :
    ∃ b < X.U, (X.M (X.fp + o1)).limb 0 * g ^ o2 = g ^ b := by
  obtain ⟨p, v3, hp, -, -, hr⟩ := hh
  rw [← e1] at hp
  rw [← e2] at hr
  have hM := (hX.readF ho1 hp).2
  obtain ⟨b, hb, hbe, -⟩ := hX.read_at hr
  exact ⟨b, hb, by rw [hM]; exact hbe⟩

/-! ## A tie to a core atom -/

/-- A `HeapBuf` atom names only its pointer. -/
theorem bufNames {h : Core.Hint} (hb : isHeapBufB h = true) {v : V}
    (hv : v ∈ Ev.names (.atom (.hint h))) : v = bufDst h := by
  cases h with
  | alloc d sz => simpa [Ev.names, atomNames, atomUses, hintUses, bufDst] using hv
  | allocDyn d s => simpa [Ev.names, atomNames, bufDst] using hv
  | _ => simp [isHeapBufB] at hb

/-- **At the atom an instruction is tied to** (the walk at it, every `HeapBuf` atom passed
paired): its step after the events before it, the values named before it written on the track,
the addresses the steps before it wrote on the track. -/
theorem Ok.tie_at (hX : X.Ok) {en : List Ev} {nb nxt : ℕ} {st : MSt} {a : Track}
    (hI : X.WInv en nb nxt st a) {x : Atom} (hx : st.cur = some x) (hxh : ∀ g, x ≠ .hint g)
    (hcq : st.cq.length ≤ st.bq.length) :
    ∃ evs : List Ev, evs ++ [Ev.atom x] <+: X.es ∧
      Step.Moded (X.pre ++ X.stepsOf evs) ⟨X.id, X.σ, X.tf.core.params, evs, .atom x⟩ ∧
      (∀ v, Step.Named ⟨X.id, X.σ, X.tf.core.params, evs, .atom x⟩ v → ∀ c,
        vcell X.pf.locs v = some c → a.W (X.fp + c)) ∧
      (∀ y b, Written (X.pre ++ X.stepsOf evs) y → y = addressOfIndex b → b < X.U → a.W b) := by
  have hlast := hI.last x hx
  have hen : en = en.dropLast ++ [Ev.atom x] := eq_dropLast_append hlast
  have hp : en.dropLast ++ [Ev.atom x] <+: X.es := hen ▸ hI.pfx
  obtain ⟨i, hi, htake⟩ := hX.step_at rfl hp
  have hmod := hX.moded i _ hi
  rw [htake] at hmod
  have hdone : doneEv en st = en.dropLast := by
    unfold doneEv; rw [hx]
    cases x <;> first | rfl | exact absurd rfl (hxh _)
  have hnb : (bufHints en.dropLast).length ≤ nb := by
    have h1 := hI.bufs
    have h2 : (bufHints en.dropLast).length ≤ (bufHints en).length := by
      conv_rhs => rw [hen]
      simp [bufHints, List.filterMap_append]
    omega
  refine ⟨en.dropLast, hp, hmod, ?_, ?_⟩
  · intro v hv c hc
    rcases hv with hv | ⟨e, he, hv⟩
    · exact hI.names v c (Or.inl hv) hc
    · cases hb : isBufEv e
      · exact hI.names v c (Or.inr (Or.inl ⟨e, by rw [hdone]; exact he, hb, hv⟩)) hc
      · obtain ⟨h, rfl, hbh⟩ : ∃ h, e = .atom (.hint h) ∧ isHeapBufB h = true := by
          cases e with
          | atom a =>
              cases a with
              | hint h => exact ⟨h, rfl, hb⟩
              | _ => simp [isBufEv] at hb
          | _ => simp [isBufEv] at hb
        have he' : Ev.atom (.hint h) ∈ en.dropLast := he
        obtain ⟨l1, l2, hl⟩ := List.append_of_mem he'
        have hp1 : l1 ++ [Ev.atom (.hint h)] <+: X.es :=
          List.IsPrefix.trans ⟨l2 ++ [Ev.atom x], by rw [hl]; simp⟩ hp
        have hk : (bufHints l1).length < nb := by
          have : (bufHints en.dropLast).length = (bufHints l1).length + 1 + (bufHints l2).length := by
            rw [hl]; simp [bufHints, List.filterMap_append, hbh]; omega
          omega
        exact hI.names v c (Or.inr (Or.inr ⟨_, hk, h, bufHints_at hbh hp1, bufNames hbh hv⟩)) hc
  · intro y b hw hy hb
    have hkeep : (X.stepsOf en.dropLast).filter (X.keep nb) = X.stepsOf en.dropLast := by
      apply List.filter_eq_self.mpr
      intro s hs
      by_cases hid : s.id = X.id
      · obtain ⟨-, -, hpre2⟩ := hX.own_step hs hid
        simp only [keep, hid, beq_self_eq_true, Bool.not_true, Bool.false_or]
        split
        · next h e =>
            cases hb2 : isHeapBufB h
            · simp
            · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
              have h1 : (bufHints s.pre).length < (bufHints en.dropLast).length := by
                obtain ⟨t, ht⟩ := hpre2
                rw [← ht, e]
                simp [bufHints, List.filterMap_append, hb2]
              omega
        · rfl
      · simp [keep, hid]
    have hd : X.dsteps en st nb = X.stepsOf en.dropLast := by
      unfold dsteps; rw [hdone, hkeep]
    exact hI.written y b (by rw [hd]; exact hw) hy hb

/-- **A load an instruction is tied to** reads an address on the track, or its destination is
on it: (a), or the value named before. -/
theorem Ok.tie_load (hX : X.Ok) {en : List Ev} {nb nxt : ℕ} {st : MSt} {a : Track}
    (hI : X.WInv en nb nxt st a) {x : Atom} (hx : st.cur = some x)
    (hcq : st.cq.length ≤ st.bq.length) :
    ∀ o1 o2 o3, loadOk X.cx (some x) o1 o2 o3 = true → ∀ b,
      (X.M (X.fp + o1)).limb 0 * g ^ o2 = g ^ b → b < X.U → a.W b ∨ a.W (X.fp + o3) := by
  intro o1 o2 o3 hl b hb hbU
  obtain ⟨d, p, off, rfl⟩ : ∃ d p off, x = .load d p off := by
    cases x <;> first | exact ⟨_, _, _, rfl⟩ | simp [loadOk] at hl
  obtain ⟨evs, hp, hmod, hnm, hwr⟩ := hX.tie_at hI hx (fun g e => by cases e) hcq
  simp only [loadOk, Bool.and_eq_true] at hl
  obtain ⟨hd, hpl⟩ := hl
  have hdc : vcell X.pf.locs d = some o3 := by simpa [isCell, cx] using hd
  by_cases hN : Step.Named ⟨X.id, X.σ, X.tf.core.params, evs, .atom (.load d p off)⟩ d
  · exact Or.inr (hnm d hN o3 hdc)
  · have hw := hmod.load d p off rfl hN
    have he : Ev.atom (.load d p off) ∈ X.es := hp.subset (by simp)
    have hl2 : (X.pf.locs[p]? = some (.cell o1) ∧ o2 = off) ∨
        ∃ ex, X.pf.locs[p]? = some (.shifted o1 ex) ∧ o2 = ex + off := by
      have hloc : X.cx.locs = X.pf.locs := rfl
      rw [hloc] at hpl
      cases hq : X.pf.locs[p]? with
      | none => simp [hq] at hpl
      | some l =>
          cases l with
          | cell n =>
              simp only [hq, Bool.and_eq_true, beq_iff_eq] at hpl
              exact Or.inl ⟨by rw [hpl.1], hpl.2⟩
          | shifted n ex =>
              simp only [hq, Bool.and_eq_true, beq_iff_eq] at hpl
              exact Or.inr ⟨ex, by rw [hpl.1], hpl.2⟩
    have hca := hX.cellAt_eq he hl2
    exact Or.inl (hwr _ b hw (by rw [show (⟨X.id, X.σ, X.tf.core.params, evs, .atom (.load d p off)⟩ :
      Step).σ = X.σ from rfl, hca]; exact hb) hbU)

/-- **A placed `KECCAK` an instruction is tied to** (`keccakTie`): each of its output cells not on
the track holds a word zero past the value, its value not named before the atom (`WInv.names`), so
(f) at the atom's step. -/
theorem Ok.tie_keccak (hX : X.Ok) {en : List Ev} {nb nxt : ℕ} {st : MSt} {a : Track}
    (hI : X.WInv en nb nxt st a) {x : Atom} (hx : st.cur = some x)
    (hcq : st.cq.length ≤ st.bq.length) {out : Cell} {f : KeccakFlags}
    (ht : keccakTie X.cx out f x = true) {c : Fin 8} (hc : f.place = some c) :
    ∀ j < placedCells c, ¬ a.W (X.fp + (out + j)) →
      LeanVM.Guest.Memory.PastZero c.val j (X.M (X.fp + (out + j))) := by
  obtain ⟨ins, outs, rfl⟩ : ∃ ins outs, x = .keccak ins outs f := by
    cases x with
    | keccak ins outs f' =>
        simp only [keccakTie, Bool.and_eq_true, decide_eq_true_eq] at ht
        exact ⟨ins, outs, by rw [ht.1.1]⟩
    | _ => simp [keccakTie] at ht
  simp only [keccakTie, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ht
  obtain ⟨⟨-, hlen⟩, hcells⟩ := ht
  obtain ⟨evs, hp, -, hnm, -⟩ := hX.tie_at hI hx (fun g e => by cases e) hcq
  intro j hj hna
  have hwr : f.written = placedCells c := by simp [KeccakFlagBits.written, hc]
  have hjo : j < outs.length := by rw [hlen, keccakOutCount, hwr]; exact hj
  have hcj : vcell X.pf.locs outs[j] = some (out + j) := by
    have := hcells (outs[j], j) (List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [hjo]))
    simpa [isCell, cx] using this
  have hN : ¬ Step.Named ⟨X.id, X.σ, X.tf.core.params, evs, .atom (.keccak ins outs f)⟩ outs[j] :=
    fun hN => hna (hnm _ hN _ hcj)
  obtain ⟨i, hi, -⟩ := hX.step_at rfl hp
  have hpz := hX.placed _ (List.mem_of_getElem? hi) ins outs f c rfl hc j hjo hN
  have he : Ev.atom (.keccak ins outs f) ∈ X.es := hp.subset (by simp)
  have hu : outs[j] ∈ (Ev.atom (.keccak ins outs f)).uses := by
    simp only [Ev.uses, atomUses]
    exact List.mem_append_right _ (List.getElem_mem _)
  rw [(hX.cell outs[j] (hX.mem_reads_uses he hu) (out + j) hcj).2]
  exact hpz

/-- **A product an instruction is tied to**, solved for a factor: the other factor is nonzero
(by (a), or a range check's pointer), or the solved factor was named before. -/
theorem Ok.tie_solve (hX : X.Ok) {en : List Ev} {nb nxt : ℕ} {st : MSt} {a : Track}
    (hI : X.WInv en nb nxt st a) {x : Atom} (hx : st.cur = some x)
    (hcq : st.cq.length ≤ st.bq.length) (x' y z : ℕ) :
    (solveAtom X.cx true x' y z x = true → X.M (X.fp + y) ≠ 0 ∨ a.W (X.fp + x')) ∧
      (solveAtom X.cx false x' y z x = true → X.M (X.fp + x') ≠ 0 ∨ a.W (X.fp + y)) := by
  cases x with
  | mul d u w =>
      obtain ⟨evs, hp, hmod, hnm, -⟩ := hX.tie_at hI hx (fun g e => by cases e) hcq
      have he : Ev.atom (.mul d u w) ∈ X.es := hp.subset (by simp)
      have hcellv : ∀ v c, v ∈ [d, u, w] → vcell X.pf.locs v = some c → X.M (X.fp + c) = X.σ v :=
        fun v c hv hc =>
          (hX.cell v (hX.mem_reads_uses he (by simpa [Ev.uses, atomUses] using hv)) c hc).2
      have hcells : ∀ left, solveAtom X.cx left x' y z (.mul d u w) = true →
          vcell X.pf.locs u = some x' ∧ vcell X.pf.locs w = some y := by
        intro left hs
        simp only [solveAtom, Bool.and_eq_true] at hs
        exact ⟨by simpa [isCell, cx] using hs.1.2, by simpa [isCell, cx] using hs.2⟩
      constructor
      · intro hs
        obtain ⟨hu, hw⟩ := hcells true hs
        by_cases hN : Step.Named ⟨X.id, X.σ, X.tf.core.params, evs, .atom (.mul d u w)⟩ u
        · exact Or.inr (hnm u hN x' hu)
        · left
          rw [hcellv w y (by simp) hw]
          exact hmod.mulL d u w rfl hN
      · intro hs
        obtain ⟨hu, hw⟩ := hcells false hs
        by_cases hN : Step.Named ⟨X.id, X.σ, X.tf.core.params, evs, .atom (.mul d u w)⟩ w
        · exact Or.inr (hnm w hN y hw)
        · left
          rw [hcellv u x' (by simp) hu]
          exact hmod.mulR d u w rfl hN
  | rangeCheck xv yv t1 t2 k =>
      constructor
      · intro hs; simp [solveAtom] at hs
      · intro hs
        simp only [solveAtom, Bool.not_false, Bool.true_and, Bool.and_eq_true] at hs
        have hxv : vcell X.pf.locs xv = some x' := by simpa [isCell, cx] using hs.1.1
        have he : Ev.atom (.rangeCheck xv yv t1 t2 k) ∈ X.es :=
          hI.pfx.subset (List.mem_of_getLast? (hI.last _ hx))
        obtain ⟨⟨-, hr⟩, -, -⟩ := hX.holds _ he
        left
        rw [(hX.cell xv (hX.mem_reads_uses he (by simp [Ev.uses, atomUses])) x' hxv).2]
        intro h0
        rw [h0] at hr
        obtain ⟨b, -, hbe, -⟩ := hX.read_at hr
        have h1 : (0 : E).limb 0 * addressOfIndex 0 = 0 := by simp [limb_zero]
        rw [h1] at hbe
        exact absurd hbe.symm (pow_ne_zero _ g_ne_zero)
  | _ => constructor <;> intro hs <;> simp [solveAtom] at hs

/-! ## The instruction runs -/

/-- **An instruction the check runs, tracked**: from the track `a` and its hints' track `a1`
holding the walk's invariant, one step to the next instruction (or a taken jump's target), the
invariant at the check's state after it. -/
theorem Ok.op_run (hX : X.Ok) {pos : ℕ} {o : LOp} (ho : (blockOps X.pf.fn.body 0)[pos]? = some o)
    {P : Prop} {KJ : E → E → Prop} (hsem : OpSem X.Γ (addressOfIndex X.fp) o pos P KJ)
    (hKJ : ∀ d fv, KJ d fv → ∃ pc' fp', g ^ pc' = d.limb 0 ∧ g ^ fp' = fv.limb 0 ∧
      pc' < X.C.ops.size ∧ fp' < maxCells)
    (hsel : ∀ x first dst, o = .slot x first dst → X.SelIn x first)
    {a a1 : Track} (hH : HintsAt X.C X.M X.U X.fp a ((X.C.hints[X.pc0 + pos]?).getD []) a1)
    (hg : LeanVM.Compiler.Grows a a1) {en : List Ev} {nb nxt : ℕ} {st st' : MSt}
    {cur : Option Atom} (hI : X.WInv en nb nxt st a1) (h : opIn X.cx cur st o = some st')
    (hload : ∀ o1 o2 o3, loadOk X.cx cur o1 o2 o3 = true → ∀ b,
      (X.M (X.fp + o1)).limb 0 * g ^ o2 = g ^ b → b < X.U → a1.W b ∨ a1.W (X.fp + o3))
    (hsolve : ∀ x y z c, cur = some c →
      (solveAtom X.cx true x y z c = true → X.M (X.fp + y) ≠ 0 ∨ a1.W (X.fp + x)) ∧
        (solveAtom X.cx false x y z c = true → X.M (X.fp + x) ≠ 0 ∨ a1.W (X.fp + y)))
    (hplz : ∀ m0 m1 m2 m3 tail b8 cap out x0 x1 f c,
      o = .keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f → f.place = some c →
      cur.any (keccakTie X.cx out f) = true → ∀ j < placedCells c, ¬ a1.W (X.fp + (out + j)) →
        LeanVM.Guest.Memory.PastZero c.val j (X.M (X.fp + (out + j)))) :
    X.TOut (X.pc0 + pos) a (pos + 1) (fun a' => P ∧ X.WInv en nb nxt st' a')
      (fun d fv a' => KJ d fv ∧ X.WInv en nb nxt st' a') (fun _ => False) (fun _ => False) := by
  obtain ⟨op, hop, hof, hsm⟩ := hX.op ho
  have hspec := hX.opOf ho hop
  cases hj : o.isJump with
  | true =>
      obtain ⟨oc, od, of, rfl⟩ : ∃ oc od of, o = .jump oc od of := by
        cases o <;> first | exact ⟨_, _, _, rfl⟩ | simp [LOp.isJump] at hj
      obtain ⟨hb, rfl⟩ := need_some h
      simp only [Bool.and_eq_true] at hb
      rcases jump_tracked X hX pos oc od of ho P KJ hsem hKJ a a1 hH (hI.minv.S _ hb.1.1)
          (hI.minv.S _ hb.1.2) (hI.minv.S _ hb.2) with
        ⟨hP, hs⟩ | ⟨d, fv, pc', fp', hk, hpc, hfp, hs⟩
      · exact ⟨1, _, _, a1, hs, hg, Or.inl ⟨by omega, rfl, hP, hI⟩⟩
      · exact ⟨1, pc', fp', a1, hs, hg, Or.inr (Or.inl ⟨d, fv, hpc, hfp, hk, hI⟩)⟩
  | false =>
      have hHP : Holds X.L (X.pc0 + pos) (addressOfIndex X.fp) (X.Γ.R o) ∧ P := by
        cases o <;> first | exact hsem | simp [LOp.isJump] at hj
      obtain ⟨hh, hP⟩ := hHP
      have hU := hX.U28
      have hderefU : ∀ o1 o2 o3 m, op = .deref o1 o2 o3 m →
          ∃ b < X.U, (X.M (X.fp + o1)).limb 0 * g ^ o2 = g ^ b := by
        intro o1 o2 o3 m e
        subst e
        obtain ⟨ho1, -, -⟩ := hsm
        cases hof with
        | deref =>
            obtain ⟨e1, e2, -, -⟩ := hspec
            exact hX.deref_addr hh e1 e2 ho1
        | slot =>
            obtain ⟨e1, e2, -, -⟩ := hspec
            exact hX.deref_addr hh e1 e2 ho1
      have hset : ∀ c k c0 c1 c2, op = .set c k → o = .set c (.const c0 c1 c2) →
          X.M (X.fp + c) = Core.word c0 c1 c2 := by
        intro c k c0 c1 c2 e1 e2
        subst e1 e2
        have hc : c < 2 ^ 28 := hsm
        have hh' : X.L.read (addressOfIndex X.fp * addressOfIndex c) =
            some (Core.word c0 c1 c2) := hh
        exact (hX.readF hc hh').2
      have hderef : ∀ o1 o2 o3 m, op = .deref o1 o2 o3 m →
          ∃ b < maxCells, (X.M (X.fp + o1)).limb 0 * g ^ o2 = g ^ b := by
        intro o1 o2 o3 m e
        obtain ⟨b, hb, hbe⟩ := hderefU o1 o2 o3 m e
        exact ⟨b, lt_of_lt_of_le hb hU, hbe⟩
      have hload' : ∀ o1 o2 o3, o = .deref o1 o2 o3 .cell → loadOk X.cx cur o1 o2 o3 = true →
          ∀ b, (X.M (X.fp + o1)).limb 0 * g ^ o2 = g ^ b → b < maxCells →
            a1.W b ∨ a1.W (X.fp + o3) := by
        intro o1 o2 o3 e hl b hb hbl
        subst e
        cases hof
        obtain ⟨b0, hb0, hb0e⟩ := hderefU o1 o2 o3 .cell rfl
        have e := LeanVM.Compiler.cell_eq hb0e hb (lt_of_lt_of_le hb0 hU) hbl
        exact hload o1 o2 o3 hl b hb (e ▸ hb0)
      have hslot : ∀ x first dst o2, o = .slot x first dst → op = .deref x o2 dst .cell →
          ∀ b, (X.M (X.fp + x)).limb 0 * g ^ o2 = g ^ b → b < maxCells → a1.W b := by
        intro x first dst o2 e1 e2 b hb hbl
        subst e1 e2
        obtain ⟨j, hjx, hjl, hjt⟩ := hsel x first dst rfl
        obtain ⟨-, e2', -, -⟩ := hspec
        have ht := hX.tablesU _ hjl
        have hge : g ^ b = g ^ (X.W.layout.tablesBase + (first + j)) := by
          rw [← hb, hjx, e2']
          simp only [LeanVM.Parameters.limb_ofK, Fin.val_zero, ↓reduceIte, addressOfIndex, ← pow_add]
          rw [show X.Γ.l.tablesBase = X.W.layout.tablesBase from rfl]
          congr 1
          omega
        have hm : maxCells ≤ 2 ^ 63 := by unfold maxCells; norm_num
        have hbe : b = X.W.layout.tablesBase + (first + j) :=
          gpow_inj (by omega) (by omega) hge
        rw [hbe]
        exact hI.tables _ hjl hjt
      have hjump : ∀ c d f, op = .jump c d f → X.M (X.fp + c) ≠ 0 →
          ∃ k < maxCells, (X.M (X.fp + f)).limb 0 = g ^ k := by
        intro c d f e
        subst e
        cases hof
        simp [LOp.isJump] at hj
      obtain ⟨a2, hOA, hm⟩ := LeanVM.Compiler.opIn_sound h hof hI.minv hset hderef hload' hslot
        (fun x y z c _ hc => hsolve x y z c hc) hjump (placed_of_opIn h hof hI.minv hplz)
      obtain ⟨hg2, hn2, hc2⟩ := opAt_keeps hOA
      obtain ⟨-, -, hf, -⟩ := hX.code ho
      have hs : step X.prog X.L ⟨addressOfIndex (X.pc0 + pos), addressOfIndex X.fp⟩ =
          some ⟨addressOfIndex (X.pc0 + pos + 1), addressOfIndex X.fp⟩ := by
        rw [step_of_fetch_eq_some hf]
        exact (execute_iff_holds (by rw [Site.R_isJump]; exact hj)).mpr ⟨hh, rfl⟩
      exact ⟨1, X.pc0 + pos + 1, X.fp, a2, TSeg.single hop hH hOA hs (hX.next_lt ho) hX.fp_lt,
        fun c hc => hg2 c (hg c hc),
        Or.inl ⟨by omega, rfl, hP, hI.sameQ (opIn_sameQ h) hg2 hn2 hc2 hm⟩⟩

end IW

/-- **One instruction of the placed body**, tracked. -/
theorem op_tracked : OpTrackedStmt := by
  intro X hX h o pos exit cs cs' st st' hc hex ho P KJ hsem hfps hKJ hsel en nb nxt a hI hpfx hpair
    hnx
  obtain ⟨hpos, -, -, -⟩ := hX.code ho
  cases exit with
  | true =>
      have hne : (hintsAt X.cx pos).isEmpty = true := by
        cases h' : (hintsAt X.cx pos).isEmpty
        · simp [chkS, h'] at hc
        · rfl
      have hnil : hintsAt X.cx pos = [] := List.isEmpty_iff.mp hne
      simp only [chkS, hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      split at hc
      · next st1 hd =>
          obtain ⟨st'', hin, he⟩ := Option.map_eq_some_iff.mp hc
          cases he
          obtain ⟨as, rfl, hp⟩ := drain_pass hd
          have hsq := opIn_sameQ hin
          have hq1 : st1.hq = [] := hsq.1 ▸ hex rfl
          have hqa : as.flatMap qOf = [] := by
            have := hp.hq
            rw [hq1, hI.hq] at this
            simpa using this.symm
          have hpfx' : en ++ as.map Ev.atom <+: X.es := by
            have hl : IW.leadAtoms (as.map Stmt.atom) = as := by
              simpa [IW.leadAtoms] using IW.leadAtoms_append as []
            simpa [hl] using hpfx
          have hW := hX.winv_pass hI hp hqa hpfx'
          have hH : HintsAt X.C X.M X.U X.fp a ((X.C.hints[X.pc0 + pos]?).getD []) a := by
            rw [hX.hints pos hpos, ← IW.hintsAt_eq X hpos, hnil]
            rfl
          have T := hX.op_run ho hsem hKJ (hsel rfl) hH (fun _ h => h) hW hin
            (fun o1 o2 o3 hl => by simp [loadOk] at hl) (fun x y z c hc => by cases hc)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht => by simp at ht)
          have e1 : IW.bufsOf (hintsAt X.cx pos) = [] := by rw [hnil]; rfl
          refine ⟨as, rfl, ?_⟩
          rw [e1]
          simpa only [List.length_nil, Nat.add_zero, List.take_zero, List.sum_nil] using T
      · cases hc
  | false =>
      simp only [chkS, Bool.false_eq_true, ↓reduceIte] at hc
      unfold stepOp at hc
      have hop : (hintsAt X.cx pos).all opHint = true := by
        cases h' : (hintsAt X.cx pos).all opHint
        · simp [h'] at hc
        · rfl
      simp only [hop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      have hca0 : (hintsAt X.cx pos).all (caOn (some o)) = true := by
        cases h' : (hintsAt X.cx pos).all (caOn (some o))
        · simp [h'] at hc
        · rfl
      simp only [hca0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      split at hc
      · next st1 cs1 hfl =>
          split at hc
          · next st2 hf =>
              obtain ⟨as1, a2, rfl, hH, hg, hW⟩ :=
                hX.fill_fire_tracked hI hpos hfl hf hop (hX.caOk_op ho hsem hfps hca0) hpfx hpair
                  hnx
              have hq2 : st2.hq = [] := hW.hq
              obtain ⟨hns, hpl | ⟨p, stt, hsk, hqt, hcq, hin⟩⟩ := opAt_cases hc
              · obtain ⟨hin, rfl⟩ := hpl
                exact ⟨as1, rfl, hX.op_run ho hsem hKJ (fun x f d e => absurd e (hns x f d)) hH hg
                  hW hin (fun o1 o2 o3 hl => by simp [loadOk] at hl) (fun x y z c hc => by cases hc)
                  (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht => by simp at ht)⟩
              · obtain ⟨as2, x, rfl, -, hp, hcur⟩ := seek_pass hsk
                have hqa : as2.flatMap qOf = [] := by
                  have := hp.hq
                  rw [hqt, hq2] at this
                  simpa using this.symm
                have hpfx2 : (en ++ as1.map Ev.atom) ++ as2.map Ev.atom <+: X.es :=
                  List.IsPrefix.trans ⟨(IW.leadAtoms cs').map Ev.atom, by
                    simp [IW.leadAtoms_append, List.append_assoc]⟩ hpfx
                have hW3 := hX.winv_pass hW hp hqa hpfx2
                rw [hcur] at hin
                have T := hX.op_run ho hsem hKJ (fun x f d e => absurd e (hns x f d)) hH hg hW3 hin
                  (hX.tie_load hW3 hcur hcq)
                  (fun x' y z c hc => by cases hc; exact hX.tie_solve hW3 hcur hcq x' y z)
                  (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hc ht => hX.tie_keccak hW3 hcur hcq ht hc)
                refine ⟨as1 ++ as2, by simp, ?_⟩
                simpa only [List.map_append, List.append_assoc] using T
          · cases hc
      · cases hc

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.op_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.op_tracked
