/-
  LeanVM.Guest.CoreMode.Fam.RefAlign

  The reference run aligned with its tree: every step an instruction of a node instance at its frame,
  its `KECCAK` steps the tree's `KECCAK` atom occurrences in order.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefTable
public import LeanVM.Guest.B2C.B2
import LeanVM.Guest.B2C.B2Final
import LeanVM.Guest.CoreMode.Fam.RefRetok
import LeanVM.Guest.B2C.CplPath
import LeanVM.Guest.B2C.CplAll
import LeanVM.Semantics.Lemmas

/-!
# The reference run aligned with its tree

* `Ref.trace`: B2's trace (`B2C.b2_trace`) on a reference whose run halts: each step a prologue `SET`
  or an instruction of a node instance at its frame (`B2C.TraceStep`), the run's `KECCAK` steps, in
  order, the tree's `KECCAK` atom occurrences (`B2C.treeOccs`), each at its instruction with its
  values' words at their cells (`B2C.KOcc.At`).
* `keccakImgRun`: each `KECCAK` step reads and writes words of the image (`KeccakImgRun`): its
  occurrence's cells.
* `keccakAtomsAt`: on a valid execution, each `KECCAK` atom of a node instance holds at a row of the
  table (`KeccakAtomsAt`): its occurrence's step is a row (`KeccakTable.keccakAt_row`).
* `Ref.loop_next`: a node instance of a loop helper has an instance of its function at its next frame,
  its tail call's (a node if taken, a phantom if not).

Each reads `Ref.OkPre` alone, so a re-tokened reference with the same tree facts has them too.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Prover.Exec (Ctx Op OpOf)

@[expose] public section

variable {r : Ref}

/-- **The reference run aligned with its tree**: on a reference whose run halts, each step a prologue
`SET` or an instruction of a node instance at its frame, its `KECCAK` steps, in order, the tree's
`KECCAK` atom occurrences, each at its instruction with its values' words at their cells. -/
theorem Ref.trace (hr : r.OkPre)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram)) :
    (∀ k < r.n, ∀ rg, run guestProgram r.img k Registers.initial = some rg → B2C.TraceStep r.hdr r.T rg) ∧
    List.Forall₂ (B2C.KOcc.At r.img) (B2C.treeOccs (0, r.T.block B2C.fs coreProgram.loop) r.T)
      (keccakStepsInRun guestProgram r.img r.n Registers.initial) := by
  obtain ⟨rd, hH, hX⟩ := hr.honest
  exact B2C.b2_trace B2C.b2Hyps hr.name hH hX.covers hrun

/-- A `KECCAK` step before a halting run's end is one of its `KECCAK` steps. -/
theorem mem_keccakSteps_of_run {κ : ℕ} {L : MemoryImage κ} {n k : ℕ} {rg : Registers K}
    (hrun : run guestProgram L n Registers.initial = some (Registers.final guestProgram)) (hk : k < n)
    (hrg : run guestProgram L k Registers.initial = some rg) {ins : LeanIsaInstruction}
    (hf : guestProgram.fetch rg.pc = some ins) (hkk : ins.opcode = .keccak) :
    rg ∈ keccakStepsInRun guestProgram L n Registers.initial := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show k + d + 1 = k + (d + 1) by omega, run_add, hrg] at hrun
  change run guestProgram L (d + 1) rg = _ at hrun
  rw [run_succ_of_ne_final (ne_final_of_run_succ hrun), Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
  obtain ⟨r', hs, -⟩ := hrun
  rw [show k + d + 1 = k + (d + 1) by omega, keccakStepsInRun_add hrg]
  exact List.mem_append_right _ (mem_keccakStepsInRun hf hkk hs)

/-- A `KECCAK` step of the run is an occurrence's, and an occurrence a step's, along `Forall₂`. -/
theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂)
    {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => cases hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

private theorem gpow_shift {a b : ℕ} (h : g ^ a = addressOfIndex b) (fp n : ℕ) :
    g ^ (fp + (a + n)) = addressOfIndex (fp + (b + n)) := by
  rw [addressOfIndex, pow_add, pow_add, h, addressOfIndex, ← pow_add, ← pow_add]

private theorem gmulA (a b : ℕ) : addressOfIndex a * addressOfIndex b = addressOfIndex (a + b) := by
  rw [addressOfIndex, addressOfIndex, addressOfIndex, pow_add]

/-- An occurrence's output cell `n` holds the word of its `n`-th output. -/
private theorem out_read {κ : ℕ} {L : MemoryImage κ} {o : B2C.KOcc}
    (hread : ∀ v ∈ o.msgs ++ o.tok :: o.outs, L.read (addressOfIndex (o.fp + B2C.cellJ o.j v)) = some (o.σ v))
    {out : ℕ} (hout : ∀ n < o.outs.length, out + n = B2C.cellJ o.j (o.outs.getD n default)) {n : ℕ}
    (hn : n < o.outs.length) : L.read (addressOfIndex (o.fp + (out + n))) = some (o.σ (o.outs.getD n default)) := by
  rw [hout n hn]
  refine hread _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
  exact List.getElem_mem hn

/-- An occurrence's message cell `c` holds the word of its `c`-th message value. -/
private theorem msg_read {κ : ℕ} {L : MemoryImage κ} {o : B2C.KOcc}
    (hread : ∀ v ∈ o.msgs ++ o.tok :: o.outs, L.read (addressOfIndex (o.fp + B2C.cellJ o.j v)) = some (o.σ v))
    (h9 : o.msgs.length = 9) (c : Fin 9) :
    L.read (addressOfIndex (o.fp + B2C.cellJ o.j (o.msgs.getD c default))) = some (o.σ (o.msgs.getD c default)) := by
  refine hread _ (List.mem_append_left _ ?_)
  have hc : (c : ℕ) < o.msgs.length := by rw [h9]; exact c.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  exact List.getElem_mem hc

/-- **Each `KECCAK` step of the reference run reads and writes words of its image**, at frames below
`maxCells` on a reference of at most `2^28` words. -/
theorem keccakImgRun (hr : r.OkPre) {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram)) (hκ : r.κ ≤ 28) :
    KeccakImgRun r C := by
  intro k hk rg hrg ⟨ins, hf, hkk⟩
  obtain ⟨o, ho, hA⟩ := forall₂_mem_right (r.trace hr hrun).2 (mem_keccakSteps_of_run hrun hk hrg hf hkk)
  obtain ⟨⟨p, ins', -, hfetch, ⟨m0, m1, m2, m3, m4, m5, run, b8, tok', out, rfl, h9, hmsg, htok, hout, hw0, hw1,
    hw2⟩, rfl⟩, hread⟩ := hA
  obtain ⟨i, op, hpc, hop, hOp, -⟩ := fetch_op hC hfetch
  obtain ⟨I, hI, bufs, kids, hIt, hIfp, -⟩ := B2C.mem_treeOccs (hdr := r.hdr) ho
  have hfp : o.fp < LeanVM.Prover.Exec.maxCells := by
    have h2 := B2C.two_le_fs o.j
    have hw := honest_within (P := coreProgram) hI (by rw [fsz_of_node hIt, hIt]; simp only [Tree.name]; omega)
    have ht := le_two_pow_logMem (r.T.total B2C.fs)
    have h28 : 2 ^ r.κ ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hκ
    rw [fsz_of_node hIt, hIt] at hw
    simp only [Tree.name] at hw
    show o.fp < 2 ^ 28
    unfold Ref.κ at h28
    omega
  refine ⟨i, o.fp, op, hfp, by rw [← hpc], hop, ?_⟩
  cases op with
  | keccak lins tok out' imm' flags' =>
    obtain ⟨-, rfl, htk, hou, l, rfl, hl⟩ := hOp
    have hl9 := hl.length_eq
    simp only [List.length_finRange] at hl9
    have hmo : ∀ c : Fin 9, g ^ (l.toArray.getD c 0) = addressOfIndex (keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c) := by
      intro c
      have hc : (c : ℕ) < l.length := by rw [← hl9]; exact c.isLt
      have := (List.forall₂_iff_get.mp hl).2 c (by simp) hc
      simp only [List.get_eq_getElem, List.getElem_finRange] at this
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hc, Option.getD_some]
      convert this using 1
      exact (keccakMessageOffset_gpow m0 m1 m2 m3 m4 m5 run b8 c).symm
    refine ⟨fun c _ ↦ ⟨o.σ (o.msgs.getD c default), ?_⟩, fun hlk ↦ ⟨o.σ o.tok, ?_⟩, fun m o' x hx ↦ ?_,
      fun d hd ↦ ?_⟩
    · rw [LeanVM.Prover.Exec.kCell, pow_add, hmo c, show g ^ o.fp = addressOfIndex o.fp from rfl, gmulA, hmsg c]
      exact msg_read hread h9 c
    · have := gpow_shift htk o.fp 0
      rw [Nat.add_zero, Nat.add_zero, htok hlk] at this
      rw [this]
      exact hread _ (List.mem_append_right _ List.mem_cons_self)
    · have hcell : ∀ n < o.outs.length, ∃ v, r.img.read (g ^ (o.fp + (out' + n))) = some v := fun n hn ↦
        ⟨_, by rw [gpow_shift hou o.fp n]; exact out_read hread hout hn⟩
      unfold LeanVM.Prover.Exec.kWrites at hx
      split at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have h1 := hw0 (by simp [*])
        have h2 := hw1 (by simp [*])
        rcases hx with rfl | rfl
        · simpa using hcell 0 (by omega)
        · exact hcell 1 (by omega)
      · simp only [List.mem_append] at hx
        rcases hx with hx | hx <;> split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
          subst hx
        · simpa using hcell 0 (hw0 (by simp [*]))
        · exact hcell 1 (hw1 (by simp [*]))
    · unfold LeanVM.Prover.Exec.kMore at hd
      split at hd
      · rw [List.mem_singleton] at hd
        subst hd
        rename_i hm
        obtain ⟨v, hv⟩ : ∃ v, r.img.read (g ^ (o.fp + (out' + 2))) = some v :=
          ⟨_, by rw [gpow_shift hou o.fp 2]; exact out_read hread hout (by have := hw2 hm; omega)⟩
        exact ⟨v, hv⟩
      · cases hd
  | _ => exact hOp.elim

/-- **Each `KECCAK` atom of a node instance holds at a row of the table**, on a valid execution: its
occurrence's step is a row of it, on the words of its cells. -/
theorem keccakAtomsAt (hr : r.OkPre) (hv : ValidExecution guestProgram r.input r.exec) : KeccakAtomsAt r := by
  intro I hI f σ bufs kids hIt msgs tok outs imm flags ha
  obtain ⟨rd, hH, hX⟩ := hr.honest
  have hocc := B2C.treeOccs_mem (hX.covers.valid hH.toHonest) I hI f σ bufs kids hIt msgs tok outs imm flags ha
  have hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram) := hv.2.1
  obtain ⟨rg, hrg, hA⟩ := forall₂_mem_left (r.trace hr hrun).2 hocc
  have T := KeccakTable.ofValid hv
  obtain ⟨n', hn', others, hperm⟩ := T.steps
  obtain rfl := run_final_unique hrun hn'
  obtain ⟨q, hq, hqr⟩ := T.exists_pos (hperm.subset (List.mem_append_left _ hrg))
  obtain ⟨⟨p, ins, -, hfetch, ⟨m0, m1, m2, m3, m4, m5, run, b8, tok', out, rfl, h9, hmsg, htok, hout, hw0, hw1, hw2⟩,
    rfl⟩, hread⟩ := hA
  refine ⟨q, lt_of_lt_of_eq hq (KeccakTable.rows_eq T).symm,
    (T.keccakAt_row (msgs := msgs.map σ) (tokw := σ tok) (outs := outs.map σ) hfetch hq hqr
      (fun c _ w hw ↦ ?_) (fun hlk w hw ↦ ?_) (fun h0 w hw ↦ ?_) (fun h1 w hw ↦ ?_) (fun h2 w hw ↦ ?_)).1⟩
  · rw [gmulA, hmsg c, msg_read hread h9 c] at hw
    have hc : (c : ℕ) < msgs.length := by rw [h9]; exact c.isLt
    rw [← Option.some.inj hw, Core.cells9]
    simp [List.getElem?_eq_getElem hc, List.getD_eq_getElem?_getD]
  · rw [gmulA, htok hlk, hread _ (List.mem_append_right _ List.mem_cons_self)] at hw
    exact (Option.some.inj hw).symm
  · have hn : 0 < outs.length := hw0 h0
    rw [gmulA, show out = out + 0 from rfl, out_read hread hout hn] at hw
    rw [← Option.some.inj hw]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  · have hn : 1 < outs.length := hw1 h1
    rw [gmulA, out_read hread hout hn] at hw
    rw [← Option.some.inj hw]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  · have hn : 2 < outs.length := hw2 h2
    rw [gmulA, out_read hread hout hn] at hw
    rw [← Option.some.inj hw]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]


/-- On a path of a loop helper returning only at its end, a last call, its closing one. -/
private theorem loop_lastCall {fn : Core.Fn} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hl : fn.loop = true) (hok : B2C.lastOkC fn.body = true) :
    ∃ c, (calls es).getLast? = some c ∧ c.f = fn.id := by
  obtain ⟨A, c, args, hb⟩ := B2C.loop_split hl
  obtain ⟨A', vs', hb', hA'⟩ := B2C.lastOkC_split hok
  rw [hb, show A ++ [Stmt.callIf c fn.id args, .ret []] =
    (A ⧺ [.callIf c fn.id args]) ⧺ [.ret []] by simp] at hb'
  obtain ⟨rfl, -⟩ := List.append_inj' hb' rfl
  rw [B2C.noRetList_append] at hA'
  rw [hb, B2C.walk_appendC] at hw
  rcases B2C.walk_noRetC A ((Bool.and_eq_true _ _).mp hA').1 with ⟨eA, h1⟩ | h1
  · have hw2 : walk σ [Stmt.callIf c fn.id args, .ret []] =
        .ret [Ev.inK c, if σ c = 0 then Ev.skip fn.id args else Ev.call fn.id args []] [] := rfl
    rw [h1, hw2] at hw
    simp only [Out.seq, Out.pre, Out.ret.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    refine ⟨⟨fn.id, args, [], !(decide (σ c = 0))⟩, ?_, rfl⟩
    simp [calls, List.filterMap_append, B2C.callIf_ev]
  · rw [h1] at hw
    cases hw

/-- **A loop helper's next iteration**: a node instance of a loop helper `f` has an instance of `f` at
`I.fp + fs f`, its tail call's (a node if taken, a phantom if not). -/
theorem Ref.loop_next (hr : r.OkPre) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids)
    (hl : coreProgram.loop f = true) :
    ∃ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, J.fp = I.fp + B2C.fs f ∧ J.t.name = f := by
  obtain ⟨rd, hH, hX⟩ := hr.honest
  rcases insts_good r.T _ r.hdr (hX.covers.valid hH.toHonest) I hI with ⟨args, rets, hv⟩ | ⟨_, _, hph⟩
  swap
  · rw [ht] at hph; cases hph
  rw [ht] at hv
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
  have hfl : fn.loop = true := by rw [← Program.loop_of_find? hf]; exact hl
  have hid : fn.id = f := Program.id_of_find? hf
  obtain ⟨j, hj⟩ : ∃ j, B2C.idxOf f = some j := by
    cases h : B2C.idxOf f with
    | none => rw [B2C.find?_none h] at hf; cases hf
    | some j => exact ⟨j, rfl⟩
  obtain ⟨i, rfl, hi, -, hfind, hcore, -, -, h1, hlt⟩ := B2C.fn_of_idx hj
  obtain rfl : fn = coreProgram[i] := Option.some.inj (hf.symm.trans hfind)
  have hlast := (B2C.cplOk_all (i + 1) h1 hlt).last
  rw [hcore] at hlast
  obtain ⟨c, hc, hcf⟩ := loop_lastCall hw hfl hlast
  have hkv := B2C.kidsValid_get hk
  have hne : (calls es) ≠ [] := fun h ↦ by rw [h] at hc; cases hc
  have hlen : 0 < (calls es).length := List.length_pos_of_ne_nil hne
  have hci : (calls es)[(calls es).length - 1]? = some c := by
    rw [← hc, List.getLast?_eq_getElem?]
  obtain ⟨k, hkk, hkn, -⟩ := hkv.2 _ c hci
  have hkids : I.t.kids ≠ [] := by
    rw [ht]; intro h; simp only [Tree.kids] at h; rw [h] at hkk; simp at hkk
  have hloopI : coreProgram.loop I.t.name = true := by rw [ht]; exact hl
  have hgl := honest_kidFps_getLast? hI hloopI hkids
  obtain ⟨J, hJ, hJt, hJfp, -⟩ := honest_kid hI (k := k) (i := (calls es).length - 1) (by rw [ht]; exact hkk)
  have hlenF : I.kidFps.length = (calls es).length := by
    rw [honest_kidFps hI, List.length_map, length_kidPos, List.length_map, ht]
    exact hkv.1
  rw [List.getLast?_eq_getElem?, hlenF, hJfp] at hgl
  rw [ht] at hgl
  simp only [Tree.name, Option.some.injEq] at hgl
  refine ⟨J, hJ, hgl, ?_⟩
  rw [hJt, hkn, hcf, hid]

end

end LeanVM.Guest.EndExec
