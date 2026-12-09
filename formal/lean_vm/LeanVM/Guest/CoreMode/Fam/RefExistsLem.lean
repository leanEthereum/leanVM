/-
  LeanVM.Guest.CoreMode.Fam.RefExistsLem

  What `ref_exists` reads of the guest and of a re-tokened reference besides the construction: the table selectors
  and hint-only values read no token value (`armsTok_guest`, `extra_notKinded`), the halting slot holds no `KECCAK`
  (`final_unlinked`), a twin's occurrences keep their tokens (`occTok_twin`) and a `KECCAK` step's cells lie below
  `maxCells` (`kCells_lt`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefRetokExists
public import LeanVM.Guest.CoreMode.Fam.RefKSpecExact
public import LeanVM.Guest.B2C.ArmsFresh
public import LeanVM.Guest.Bridge.ProgAlDefs
import LeanVM.Prover.ExecuteSound
import LeanVM.Guest.CoreMode.Fam.RefTypedTrace
import LeanVM.Guest.CoreMode.Fam.RefRetok
import LeanVM.Guest.CoreMode.Fam.RefValid
import LeanVM.Guest.B2C.Cells
import LeanVM.Guest.B2C.FrameAll
import LeanVM.Guest.Code
import LeanVM.Guest.CoreMode.Fam.RefCode
import LeanVM.Guest.Bytecode
import LeanVM.Guest.SoundBase
import LeanVM.Guest.EndExecXOp
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Prover.ExecuteCompleteLog
import LeanVM.Semantics.Lemmas

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Prover.Exec

@[expose] public section

/-! ## Static facts of the guest -/

section Static

open LeanVM.Guest.B2C

/-- An arm's selector is no token value of its function (by compiled index). -/
noncomputable def armTokOk (k : ℕ) (a : ℕ × ℕ × ℕ) : Bool := !bitK (tokJ k) a.1

/-- Neither selector of a chained `match` is a token value of its function. -/
noncomputable def chainTokOk (k : ℕ) (ch : ℕ × ℕ × List ℕ × ℕ × ℕ) : Bool :=
  !bitK (tokJ k) ch.2.1 && !bitK (tokJ k) ch.2.2.2.1

/-- Both checks, in one declaration: they read the same functions' token values. -/
theorem plumbs_tok : armsCheck armTokOk Data.plumbs 0 = true ∧ chainsCheck chainTokOk Data.plumbs 0 = true := by
  decide +kernel

/-- **No table selector is a token value of its function.** -/
theorem armsTok_guest : ArmsTok guestTk := by
  refine ⟨fun f j hj a ha => ?_, fun f j hj ch hch => ?_⟩
  · obtain ⟨rfl, -⟩ := idxOf_eq_some hj
    have h := armsCheck_spec plumbs_tok.1 _ a ha
    simp only [armTokOk, Nat.add_zero, bitK_eq, Bool.not_eq_true'] at h
    rw [guestTk_eq]; exact h
  · obtain ⟨rfl, -⟩ := idxOf_eq_some hj
    have h := chainsCheck_spec plumbs_tok.2 _ ch hch
    simp only [chainTokOk, Nat.add_zero, bitK_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [guestTk_eq, guestTk_eq]; exact h

/-- A hint-only value of compiled function `j` is no token value and no temporary of it. -/
noncomputable def extraOk (j : ℕ) : Bool :=
  (Bridge.extraOf j).all fun p => !bitK (tokJ j) p.1 && !memK p.1 (armTemps j)

/-- The check over every compiled function, `__jump_tables` holding no hint-only value. -/
theorem extras_ok : (List.range nFns).all extraOk = true ∧ Bridge.extraOf 0 = [] := by
  decide +kernel

/-- **No hint-only value is a token value or a temporary of its function.** -/
theorem extra_notKinded : ∀ f, ∀ p ∈ refExtra f, ¬ Kinded f ⟨[], 0, p.1⟩ := by
  intro f p hp hk
  unfold refExtra at hp
  cases hj : idxOf f with
  | none => rw [hj, Option.getD_none, extras_ok.2] at hp; exact List.not_mem_nil hp
  | some j =>
    rw [hj, Option.getD_some] at hp
    obtain ⟨i, rfl, hi, -, hf, hc, -, -, -, h2⟩ := fn_of_idx hj
    have h := List.all_eq_true.mp extras_ok.1 (i + 1) (List.mem_range.mpr h2)
    simp only [extraOk, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', bitK_eq, memK_eq] at h
    obtain ⟨ht, hm⟩ := h p hp
    obtain ⟨rfl, -⟩ := idxOf_eq_some hj
    rcases hk with hk | hk
    · simp [guestTk_eq, ht] at hk
    · rw [Program.temps, hf, ← hc] at hk
      have : p.1 ∈ armTemps (i + 1) := by
        rw [← armTemps_eq]; exact List.mem_map_of_mem (f := V.idx) hk
      simp [this] at hm

end Static

/-! ## The halting slot -/

/-- **The guest's halting slot holds no `KECCAK`**: the state a run halts in is no linked one's. -/
theorem final_unlinked {adv : Advice} {C : Ctx} (hC : Ctx.of guestProgram adv = .ok C) {pc fp : ℕ}
    (h : (⟨g ^ pc, g ^ fp⟩ : Registers K) = Registers.final guestProgram) {ins : Array ℕ} {tok out : ℕ} {imm : K}
    {fl : KeccakFlags} (hop : C.ops[pc]? = some (.keccak ins tok out imm fl)) : fl.linked = false := by
  exfalso
  obtain ⟨hsize, -⟩ := ctx_of_spec hC
  obtain ⟨hpc, -⟩ := Array.getElem?_eq_some_iff.mp hop
  rw [hsize, guest_logSize] at hpc
  obtain ⟨i, hf, hio, -⟩ := op_fetch hC hop
  have hk := opcode_of_keccak hio
  have e : pc = 2 ^ 19 - 1 := by
    simp only [Registers.final, LeanIsaProgram.pcFinal, Registers.mk.injEq, guest_logSize] at h
    exact gpow_inj (by omega) (by omega) h.1
  subst e
  have hpad := guest_fetch_pad (le_of_lt codeLen_lt) (by norm_num)
  rw [show (g ^ (2 ^ 19 - 1) : K) = addressOfIndex (2 ^ 19 - 1) from rfl, hpad, Option.some.injEq] at hf
  subst hf
  exact absurd hk (by decide)

/-! ## A `KECCAK` step's cells -/

/-- **A `KECCAK` step's cells lie below `maxCells`**: its message cells and token cell are its occurrence's values'
cells, words of the image; its third output cell lies in its function's frame (`kCellsIn`). -/
theorem kCells_lt {r : Ref} (hr : r.OkPre) {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram)) (hκ : r.κ ≤ 28) :
    ∀ k < r.n, ∀ pc fp ins tok out imm flags, fp < maxCells →
      run guestProgram r.img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
      C.ops[pc]? = some (.keccak ins tok out imm flags) →
      (∀ c, kCell fp ins c < maxCells) ∧ (flags.linked = true → fp + tok < maxCells) ∧
        fp + (out + 2) < maxCells := by
  intro k hk pc fp ins tok out imm flags hfp hrg hop
  obtain ⟨-, -, -, hsm1, hsm2, hsm3⟩ := op_fetch hC hop
  obtain ⟨i0, hf0, hk0⟩ := fetch_keccak hC hop
  have hst := keccakSteps_at hrun hk hrg hf0 hk0
  obtain ⟨o, hoj, hA⟩ := forall₂_getElem? (r.trace hr hrun).2 hst
  have hmem : o ∈ B2C.treeOccs (0, r.T.block B2C.fs coreProgram.loop) r.T := List.mem_of_getElem? hoj
  obtain ⟨⟨p, ins', hcode, hfetch, hKO, hrg'⟩, hread⟩ := hA
  obtain ⟨m0, m1, m2, m3, m4, m5, run', b8, tok', out', rfl, h9, hmsg, htok, hout, hw0, hw1, hw2⟩ := hKO
  obtain ⟨i, op, hpc, hop', hOp, -⟩ := fetch_op hC hfetch
  obtain ⟨hpcE, hfpE⟩ := Registers.mk.inj hrg'
  have hi : pc = i := gpow_inj (pc_lt hC hop) (pc_lt hC hop') (by rw [← hpc, ← hpcE])
  subst hi
  rw [hop, Option.some.injEq] at hop'
  subst hop'
  obtain ⟨-, hfl, htk, hou, l, hl, hlm⟩ := hOp
  subst hfl
  have gfp : g ^ fp = addressOfIndex o.fp := hfpE
  have hmc : 2 ^ r.κ ≤ maxCells := by unfold maxCells; exact Nat.pow_le_pow_right (by norm_num) hκ
  -- a cell at `fp + x` whose power is a value's cell of the occurrence is a word of the image
  have bound : ∀ {x b : ℕ}, x < 2 ^ 30 → g ^ x = addressOfIndex b →
      (∃ w, r.img.read (addressOfIndex (o.fp + b)) = some w) → fp + x < maxCells := by
    intro x b hx hxb ⟨w, hw⟩
    have h1 : r.img.read (g ^ (fp + x)) = some w := by
      rw [pow_add, gfp, hxb, addressOfIndex, addressOfIndex, ← pow_add]; exact hw
    have := lt_of_read hκ (by unfold maxCells at hfp; omega) h1
    omega
  have hl9 : l.length = 9 := by have := hlm.length_eq; simpa using this.symm
  refine ⟨fun c => ?_, fun hlk => ?_, ?_⟩
  · have hc : (c : ℕ) < l.length := by rw [hl9]; exact c.isLt
    have hlc := (List.forall₂_iff_get.mp hlm).2 c (by simp) hc
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at hlc
    have hgx : g ^ (ins.getD c.val 0) = addressOfIndex (B2C.cellJ o.j (o.msgs.getD c default)) := by
      rw [hl, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hc, Option.getD_some,
        hlc, keccakMessageOffset_gpow, hmsg c]
    have hx : ins.getD c.val 0 < 2 ^ 30 := by
      have hil : ins.toList = l := by rw [hl]
      have hm : l[(c : ℕ)] ∈ ins.toList := by rw [hil]; exact List.getElem_mem hc
      have := hsm1 _ hm
      rw [hl, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hc, Option.getD_some]
      omega
    have hc' : (c : ℕ) < o.msgs.length := by rw [h9]; exact c.isLt
    refine bound hx hgx ⟨_, hread _ (List.mem_append_left _ ?_)⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
    exact List.getElem_mem hc'
  · have ht : g ^ tok = addressOfIndex (B2C.cellJ o.j o.tok) := by rw [htk, ← htok hlk]
    exact bound (by omega) ht ⟨_, hread _ (by simp)⟩
  · cases hmo : o.flags.more
    · -- the third output cell in the frame
      obtain ⟨I, hI, bufs, kids, hIt, hIfp, hev⟩ := B2C.mem_treeOccs (hdr := r.hdr) hmem
      have hfind : ∃ fn, coreProgram.find? o.j = some fn := by
        rw [hIt] at hev
        unfold Memory.Tree.events at hev
        simp only [Memory.Tree.name, Memory.Tree.val] at hev
        cases hf : coreProgram.find? o.j with
        | none => simp [hf] at hev
        | some fn => exact ⟨fn, rfl⟩
      obtain ⟨fn, hf⟩ := hfind
      obtain ⟨j, hj⟩ := B2C.idxOf_of_find hf
      obtain ⟨n0, rfl, -, -, -, -, hfs, -, h1, h2⟩ := B2C.fn_of_idx hj
      obtain ⟨hjo, -⟩ := B2C.idxOf_eq_some hj
      have hok := insOk_code h2 (by rw [hjo]; exact List.mem_of_getElem? hcode)
      simp only [insOk, kCellsIn, Bool.and_eq_true, Nat.blt_eq] at hok
      have hF := ckF_eq h1 h2
      have hw : I.fp + B2C.fs o.j ≤ r.T.total B2C.fs := by
        have := honest_within_node hI hIt (by rw [hIt]; have := B2C.two_le_fs o.j; simp only [Memory.Tree.fsz]; omega)
        rwa [hIt] at this
      have htot : r.T.total B2C.fs ≤ 2 ^ r.κ := le_two_pow_logMem _
      have hle : o.fp + B2C.fs o.j ≤ maxCells := by rw [← hIfp]; exact hw.trans (htot.trans hmc)
      have hm28 : maxCells = 2 ^ 28 := rfl
      have hout2 : out' + 2 < B2C.fs o.j := by rw [hfs, ← hF]; exact hok.2.1
      have hfo : fp = o.fp := gpow_inj (by omega) (by omega) gfp
      have hoo : out = out' := gpow_inj (by omega) (by omega) hou
      omega
    · have h3 := hw2 hmo
      have hgo : g ^ (out + 2) = addressOfIndex (B2C.cellJ o.j (o.outs.getD 2 default)) := by
        rw [← hout 2 (by omega), pow_add, hou, addressOfIndex, addressOfIndex, pow_add]
      refine bound (by omega) hgo ⟨_, hread _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_))⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _

/-! ## Twins' occurrences -/

section Twin

open LeanVM.Guest.B2C

variable {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {W : ℕ → E} {N : ℕ}

/-- **Two occurrences of one atom**, the second's valuation the first's at the atom's values. -/
def OccSame (o1 o2 : KOcc) : Prop :=
  o2.j = o1.j ∧ o2.fp = o1.fp ∧ o2.msgs = o1.msgs ∧ o2.tok = o1.tok ∧ o2.outs = o1.outs ∧ o2.imm = o1.imm ∧
    o2.flags = o1.flags ∧ ∀ v ∈ o1.msgs ++ o1.tok :: o1.outs, o2.σ v = o1.σ v

theorem evOccs_same {j fp : ℕ} {σ1 σ2 : Val} {Dk1 Dk2 : ℕ → List KOcc}
    (hD : ∀ i, List.Forall₂ OccSame (Dk1 i) (Dk2 i)) {es0 : List Ev}
    (hσ : ∀ msgs tok outs imm fl, Ev.atom (.keccak msgs tok outs imm fl) ∈ es0 →
      ∀ v ∈ msgs ++ tok :: outs, σ2 v = σ1 v) :
    ∀ (n : ℕ) (es : List Ev), (∀ e ∈ es, e ∈ es0) →
      List.Forall₂ OccSame (evOccs j fp σ1 Dk1 n es) (evOccs j fp σ2 Dk2 n es)
  | _, [], _ => by simp only [evOccs]; exact .nil
  | n, e :: es, h => by
    rw [evOccs, evOccs]
    refine List.rel_append ?_ (evOccs_same hD hσ _ es fun e he => h e (List.mem_cons_of_mem _ he))
    cases e with
    | atom a =>
      cases a with
      | keccak msgs tok outs imm fl =>
        exact .cons ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hσ msgs tok outs imm fl (h _ List.mem_cons_self)⟩ .nil
      | _ => exact .nil
    | inK _ => exact .nil
    | call g args rets => exact hD n
    | skip g args => exact .nil

/-- A twin's `KECCAK` atom's values: one word in both, the twins' token words being one map's. -/
theorem tv_atom {f : FnId} {σ1 σ2 : Val} (hs : TV tk W W N tT true f σ1 σ2)
    {bufs : List ℕ} {kids : List Memory.Tree} {msgs : List V} {tok : V} {outs : List V} {imm : ℕ} {fl : KeccakFlags}
    (ha : Ev.atom (.keccak msgs tok outs imm fl) ∈ (Memory.Tree.node f σ1 bufs kids).events coreProgram) :
    ∀ v ∈ msgs ++ tok :: outs, σ2 v = σ1 v := by
  intro v hv
  obtain ⟨hoff, ⟨fn, es, vs, hf, hw, hn⟩, -⟩ := hs
  rw [events_node hf hw] at ha
  have hu : ∃ e ∈ es, v ∈ e.uses := ⟨_, ha, by simpa [Ev.uses, atomUses] using hv⟩
  by_cases hd : DV tk f v
  · rcases hd with ht | ht
    · obtain ⟨j, -, e1, e2⟩ := hn v ht (Or.inr (Or.inl hu))
      rw [e1, e2]
    · exact absurd ht (not_temp_named hf hw (Or.inr (Or.inl hu)))
  · exact hoff v hd

mutual
/-- **Twins' occurrences correspond**, one word map's twins at each atom's values. -/
theorem treeOccs_same (hTT : TokTyped coreProgram tk tr) :
    ∀ (t1 t2 : Memory.Tree) (p : ℕ × ℕ), t1.Twin (TV tk W W N tT) t2 →
      List.Forall₂ OccSame (treeOccs p t1) (treeOccs p t2)
  | .node f σ1 b ks1, .node f' σ2 b' ks2, p, h => by
    rw [twin_node] at h
    obtain ⟨hf, hb, hs, hk⟩ := h
    subst f' b'
    simp only [treeOccs]
    rw [events_tv hTT hs (bufs := b) (ks := ks1), twinKids_map_sz hk]
    exact evOccs_same (fun i => kidsOccs_same hTT ks1 ks2 _ hk i) (fun msgs tok outs imm fl ha =>
      tv_atom hs ha) 0 _ fun _ he => he
  | .phantom .., .phantom .., _, _ => by simp only [treeOccs]; exact .nil
  | .node .., .phantom .., _, h => (not_twin_np h).elim
  | .phantom .., .node .., _, h => (not_twin_pn h).elim

theorem kidsOccs_same (hTT : TokTyped coreProgram tk tr) :
    ∀ (ks1 ks2 : List Memory.Tree) (ps : List (ℕ × ℕ)), Memory.Tree.TwinKids (TV tk W W N tT) ks1 ks2 →
      ∀ i, List.Forall₂ OccSame ((kidsOccs ps ks1).getD i []) ((kidsOccs ps ks2).getD i [])
  | [], [], ps, _, i => by cases ps <;> simp [kidsOccs]
  | k1 :: ks1, k2 :: ks2, [], _, i => by simp [kidsOccs]
  | k1 :: ks1, k2 :: ks2, p :: ps, h, i => by
    rw [twinKids_cons] at h
    cases i with
    | zero => simp only [kidsOccs, List.getD_cons_zero]; exact treeOccs_same hTT k1 k2 p h.1
    | succ i => simp only [kidsOccs, List.getD_cons_succ]; exact kidsOccs_same hTT ks1 ks2 ps h.2 i
  | [], _ :: _, _, h, _ => absurd h (by simp [Memory.Tree.TwinKids])
  | _ :: _, [], _, h, _ => absurd h (by simp [Memory.Tree.TwinKids])
end

/-- **Corresponding occurrences hold the same tokens**, each `more` one of the second with its three outputs. -/
theorem occTok_same {cont : ℕ → Option ℕ} {occs1 occs2 : List KOcc} (h : List.Forall₂ OccSame occs1 occs2)
    (hm : ∀ o ∈ occs2, o.flags.more = true → 3 ≤ o.outs.length) (ok : OccTok W cont occs1) :
    OccTok W cont occs2 := by
  intro j o2 ho2
  obtain ⟨o1, ho1, hj, hfp, hmsg, htok, houts, himm, hfl, hσ⟩ := forall₂_getElem? h ho2
  obtain ⟨t1, t2, t3⟩ := ok j o1 ho1
  rw [hfl]
  refine ⟨fun hmo => ?_, fun hl => ?_, t3⟩
  · have h3 := hm o2 (List.mem_of_getElem? ho2) (hfl ▸ hmo)
    rw [houts] at h3 ⊢
    have hmem : o1.outs.getD 2 default ∈ o1.msgs ++ o1.tok :: o1.outs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.getElem_mem _))
    rw [hσ _ hmem]
    exact t1 hmo
  · obtain ⟨w, hw, he⟩ := t2 hl
    exact ⟨w, hw, by rw [htok, hσ _ (by simp)]; exact he⟩

end Twin

end

end LeanVM.Guest.EndExec
