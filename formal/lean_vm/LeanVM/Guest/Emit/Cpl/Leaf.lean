/-
  LeanVM.Guest.Emit.Cpl.Leaf

  The statements that do not branch, on the path: an atom, a call, a conditional call or a loop
  tail, a dispatch, a return.
-/

module

public import LeanVM.Guest.Emit.Cpl.Step
import LeanVM.Guest.Emit.Cpl.Call
import LeanVM.Guest.B2C.CplPath
import LeanVM.Guest.Emit.Cpl.Atom
import LeanVM.Parameters.Field

/-!
# Statements without blocks

For a statement `t` the walk lifts (`liftH`), from `st` with companion `c` to `f st` with the hook's
companion: `concl_leaf` turns its run, its names and its sites into `Concl`. `leaf_atom`, `leaf_call`,
`leaf_callIf`, `leaf_dispatch`, `leaf_ret` give each kind's.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

section

variable {j : ℕ} {X : Ctx} {cl : V → ℕ} {q : Q} {fin : St} {σ : Val} {es : List Ev} {vs : List V}

set_option quotPrecheck false in
local notation "H" => hooks X cl (coreOf j).params.length q

theorem eff_stmt (t : Core.Stmt) {st st' : St} {c : CplK.CS} (hb : Grows c.base st) (h : Grows st st') (op : Opcode) :
    Eff ((H).stmt t st st' c) st' op = Eff c st op + spanC st st' op := by
  rw [hooks_stmt]
  unfold Eff
  dsimp only
  rw [spanAdd_f, spanC_refl, spanC_trans hb h]
  omega

/-- **A statement the walk lifts gives `Concl`** from its names, its sites and its run. -/
theorem concl_leaf (t : Core.Stmt) {f : St → St} {st : St} {c : CplK.CS} {pre : List Ev} {o : Out}
    (hb : Grows c.base st) (hg : Grows st (f st))
    (hn : ∀ e, o = .fall e → NmOk (coreOf j).params (pre ++ e) ((H).stmt t st (f st) c).nm)
    (hgood : Good j st (f st) o.evs)
    (hrun : ∀ {P : Registers K → Prop} {Dk : ℕ → List (Registers K → Prop)} {κ : ℕ} (L : MemoryImage κ) (fp : ℕ)
      (kfps : List ℕ) (hdr : Parameters.E × Parameters.E)
      (ck : List (Opcode → ℕ)), MEnv j L fp σ es vs kfps hdr ck P Dk → ScOk X L fp st.sc →
      ∃ (r : Registers K) (c' : Opcode → ℕ),
        RunT guestProgram L P (evDems L j fp σ Dk (calls pre).length o.evs) (reg X fp st.pc) r c' ∧
        (∀ op, kS ck (calls pre).length op + c' op ≤ spanC st (f st) op + kS ck (calls (pre ++ o.evs)).length op) ∧
        ((Done j L fp σ vs r ∧ ((∃ e v, o = .ret e v) ∨ (f st).tail = true)) ∨
          ((∃ e, o = .fall e) ∧ r = reg X fp (f st).pc ∧ ScOk X L fp (f st).sc))) :
    Concl j X σ es vs (st, c) (f st, (H).stmt t st (f st) c) pre o := by
  refine ⟨hn, hgood, fun L fp kfps hdr ck M hsc ↦ ?_⟩
  obtain ⟨r, c', h1, h2, h3⟩ := hrun L fp kfps hdr ck M hsc
  refine ⟨r, c', h1, fun op ↦ ?_, h3⟩
  dsimp only
  rw [eff_stmt t hb hg op]
  have := h2 op
  omega

/-- A segment of the run that ends where the statement does. -/
theorem run_of_seg {κ : ℕ} {L : MemoryImage κ} {fp : ℕ} {P : Registers K → Prop} {D : List (Registers K → Prop)}
    {st st' : St} {k : Opcode → ℕ} (h : Seg X L fp P st st' k D) (hsc : ScOk X L fp st.sc) (ho : OwnP X fp P st st') :
    ∃ (r : Registers K) (c' : Opcode → ℕ), RunT guestProgram L P D (reg X fp st.pc) r c' ∧
      (∀ op, c' op = spanC st st' op + k op) ∧ r = reg X fp st'.pc ∧ ScOk X L fp st'.sc := by
  obtain ⟨h1, h2⟩ := h hsc ho
  exact ⟨_, _, h1, fun _ ↦ rfl, rfl, h2⟩

/-! ## Atoms -/

theorem atomStep_fst (s : Site) (nm : ℕ) (a : Core.Atom) : (atomStep cl q s nm a).1 = atomOk cl q s a := by
  cases a <;> rfl

theorem atomStep_snd (s : Site) (nm : ℕ) (a : Core.Atom) : (atomStep cl q s nm a).2 = addN q nm (atomUses a) := by
  cases a <;> simp only [atomStep, atomUses, addN_append]

theorem namedOf_mem {params : List V} {es : List Ev} {vs : List V} {e : Ev} (he : e ∈ es) {v : V} (hv : v ∈ e.uses) :
    v ∈ namedOf params es vs := by
  unfold namedOf
  simp only [List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inr ⟨e, he, hv⟩)

theorem mem_of_es {pre post e : List Ev} {x : Ev} (hes : es = pre ++ e ++ post) (hx : x ∈ e) : x ∈ es := by
  rw [hes]; simp [hx]

/-- **An atom's statement.** -/
theorem leaf_atom (S : SEnv j X cl q fin σ es vs) (a : Core.Atom) {st : St} {c : CplK.CS} {pre post : List Ev}
    (hes : es = pre ++ [.atom a] ++ post) (hb : Grows c.base st) (hnm : NmOk (coreOf j).params pre c.nm)
    (hW : Weak (sAtom X cl q.fs (coreOf j).params.length a st) fin)
    (hok : ((H).stmt (.atom a) st (sAtom X cl q.fs (coreOf j).params.length a st) c).ok = true) :
    Concl j X σ es vs (st, c) (sAtom X cl q.fs (coreOf j).params.length a st,
      (H).stmt (.atom a) st (sAtom X cl q.fs (coreOf j).params.length a st) c) pre (.fall [.atom a]) := by
  have hg := (adv_sAtom X cl q.fs (coreOf j).params.length a st).gr
  rw [hooks_stmt, Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨-, hpre⟩, hat⟩ := hok
  simp only [stmtStep, atomStep_fst] at hat
  refine concl_leaf (.atom a) hb hg (fun e he ↦ ?_) (good_nil (by rw [show (Out.fall [Ev.atom a]).evs = [Ev.atom a] from rfl, calls_none rfl]; rfl)) ?_
  · cases he
    rw [hooks_stmt]
    dsimp only [stmtStep]
    rw [atomStep_snd]
    exact hnm.addN fun v hv ↦ by simpa [Ev.uses] using hv
  · intro P Dk κ L fp kfps hdr ck M hsc
    have hev : Ev.atom a ∈ es := mem_of_es hes (List.mem_singleton_self _)
    unfold sAtom at hW ⊢
    rcases hp : pop st with ⟨s, st0⟩
    rw [hp] at hW hat hpre
    dsimp only at hW hat hpre ⊢
    have hS := statOk_of (L := L) (fp := fp) S.stat fun p hp' h2 hf ↦ M.frame.stat p hp' h2 (S.fs ▸ hf)
    have hhd : ∃ v, L.read (addressOfIndex (fp + 0)) = some v := ⟨_, M.frame.hdr0⟩
    have hga := (adv_emitAtomK X cl s a (plumbs X s.pre st0)).gr.trans hW.gr
    have hp' := pop_snd hp
    have s1 : Seg X L fp P st st0 0 := Seg.keeps ⟨hp'.1, hp'.2.1⟩ fun h ↦ by rw [hp'.2.2.1]; exact h
    have s2 : Seg X L fp P st0 (plumbs X s.pre st0) 0 := seg_plumbs S.code S.sfx S.nofail hS hhd hpre hga
    have env : AtomEnv (L := L) (fp := fp) cl q σ a :=
      ⟨fun v hv hk ↦ vread S M (namedOf_mem hev (by simpa [Ev.uses] using hv)) hk,
       fun t ht hk ↦ by
         obtain ⟨h2, hf⟩ := inF_spec hk
         rw [S.cl] at h2 hf ⊢; rw [S.fs] at hf; rw [rd_add']
         exact M.frame.tmp _ hev t (by simpa [Ev.tmps] using ht) h2 hf,
       M.ev _ hev,
       fun p r rs he ↦ by
         subst he
         rw [S.cl]
         exact M.frame.addr (p, r) (List.mem_filterMap.mpr ⟨_, hev, rfl⟩)⟩
    have s3 := seg_atom (P := P) S.code S.sfx S.nofail (S.hm M) hat env hW.gr
    have := Seg.trans (adv_pop' hp).gr ((adv_plumbs _ _ _).trans (adv_emitAtomK _ _ _ _ _)).gr s1
      (Seg.trans (adv_plumbs _ _ _).gr (adv_emitAtomK _ _ _ _ _).gr s2 s3)
    obtain ⟨r, c', h1, h2, h3, h4⟩ := run_of_seg this hsc (S.ownP M hW.gr)
    have himp : List.Forall₂ (fun d d' ↦ ∀ r, d r → d' r) (atomD X fp (plumbs X s.pre st0) a)
        (evDem L j fp σ Dk (calls pre).length (.atom a)) := by
      cases a with
      | keccak msgs tok outs imm f =>
        refine .cons (fun r hr ↦ ?_) .nil
        subst hr
        obtain ⟨ins, hins, hk⟩ := keccakOf_of S.code S.cl (keccakAtE_of S.sfx S.nofail hW.gr)
        refine ⟨⟨_, ins, hins, by rw [← S.ctx.1]; exact (S.code.fetch _ _ hins).1, hk, by unfold reg; rw [S.ctx.1]⟩,
          fun v hv ↦ ?_⟩
        simp only [CplK.atomOk, Bool.and_eq_true] at hat
        obtain ⟨⟨hm, ht⟩, ho⟩ := hat
        have hok : vOk cl q v = true := by
          rcases List.mem_append.mp hv with hv | hv
          · exact vsOk_mem hm hv
          · rcases List.mem_cons.mp hv with rfl | hv
            · exact ht
            · exact vsOk_mem ho hv
        rw [← S.cl, ← rd_add']
        exact env.hv v (by simpa [atomUses] using hv) hok
      | _ => exact .nil
    refine ⟨r, c', ?_, fun op ↦ by
      rw [h2, show (Out.fall [Ev.atom a]).evs = [Ev.atom a] from rfl, calls_append, calls_none rfl, List.append_nil]
      simp only [Pi.zero_apply]; omega, Or.inr ⟨⟨_, rfl⟩, h3, h4⟩⟩
    rw [show (Out.fall [Ev.atom a]).evs = [Ev.atom a] from rfl, evDems_single]
    exact h1.imp himp


/-! ## Calls -/

theorem land_land2 (x : ℕ) : Nat.beq (Nat.land (Nat.land x 1) 2) 2 = false := by
  have : Nat.land (Nat.land x 1) 2 = 0 := by
    show (x &&& 1) &&& 2 = 0
    rw [Nat.and_assoc, show (1 : ℕ) &&& 2 = 0 from rfl, Nat.and_zero]
  rw [this]; rfl

theorem statImm_entry {c : ℕ} {f : FnId} (h : statImm X q c (.entry f) = true) :
    ∃ e, entryOf X f = some e ∧ immVal X (.entry f) = ofK (addressOfIndex e) := by
  simp only [statImm, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · simp only [immOk, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · rename_i e he
      exact ⟨e, he, by simp only [immVal, he]⟩
    · cases h
  · cases h

theorem vsOk_cells {vs' : List V} (h : vsOk cl q vs' = true) (k : ℕ) (hk : k < vs'.length) :
    vOk cl q vs'[k] = true := vsOk_mem h (List.getElem_mem hk)

theorem cellsOfK_get {vs' : List V} {k : ℕ} (hk : k < (cellsOfK cl vs').length) :
    (cellsOfK cl vs')[k] = cl (vs'[k]'(by simpa [cellsOfK] using hk)) := by
  simp [cellsOfK]

/-- **A call site's code runs** (`emitCall` without a tail call's copies), its frame's words from
`MEnv` and the completeness checks: call `i` of the path, `c0` its condition's word. -/
theorem seg_callSite (S : SEnv j X cl q fin σ es vs) {κ : ℕ} {L : MemoryImage κ} {fp : ℕ} {kfps : List ℕ}
    {hdr : Parameters.E × Parameters.E} {ck : List (Opcode → ℕ)} {P : Registers K → Prop}
    {Dk : ℕ → List (Registers K → Prop)} (M : MEnv j L fp σ es vs kfps hdr ck P Dk) {i : ℕ} {cc : Call}
    (hci : (calls es)[i]? = some cc)
    (hnamed : ∀ v ∈ cc.args ++ cc.rets, v ∈ namedOf (coreOf j).params es vs)
    {form nfp en oc : ℕ} {stI : St}
    (hg : Grows (emitCall form cc.f nfp en oc (cellsOfK cl cc.args) (cellsOfK cl cc.rets) stI) fin)
    (h2 : Nat.beq (Nat.land form 2) 2 = false)
    (hen : statImm X q en (.entry cc.f) = true) (hnfp : inF q nfp = true) (hA : vsOk cl q cc.args = true)
    (hR : vsOk cl q cc.rets = true) (hnl : ¬((coreOf j).loop = true ∧ i + 1 = (calls es).length))
    (hself : Nat.beq (Nat.land form 1) 1 = true → memN (Nat.add 2 cc.args.length) (selfsOf q.selfs cc.f) = true)
    (hsite : siteOk q cc.args cc.rets nfp 0 (Nat.add X.entry (Nat.sub (emitCall form cc.f nfp en oc
      (cellsOfK cl cc.args) (cellsOfK cl cc.rets) stI).pc cc.rets.length)))
    {c0 : Parameters.E} (hoc : L.read (addressOfIndex fp * addressOfIndex oc) = some c0) (hK : IsInK c0)
    (htk : c0 ≠ 0 → cc.taken = true) (hR0 : c0 = 0 → cc.rets = []) :
    Seg X L fp P stI (emitCall form cc.f nfp en oc (cellsOfK cl cc.args) (cellsOfK cl cc.rets) stI)
      (if c0 = 0 then 0 else ck.getD i 0) (if c0 = 0 then [] else Dk i) := by
  have hlen : i < kfps.length := by rw [M.frame.len]; exact (List.getElem?_eq_some_iff.mp hci).1
  have hk := List.getElem?_eq_getElem hlen
  obtain ⟨s', hs', hq, ht, hr⟩ := siteOk_spec hsite
  rw [siteBy_eq S.sites cc] at hs'
  obtain ⟨e, hee, hent⟩ := statImm_entry hen
  have hS := statOk_of (L := L) (fp := fp) S.stat fun p hp' h2 hf ↦ M.frame.stat p hp' h2 (S.fs ▸ hf)
  obtain ⟨hkd0, hkd1, hkargs, hkself⟩ := M.frame.kid i cc kfps[i] hci hk
  have hhdr := kidHdr_site (fp := fp) (hdr := hdr) hci hs' hnl
  rw [hhdr] at hkd0 hkd1
  obtain ⟨n2, nf⟩ := inF_spec hnfp
  have hn : L.read (addressOfIndex fp * addressOfIndex nfp) = some (ofK (addressOfIndex kfps[i])) := by
    rw [rd_add', ← hq]
    exact (M.frame.site i cc kfps[i] s' hci hk hs').1 (hq ▸ n2) (by rw [hq, ← S.fs]; exact nf)
  refine seg_emitCall S.code S.sfx S.nofail hg h2 hn hent (statImm_sound S.code.pows hS hen ▸ (rd_add' fp en).symm ▸ rfl)
    (fun k hk' ↦ ?_) (fun h1 ↦ ?_) (by rw [rd_add']; exact hkd1) ?_ ⟨_, by rw [rd_add']; exact M.frame.hdr0⟩ hoc hK
    (fun h0 ↦ ?_) (fun h0 k hk' ↦ ?_) (fun h0 ↦ by rw [hR0 h0]; rfl)
  · have hk2 : k < cc.args.length := by simpa [cellsOfK] using hk'
    refine ⟨σ cc.args[k], ?_, by rw [rd_add']; exact hkargs k hk2⟩
    rw [cellsOfK_get]
    exact vread S M (hnamed _ (List.mem_append_left _ (List.getElem_mem hk2))) (vsOk_cells hA k hk2)
  · have hm := S.selfs _ _ (memN_spec (hself h1))
    rw [rd_add']
    simpa [cellsOfK] using hkself _ hm
  · rw [rd_add', hkd0, hr]
    simp [cellsOfK]
  · obtain ⟨⟨r, hrr, hrun⟩, -⟩ := M.kids.2 i cc kfps[i] hci hk (htk h0)
    rw [S.entry hee] at hrun
    unfold retRegs at hrr
    rw [rd_add', hkd0, rd_add', hkd1] at hrr
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, limb_ofK0] at hrr
    subst hrr
    rw [hr] at hrun
    simpa [reg, cellsOfK] using hrun
  · have hk2 : k < cc.rets.length := by simpa [cellsOfK] using hk'
    refine ⟨σ cc.rets[k], ?_, ?_⟩
    · rw [cellsOfK_get]
      exact vread S M (hnamed _ (List.mem_append_right _ (List.getElem_mem hk2))) (vsOk_cells hR k hk2)
    · obtain ⟨-, hrets⟩ := M.kids.2 i cc kfps[i] hci hk (htk h0)
      rw [rd_add']
      simpa [cellsOfK, Nat.add_assoc] using hrets k hk2


theorem land_land1 (x : ℕ) : Nat.land (Nat.land x 1) 1 = Nat.land x 1 := by
  show (x &&& 1) &&& 1 = x &&& 1
  rw [Nat.and_assoc]; rfl

/-- One site cell written fresh on the path. -/
theorem good_fresh1 {st Y st' : St} {x : ℕ} {evs : List Ev} (hc : siteCells j (calls evs) = [x]) (hx : has x = true)
    (h1 : Adv st Y) (h2 : Adv (freshW x Y) st') (hb : st'.bad = 0) : Good j st st' evs := by
  obtain ⟨hf0, hf1⟩ := fresh_of (Y := Y) hx (by have := h2.bad; omega)
  rw [Good, hc]
  refine ⟨List.nodup_singleton _, fun c hc' ↦ ?_⟩
  rw [List.mem_singleton] at hc'; subst hc'
  refine ⟨?_, h2.may _ hf1⟩
  cases hh : bit st.may c
  · rfl
  · have := h1.may c hh; rw [hf0] at this; cases this

theorem calls_es {pre post : List Ev} {ev : Ev} {cc : Call} (hes : es = pre ++ [ev] ++ post) (hc : ev.call? = some cc) :
    (calls es)[(calls pre).length]? = some cc := by
  rw [hes, List.append_assoc, List.singleton_append]; exact calls_at hc

theorem notLast_of (S : SEnv j X cl q fin σ es vs) {i : ℕ} {cc : Call} (hci : (calls es)[i]? = some cc)
    (h : (!(q.loop && cc.f == q.name)) = true) : ¬((coreOf j).loop = true ∧ i + 1 = (calls es).length) := by
  by_cases hl : (coreOf j).loop = true
  · refine S.notLast hci fun he ↦ ?_
    rw [S.loop, hl, S.name, he] at h
    simp at h
  · exact fun h' ↦ hl h'.1

theorem evDems_callIf {κ : ℕ} {L : MemoryImage κ} {fp : ℕ} {σ' : Val} {Dk : ℕ → List (Registers K → Prop)}
    {n : ℕ} (cv : V) (f : FnId) (args : List V) :
    evDems L j fp σ' Dk n [.inK cv, if σ cv = 0 then .skip f args else .call f args []] =
      if σ cv = 0 then [] else Dk n := by
  rw [evDems_inK]
  split
  · rfl
  · exact List.append_nil (Dk n)

/-- **A call statement.** -/
theorem leaf_call (S : SEnv j X cl q fin σ es vs) (f : FnId) (args rets : List V) {st : St} {c : CplK.CS}
    {pre post : List Ev} (hes : es = pre ++ [.call f args rets] ++ post) (hb : Grows c.base st)
    (hnm : NmOk (coreOf j).params pre c.nm) (hW : Weak (sCall X cl q.fs (coreOf j).params.length f args rets st) fin)
    (hok : ((H).stmt (.call f args rets) st (sCall X cl q.fs (coreOf j).params.length f args rets st) c).ok = true) :
    Concl j X σ es vs (st, c) (sCall X cl q.fs (coreOf j).params.length f args rets st,
      (H).stmt (.call f args rets) st (sCall X cl q.fs (coreOf j).params.length f args rets st) c) pre
      (.fall [.call f args rets]) := by
  have hg := (adv_sCall X cl q.fs (coreOf j).params.length f args rets st).gr
  have hnm' : NmOk (coreOf j).params (pre ++ [.call f args rets])
      ((H).stmt (.call f args rets) st (sCall X cl q.fs (coreOf j).params.length f args rets st) c).nm := by
    rw [hooks_stmt]; dsimp only [stmtStep]; rw [← addN_append]
    exact hnm.addN fun v hv ↦ by simpa [Ev.uses] using hv
  rw [hooks_stmt, Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨-, hpre⟩, hco⟩ := hok
  dsimp only [stmtStep] at hco
  have hci := calls_es (cc := ⟨f, args, rets, true⟩) hes rfl
  have hev : Ev.call f args rets ∈ es := mem_of_es hes (List.mem_singleton_self _)
  rcases hp : pop st with ⟨s, st0⟩
  rw [hp] at hpre hco
  dsimp only at hpre hco
  unfold CplK.callOk at hco
  rcases hcs : s.cells with _ | ⟨nfp, _ | ⟨en, tl⟩⟩ <;> rw [hcs] at hco <;> try cases hco
  rcases tl with _ | ⟨one, tl⟩
  · have hres : sCall X cl q.fs (coreOf j).params.length f args rets st = push (.fail 50) (plumbsS X s.pre st0) := by
      unfold sCall; rw [hp]; dsimp only; rw [hcs]
    rw [hres] at hW
    exact (push_fail_false hW.gr S.nofail).elim
  have hres : sCall X cl q.fs (coreOf j).params.length f args rets st = filePost (Nat.add 2 args.length) (cellsOfK cl rets)
      (postOf X f) (emitCall (Nat.land s.form 1) f nfp en one
      (cellsOfK cl args) (cellsOfK cl rets) (need (holds (plumbsS X s.pre st0).sc one 1 && loopOk X f s.form &&
        semCallOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (some one) none f (cellsOfK cl args)) 52 (plumbsS X s.pre st0))) := by
    unfold sCall; rw [hp]; dsimp only; rw [hcs]
  rw [hres] at hco hW
  rw [filePost_pc] at hco
  have hW0 := (adv_filePost _ _ _ _).weak.trans hW
  simp only [Bool.and_eq_true] at hco
  obtain ⟨⟨⟨⟨⟨⟨hen, hnfp⟩, hA⟩, hR⟩, hnl⟩, hself⟩, hsite⟩ := hco
  obtain ⟨s', hs', hq, ht, -⟩ := siteOk_spec hsite
  have hs'' : siteOf j ⟨f, args, rets, true⟩ = some s' := by rw [← siteBy_eq S.sites]; exact hs'
  have hsc1 : siteCells j (calls (Out.fall [Ev.call f args rets]).evs) = [nfp] := by
    show siteCells j (calls [Ev.call f args rets]) = [nfp]
    rw [calls_one rfl]
    simp [siteCells, hs'', hq, ht]
  have a0 : Adv st (need (holds (plumbsS X s.pre st0).sc one 1 && loopOk X f s.form &&
        semCallOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (some one) none f (cellsOfK cl args)) 52 (plumbsS X s.pre st0)) :=
    ((adv_pop' hp).trans (adv_plumbsS _ _ _)).trans (adv_need _ _ _)
  refine concl_leaf (.call f args rets) hb hg (fun e he ↦ by cases he; exact hnm') ?_ ?_
  · rw [hres]
    obtain ⟨Y, hY1, hY2⟩ := emitCall_fresh (Nat.land s.form 1) f nfp en one (cellsOfK cl args) (cellsOfK cl rets)
      (need (holds (plumbsS X s.pre st0).sc one 1 && loopOk X f s.form &&
        semCallOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (some one) none f (cellsOfK cl args)) 52 (plumbsS X s.pre st0))
    exact good_fresh1 hsc1 (has_of_inF hnfp) (a0.trans hY1) (hY2.trans (adv_filePost _ _ _ _))
      (by have := hW.bad; rw [S.bad] at this; omega)
  · intro P Dk κ L fp kfps hdr ck M hsc
    rw [hres]
    have hS := statOk_of (L := L) (fp := fp) S.stat fun p hp' h2 hf ↦ M.frame.stat p hp' h2 (S.fs ▸ hf)
    have hhd : ∃ v, L.read (addressOfIndex (fp + 0)) = some v := ⟨_, M.frame.hdr0⟩
    have hp' := pop_snd hp
    have gN : Grows (need (holds (plumbsS X s.pre st0).sc one 1 && loopOk X f s.form &&
        semCallOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (some one) none f (cellsOfK cl args)) 52 (plumbsS X s.pre st0)) fin :=
      (adv_emitCall _ _ _ _ _ _ _ _).gr.trans hW0.gr
    have s1 : Seg X L fp P st st0 0 := Seg.keeps ⟨hp'.1, hp'.2.1⟩ fun h ↦ by rw [hp'.2.2.1]; exact h
    have s2 : Seg X L fp P st0 (plumbsS X s.pre st0) 0 :=
      seg_plumbsS S.code S.sfx S.nofail hS hhd hpre ((adv_need _ _ _).gr.trans gN)
    have s3 := seg_need (X := X) (L := L) (fp := fp) (P := P) gN S.nofail
    have s12 := seg_trans0 (adv_pop' hp).gr (adv_plumbsS _ _ _).gr s1 s2
    have sa := seg_trans0 ((adv_pop' hp).trans (adv_plumbsS _ _ _)).gr (adv_need _ _ _).gr s12 s3
    have hone := holds_sound (s12 hsc (S.ownP M ((adv_need _ _ _).gr.trans gN))).2
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (need_true gN S.nofail)).1).1
    rw [imm_one, ← rd_add'] at hone
    have sb := seg_callSite (cc := ⟨f, args, rets, true⟩) S M hci
      (fun v hv ↦ namedOf_mem hev (by simpa [Ev.uses] using hv)) hW0.gr (land_land2 _) hen hnfp hA hR
      (notLast_of S hci hnl) (fun h1 ↦ by
        rw [land_land1] at h1; rw [h1] at hself; exact hself) hsite hone (by rw [← ofK_one]; exact inK_ofK 1)
      (fun _ ↦ rfl) (fun h0 ↦ absurd h0 one_ne_zero)
    simp only [one_ne_zero, ↓reduceIte] at sb
    obtain ⟨r, c', h1, h2, h3, h4⟩ := run_of_seg (Seg.trans a0.gr
      ((adv_emitCall _ _ _ _ _ _ _ _).trans (adv_filePost _ _ _ _)).gr sa (seg_filePost _ _ _ sb)) hsc (S.ownP M hW.gr)
    refine ⟨r, c', ?_, fun op ↦ ?_, Or.inr ⟨⟨_, rfl⟩, h3, h4⟩⟩
    · rw [show (Out.fall [Ev.call f args rets]).evs = [Ev.call f args rets] from rfl, evDems_single]
      exact h1
    rw [h2, show (Out.fall [Ev.call f args rets]).evs = [Ev.call f args rets] from rfl, calls_append, calls_one rfl,
      List.length_append, List.length_singleton, kS_succ]
    simp only [Pi.zero_apply]
    omega


theorem calls_es2 {pre post : List Ev} {e1 e2 : Ev} {cc : Call} (hes : es = pre ++ [e1, e2] ++ post)
    (h1 : e1.call? = none) (hc : e2.call? = some cc) : (calls es)[(calls pre).length]? = some cc := by
  have : es = (pre ++ [e1]) ++ e2 :: post := by rw [hes]; simp
  rw [this, show (calls pre).length = (calls (pre ++ [e1])).length by rw [calls_append, calls_none h1, List.append_nil]]
  exact calls_at hc

theorem calls_two {e1 e2 : Ev} {cc : Call} (h1 : e1.call? = none) (hc : e2.call? = some cc) : calls [e1, e2] = [cc] := by
  simp [calls, h1, hc]

theorem jumpsTo_fall' {κ : ℕ} {L : MemoryImage κ} {pc oc od of : ℕ} {fp' : K} {d f : K}
    (h0 : L.read (fp' * addressOfIndex oc) = some 0) (hd : L.read (fp' * addressOfIndex od) = some (ofK d))
    (hf : L.read (fp' * addressOfIndex of) = some (ofK f)) :
    JumpsTo L pc fp' oc od of ⟨addressOfIndex (pc + 1), fp'⟩ :=
  jumpsTo_fall h0 hd hf (inK_ofK _) (inK_ofK _)

/-- **A conditional call or a loop helper's tail call.** -/
theorem leaf_callIf (S : SEnv j X cl q fin σ es vs) (cv : V) (f : FnId) (args : List V) {st : St} {c : CplK.CS}
    {pre post : List Ev}
    (hes : es = pre ++ [.inK cv, if σ cv = 0 then .skip f args else .call f args []] ++ post) (hb : Grows c.base st)
    (hnm : NmOk (coreOf j).params pre c.nm) (hW : Weak (sCallIf X cl q.fs (coreOf j).params.length cv f args st) fin)
    (hok : ((H).stmt (.callIf cv f args) st (sCallIf X cl q.fs (coreOf j).params.length cv f args st) c).ok = true)
    (htail : (sCallIf X cl q.fs (coreOf j).params.length cv f args st).tail = true → calls post = []) :
    Concl j X σ es vs (st, c) (sCallIf X cl q.fs (coreOf j).params.length cv f args st,
      (H).stmt (.callIf cv f args) st (sCallIf X cl q.fs (coreOf j).params.length cv f args st) c) pre
      (.fall [.inK cv, if σ cv = 0 then .skip f args else .call f args []]) := by
  have hg := (adv_sCallIf X cl q.fs (coreOf j).params.length cv f args st).gr
  have hev2 : ∀ v ∈ args, v ∈ (if σ cv = 0 then Ev.skip f args else Ev.call f args []).uses := fun v hv ↦ by
    split_ifs <;> simp [Ev.uses, hv]
  have hnm' : NmOk (coreOf j).params (pre ++ [.inK cv, if σ cv = 0 then .skip f args else .call f args []])
      ((H).stmt (.callIf cv f args) st (sCallIf X cl q.fs (coreOf j).params.length cv f args st) c).nm := by
    rw [hooks_stmt]; dsimp only [stmtStep]
    refine hnm.addN fun v hv ↦ ?_
    rcases List.mem_cons.mp hv with rfl | hv
    · simp [Ev.uses]
    · exact List.mem_flatMap.mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hev2 v hv⟩
  rw [hooks_stmt, Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨-, hpre⟩, hco⟩ := hok
  dsimp only [stmtStep] at hco
  have hci := calls_es2 (cc := ⟨f, args, [], !(decide (σ cv = 0))⟩) hes rfl (callIf_ev cv f args)
  have hinK : Ev.inK cv ∈ es := mem_of_es hes List.mem_cons_self
  have hev : (if σ cv = 0 then Ev.skip f args else Ev.call f args []) ∈ es :=
    mem_of_es hes (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnamed : ∀ v ∈ args, v ∈ namedOf (coreOf j).params es vs := fun v hv ↦ namedOf_mem hev (hev2 v hv)
  have hcvn : cv ∈ namedOf (coreOf j).params es vs := namedOf_mem hinK (by simp [Ev.uses])
  have hcalls : calls (Out.fall [.inK cv, if σ cv = 0 then .skip f args else .call f args []]).evs =
      [⟨f, args, [], !(decide (σ cv = 0))⟩] := calls_two rfl (callIf_ev cv f args)
  rcases hp : pop st with ⟨s, st0⟩
  rw [hp] at hpre hco
  dsimp only at hpre hco
  unfold CplK.callIfOk at hco
  have hS := fun {κ : ℕ} (L : MemoryImage κ) (fp : ℕ) {kfps : List ℕ} {hdr : Parameters.E × Parameters.E}
      {ck : List (Opcode → ℕ)} {P : Registers K → Prop} {Dk : ℕ → List (Registers K → Prop)}
      (M : MEnv j L fp σ es vs kfps hdr ck P Dk) ↦
    statOk_of (L := L) (fp := fp) S.stat fun p hp' h2 hf ↦ M.frame.stat p hp' h2 (S.fs ▸ hf)
  have hp' := pop_snd hp
  cases hf4 : Nat.beq (Nat.land s.form 4) 4 <;> rw [hf4] at hco
  · -- the loop's tail call
    rcases hcs : s.cells with _ | ⟨scale, _ | ⟨nfp, _ | ⟨en, tl⟩⟩⟩ <;> rw [hcs] at hco <;> try cases hco
    simp only [Bool.and_eq_true] at hco
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmid, hloop⟩, hnm0⟩, hscl⟩, hen⟩, hcvok⟩, hA⟩, hnfp⟩, hself⟩, hns⟩ := hco
    rcases tl with _ | ⟨fpc, tl⟩
    · have hres : sCallIf X cl q.fs (coreOf j).params.length cv f args st = push (.fail 61) (plumbsS X s.pre st0) := by
        unfold sCallIf; rw [hp]; dsimp only; rw [hf4, hcs]
      rw [hres] at hW
      exact (push_fail_false hW.gr S.nofail).elim
    have hres : sCallIf X cl q.fs (coreOf j).params.length cv f args st =
        { emitTail X q.fs f s.mid scale nfp en fpc (cl cv) (cellsOfK cl args) (need (!X.main && semCallOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (some (cl cv)) none f (cellsOfK cl args)) 62 (plumbsS X s.pre st0))
          with tail := true } := by
      unfold sCallIf; rw [hp]; dsimp only; rw [hf4, hcs]
    have hpost := htail (by rw [hres])
    rw [S.loop] at hloop
    have hsite : siteOf j ⟨f, args, [], !(decide (σ cv = 0))⟩ = none := by
      rw [← siteBy_eq S.sites]; exact noSite_spec hns
    have hlast : (calls pre).length + 1 = (calls es).length := by
      rw [hes, calls_append, calls_append, calls_two rfl (callIf_ev cv f args), hpost]; simp
    have hj1 : j ≠ 1 := fun h ↦ by
      have := S.ctx.2.1; rw [h] at this; simp at this; rw [this] at hnm0; cases hnm0
    refine concl_leaf (.callIf cv f args) hb hg (fun e he ↦ by cases he; exact hnm')
      (good_nil (by rw [hcalls]; simp [siteCells, hsite])) ?_
    intro P Dk κ L fp kfps hdr ck M hsc
    have hlen : (calls pre).length < kfps.length := by rw [M.frame.len]; omega
    have hk := List.getElem?_eq_getElem hlen
    have hkfp : kfps[(calls pre).length] = fp + q.fs := by
      rw [S.fs]
      refine M.frame.tail hloop _ ?_
      rw [List.getLast?_eq_getElem?, show kfps.length - 1 = (calls pre).length by rw [M.frame.len]; omega]
      exact hk
    obtain ⟨hkd0, hkd1, hkargs, hkself⟩ := M.frame.kid _ _ _ hci hk
    rw [kidHdr_last hci hloop hlast, hkfp] at hkd0 hkd1
    rw [hkfp] at hkargs hkself
    have hm := S.selfs _ _ (memN_spec hself)
    have hselfr : L.read (addressOfIndex (fp + q.fs) * addressOfIndex (Nat.add 2 (cellsOfK cl args).length)) =
        some (ofK (addressOfIndex (fp + q.fs))) := by
      rw [rd_add']; simpa [cellsOfK] using hkself _ hm
    have hn : L.read (addressOfIndex fp * addressOfIndex nfp) = some (ofK (addressOfIndex (fp + q.fs))) := by
      rw [rd_add']
      rcases Bool.or_eq_true _ _ |>.mp hnfp with h | h
      · exact statFpg_sound (hS L fp M) h
      · rw [Nat.eq_of_beq_eq_true h]
        show L.read (addressOfIndex (fp + (q.fs + (2 + args.length)))) = _
        rw [← Nat.add_assoc, ← rd_add']
        simpa [cellsOfK] using hselfr
    obtain ⟨e, hee, hent⟩ := statImm_entry hen
    have he := statImm_sound S.code.pows (hS L fp M) hen
    rw [← rd_add'] at he
    have hg' : Grows (emitTail X q.fs f s.mid scale nfp en fpc (cl cv) (cellsOfK cl args)
        (need (!X.main && semCallOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (some (cl cv)) none f (cellsOfK cl args)) 62 (plumbsS X s.pre st0))) fin := by rw [hres] at hW; exact Grows.of_src hW.gr rfl rfl
    obtain ⟨T, hTe, sT, aT, -⟩ := seg_emitTail S.code S.sfx S.nofail (S.hm M) (hS L fp M) ⟨_, M.frame.hdr0⟩ hg' hmid
      (by rw [rd_add']; exact statImm_sound S.code.pows (hS L fp M) hscl) hn he
      (fun k hk' ↦ by
        have hk2 : k < args.length := by simpa [cellsOfK] using hk'
        refine ⟨σ args[k], ?_, by rw [rd_add']; exact hkargs k hk2⟩
        rw [cellsOfK_get]; exact vread S M (hnamed _ (List.getElem_mem hk2)) (vsOk_cells hA k hk2))
      hselfr ⟨_, by rw [rd_add']; exact M.frame.hdr1, by rw [rd_add']; exact hkd1⟩
      ⟨_, by rw [rd_add']; exact M.frame.hdr0, by rw [rd_add']; exact hkd0⟩
    -- up to the jump
    have g62 : Grows (need (!X.main && semCallOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (some (cl cv)) none f (cellsOfK cl args)) 62 (plumbsS X s.pre st0)) fin := (adv_emitTail _ _ _ _ _ _ _ _ _ _ _).gr.trans hg'
    have s1 : Seg X L fp P st st0 0 := Seg.keeps ⟨hp'.1, hp'.2.1⟩ fun h ↦ by rw [hp'.2.2.1]; exact h
    have s2 : Seg X L fp P st0 (plumbsS X s.pre st0) 0 :=
      seg_plumbsS S.code S.sfx S.nofail (hS L fp M) ⟨_, M.frame.hdr0⟩ hpre ((adv_need _ _ _).gr.trans g62)
    have s3 : Seg X L fp P (plumbsS X s.pre st0) (need (!X.main && semCallOk X (plumbsS X s.pre st0).sc
        (plumbsS X s.pre st0).pc (some (cl cv)) none f (cellsOfK cl args)) 62 (plumbsS X s.pre st0)) 0 :=
      seg_need g62 S.nofail
    have sa := seg_trans0 (adv_pop' hp).gr ((adv_plumbsS _ _ _).trans ((adv_need _ _ _).trans aT)).gr s1 <|
      seg_trans0 (adv_plumbsS _ _ _).gr ((adv_need _ _ _).trans aT).gr s2 <| seg_trans0 (adv_need _ _ _).gr aT.gr s3 sT
    have aT' : Adv st T := (adv_pop' hp).trans ((adv_plumbsS _ _ _).trans ((adv_need _ _ _).trans aT))
    have gJ : Grows (put (.jump (cl cv) en nfp) T) fin := by rw [← hTe]; exact hg'
    obtain ⟨r1, c1, h1, h2, h3, h4⟩ := run_of_seg sa hsc (S.ownP M ((grows_put _ _).trans gJ))
    subst h3
    have hsJ := Sfx.of_grows gJ S.sfx
    have hoc := vread S M hcvn hcvok
    have he' : L.read (addressOfIndex fp * addressOfIndex en) = some (ofK (addressOfIndex e)) := hent ▸ he
    have hpcR : (sCallIf X cl q.fs (coreOf j).params.length cv f args st).pc = T.pc + 1 := by
      rw [hres, hTe]; exact put_pc _ _
    have hspan : ∀ op, spanC st (sCallIf X cl q.fs (coreOf j).params.length cv f args st) op =
        spanC st T op + spanC T (put (.jump (cl cv) en nfp) T) op := fun op ↦ by
      rw [← spanC_trans aT'.gr (grows_put _ _), hres, hTe]; rfl
    have hcl : (calls (pre ++ [.inK cv, if σ cv = 0 then .skip f args else .call f args []])).length =
        (calls pre).length + 1 := by rw [calls_append, calls_two rfl (callIf_ev cv f args)]; simp
    by_cases h0 : σ cv = 0
    · rw [h0] at hoc
      have hJ := jumpsTo_fall' (pc := X.entry + T.pc) hoc he' hn
      have hR := h1.trans (run_jump S.code hsJ hJ (S.ownPut M gJ))
      refine ⟨_, _, hR.congrD ?_, fun op ↦ ?_, Or.inr ⟨⟨_, rfl⟩, ?_, ?_⟩⟩
      · rw [show (Out.fall [.inK cv, if σ cv = 0 then .skip f args else .call f args []]).evs =
          [.inK cv, if σ cv = 0 then .skip f args else .call f args []] from rfl, evDems_callIf]
        simp [h0]
      · rw [show (Out.fall [.inK cv, if σ cv = 0 then .skip f args else .call f args []]).evs =
          [.inK cv, if σ cv = 0 then .skip f args else .call f args []] from rfl, hcl, kS_succ, hspan]
        simp only [Pi.add_apply, h2, Pi.zero_apply]
        omega
      · rw [hpcR]; rfl
      · rw [hres, hTe]; exact h4.put _
    · have hK : IsInK (σ cv) := M.ev _ hinK
      have hJ := jumpsTo_go (pc := X.entry + T.pc) h0 hK hoc he' hn
      obtain ⟨⟨r, hrr, hrun⟩, -⟩ := M.kids.2 _ _ _ hci hk (by simp [h0])
      rw [hkfp] at hrr hrun
      rw [show (⟨f, args, [], !(decide (σ cv = 0))⟩ : Call).f = f from rfl, S.entry hee] at hrun
      have hR := (h1.trans (run_jump S.code hsJ hJ (S.ownPut M gJ))).trans hrun
      refine ⟨r, _, hR.congrD ?_, fun op ↦ ?_, Or.inl ⟨⟨?_, fun k hk ↦ ?_⟩, Or.inr (by rw [hres])⟩⟩
      · rw [show (Out.fall [.inK cv, if σ cv = 0 then .skip f args else .call f args []]).evs =
          [.inK cv, if σ cv = 0 then .skip f args else .call f args []] from rfl, evDems_callIf]
        simp [h0]
      · rw [show (Out.fall [.inK cv, if σ cv = 0 then .skip f args else .call f args []]).evs =
          [.inK cv, if σ cv = 0 then .skip f args else .call f args []] from rfl, hcl, kS_succ, hspan]
        simp only [Pi.add_apply, h2, Pi.zero_apply]
        omega
      · simp only [hj1, ↓reduceIte]
        unfold retRegs at hrr ⊢
        rw [rd_add', hkd0, rd_add', hkd1] at hrr
        rw [rd_add', M.frame.hdr0, rd_add', M.frame.hdr1]
        exact hrr
      · rw [S.loop_vs hloop] at hk; simp at hk
  · -- a conditional call
    rcases hcs : s.cells with _ | ⟨nfp, _ | ⟨en, tl⟩⟩ <;> rw [hcs] at hco <;> try cases hco
    have hres0 : sCallIf X cl q.fs (coreOf j).params.length cv f args st =
        (bif Nat.beq (Nat.land s.form 2) 2 then
          { emitCall s.form f nfp en (cl cv) (cellsOfK cl args) []
              (need (!X.main && loopOk X f s.form && semCallOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (some (cl cv)) none f (cellsOfK cl args)) 62 (plumbsS X s.pre st0)) with
            tail := true }
        else emitCall s.form f nfp en (cl cv) (cellsOfK cl args) [] (need (loopOk X f s.form && semCallOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (some (cl cv)) none f (cellsOfK cl args)) 63 (plumbsS X s.pre st0))) := by
      unfold sCallIf; rw [hp]; dsimp only; rw [hf4, hcs]
    simp only [Bool.and_eq_true] at hco
    obtain ⟨⟨⟨⟨⟨⟨⟨hen, hnfp⟩, hcvok⟩, hA⟩, h20⟩, hnl⟩, hself⟩, hsite⟩ := hco
    have h22 : Nat.beq (Nat.land s.form 2) 2 = false := by rw [Nat.eq_of_beq_eq_true h20]; rfl
    rw [h22, Bool.cond_false] at hres0
    rw [hres0] at hsite hW
    obtain ⟨s', hs', hq, ht, -⟩ := siteOk_spec hsite
    have hs'' : siteOf j ⟨f, args, [], !(decide (σ cv = 0))⟩ = some s' := by rw [← siteBy_eq S.sites]; exact hs'
    have a0 : Adv st (need (loopOk X f s.form && semCallOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (some (cl cv)) none f (cellsOfK cl args)) 63 (plumbsS X s.pre st0)) :=
      ((adv_pop' hp).trans (adv_plumbsS _ _ _)).trans (adv_need _ _ _)
    refine concl_leaf (.callIf cv f args) hb hg (fun e he ↦ by cases he; exact hnm') ?_ ?_
    · rw [hres0]
      obtain ⟨Y, hY1, hY2⟩ := emitCall_fresh s.form f nfp en (cl cv) (cellsOfK cl args) []
        (need (loopOk X f s.form && semCallOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (some (cl cv)) none f (cellsOfK cl args)) 63 (plumbsS X s.pre st0))
      exact good_fresh1 (by rw [hcalls]; simp [siteCells, hs'', hq, ht]) (has_of_inF hnfp) (a0.trans hY1) hY2
        (by have := hW.bad; rw [S.bad] at this; omega)
    · intro P Dk κ L fp kfps hdr ck M hsc
      rw [hres0]
      have gN : Grows (need (loopOk X f s.form && semCallOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (some (cl cv)) none f (cellsOfK cl args)) 63 (plumbsS X s.pre st0)) fin :=
        (adv_emitCall _ _ _ _ _ _ _ _).gr.trans hW.gr
      have s1 : Seg X L fp P st st0 0 := Seg.keeps ⟨hp'.1, hp'.2.1⟩ fun h ↦ by rw [hp'.2.2.1]; exact h
      have s2 : Seg X L fp P st0 (plumbsS X s.pre st0) 0 :=
        seg_plumbsS S.code S.sfx S.nofail (hS L fp M) ⟨_, M.frame.hdr0⟩ hpre ((adv_need _ _ _).gr.trans gN)
      have sa := seg_trans0 ((adv_pop' hp).trans (adv_plumbsS _ _ _)).gr (adv_need _ _ _).gr
        (seg_trans0 (adv_pop' hp).gr (adv_plumbsS _ _ _).gr s1 s2) (seg_need gN S.nofail)
      have hK : IsInK (σ cv) := M.ev _ hinK
      have sb := seg_callSite (cc := ⟨f, args, [], !(decide (σ cv = 0))⟩) S M hci
        (fun v hv ↦ hnamed v (by simpa using hv)) hW.gr h22 hen hnfp hA rfl (notLast_of S hci hnl)
        (fun h1 ↦ by rw [h1] at hself; exact hself) hsite
        (vread S M hcvn hcvok) hK (fun h0 ↦ by simp [h0]) (fun _ ↦ rfl)
      rw [show cellsOfK cl ([] : List V) = [] from rfl] at sb
      obtain ⟨r, c', h1, h2, h3, h4⟩ := run_of_seg (Seg.trans a0.gr (adv_emitCall _ _ _ _ _ _ _ _).gr sa sb) hsc
        (S.ownP M hW.gr)
      refine ⟨r, c', ?_, fun op ↦ ?_, Or.inr ⟨⟨_, rfl⟩, h3, h4⟩⟩
      · rw [show (Out.fall [.inK cv, if σ cv = 0 then .skip f args else .call f args []]).evs =
          [.inK cv, if σ cv = 0 then .skip f args else .call f args []] from rfl, evDems_callIf]
        exact h1
      rw [h2, show (Out.fall [.inK cv, if σ cv = 0 then .skip f args else .call f args []]).evs =
          [.inK cv, if σ cv = 0 then .skip f args else .call f args []] from rfl, calls_append,
        calls_two rfl (callIf_ev cv f args), List.length_append, List.length_singleton, kS_succ]
      simp only [Pi.zero_apply, Nat.zero_add]
      split_ifs <;> simp <;> omega


/-! ## Dispatches -/

theorem pick_fall {x : V} {args rets : List V} : ∀ (fs' : List FnId) (k0 : ℕ) {o : Out},
    pick σ x args rets k0 fs' = o → o ≠ .stuck →
      ∃ k fk, fs'[k]? = some fk ∧ σ x = ofK (addressOfIndex (k0 + k)) ∧ o = .fall [.call fk args rets]
  | [], _, o, h, ho => by subst h; exact absurd rfl ho
  | g :: gs, k0, o, h, ho => by
      unfold pick at h
      split_ifs at h with hx
      · exact ⟨0, g, rfl, by simpa using hx, h.symm⟩
      · obtain ⟨k, fk, h1, h2, h3⟩ := pick_fall gs (k0 + 1) h ho
        exact ⟨k + 1, fk, by simpa using h1, by rw [h2]; congr 2; omega, h3⟩

theorem entriesObl_mem : ∀ (fs' : List FnId) (first : ℕ) (t : List (ℕ × Imm)) (k : ℕ) (fk : FnId),
    fs'[k]? = some fk → (first + k, Imm.entry fk) ∈ entriesObl first fs' t
  | [], _, _, _, _, h => by simp at h
  | g :: gs, first, t, k, fk, h => by
      show (first + k, Imm.entry fk) ∈ entriesObl (Nat.succ first) gs ((first, .entry g) :: t)
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        obtain ⟨l, hl⟩ := entriesObl_eq (Nat.succ first) gs ((first, .entry g) :: t)
        rw [hl]; simp
      | succ k =>
        simp only [List.getElem?_cons_succ] at h
        have := entriesObl_mem gs (Nat.succ first) ((first, .entry g) :: t) k fk h
        rwa [show Nat.succ first + k = first + (k + 1) by omega] at this

/-- Two site cells written fresh on the path, one after the other. -/
theorem good_fresh2 {st Y Z st' : St} {x y : ℕ} {evs : List Ev} (hc : siteCells j (calls evs) = [x, y])
    (hx : has x = true) (hy : has y = true) (h1 : Adv st Y) (h2 : Adv (freshW x Y) Z) (h3 : Adv (freshW y Z) st')
    (hb : st'.bad = 0) : Good j st st' evs := by
  obtain ⟨hy0, hy1⟩ := fresh_of (Y := Z) hy (by have := h3.bad; omega)
  obtain ⟨hx0, hx1⟩ := fresh_of (Y := Y) hx (by have := h3.bad; have := h2.bad; have := (adv_freshW y Z).bad; omega)
  have hxy : x ≠ y := fun he ↦ by subst he; rw [h2.may _ hx1] at hy0; cases hy0
  rw [Good, hc]
  refine ⟨by simp [hxy], fun c hc' ↦ ?_⟩
  have hst : ∀ c, bit (freshW c Y).may c = true → bit Y.may c = false → bit st.may c = false := fun c _ h0 ↦ by
    cases hh : bit st.may c
    · rfl
    · have := h1.may c hh; rw [h0] at this; cases this
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact ⟨hst _ hx1 hx0, h3.may _ ((adv_freshW y Z).may _ (h2.may _ hx1))⟩
  · rw [List.mem_singleton] at hc'; subst hc'
    refine ⟨?_, h3.may _ hy1⟩
    cases hh : bit st.may c
    · rfl
    · have := h2.may c ((adv_freshW x Y).may c (h1.may c hh)); rw [hy0] at this; cases this

theorem tbl_dispatch {xc : ℕ} {fs' : List FnId} {first nfp jn en one tJ : ℕ} {A R : List ℕ} {st : St} {k : ℕ}
    {fk : FnId} (h : fs'[k]? = some fk) :
    (first + k, Imm.entry fk) ∈ (emitDispatch xc fs' first nfp jn en one tJ A R st).tbl := by
  unfold emitDispatch
  exact (adv_derefsFrom _ _ _ _).tbl.mem (entriesObl_mem _ _ _ _ _ h)

/-- **A dispatch statement**, on its path's callee `fk`, selector `g^k`. -/
theorem leaf_dispatch (S : SEnv j X cl q fin σ es vs) (x : V) (fs' : List FnId) (args rets : List V) {k : ℕ}
    {fk : FnId} (hfk : fs'[k]? = some fk) (hxk : σ x = ofK (addressOfIndex k)) {st : St} {c : CplK.CS}
    {pre post : List Ev} (hes : es = pre ++ [.call fk args rets] ++ post) (hb : Grows c.base st)
    (hnm : NmOk (coreOf j).params pre c.nm)
    (hW : Weak (sDispatch X cl q.fs (coreOf j).params.length x fs' args rets st) fin)
    (hok : ((H).stmt (.dispatch x fs' args rets) st (sDispatch X cl q.fs (coreOf j).params.length x fs' args rets st)
      c).ok = true) :
    Concl j X σ es vs (st, c) (sDispatch X cl q.fs (coreOf j).params.length x fs' args rets st,
      (H).stmt (.dispatch x fs' args rets) st (sDispatch X cl q.fs (coreOf j).params.length x fs' args rets st) c) pre
      (.fall [.call fk args rets]) := by
  have hg := (adv_sDispatch X cl q.fs (coreOf j).params.length x fs' args rets st).gr
  have hnm' : NmOk (coreOf j).params (pre ++ [.call fk args rets])
      ((H).stmt (.dispatch x fs' args rets) st (sDispatch X cl q.fs (coreOf j).params.length x fs' args rets st) c).nm := by
    rw [hooks_stmt]; dsimp only [stmtStep]; rw [← addN_append]
    exact hnm.addN fun v hv ↦ by simpa [Ev.uses] using hv
  rw [hooks_stmt, Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨-, hpre⟩, hco⟩ := hok
  dsimp only [stmtStep] at hco
  have hci := calls_es (cc := ⟨fk, args, rets, true⟩) hes rfl
  have hev : Ev.call fk args rets ∈ es := mem_of_es hes (List.mem_singleton_self _)
  rcases hp : pop st with ⟨s, st0⟩
  rw [hp] at hpre hco
  dsimp only at hpre hco
  unfold CplK.dispatchOk at hco
  rcases hcs : s.cells with _ | ⟨nfp, _ | ⟨jn, _ | ⟨en, tl⟩⟩⟩ <;>
    rcases hts : s.tgts with _ | ⟨tJ, ts⟩ <;> rw [hcs, hts] at hco <;> try cases hco
  rcases tl with _ | ⟨one, tl⟩
  · have hres : sDispatch X cl q.fs (coreOf j).params.length x fs' args rets st = push (.fail 72) (plumbsS X s.pre st0) := by
      unfold sDispatch; rw [hp]; dsimp only; rw [hcs, hts]
    rw [hres] at hW
    exact (push_fail_false hW.gr S.nofail).elim
  have hres : sDispatch X cl q.fs (coreOf j).params.length x fs' args rets st = emitDispatch (cl x) fs' s.tbl nfp jn en
      one tJ (cellsOfK cl args) (cellsOfK cl rets)
      (need (selOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (cl x) fs'.length s.sel && noLoops X fs' &&
        semDispOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (cl x) (cellsOfK cl args) 0 fs') 73 (plumbsS X s.pre st0)) := by
    unfold sDispatch; rw [hp]; dsimp only; rw [hcs, hts]
  rw [hres] at hW
  simp only [Bool.and_eq_true] at hco
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hjn, hnfp⟩, hall⟩, hen⟩, hxok⟩, hsel⟩, hA⟩, hR⟩, hsite⟩ := hco
  obtain ⟨s', hs', hq, ht, hr⟩ := siteOk_spec hsite
  have hs'' : siteOf j ⟨fk, args, rets, true⟩ = some s' := by rw [← siteBy_eq S.sites]; exact hs'
  have hen0 : en ≠ 0 := by have := (inF_spec hen).1; omega
  have a0 : Adv st (need (selOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (cl x) fs'.length s.sel && noLoops X fs' &&
        semDispOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (cl x) (cellsOfK cl args) 0 fs') 73 (plumbsS X s.pre st0)) :=
    ((adv_pop' hp).trans (adv_plumbsS _ _ _)).trans (adv_need _ _ _)
  refine concl_leaf (.dispatch x fs' args rets) hb hg (fun e he ↦ by cases he; exact hnm') ?_ ?_
  · rw [hres]
    obtain ⟨Y, Z, hY1, hY2, hY3⟩ := emitDispatch_fresh (cl x) fs' s.tbl nfp jn en one tJ (cellsOfK cl args)
      (cellsOfK cl rets) (need (selOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (cl x) fs'.length s.sel && noLoops X fs' &&
        semDispOk X (plumbsS X s.pre st0).sc (plumbsS X s.pre st0).pc (cl x) (cellsOfK cl args) 0 fs') 73 (plumbsS X s.pre st0))
    refine good_fresh2 ?_ (has_of_inF hnfp) (has_of_inF hen) (a0.trans hY1) hY2 hY3
      (by have := hW.bad; rw [S.bad] at this; omega)
    show siteCells j (calls [Ev.call fk args rets]) = [nfp, en]
    rw [calls_one rfl]
    simp [siteCells, hs'', hq, ht, hen0]
  · intro P Dk κ L fp kfps hdr ck M hsc
    rw [hres]
    have hS := statOk_of (L := L) (fp := fp) S.stat fun p hp' h2 hf ↦ M.frame.stat p hp' h2 (S.fs ▸ hf)
    have hp' := pop_snd hp
    have gN := (adv_emitDispatch _ _ _ _ _ _ _ _ _ _ _).gr.trans hW.gr
    have s1 : Seg X L fp P st st0 0 := Seg.keeps ⟨hp'.1, hp'.2.1⟩ fun h ↦ by rw [hp'.2.2.1]; exact h
    have s2 : Seg X L fp P st0 (plumbsS X s.pre st0) 0 :=
      seg_plumbsS S.code S.sfx S.nofail hS ⟨_, M.frame.hdr0⟩ hpre ((adv_need _ _ _).gr.trans gN)
    have sa := seg_trans0 ((adv_pop' hp).trans (adv_plumbsS _ _ _)).gr (adv_need _ _ _).gr
      (seg_trans0 (adv_pop' hp).gr (adv_plumbsS _ _ _).gr s1 s2) (seg_need gN S.nofail)
    have hlen : (calls pre).length < kfps.length := by rw [M.frame.len]; exact (List.getElem?_eq_some_iff.mp hci).1
    have hk := List.getElem?_eq_getElem hlen
    have hnl : ¬((coreOf j).loop = true ∧ (calls pre).length + 1 = (calls es).length) :=
      notLast_of S hci (List.all_eq_true.mp hall fk (List.mem_of_getElem? hfk))
    obtain ⟨hkd0, hkd1, hkargs, -⟩ := M.frame.kid _ _ _ hci hk
    rw [kidHdr_site hci hs'' hnl] at hkd0 hkd1
    obtain ⟨n2, nf⟩ := inF_spec hnfp
    obtain ⟨e2, ef⟩ := inF_spec hen
    have hsi := M.frame.site _ _ _ s' hci hk hs''
    have hn : L.read (addressOfIndex fp * addressOfIndex nfp) = some (ofK (addressOfIndex kfps[(calls pre).length])) := by
      rw [rd_add', ← hq]; exact hsi.1 (hq ▸ n2) (by rw [hq, ← S.fs]; exact nf)
    have hen' : L.read (addressOfIndex fp * addressOfIndex en) = some (ofK (addressOfIndex (B2C.entryOf fk))) := by
      rw [rd_add', ← ht]; exact hsi.2 (ht ▸ hen0) (ht ▸ e2) (by rw [ht, ← S.fs]; exact ef)
    obtain ⟨hxv, hxm⟩ := selN_mem hnm hsel
    have hxn : x ∈ namedOf (coreOf j).params es vs := named_of_pre hxm (by rw [hes, List.append_assoc])
    have hx := vread S M hxn hxok
    rw [hxk] at hx
    obtain ⟨pc, hpc1, hpc2⟩ := S.tbl _ (hW.tbl.mem (tbl_dispatch (first := s.tbl) hfk))
    have hpc3 : B2C.entryOf fk = pc := S.entry (show entryOf X fk = some pc from hpc1)
    have hslot : L.read (addressOfIndex k * addressOfIndex (X.tblBase + s.tbl)) =
        some (ofK (addressOfIndex (B2C.entryOf fk))) := by
      rw [gmul, show k + (X.tblBase + s.tbl) = X.tblBase + (s.tbl + k) by omega, hpc3]
      exact M.jt _ _ hpc2
    obtain ⟨⟨r, hrr, hrun⟩, hrets⟩ := M.kids.2 _ _ _ hci hk rfl
    have hr' : r = reg X fp tJ := by
      unfold retRegs at hrr
      rw [rd_add', hkd0, rd_add', hkd1] at hrr
      simp only [Option.bind_some, Option.map_some, Option.some.injEq, limb_ofK0] at hrr
      rw [← hrr, hr]; rfl
    subst hr'
    have sb := seg_emitDispatch S.code S.sfx S.nofail hW.gr hn
      (fun k hk' ↦ by
        have hk2 : k < args.length := by simpa [cellsOfK] using hk'
        refine ⟨σ args[k], ?_, by rw [rd_add']; exact hkargs k hk2⟩
        rw [cellsOfK_get]
        exact vread S M (namedOf_mem hev (by simp [Ev.uses, List.getElem_mem hk2])) (vsOk_cells hA k hk2))
      (by rw [rd_add']; exact hkd1) (by rw [rd_add']; exact statImm_sound S.code.pows hS hjn)
      (by rw [rd_add', hkd0, hr]; rfl) ⟨_, by rw [rd_add']; exact M.frame.hdr0⟩ hx hen' hslot hrun
      (fun k hk' ↦ by
        have hk2 : k < rets.length := by simpa [cellsOfK] using hk'
        refine ⟨σ rets[k], ?_, ?_⟩
        · rw [cellsOfK_get]
          exact vread S M (namedOf_mem hev (by simp [Ev.uses, List.getElem_mem hk2])) (vsOk_cells hR k hk2)
        · rw [rd_add']; simpa [cellsOfK, Nat.add_assoc] using hrets k hk2)
    obtain ⟨r, c', h1, h2, h3, h4⟩ := run_of_seg (Seg.trans a0.gr (adv_emitDispatch _ _ _ _ _ _ _ _ _ _ _).gr sa sb) hsc
      (S.ownP M hW.gr)
    refine ⟨r, c', ?_, fun op ↦ ?_, Or.inr ⟨⟨_, rfl⟩, h3, h4⟩⟩
    · rw [show (Out.fall [Ev.call fk args rets]).evs = [Ev.call fk args rets] from rfl, evDems_single]
      exact h1
    rw [h2, show (Out.fall [Ev.call fk args rets]).evs = [Ev.call fk args rets] from rfl, calls_append, calls_one rfl,
      List.length_append, List.length_singleton, kS_succ]
    simp only [Pi.zero_apply]
    omega


/-! ## Returns -/

theorem retCopies_id (one : ℕ) : ∀ (o : ℕ) (cs : List ℕ) (st : St), runCells o cs = true → retCopies one o cs st = st
  | _, [], _, _ => rfl
  | o, c :: cs, st, h => by
      simp only [runCells, Bool.and_eq_true, beq_iff_eq] at h
      show retCopies one (Nat.succ o) cs (bif Nat.beq c o then st else _) = st
      rw [h.1, Nat.beq_refl, Bool.cond_true]
      exact retCopies_id one (o + 1) cs st h.2

theorem runCells_get : ∀ (o : ℕ) (cs : List ℕ), runCells o cs = true → ∀ k (hk : k < cs.length), cs[k] = o + k
  | _, [], _, k, hk => absurd hk (by simp)
  | o, c :: cs, h, k, hk => by
      simp only [runCells, Bool.and_eq_true, beq_iff_eq] at h
      cases k with
      | zero => simpa using h.1
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [runCells_get (o + 1) cs h.2 k (by simpa using hk)]; omega

/-- **A `ret` statement**, the function's return. -/
theorem leaf_ret (S : SEnv j X cl q fin σ es vs) {st : St} {c : CplK.CS} {pre : List Ev} (hb : Grows c.base st)
    (hW : Weak (sRet X cl q.fs (coreOf j).params.length vs st) fin)
    (hok : ((H).stmt (.ret vs) st (sRet X cl q.fs (coreOf j).params.length vs st) c).ok = true) :
    Concl j X σ es vs (st, c) (sRet X cl q.fs (coreOf j).params.length vs st,
      (H).stmt (.ret vs) st (sRet X cl q.fs (coreOf j).params.length vs st) c) pre (.ret [] vs) := by
  have hg := (adv_sRet X cl q.fs (coreOf j).params.length vs st).gr
  rw [hooks_stmt, Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨-, hpre⟩, hco⟩ := hok
  dsimp only [stmtStep] at hco
  rcases hp : pop st with ⟨s, st0⟩
  rw [hp] at hpre hco
  dsimp only at hpre hco
  unfold CplK.retOkC at hco
  refine concl_leaf (.ret vs) hb hg (fun e he ↦ by cases he) (good_nil rfl) ?_
  intro P Dk κ L fp kfps hdr ck M hsc
  have hS := statOk_of (L := L) (fp := fp) S.stat fun p hp' h2 hf ↦ M.frame.stat p hp' h2 (S.fs ▸ hf)
  have hp' := pop_snd hp
  set N1 := need (fasOk (plumbsS X s.pre st0) ((plumbsS X s.pre st0).fas ++ (plumbsS X s.pre st0).fasOut)) 49
    (plumbsS X s.pre st0) with hN1
  have a1 : Adv st N1 := ((adv_pop' hp).trans (adv_plumbsS _ _ _)).trans (adv_need _ _ _)
  have hcalls : (calls (pre ++ (Out.ret [] vs).evs)).length = (calls pre).length := by simp [Out.evs]
  have hbound : ∀ (c' : Opcode → ℕ), (∀ op, c' op = spanC st (sRet X cl q.fs (coreOf j).params.length vs st) op) →
      ∀ op, kS ck (calls pre).length op + c' op ≤ spanC st (sRet X cl q.fs (coreOf j).params.length vs st) op +
        kS ck (calls (pre ++ (Out.ret [] vs).evs)).length op := fun c' h op ↦ by rw [h, hcalls]; omega
  have sN1 : ∀ (g : Grows N1 fin), Seg X L fp P st N1 0 := fun g ↦
    seg_trans0 (adv_pop' hp).gr ((adv_plumbsS _ _ _).trans (adv_need _ _ _)).gr
      (Seg.keeps ⟨hp'.1, hp'.2.1⟩ fun h ↦ by rw [hp'.2.2.1]; exact h)
      (seg_trans0 (adv_plumbsS _ _ _).gr (adv_need _ _ _).gr
        (seg_plumbsS S.code S.sfx S.nofail hS ⟨_, M.frame.hdr0⟩ hpre ((adv_need _ _ _).gr.trans g))
        (seg_need g S.nofail))
  cases hm : X.main
  · -- a function's return
    rw [hm] at hco
    simp only [Bool.and_eq_true] at hco
    obtain ⟨⟨hmid, hrun⟩, hin⟩ := hco
    have g84 : Grows (need (postOk X (need (fasOk (plumbsS X s.pre st0) ((plumbsS X s.pre st0).fas ++
        (plumbsS X s.pre st0).fasOut)) 49 (plumbsS X s.pre st0)).sc (coreOf j).params.length (cellsOfK cl vs)) 84
        (need (fasOk (plumbsS X s.pre st0) ((plumbsS X s.pre st0).fas ++ (plumbsS X s.pre st0).fasOut)) 49
          (plumbsS X s.pre st0))) fin := by
      have h := hW.gr
      unfold sRet at h; rw [hp] at h; dsimp only at h; rw [hm] at h; dsimp only at h
      exact (((adv_retCopies _ _ _ _).trans (adv_plumbs _ _ _)).trans ((adv_need _ _ _).trans (adv_put _ _))).gr.trans h
    have hres : sRet X cl q.fs (coreOf j).params.length vs st = put (.jump (cell0 s) 0 1)
        (need (holds (plumbs X s.mid N1).sc (cell0 s) 1) 82 (plumbs X s.mid N1)) := by
      unfold sRet; rw [hp]; dsimp only; rw [hm]; dsimp only
      rw [need_eq g84 S.nofail, retCopies_id _ _ (cellsOfK cl vs) _ hrun]
    have hj1 : j ≠ 1 := fun h ↦ by have := S.ctx.2.1; rw [h, hm] at this; cases this
    rw [hres] at hW hbound ⊢
    have g82 : Grows (need (holds (plumbs X s.mid N1).sc (cell0 s) 1) 82 (plumbs X s.mid N1)) fin :=
      (grows_put _ _).trans hW.gr
    have s2 : Seg X L fp P N1 (plumbs X s.mid N1) 0 :=
      seg_plumbs S.code S.sfx S.nofail hS ⟨_, M.frame.hdr0⟩ hmid ((grows_need _ _ _).trans g82)
    have s12 := seg_trans0 a1.gr (adv_plumbs _ _ _).gr (sN1 ((adv_plumbs _ _ _).gr.trans
      ((grows_need _ _ _).trans g82))) s2
    obtain ⟨r1, hsc2⟩ := s12 hsc (S.ownP M ((grows_need _ _ _).trans g82))
    have hone := holds_sound hsc2 (need_true g82 S.nofail)
    rw [imm_one, ← rd_add'] at hone
    rw [need_eq g82 S.nofail] at hW hbound ⊢
    obtain ⟨hK0, hK1⟩ := M.frame.hdrK hj1
    have hJ : JumpsTo L (X.entry + (plumbs X s.mid N1).pc) (addressOfIndex fp) (cell0 s) 0 1
        ⟨hdr.1.limb 0, hdr.2.limb 0⟩ :=
      ⟨1, hdr.1, hdr.2, hone, by rw [rd_add']; exact M.frame.hdr0, by rw [rd_add']; exact M.frame.hdr1,
        by rw [← ofK_one]; exact inK_ofK 1, hK0, hK1, by simp⟩
    refine ⟨_, _, r1.trans (run_jump S.code (Sfx.of_grows hW.gr S.sfx) hJ (S.ownPut M hW.gr)), hbound _ fun op ↦ ?_,
      Or.inl ⟨⟨?_, ?_⟩, Or.inl ⟨_, _, rfl⟩⟩⟩
    · simp only [Pi.add_apply, Pi.zero_apply, Nat.add_zero]
      rw [← spanC_trans (a1.trans (adv_plumbs _ _ _)).gr (grows_put _ _)]
    · simp only [hj1, ↓reduceIte, retRegs]
      rw [rd_add', M.frame.hdr0, rd_add', M.frame.hdr1]
      rfl
    · intro k hk
      have hk' : k < (vs.map cl).length := by simpa using hk
      have := runCells_get _ _ hrun k hk'
      simp only [List.getElem_map] at this
      rw [show 2 + (coreOf j).params.length + k = Nat.add 2 (coreOf j).params.length + k by rfl, ← this, ← rd_add']
      exact vread S M (by simp [namedOf, List.getElem_mem hk])
        (by simp only [vOk, Bool.or_eq_true]; exact Or.inl (List.all_eq_true.mp hin _ (List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩)))
  · -- `main` halts
    rw [hm] at hco
    rcases hcs : s.cells with _ | ⟨d, tl⟩ <;> rw [hcs] at hco <;> try cases hco
    simp only [Bool.and_eq_true] at hco
    obtain ⟨hd, hvs⟩ := hco
    have hj1 : j = 1 := by have := S.ctx.2.1; rw [hm] at this; exact (beq_iff_eq.mp this.symm)
    rcases tl with _ | ⟨one, tl⟩
    · have hres : sRet X cl q.fs (coreOf j).params.length vs st = push (.fail 81) N1 := by
        unfold sRet; rw [hp]; dsimp only; rw [hm, hcs]
      rw [hres] at hW
      exact (push_fail_false hW.gr S.nofail).elim
    have hres : sRet X cl q.fs (coreOf j).params.length vs st =
        put (.jump one d one) (put (.set d .halt) (need (holds N1.sc one 1) 80 N1)) := by
      unfold sRet; rw [hp]; dsimp only; rw [hm, hcs]
    rw [hres] at hW hbound ⊢
    have g80 : Grows (need (holds N1.sc one 1) 80 N1) fin := ((grows_put _ _).trans (grows_put _ _)).trans hW.gr
    have sa := seg_trans0 a1.gr ((adv_need _ _ _).trans (adv_put _ _)).gr (sN1 ((grows_need _ _ _).trans g80)) <|
      seg_trans0 (adv_need _ _ _).gr (adv_put _ _).gr (seg_need g80 S.nofail)
        (seg_put S.code (Sfx.of_grows ((grows_put _ _).trans hW.gr) S.sfx) noJump_set fun _ ↦ by
          show L.read _ = _; rw [rd_add']; exact statImm_sound S.code.pows hS hd)
    obtain ⟨r1, hsc2⟩ := sa hsc (S.ownP M ((grows_put _ _).trans hW.gr))
    have hone := holds_sound (sN1 ((grows_need _ _ _).trans g80) hsc (S.ownP M ((grows_need _ _ _).trans g80))).2
      (need_true g80 S.nofail)
    rw [imm_one, ← rd_add', ← ofK_one] at hone
    have hd' : L.read (addressOfIndex fp * addressOfIndex d) = some (ofK (addressOfIndex X.halt)) := by
      rw [rd_add']; exact statImm_sound S.code.pows hS hd
    have hJ := jumpsTo_go (pc := X.entry + (put (.set d .halt) (need (holds N1.sc one 1) 80 N1)).pc)
      (by rw [ofK_one]; exact one_ne_zero) (inK_ofK 1) hone hd' (show _ = some (ofK 1) from hone)
    refine ⟨_, _, r1.trans (run_jump S.code (Sfx.of_grows hW.gr S.sfx) hJ (S.ownPut M hW.gr)), hbound _ fun op ↦ ?_,
      Or.inl ⟨⟨?_, ?_⟩, Or.inl ⟨_, _, rfl⟩⟩⟩
    · simp only [Pi.add_apply, Pi.zero_apply, Nat.add_zero]
      rw [← spanC_trans (a1.trans ((adv_need _ _ _).trans (adv_put _ _))).gr (grows_put _ _)]
    · simp only [hj1, ↓reduceIte]
      show (⟨addressOfIndex X.halt, 1⟩ : Registers K) = ⟨(Registers.final guestProgram).pc, 1⟩
      rw [S.ctx.2.2.2.2.1 hm]
    · intro k hk
      rw [List.isEmpty_iff.mp hvs] at hk; simp at hk

end

end
end LeanVM.Guest.Emit
