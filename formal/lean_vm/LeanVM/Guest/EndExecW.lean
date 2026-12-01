/-
  LeanVM.Guest.EndExecW

  Facts carried down the honest tree at listed parameters (`Res.carried`): values in `K`, and the
  exponent tables' base.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefAll
public import LeanVM.Guest.CoreMode.Fam.CarryDefs
public import LeanVM.Guest.CoreMode.Fam.ResT
public import LeanVM.Guest.CoreMode.Gen.CarryOk
public import LeanVM.Guest.B1.Bits.Log2
public import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.Data.NameStrings

/-!
# Facts carried at listed parameters

`CarryQ r J`: at an instance `J` of a callee listed in `Res.carried`, each listed parameter holds
its fact (`KH`): in `K`, or the base of the exponent tables, their window section included, on the
reference memory.

`carryQ_all`: at every honest instance, by `Res.insts_down`. A caller passes the facts on at every
call site (`Res.carry_all`, the check `Res.carryG`): an argument in `K` (`Res.kOf`) is one of the
caller's carried values, its loop counter (a power of `g`, `Res.insts_ctr`), pinned by an atom of
its spine on the path (an allocation by the placement, `Inst.nodeAt`; a load, touch, range check or
frame address holding on the reference), or a product of such; the tables' base is one of the
caller's carried values or the return of a call of `exponent_tables` on the path
(`exponent_tables_holds`). `main` is listed nowhere.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Res (Kd carried cvars pinK kOf scanCall pin siteC witAtomC carryG carry_all)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- A carried fact of a value, on the reference memory. -/
def KH (r : Ref) : Kd → E → Prop
  | .inK, x => IsInK x
  | .tab, x => B1.ExpTables r.img.read x ∧ B1.ExpWinTab r.img.read x

/-- **The carried facts at an instance.** -/
def CarryQ (r : Ref) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ fn, coreProgram.find? f = some fn → ∀ c ∈ carried,
    c.1 = f → ∀ v, fn.params[c.2.1]? = some v → KH r c.2.2 (σ v)

end

public section

/-! ## The checks' soundness -/

/-- **`kOf` puts its value in `K`**, given its listed values and the atoms pinning in `K`. -/
theorem kOf_sound {kv : List V} {sp : List Atom} {σ : Val} {rd : Reader}
    (hkv : ∀ u ∈ kv, IsInK (σ u)) (hpin : ∀ a ∈ sp, ∀ v, pinK v a = true → IsInK (σ v))
    (hh : ∀ a ∈ sp, a.Holds rd σ) : ∀ n v, kOf kv sp n v = true → IsInK (σ v)
  | 0, v, h => by
    simp only [kOf, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
    rcases h with h | ⟨a, ha, hp⟩
    · exact hkv v h
    · exact hpin a ha v hp
  | n + 1, v, h => by
    simp only [kOf, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
    rcases h with (h | ⟨a, ha, hp⟩) | ⟨a, ha, hm⟩
    · exact hkv v h
    · exact hpin a ha v hp
    · cases a with
      | mul d x y =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        obtain ⟨⟨rfl, hx⟩, hy⟩ := hm
        have := hh _ ha
        simp only [Atom.Holds] at this
        rw [this]
        exact LeanVM.Guest.B1.isInK_mul (kOf_sound hkv hpin hh n x hx) (kOf_sound hkv hpin hh n y hy)
      | _ => simp at hm

/-- **A top-level call is on every returning path.** -/
theorem scanCall_sound {σ : Val} {p : FnId → List V → List V → Bool} :
    ∀ {ss : List Stmt} {es : List Ev} {vs : List V}, scanCall p ss = true → walk σ ss = .ret es vs →
      ∃ f args rets, p f args rets = true ∧ Ev.call f args rets ∈ es
  | [], _, _, h, _ => by simp [scanCall] at h
  | s :: ss, es, vs, h, hw => by
    simp only [scanCall, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hn, h⟩
    · cases s with
      | call f args rets =>
        rw [walk] at hw
        simp only [walk1, Out.seq] at hw
        cases h2 : walk σ ss with
        | fall _ => rw [h2] at hw; simp [Out.pre] at hw
        | ret es2 vs2 =>
          rw [h2] at hw
          simp only [Out.pre, Out.ret.injEq] at hw
          exact ⟨f, args, rets, h, by rw [← hw.1]; exact List.mem_cons_self⟩
        | stuck => rw [h2] at hw; simp [Out.pre] at hw
      | _ => simp at h
    · obtain ⟨es1, es2, -, h2, rfl⟩ := Res.walk_cons_noRet hn hw
      obtain ⟨f, args, rets, hp, he⟩ := scanCall_sound h h2
      exact ⟨f, args, rets, hp, List.mem_append_right _ he⟩

theorem cvars_mem {fn : Fn} {kd : Kd} {u : V} (h : u ∈ cvars fn kd) :
    (∃ c ∈ carried, c.1 = fn.id ∧ c.2.2 = kd ∧ fn.params[c.2.1]? = some u) ∨
      (kd = .inK ∧ fn.loop = true ∧ u ∈ fn.params.take 1) := by
  unfold cvars at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨c, hc, hu⟩ := List.mem_filterMap.mp h
    split_ifs at hu with hb
    · simp only [Bool.and_eq_true, beq_iff_eq] at hb
      exact Or.inl ⟨c, hc, hb.1, hb.2, hu⟩
  · split_ifs at h with hb
    · simp only [Bool.and_eq_true, beq_iff_eq] at hb
      exact Or.inr ⟨hb.1, hb.2, h⟩
    · simp at h

/-! ## At the honest instances -/

section

variable {r : Ref}

theorem inst_valid' (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {f : FnId} {σ : Core.Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) :
    ∃ args rets, (Memory.Tree.node f σ bufs kids).Valid coreProgram r.img.read args rets := by
  obtain ⟨rd, hH, hXh⟩ := hr.honest
  have hv := Covers.valid hH.toHonest hXh.covers
  rcases insts_good r.T _ r.hdr hv I hI with ⟨args, rets, hval⟩ | ⟨_, _, hph⟩
  · rw [ht] at hval; exact ⟨args, rets, hval⟩
  · rw [ht] at hph; cases hph

/-- A loop helper's counter at an honest instance is a power of `g`. -/
theorem inst_ctr (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {f : FnId} {σ : Core.Val} {bufs : List ℕ} {kids : List Tree} (hn : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hl : fn.loop = true) :
    ∃ p0 prest e', fn.params = p0 :: prest ∧ σ p0 = ofK (addressOfIndex e') := by
  obtain ⟨rd, hH⟩ := hr.honest
  have hroot : Res.CtrOk coreProgram r.fs (r.T.total r.fs + 1) r.T := by
    intro f' σ' _ _ fn' hT' hg hl'
    have := (progOk_guest.loop f' fn' hg hl').1
    have hn' := hr.name
    rw [hT'] at hn'
    simp only [Tree.name] at hn'
    subst hn'
    exact absurd this (by decide)
  have hfs := hr.fs_pos
  obtain ⟨p0, prest, e1, hps, hσ0, -⟩ := Res.insts_ctr hfs progOk_guest r.T _ r.hdr hH.valid le_rfl hroot I hI
    f σ bufs kids fn hn hf hl
  exact ⟨p0, prest, e1, hps, hσ0⟩

/-- **An atom on an honest instance's path pins in `K`.** -/
theorem pinK_sound (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {f : FnId} {σ : Core.Val} {bufs : List ℕ} {kids : List Tree} (hIt : I.t = .node f σ bufs kids)
    {es : List Ev} (hev : I.t.events coreProgram = es) (hh : ∀ e ∈ es, e.Holds r.img.read σ)
    {a : Atom} (ha : Ev.atom a ∈ es) {v : V} (hp : pinK v a = true) : IsInK (σ v) := by
  have hhold : a.Holds r.img.read σ := hh _ ha
  cases a with
  | hint h =>
    have hal : Res.allocOf (.hint h) = some v := by
      cases h <;> simp_all [pinK, Res.allocOf]
    obtain ⟨rd, hH⟩ := hr.honest
    have hTp : r.T.Placed coreProgram r.fs r.cert (0, r.T.block r.fs coreProgram.loop) := hH.placed
    have hI' : I ∈ r.T.insts r.fs coreProgram.loop r.H (0, r.T.block r.fs coreProgram.loop) r.hdr := hI
    have h1 := (Inst.nodeAt (insts_placedAt r.T _ r.hdr hTp I hI') (insts_placed r.T _ r.hdr (by omega) I hI') hIt).1
    have h2 : σ v ∈ (allocDsts (I.t.events coreProgram)).map σ :=
      List.mem_map.mpr ⟨v, by rw [hev]; exact Res.allocDsts_of_mem ha hal, rfl⟩
    rw [h1] at h2
    obtain ⟨b, -, hb⟩ := List.mem_map.mp h2
    rw [← hb]
    exact Value.ofK_isInK _
  | load d p off =>
    simp only [pinK, decide_eq_true_eq] at hp
    subst hp
    exact hhold.1
  | touch t p =>
    simp only [pinK, decide_eq_true_eq] at hp
    subst hp
    exact hhold.1
  | rangeCheck x y t1 t2 k =>
    simp only [pinK, Bool.or_eq_true, decide_eq_true_eq] at hp
    rcases hp with rfl | rfl
    · exact hhold.1.1
    · exact hhold.2.2.1
  | frameAddr p run =>
    simp only [pinK, decide_eq_true_eq] at hp
    subst hp
    exact hhold.1
  | _ => simp [pinK] at hp

/-- **A pinned value holds its fact** at an honest instance with its carried facts. -/
theorem pin_sound (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {f : FnId} {σ : Core.Val} {bufs : List ℕ} {kids : List Tree} (hIt : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hh : ∀ e ∈ es, e.Holds r.img.read σ) (hQ : CarryQ r I) {kd : Kd} {a : V} (hp : pin fn kd a = true) :
    KH r kd (σ a) := by
  have hname : fn.id = f := fn_name_of_find hf
  have hev : I.t.events coreProgram = es := by rw [hIt]; exact events_node hf hw
  have hcar : ∀ kd u, u ∈ cvars fn kd → (∃ c ∈ carried, c.1 = fn.id ∧ c.2.2 = kd ∧ fn.params[c.2.1]? = some u) →
      KH r kd (σ u) := fun kd u _ ⟨c, hc, h1, h2, h3⟩ ↦ by
    rw [← h2]; exact hQ f σ bufs kids hIt fn hf c hc (by rw [h1, hname]) u h3
  cases kd with
  | inK =>
    refine kOf_sound (rd := r.img.read) (fun u hu ↦ ?_) (fun b hb v hv ↦ ?_) (fun b hb ↦ ?_) _ _ hp
    · rcases cvars_mem hu with h | ⟨-, hl, hu'⟩
      · exact hcar .inK u hu h
      · obtain ⟨p0, prest, e', hps, hσ⟩ := inst_ctr hr hI hIt hf hl
        rw [hps] at hu'
        simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hu'
        rw [hu', hσ]
        exact Value.ofK_isInK _
    · exact pinK_sound hr hI hIt hev hh (Res.spine_on_path _ hw b hb) hv
    · exact hh _ (Res.spine_on_path _ hw b hb)
  | tab =>
    simp only [pin, Bool.or_eq_true, List.contains_iff_mem] at hp
    rcases hp with hu | hs
    · rcases cvars_mem hu with h | ⟨h, -⟩
      · exact hcar .tab a hu h
      · cases h
    · obtain ⟨g, args, rets, hp, he⟩ := scanCall_sound hs hw
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hp
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
      obtain ⟨args', rets', hv⟩ := inst_valid' hr hI hIt
      obtain ⟨fn', hf', -, es', vs', hw', -, -, hk⟩ := hv
      obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
      rw [hw] at hw'
      obtain ⟨rfl, -⟩ := Out.ret.inj hw'
      have hrel := Tree.KidsValid.rel σ kids (calls es) hk _ (mem_calls_of_call he) rfl
      exact (B1.exponent_tables_holds _ _ _).mp hrel

/-- **The carried facts pass down a call.** -/
theorem carryQ_step (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read r.H (honestInsts coreProgram r.fs r.H r.hdr r.T) (CarryQ r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph hQI
    f σ bufs kids hJt fn hfn cc hcc hcf v hv
  have hct : c.taken = true := by
    cases h : c.taken
    · obtain ⟨g', σ', h'⟩ := hph h
      rw [hJt] at h'; cases h'
    · rfl
  have hJv := hval hct
  rw [hJt] at hJv
  obtain ⟨fn', hfn', hpar, -⟩ := hJv
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hfn')
  have hcf' : c.f = f := by rw [← hname, hJt]; rfl
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have hG := carry_all fnI (List.mem_of_find?_eq_some hfI)
  simp only [carryG, Bool.and_eq_true] at hG
  have hs : siteC fnI c.f c.args c.rets = true := Res.calls_sites hG.1 hw c hc
  have hs' := List.all_eq_true.mp hs cc hcc
  rw [hcf', ← hcf] at hs'
  simp only [bne_self_eq_false, Bool.false_or] at hs'
  have hpv : (fn.params.map σ)[cc.2.1]? = some (σ v) := by simp [hv]
  rw [hpar] at hpv
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hpv
  obtain ⟨a, ha, hav⟩ := hpv
  rw [ha] at hs'
  rw [← hav]
  exact pin_sound hr hI hIt hfI hw hh hQI hs'

/-- **The carried facts at every honest instance.** -/
theorem carryQ_all (hr : r.Ok) : ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, CarryQ r J := by
  refine insts_all hr (carryQ_step hr) fun J hm ↦ ?_
  intro f σ bufs kids hJt fn _ c hc hcf
  have hn := hm _ _ _ _ hJt
  subst hn
  have : ∀ c ∈ carried, c.1 ≠ fn_idx% «main» := by decide
  exact absurd hcf (this c hc)

end

/-! ## The heap witness pointers -/

mutual
/-- **Every atom of a block passes `p`** when `blockAll p` accepts it. -/
theorem blockAll_atoms (p : Atom → Bool) : ∀ (ss : List Stmt), Res.blockAll p ss = true →
    ∀ a ∈ Compiler.atomsOfL ss, p a = true
  | [], _, a, ha => by simp [Compiler.atomsOfL] at ha
  | .atom b :: ss, h, a, ha => by
    have h' : (p b && Res.blockAll p ss) = true := h
    rw [Bool.and_eq_true] at h'
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha
    · exact h'.1
    · exact blockAll_atoms p ss h'.2 a ha
  | .ite _ z n :: ss, h, a, ha => by
    have h' : ((Res.blockAll p z && Res.blockAll p n) && Res.blockAll p ss) = true := h
    simp only [Bool.and_eq_true] at h'
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact blockAll_atoms p z h'.1.1 a ha
    · exact blockAll_atoms p n h'.1.2 a ha
    · exact blockAll_atoms p ss h'.2 a ha
  | .match_ _ arms :: ss, h, a, ha => by
    have h' : (Res.armsAll p arms && Res.blockAll p ss) = true := h
    rw [Bool.and_eq_true] at h'
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.mem_append] at ha
    rcases ha with ha | ha
    · exact armsAll_atoms p arms h'.1 a ha
    · exact blockAll_atoms p ss h'.2 a ha
  | .call .. :: ss, h, a, ha => by
    have h' : (true && Res.blockAll p ss) = true := h
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.nil_append] at ha
    exact blockAll_atoms p ss (by simpa using h') a ha
  | .callIf .. :: ss, h, a, ha => by
    have h' : (true && Res.blockAll p ss) = true := h
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.nil_append] at ha
    exact blockAll_atoms p ss (by simpa using h') a ha
  | .dispatch .. :: ss, h, a, ha => by
    have h' : (true && Res.blockAll p ss) = true := h
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.nil_append] at ha
    exact blockAll_atoms p ss (by simpa using h') a ha
  | .ret _ :: ss, h, a, ha => by
    have h' : (true && Res.blockAll p ss) = true := h
    simp only [Compiler.atomsOfL, Compiler.atomsOfS, List.nil_append] at ha
    exact blockAll_atoms p ss (by simpa using h') a ha

/-- **Every atom of arms passes `p`** when `armsAll p` accepts them. -/
theorem armsAll_atoms (p : Atom → Bool) : ∀ (arms : List (List Stmt)), Res.armsAll p arms = true →
    ∀ a ∈ Compiler.atomsOfA arms, p a = true
  | [], _, a, ha => by simp [Compiler.atomsOfA] at ha
  | b :: as, h, a, ha => by
    have h' : (Res.blockAll p b && Res.armsAll p as) = true := h
    rw [Bool.and_eq_true] at h'
    simp only [Compiler.atomsOfA, List.mem_append] at ha
    rcases ha with ha | ha
    · exact blockAll_atoms p b h'.1 a ha
    · exact armsAll_atoms p as h'.2 a ha
end

/-- **A heap witness pointer its spine does not pin** writes from offset `0`, at least one word, and
is in `K` by the carried values (`Res.witAtomC`), at an honest instance. -/
theorem witPtr_unpinned {r : Ref} (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T)
    {f : String} {σ : Core.Val} {bufs : List ℕ} {kids : List Tree} (hIt : I.t = .node f σ bufs kids) {fn : Fn}
    (hfn : coreProgram.find? f = some fn) {S} {p : V} {off len : ℕ}
    (hatom : Ev.atom (.hint (.witness S (.heap p off len))) ∈ I.t.events coreProgram)
    (hpk : Res.ptrOk (Res.spine fn.body) p = false) : off = 0 ∧ 0 < len ∧ IsInK (σ p) := by
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI hIt
  obtain ⟨fn', hf', -, es, vs, hw, -, hh, -⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hf')
  have hev : I.t.events coreProgram = es := by rw [hIt]; exact events_node hfn hw
  rw [hev] at hatom
  have hG := carry_all fn (List.mem_of_find?_eq_some hfn)
  simp only [carryG, Bool.and_eq_true] at hG
  have hA := blockAll_atoms _ fn.body hG.2 _
    (Compiler.Complete.walk_atomsK (σ := σ) fn.body (by rw [hw]; exact hatom))
  simp only [Res.witAtomC, hpk, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hA
  obtain ⟨⟨hk, rfl⟩, hlen⟩ := hA
  exact ⟨rfl, hlen, pin_sound hr hI hIt hfn hw hh (carryQ_all hr I hI) (kd := .inK) (a := p) hk⟩

end

end LeanVM.Guest.EndExec
