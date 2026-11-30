/-
  LeanVM.Guest.Emit.Cpl.Match

  A `match` on its path: the header's slot read and jump into the arm the selector picks, the arm,
  its closing jump to the join.
-/

module

public import LeanVM.Guest.Emit.Cpl.Ite

/-!
# Table jumps

`AOk`: the arms' walk `ra` from arm `j0` on, on the path through the arm `k` the selector picks, records
the arm's start `t` in the table obligations (slot `first + k`) and runs from `t` to the join `tJ`.
`arm_cons`: from an arm's block and the next arms'. `stm_match`: a `match`'s, its header's slot read
landing at `t` through the jump table (`JTHolds`, `B2C.tbl_armWord`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

section

variable {j : ℕ} {X : Ctx} {cl : V → ℕ} {q : Q} {fin : St} {σ : Val} {es : List Ev} {vs : List V}

set_option quotPrecheck false in
local notation "H" => hooks X cl (coreOf j).params.length q

/-- The counts of arm `k` of a `match` whose arms are counted separately (`key`), `0` if not. -/
def armW (key : Option (List (List ℕ))) (k : ℕ) (op : Opcode) : ℕ :=
  match key with
  | some cs => (listElementOrDefault cs k []).getD (opIdx op) 0
  | none => 0

theorem led_drop : ∀ (cs : List (List ℕ)) (k : ℕ), listElementOrDefault cs k [] = (cs.drop k).headD []
  | [], k => by cases k <;> rfl
  | _ :: _, 0 => rfl
  | _ :: as, k + 1 => led_drop as k

/-- Arm `k`'s counts are the head of the running companion's `ac`. -/
theorem armW_eq (key : Option (List (List ℕ))) (k : ℕ) (op : Opcode) :
    armW key k op = (((key.getD []).drop k).headD []).getD (opIdx op) 0 := by
  cases key with
  | none => simp [armW]
  | some cs => simp only [armW, Option.getD_some, led_drop]

/-- The path through the arm `k` it picks: its counts and its block's. -/
theorem costArms_pick {acs : List (ℕ × List (List ℕ))} {x : V} {key : Option (List (List ℕ))} {k : ℕ}
    {a : List Stmt} {as : List (List Stmt)} (hx : σ x = ofK (addressOfIndex k)) (op : Opcode) :
    costArms acs σ x key k (a :: as) op = armW key k op + costW acs σ a op := by
  simp only [costArms, hx, ↓reduceIte, Pi.add_apply]
  rfl

theorem costArms_skip {acs : List (ℕ × List (List ℕ))} {x : V} {key : Option (List (List ℕ))} {k : ℕ}
    {a : List Stmt} {as : List (List Stmt)} (hx : ¬σ x = ofK (addressOfIndex k)) :
    costArms acs σ x key k (a :: as) = costArms acs σ x key (k + 1) as := by
  simp [costArms, hx]

/-- **The arms' walk on the path**, from arm `j0` on, the running companion `c` at least the header's
counts and holding the counts of the arms from `j0` on if counted separately. -/
def AOk (j : ℕ) (X : Ctx) (q : Q) (fin : St) (σ : Val) (es : List Ev) (vs : List V) (x : V) (first jn one fpc tJ : ℕ)
    (sc0 : Scope) (ent : St) (c0 : CplK.CS) (as : List (List Stmt)) (ra : ℕ → St × CplK.CS → St × CplK.CS) : Prop :=
  ∀ (j0 : ℕ) (st : St) (c : CplK.CS) (pre post : List Ev) (o : Out),
    walkArms σ x j0 as = o → o ≠ .stuck → es = pre ++ o.evs ++ post → (∀ e v, o = .ret e v → v = vs ∧ post = []) →
    NmOk (coreOf j).params pre c0.nm → Grows c.base st → st.pc ≤ c.base.pc → MayLe ent st →
    (∀ op, c0.cnt.f op ≤ c.cnt.f op) → c.ac = (armList q x).drop j0 →
    Weak (ra j0 (st, c)).1 fin → (ra j0 (st, c)).2.ok = true → (ra j0 (st, c)).1.pc = tJ →
    Good j ent (ra j0 (st, c)).1 o.evs ∧ ∃ k t, σ x = ofK (addressOfIndex k) ∧
      (first + k, Imm.pc t) ∈ (ra j0 (st, c)).1.tbl ∧
      ∀ {κ : ℕ} (L : MemoryImage κ) (fp : ℕ) (kfps : List ℕ) (hdr : Parameters.E × Parameters.E)
        (ck : List (Opcode → ℕ)), MEnv j L fp σ es vs kfps hdr ck → ScOk X L fp sc0 →
        L.read (addressOfIndex fp * addressOfIndex one) = some (ofK 1) →
        L.read (addressOfIndex fp * addressOfIndex jn) = some (ofK (addressOfIndex (X.entry + tJ))) →
        L.read (addressOfIndex fp * addressOfIndex fpc) = some (ofK (addressOfIndex fp)) →
        ∃ (r : Registers K) (cnt : Opcode → ℕ), RunC guestProgram L (reg X fp t) r cnt ∧
          (∀ op, c0.cnt.f op + kS ck (calls pre).length op + cnt op ≤
            Eff (ra j0 (st, c)).2 (ra j0 (st, c)).1 op + kS ck (calls (pre ++ o.evs)).length op +
              costArms q.acs σ x (armRaw q.acs x.idx) j0 as op) ∧
          (Done j L fp σ vs r ∨ ((∃ e, o = .fall e) ∧ r = reg X fp tJ))

theorem aOk_nil (x : V) (first jn one fpc tJ : ℕ) (sc0 : Scope) (ent : St) (c0 : CplK.CS)
    (ra : ℕ → St × CplK.CS → St × CplK.CS) : AOk j X q fin σ es vs x first jn one fpc tJ sc0 ent c0 [] ra := by
  intro j0 st c pre post o hw ho
  exact absurd hw.symm ho


theorem mayLe_joinMM_left (a b : St) : MayLe a (joinMM a b) := fun c h ↦ by simp only [joinMM, bit_lor, h, Bool.true_or]
theorem mayLe_joinMM_right (a b : St) : MayLe b (joinMM a b) := fun c h ↦ by simp only [joinMM, bit_lor, h, Bool.or_true]
theorem weak_joinMM {a b : St} (h : Weak (joinMM a b) fin) : Weak b fin := ⟨h.gr, h.bad, h.tbl⟩

/-- **An arm and the next ones.** -/
theorem arm_cons (S : SEnv j X cl q fin σ es vs) (x : V) (first jn one fpc tJ : ℕ) (sc0 : Scope) (ent : St)
    (c0 : CplK.CS) (a : List Stmt) (as : List (List Stmt)) (ra : St × CplK.CS → St × CplK.CS)
    (ras : ℕ → St × CplK.CS → St × CplK.CS) (hblk : BOk j X q.acs fin σ es vs ra a) (mA : MonoW ra) (eAw : EndW ra)
    (pAw : EndP ra) (hras : AOk j X q fin σ es vs x first jn one fpc tJ sc0 ent c0 as ras)
    (mras : ∀ j0 st c, Grows c.base st → st.pc ≤ c.base.pc →
      Mono c st (ras j0 (st, c)).2 (ras j0 (st, c)).1 ∧ (ras j0 (st, c)).1.pc ≤ (ras j0 (st, c)).2.base.pc)
    (wras : ∀ j0 st c, MayLe ent st → Weak st (ras j0 (st, c)).1 ∧ MayLe ent (ras j0 (st, c)).1) :
    AOk j X q fin σ es vs x first jn one fpc tJ sc0 ent c0 (a :: as)
      (fun j0 ↦ aConsH H X cl q.fs (coreOf j).params.length first jn one fpc [] sc0 ent c0 j0 a as ra ras) := by
  intro j0 st c pre post o hw ho hes hret hnm hb hpc hent hc0 hac hW hok hpcR
  unfold aConsH at hW hok hpcR ⊢
  dsimp only at hW hok hpcR ⊢
  generalize hF : ({ fork sc0 ent st with tbl := (Nat.add first j0, .pc st.pc) :: st.tbl } : St) = sF at hW hok hpcR ⊢
  have hFpc : sF.pc = st.pc := by rw [← hF]; rfl
  have hFsc : sF.sc = sc0 := by rw [← hF]; rfl
  have hFmay : sF.may = ent.may := by rw [← hF]; rfl
  have hFtbl : (first + j0, Imm.pc st.pc) ∈ sF.tbl := by rw [← hF]; exact List.mem_cons_self
  have hFgr : Grows st sF := by rw [← hF]; exact Keeps.grows ⟨rfl, rfl⟩
  have gb : Grows ((H).armIn c0 c).base (open1 sF) := hb.trans (hFgr.trans (adv_open1 _).gr)
  obtain ⟨mqA, aqA⟩ := mA (open1 sF) ((H).armIn c0 c) gb
  have eqA := eAw (open1 sF) ((H).armIn c0 c)
  have pqA := pAw (open1 sF) ((H).armIn c0 c)
  generalize hqA : ra (open1 sF, (H).armIn c0 c) = qA at mqA aqA eqA pqA hW hok hpcR ⊢
  have aFA : Adv (open1 sF) qA.1 := aqA
  have heIn : Eff ((H).armIn c0 c) (open1 sF) = ((H).armIn c0 c).cnt.f := funext fun op ↦
    eff_base (c := (H).armIn c0 c) (show (open1 sF).pc ≤ c.base.pc by rw [show (open1 sF).pc = sF.pc from rfl, hFpc]; exact hpc) op
  have hmayF : MayLe ent (open1 sF) := fun x h ↦ by rw [show (open1 sF).may = sF.may from rfl, hFmay]; exact h
  have hwa : walkArms σ x j0 (a :: as) = if σ x = ofK (addressOfIndex j0) then Memory.walk σ a
      else walkArms σ x (j0 + 1) as := rfl
  rw [hwa] at hw
  have hcnt : ∀ (hWA : Weak qA.1 fin) op, Eff qA.2 qA.1 op = qA.2.cnt.f op := fun hWA op ↦
    eff_base (endW_pc eqA hWA S.nofail) op
  -- the arm's counts, if counted separately, are the running companion's `ac`'s head
  have hw0 : ∀ op, armW (armRaw q.acs x.idx) j0 op = (c.ac.headD []).getD (opIdx op) 0 := fun op ↦ by
    rw [armW_eq, hac]; rfl
  rcases as with _ | ⟨a1, as⟩
  · -- the last arm
    dsimp only [List.isEmpty, Bool.cond_true] at hW hok hpcR ⊢
    have hWA : Weak qA.1 fin := Weak.ofAdv (adv_nest sF qA.1) hW
    by_cases hx : σ x = ofK (addressOfIndex j0)
    · simp only [hx, ↓reduceIte] at hw
      have IH := hblk (open1 sF) ((H).armIn c0 c) pre post o hw ho hes hret gb hnm (by rw [hqA]; exact hWA)
        (by rw [hqA]; exact (armOut_spec X cl _ q _ _ c0 c qA.2).2.1 hok)
      rw [hqA] at IH
      obtain ⟨-, gA, rA⟩ := IH
      refine ⟨gA.mono hmayF (adv_nest sF qA.1).may, j0, st.pc, hx,
        (adv_nest sF qA.1).tbl.mem (aFA.tbl.mem ((adv_open1 sF).tbl.mem hFtbl)), ?_⟩
      intro κ L fp kfps hdr ck M hsc0 _ _ _
      obtain ⟨r, ca, hr, hbd, hd⟩ := rA L fp kfps hdr ck M
        (by rw [show (open1 sF).sc = sF.sc from rfl, hFsc]; exact hsc0) _ ((at_reg rfl).mpr rfl)
      rw [show (open1 sF).pc = st.pc by rw [← hFpc]; rfl] at hr
      refine ⟨r, ca, hr, fun op ↦ ?_, ?_⟩
      · have h1 := hbd op
        rw [congrFun heIn op, hcnt hWA op] at h1
        have h2 := armOut_le X cl _ q (nest sF qA.1) (nest sF qA.1) c0 c qA.2 hok hc0 op
        rw [spanAdd_f, spanC_refl] at h2
        have h3 := cnt_le_eff ((H).armOut (nest sF qA.1) (nest sF qA.1) c0 c qA.2) (nest sF qA.1) op
        rw [costArms_pick hx, hw0]
        omega
      · rcases hd with hd | ⟨he, hr', -⟩
        · exact Or.inl hd
        · exact Or.inr ⟨he, by rw [(at_reg pqA).mp hr', ← hpcR]; rfl⟩
    · simp only [hx, ↓reduceIte] at hw
      exact absurd hw.symm ho
  · -- an arm before the last
    dsimp only [List.isEmpty, Bool.cond_false] at hW hok hpcR ⊢
    set sA := nest sF qA.1 with hsA
    set sJ := put (.jump one jn fpc) sA with hsJ
    have aAJ : Adv qA.1 sJ := (adv_nest _ _).trans (adv_put _ _)
    have hmJ : MayLe ent sJ := fun z h ↦ aAJ.may z (aFA.may z (hmayF z h))
    obtain ⟨hOb, hOok, hOcnt⟩ := armOut_spec X cl _ q sA sJ c0 c qA.2
    obtain ⟨mR, hpcRb⟩ := mras (j0 + 1) sJ ((H).armOut sA sJ c0 c qA.2) (by rw [hOb]; exact Grows.refl _) (by rw [hOb])
    obtain ⟨wR, -⟩ := wras (j0 + 1) sJ ((H).armOut sA sJ c0 c qA.2) hmJ
    generalize hqR : ras (j0 + 1) (sJ, (H).armOut sA sJ c0 c qA.2) = qR at mR hpcRb wR hW hok hpcR ⊢
    have hWR : Weak qR.1 fin := weak_joinMM hW
    have hWJ : Weak sJ fin := wR.trans hWR
    have hWA : Weak qA.1 fin := Weak.ofAdv aAJ hWJ
    have hokR : qR.2.ok = true := hok
    have hokO := mR.ok hokR
    have hJE : ∀ op, c0.cnt.f op + (qA.2.cnt.f op + spanC sA sJ op) ≤
        Eff ((H).armOut sA sJ c0 c qA.2) sJ op + ((H).armIn c0 c).cnt.f op + (c.ac.headD []).getD (opIdx op) 0 :=
      fun op ↦ by
        have h2 := armOut_le X cl _ q sA sJ c0 c qA.2 hokO hc0 op
        rw [spanAdd_f] at h2
        have h3 := cnt_le_eff ((H).armOut sA sJ c0 c qA.2) sJ op
        omega
    by_cases hx : σ x = ofK (addressOfIndex j0)
    · simp only [hx, ↓reduceIte] at hw
      have IH := hblk (open1 sF) ((H).armIn c0 c) pre post o hw ho hes hret gb hnm (by rw [hqA]; exact hWA)
        (by rw [hqA]; exact hOok hokO)
      rw [hqA] at IH
      obtain ⟨-, gA, rA⟩ := IH
      refine ⟨gA.mono hmayF fun z h ↦ mayLe_joinMM_left _ _ z (aAJ.may z h), j0, st.pc, hx,
        wR.tbl.mem (aAJ.tbl.mem (aFA.tbl.mem ((adv_open1 sF).tbl.mem hFtbl))), ?_⟩
      intro κ L fp kfps hdr ck M hsc0 hone hjn hfpc
      obtain ⟨r, ca, hr, hbd, hd⟩ := rA L fp kfps hdr ck M
        (by rw [show (open1 sF).sc = sF.sc from rfl, hFsc]; exact hsc0) _ ((at_reg rfl).mpr rfl)
      rw [show (open1 sF).pc = st.pc by rw [← hFpc]; rfl] at hr
      have hb1 : ∀ op, ((H).armIn c0 c).cnt.f op + kS ck (calls pre).length op + ca op ≤
          qA.2.cnt.f op + kS ck (calls (pre ++ o.evs)).length op + costW q.acs σ a op := fun op ↦ by
        have h1 := hbd op
        rw [congrFun heIn op, hcnt hWA op] at h1
        exact h1
      rcases hd with hd | ⟨he, hr', -⟩
      · refine ⟨r, ca, hr, fun op ↦ ?_, Or.inl hd⟩
        have := hb1 op; have := hJE op; have := mR.cnt op
        show _ ≤ Eff qR.2 qR.1 op + _ + _
        rw [costArms_pick hx, hw0]
        omega
      · have hr' := (at_reg pqA).mp hr'
        subst hr'
        have hJ := jumpsTo_go (pc := X.entry + sA.pc) (by rw [ofK_one]; exact one_ne_zero) (inK_ofK 1) hone hjn hfpc
        have rJ := run_jump S.code (Sfx.of_grows hWJ.gr S.sfx) hJ
        refine ⟨_, _, hr.trans rJ, fun op ↦ ?_, Or.inr ⟨he, rfl⟩⟩
        have := hb1 op; have := hJE op; have := mR.cnt op
        show _ ≤ Eff qR.2 qR.1 op + _ + _
        have : spanC sA (put (.jump one jn fpc) sA) op = spanC sA sJ op := rfl
        rw [costArms_pick hx, hw0]
        simp only [Pi.add_apply]
        omega
    · simp only [hx, ↓reduceIte] at hw
      obtain ⟨gR, k, t, hxk, htbl, hrun⟩ := hras (j0 + 1) sJ ((H).armOut sA sJ c0 c qA.2) pre post o
        (by rw [← hw]) ho hes hret hnm (by rw [hOb]; exact Grows.refl _) (by rw [hOb]) hmJ
        (fun op ↦ (hc0 op).trans (hOcnt op)) (by rw [armOut_ac, hac, List.tail_drop])
        (by rw [hqR]; exact hWR) (by rw [hqR]; exact hokR) (by rw [hqR]; exact hpcR)
      rw [hqR] at gR htbl hrun
      refine ⟨gR.mono (MayLe.refl _) (mayLe_joinMM_right _ _), k, t, hxk, htbl, fun L fp kfps hdr ck M h1 h2 h3 h4 ↦ ?_⟩
      rw [costArms_skip hx]
      exact hrun L fp kfps hdr ck M h1 h2 h3 h4


theorem land3 {f : ℕ} (h : Nat.beq (Nat.land f 3) 0 = true) :
    Nat.beq (Nat.land f 2) 2 = false ∧ Nat.beq (Nat.land f 1) 1 = false := by
  have h3 : f &&& 3 = 0 := Nat.eq_of_beq_eq_true h
  have h2 : f &&& 2 = 0 := by
    rw [show (2 : ℕ) = 3 &&& 2 from rfl, ← Nat.and_assoc, h3]; rfl
  have h1 : f &&& 1 = 0 := by
    rw [show (1 : ℕ) = 3 &&& 1 from rfl, ← Nat.and_assoc, h3]; rfl
  exact ⟨by show Nat.beq (f &&& 2) 2 = false; rw [h2]; rfl, by show Nat.beq (f &&& 1) 1 = false; rw [h1]; rfl⟩

theorem armOk_spec {x : V} {en base : ℕ} (h : armOk q x en base = true) : (x.idx, en, base) ∈ q.arms := by
  unfold armOk at h
  obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [← h1, ← h2, ← h3]
  exact ha

/-- **A `match` on its path**, from its arms'. -/
theorem stm_match (S : SEnv j X cl q fin σ es vs) (x : V) (arms : List (List Stmt))
    (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → CplK.CS → ℕ → St × CplK.CS → St × CplK.CS)
    (hA : ∀ first jn one fpc tJ sc0 ent c0, AOk j X q fin σ es vs x first jn one fpc tJ sc0 ent c0 arms
      (fun j0 ↦ ra first jn one fpc [] sc0 ent c0 j0)) (mA : MonoA ra)
    (wA : ∀ first jn one fpc nx sc0 ent c0 j0 st c, MayLe ent st →
      Weak st (ra first jn one fpc nx sc0 ent c0 j0 (st, c)).1)
    (pA : ∀ first jn one fpc nx sc0 ent c0 j0 st c, c.pend = 0 →
      (ra first jn one fpc nx sc0 ent c0 j0 (st, c)).2.pend = 0)
    {st : St} {c : CplK.CS} {pre post : List Ev} {o : Out} (hw : walk1 σ (.match_ x arms) = o)
    (ho : o ≠ .stuck) (hes : es = pre ++ o.evs ++ post) (hret : ∀ e v, o = .ret e v → v = vs ∧ post = [])
    (hb : Grows c.base st) (hnm : NmOk (coreOf j).params pre c.nm)
    (hW : Weak (sMatchH H X cl q.fs (coreOf j).params.length x arms ra (st, c)).1 fin)
    (hok : (sMatchH H X cl q.fs (coreOf j).params.length x arms ra (st, c)).2.ok = true) :
    ConclW j X σ es vs (cost1 q.acs σ (.match_ x arms)) (st, c)
      (sMatchH H X cl q.fs (coreOf j).params.length x arms ra (st, c)) pre o := by
  unfold sMatchH at hW hok ⊢
  rcases hp : pop st with ⟨s, st0⟩
  rw [hp] at hW hok
  dsimp only at hW hok ⊢
  have hp' := pop_snd hp
  have a1 : Adv st (plumbsS X s.pre st0) := (adv_pop' hp).trans (adv_plumbsS _ _ _)
  generalize hst1 : plumbsS X s.pre st0 = st1 at hW hok a1 ⊢
  revert hW hok
  rcases hm : matchHead X cl x arms s st1 with _ | ⟨jn, fp, one, tJ, st2⟩ <;> dsimp only <;> intro hW hok
  · exact (push_fail_false hW.gr S.nofail).elim
  have a2 : Adv st1 st2 := adv_matchHead X cl hm
  have hmo : ∀ nx, (ra s.tbl jn one fp nx st1.sc st2 ((H).matchIn x st st2 c) 0 (st2, (H).matchIn x st st2 c)).2.ok =
      true → matchOk X cl q s c.pend c.nm x = true ∧ (chainStep X cl q s c.nm x).1 = true := fun nx h ↦ by
    have := (mA _ _ _ _ _ _ _ _ _ st2 ((H).matchIn x st st2 c) (Grows.refl _) (le_refl _)).1.ok h
    simp only [hooks, Bool.and_eq_true] at this
    rw [hp] at this
    exact ⟨this.1.2, this.2⟩
  cases hf1 : Nat.beq (Nat.land s.form 1) 1 <;> rw [hf1] at hW hok
  · dsimp only at hW hok ⊢
    have hmok := (hmo [] hok).1
    unfold matchOk at hmok
    cases h2f : Nat.beq (Nat.land s.form 2) 2 <;>
      simp only [h2f, Bool.cond_true, Bool.cond_false, Bool.and_false, Bool.false_eq_true, Bool.and_eq_true] at hmok
    obtain ⟨⟨hxok, hsel⟩, ⟨⟨⟨-, hpend⟩, hpre⟩, hcells⟩⟩ := hmok
    have hpend : c.pend = 0 := Nat.eq_of_beq_eq_true hpend
    unfold matchHead at hm
    rw [h2f, Bool.cond_false] at hm
    rcases hcs : s.cells with _ | ⟨jn', _ | ⟨en, _ | ⟨fp', _ | ⟨one', cs⟩⟩⟩⟩ <;>
      rcases hts : s.tgts with _ | ⟨tJ', ts⟩ <;> rw [hcs, hts] at hm hcells <;> dsimp only at hm hcells <;>
      try (cases hm; done)
    obtain ⟨hjn', hfp', hone', htJ', rfl⟩ : jn' = jn ∧ fp' = fp ∧ one' = one ∧ tJ' = tJ ∧ _ := by
      simpa only [Option.some.injEq, Prod.mk.injEq] using hm
    subst jn' fp' one' tJ'
    have hcells' : (statImm X q jn (.pc tJ) = true ∧ inF q en = true) ∧
        armOk q x en (Nat.add X.tblBase s.tbl) = true := by simpa only [Bool.and_eq_true] using hcells
    obtain ⟨⟨hjn, hen⟩, harm⟩ := hcells'
    set S2 := need (selOk X st1.sc st1.pc (cl x) arms.length s.sel) 46
      (need (fpOk X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) 40 st1) with hS2
    set S3 := put (.set jn (.pc tJ)) S2 with hS3
    set S4 := put (.slot (cl x) s.tbl en) S3 with hS4
    set st2 := put (.jump one en fp) S4 with hst2
    set c2 := (H).matchIn x st st2 c with hc2
    obtain ⟨mE, -⟩ := mA s.tbl jn one fp [] st1.sc st2 c2 0 st2 c2 (Grows.refl _) (le_refl _)
    have wE := wA s.tbl jn one fp [] st1.sc st2 c2 0 st2 c2 (MayLe.refl _)
    have hc2p : c2.pend = 0 := by simp only [hc2, hooks, hp, chainStep, hf1, Bool.cond_false]
    have pE := pA s.tbl jn one fp [] st1.sc st2 c2 0 st2 c2 hc2p
    generalize hqE : ra s.tbl jn one fp [] st1.sc st2 c2 0 (st2, c2) = qE at mE wE pE hW hok ⊢
    have aER : Adv qE.1 (need (Nat.beq qE.1.pc tJ) 41 { qE.1 with sc := st1.sc }) :=
      Adv.trans (b := { qE.1 with sc := st1.sc }) (adv_same rfl rfl rfl rfl rfl) (adv_need _ _ _)
    have hWE : Weak qE.1 fin := Weak.ofAdv aER hW
    have hpcQ : qE.1.pc = tJ := Nat.eq_of_beq_eq_true (need_true hW.gr S.nofail)
    have hpcR : (need (Nat.beq qE.1.pc tJ) 41 { qE.1 with sc := st1.sc }).pc = tJ := by
      rw [need_eq hW.gr S.nofail]; exact hpcQ
    obtain ⟨gE, k, t, hxk, htbl, hrun⟩ := hA s.tbl jn one fp tJ st1.sc st2 c2 0 st2 c2 pre post o hw ho hes hret hnm
      (Grows.refl _) (le_refl _) (MayLe.refl _) (fun _ ↦ le_refl _) (by rw [List.drop_zero]; rfl)
      (by dsimp only; rw [hqE]; exact hWE) (by dsimp only; rw [hqE]; exact hok)
      (by dsimp only; rw [hqE]; exact hpcQ)
    dsimp only at gE htbl hrun
    rw [hqE] at gE htbl hrun
    have a12 : Adv st1 st2 := ((((adv_need _ _ _).trans (adv_need _ _ _)).trans (adv_put _ _)).trans (adv_put _ _)).trans
      (adv_put _ _)
    refine ⟨fun e _ ↦ hnm.mono e, gE.mono (fun z h ↦ (a1.trans a12).may z h) aER.may, ?_⟩
    intro κ L fp' kfps hdr ck M hsc r0 h0
    rw [(at_reg hpend).mp h0]
    have hS := statOk_of (L := L) (fp := fp') S.stat fun p hp' h2 hf ↦ M.frame.stat p hp' h2 (S.fs ▸ hf)
    have gE : Grows st2 fin := wE.gr.trans hWE.gr
    have g4 : Grows S4 fin := (grows_put _ _).trans gE
    have g3 : Grows S3 fin := (grows_put _ _).trans g4
    have g2 : Grows S2 fin := (grows_put _ _).trans g3
    have g40 : Grows (need (fpOk X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) 40 st1) fin :=
      (grows_need _ _ _).trans g2
    have s1 : Seg X L fp' st st1 0 := by
      rw [← hst1]
      exact seg_trans0 (adv_pop' hp).gr (adv_plumbsS _ _ _).gr
        (Seg.keeps ⟨hp'.1, hp'.2.1⟩ fun h ↦ by rw [hp'.2.2.1]; exact h)
        (seg_plumbsS S.code S.sfx S.nofail hS ⟨_, M.frame.hdr0⟩ hpre (hst1 ▸ (grows_need _ _ _).trans g40))
    obtain ⟨r1, hsc1⟩ := s1 hsc
    have h40 := need_true g40 S.nofail
    simp only [Bool.and_eq_true] at h40
    have hfp := fpOk_sound hsc1 (S.hm M) h40.1.1
    have hone := holds_sound hsc1 h40.1.2
    rw [imm_one, ← rd_add', ← ofK_one] at hone
    rw [← rd_add'] at hfp
    have hjn' := statImm_sound S.code.pows hS hjn
    rw [← rd_add'] at hjn'
    -- the table slot
    obtain ⟨pc, hsl, hjt⟩ := S.tbl _ (hW.tbl.mem (aER.tbl.mem htbl))
    have hpc : pc = X.entry + t := (Option.some.inj hsl).symm
    subst hpc
    have hjt' : glob.jt.get (X.tblBase + s.tbl + k) = some (X.entry + t) := by rw [Nat.add_assoc]; exact hjt
    obtain ⟨hfind, hlt⟩ := tbl_slot M.jt M.tab hjt'
    obtain ⟨hxv, hxm⟩ := selN_mem hnm hsel
    have harmw : armWord σ x.idx (X.tblBase + s.tbl) = ofK (addressOfIndex (X.entry + t)) :=
      tbl_armWord (by rw [← hxv]; exact hxk) hfind hlt
    obtain ⟨e2, ef⟩ := inF_spec hen
    have hen' : L.read (addressOfIndex fp' * addressOfIndex en) = some (ofK (addressOfIndex (X.entry + t))) := by
      rw [rd_add', ← harmw]
      exact M.frame.arm _ (by rw [← S.arms]; exact armOk_spec harm) e2 (by rw [← S.fs]; exact ef)
    have hxn : x ∈ namedOf (coreOf j).params es vs := named_of_pre hxm (by rw [hes, List.append_assoc])
    have hx := vread S M hxn hxok
    rw [hxk] at hx
    have hslot : L.read ((ofK (addressOfIndex k)).limb 0 * addressOfIndex (X.tblBase + s.tbl)) =
        some (ofK (addressOfIndex (X.entry + t))) := by
      rw [limb_ofK0, gmul, show k + (X.tblBase + s.tbl) = X.tblBase + s.tbl + k by omega]
      exact M.jt _ _ hjt'
    have s14 : Seg X L fp' st1 S4 0 :=
      seg_trans0 ((adv_need _ _ _).trans (adv_need _ _ _)).gr ((adv_put _ _).trans (adv_put _ _)).gr
        (seg_trans0 (adv_need _ _ _).gr (adv_need _ _ _).gr (seg_need g40 S.nofail) (seg_need g2 S.nofail)) <|
      seg_trans0 (adv_put _ _).gr (adv_put _ _).gr
        (seg_put S.code (Sfx.of_grows g3 S.sfx) noJump_set fun _ ↦ hjn') <|
        seg_put S.code (Sfx.of_grows g4 S.sfx) (by intro _ _ _ h; cases h) fun _ ↦
          ⟨_, _, hx, inK_ofK _, hen', hslot⟩
    obtain ⟨r14, -⟩ := s14 hsc1
    have hJ := jumpsTo_go (pc := X.entry + S4.pc) (by rw [ofK_one]; exact one_ne_zero) (inK_ofK 1) hone hen' hfp
    have rJ := run_jump S.code (Sfx.of_grows gE S.sfx) hJ
    obtain ⟨r, ca, hr, hbd, hd⟩ := hrun L fp' kfps hdr ck M hsc1 hone hjn' hfp
    refine ⟨r, _, ((r1.trans r14).trans rJ).trans hr, fun op ↦ ?_, ?_⟩
    · have h1 := hbd op
      have h2 := eff_le mE.base aER.gr op
      have h3 : c2.cnt.f op = Eff c st op + spanC st st2 op := by
        simp only [hc2, hooks, Eff]; rw [spanAdd_f, spanC_trans hb (a1.trans a12).gr]; omega
      have g14 : Grows st1 S4 := (((adv_need _ _ _).trans (adv_need _ _ _)).trans
        ((adv_put _ _).trans (adv_put _ _))).gr
      have g42 : Grows S4 st2 := grows_put _ _
      have h4 : spanC st st2 op = spanC st st1 op + spanC st1 S4 op + spanC S4 st2 op := by
        rw [spanC_trans a1.gr a12.gr, spanC_trans g14 g42 op]
        omega
      have h5 : spanC S4 (put (.jump one en fp) S4) op = spanC S4 st2 op := rfl
      rw [show cost1 q.acs σ (.match_ x arms) op = costArms q.acs σ x (armRaw q.acs x.idx) 0 arms op by
        simp only [cost1]]
      refine le_trans (le_of_eq ?_) (le_trans h1 (Nat.add_le_add_right (Nat.add_le_add_right
        (eff_le mE.base aER.gr op) _) _))
      simp only [Pi.add_apply, Pi.zero_apply, Nat.add_zero]
      omega
    · rcases hd with hd | ⟨he, hr'⟩
      · exact Or.inl hd
      · have hpF : ((H).matchOut c qE.2).pend = 0 := pE
        exact Or.inr ⟨he, (at_reg hpF).mpr (by rw [hr', hpcR]), by rw [need_eq hW.gr S.nofail]; exact hsc1⟩
  · exfalso
    revert hW hok
    rcases s.chain with _ | ⟨a0, _ | ⟨xn, _ | ⟨nf, nx⟩⟩⟩ <;> dsimp only <;> intro hW hok <;>
      try exact (push_fail_false hW.gr S.nofail).elim
    have hmok := (hmo _ hok).1
    unfold matchOk at hmok
    cases h2f : Nat.beq (Nat.land s.form 2) 2 <;>
      simp only [h2f, Bool.cond_true, Bool.cond_false, Bool.and_false, Bool.false_eq_true, Bool.and_eq_true] at hmok
    have h1 := Nat.eq_of_beq_eq_true hmok.2.1.1.1
    rw [h1] at hf1
    cases hf1

end

end
end LeanVM.Guest.Emit
