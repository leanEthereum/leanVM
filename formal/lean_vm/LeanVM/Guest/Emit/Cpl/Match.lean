/-
  LeanVM.Guest.Emit.Cpl.Match

  A `match` on its path: the header's slot read and jump into the arm the selector picks (or, chained
  into, the previous `match`'s pending jump), the arm, its closing jump to the join (or, chained out,
  through the next `match`'s table).
-/

module

public import LeanVM.Guest.Emit.Cpl.Ite
import LeanVM.Guest.Emit.Cpl.Call
import LeanVM.Guest.B2C.Table
import LeanVM.Guest.Emit.Cpl.Atom
import LeanVM.Parameters.Field

/-!
# Table jumps

`AOk`: the arms' walk `ra` from arm `j0` on, on the path through the arm `k` the selector picks, records
the arm's start `t` in the table obligations (slot `first + k`) and runs from `t` to where the arm ends
(`ArmEnd`): the join `tJ`, or, chained out (`nx`, the site's chain), the arm of the next `match` its
selector picks. `arm_cons`, `arm_cons_chain`: from an arm's block and the next arms'. `stm_match`: a
`match`'s, its header's slot read, or the previous `match`'s pending jump (`PendAt`), landing at `t`
through the jump table (`JTHolds`, `B2C.tbl_armWord`).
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

/-- **Where the path through an arm ends**, `nx` the `match`'s chain if chained out (`Site.chain`): at
the join `tJ`, or, chained out (`en2 :: xn :: nf :: _`), at the arm of the next `match` its selector, in
cell `xn`, picks from the table at `nf`. -/
def ArmEnd (X : Ctx) {κ : ℕ} (L : MemoryImage κ) (fp : ℕ) (nx : List ℕ) (tJ : ℕ) (r : Registers K) : Prop :=
  match nx with
  | _ :: xn :: nf :: _ => ∀ k t, L.read (addressOfIndex fp * addressOfIndex xn) = some (ofK (addressOfIndex k)) →
      glob.jt.get (X.tblBase + nf + k) = some (X.entry + t) → r = reg X fp t
  | _ => r = reg X fp tJ

/-- Not chained out, the arms' walk ends at the join `tJ` (the emitter's check `41`). -/
def JoinAt (nx : List ℕ) (pc tJ : ℕ) : Prop :=
  match nx with
  | _ :: _ :: _ :: _ => True
  | _ => pc = tJ

/-- Chained out, at arm `j0`: the chain's checks passed (`chainStep`, `nm` the values named at the
`match`), and the running companion `c` leaves a target cell to each arm to come (`pendOk`). -/
def ChainArm (X : Ctx) (cl : V → ℕ) (q : Q) (nm : ℕ) (x : V) (nx : List ℕ) (j0 : ℕ) (c : CplK.CS) : Prop :=
  match nx with
  | en2 :: xn :: nf :: _ => ∃ ch, chainOf q x = some ch ∧ x = V.n x.idx ∧ inF q en2 = true ∧
      chainCk cl q nm ch en2 xn (X.tblBase + nf) = true ∧ j0 + c.pend = ch.2.2.1.length + 1 ∧ c.pend ≠ 0
  | _ => True

/-- **The path through a `match`'s arm from its start `t`**, given the header's cells `one`, `jn`, `fpc`
and its scope `sc0`: a counted run to the return or to where the arm ends (`ArmEnd`), the header's
counts `c0` and the run's within the pair `P`'s and `w`. -/
def ArmRun (j : ℕ) (X : Ctx) (σ : Val) (es : List Ev) (vs : List V) (one jn fpc : ℕ) (nx : List ℕ) (tJ : ℕ)
    (sc0 : Scope) (c0 : CplK.CS) (pre : List Ev) (o : Out) (P : St × CplK.CS) (w : Opcode → ℕ) (t : ℕ) : Prop :=
  ∀ {Ps : Registers K → Prop} {Dk : ℕ → List (Registers K → Prop)} {κ : ℕ} (L : MemoryImage κ) (fp : ℕ)
    (kfps : List ℕ) (hdr : Parameters.E × Parameters.E)
    (ck : List (Opcode → ℕ)), MEnv j L fp σ es vs kfps hdr ck Ps Dk → ScOk X L fp sc0 →
    L.read (addressOfIndex fp * addressOfIndex one) = some (ofK 1) →
    L.read (addressOfIndex fp * addressOfIndex jn) = some (ofK (addressOfIndex (X.entry + tJ))) →
    L.read (addressOfIndex fp * addressOfIndex fpc) = some (ofK (addressOfIndex fp)) →
    ∃ (r : Registers K) (cnt : Opcode → ℕ),
      RunT guestProgram L Ps (evDems L j fp σ Dk (calls pre).length o.evs) (reg X fp t) r cnt ∧
      (∀ op, c0.cnt.f op + kS ck (calls pre).length op + cnt op ≤
        Eff P.2 P.1 op + kS ck (calls (pre ++ o.evs)).length op + w op) ∧
      ((Done j L fp σ vs r ∧ ∃ e v, o = .ret e v) ∨ ((∃ e, o = .fall e) ∧ ArmEnd X L fp nx tJ r))

/-- **The arms' walk on the path**, from arm `j0` on, the running companion `c` at least the header's
counts and holding the counts of the arms from `j0` on if counted separately; `nx` the chain if
chained out. -/
def AOk (j : ℕ) (X : Ctx) (cl : V → ℕ) (q : Q) (fin : St) (σ : Val) (es : List Ev) (vs : List V) (x : V)
    (first jn one fpc : ℕ) (nx : List ℕ) (tJ : ℕ) (sc0 : Scope) (ent : St) (c0 : CplK.CS) (as : List (List Stmt))
    (ra : ℕ → St × CplK.CS → St × CplK.CS) : Prop :=
  ∀ (j0 : ℕ) (st : St) (c : CplK.CS) (pre post : List Ev) (o : Out),
    walkArms σ x j0 as = o → o ≠ .stuck → es = pre ++ o.evs ++ post → (∀ e v, o = .ret e v → v = vs ∧ post = []) →
    NmOk (coreOf j).params pre c0.nm → Grows c.base st → st.pc ≤ c.base.pc → MayLe ent st →
    (∀ op, c0.cnt.f op ≤ c.cnt.f op) → c.ac = (armList q x).drop j0 → ChainArm X cl q c0.nm x nx j0 c →
    Weak (ra j0 (st, c)).1 fin → (ra j0 (st, c)).2.ok = true → JoinAt nx (ra j0 (st, c)).1.pc tJ →
    Good j ent (ra j0 (st, c)).1 o.evs ∧ ∃ k t, σ x = ofK (addressOfIndex k) ∧
      (first + k, Imm.pc t) ∈ (ra j0 (st, c)).1.tbl ∧
      ArmRun j X σ es vs one jn fpc nx tJ sc0 c0 pre o (ra j0 (st, c)) (costArms q.acs σ x (armRaw q.acs x.idx) j0 as) t

theorem aOk_nil (x : V) (first jn one fpc : ℕ) (nx : List ℕ) (tJ : ℕ) (sc0 : Scope) (ent : St) (c0 : CplK.CS)
    (ra : ℕ → St × CplK.CS → St × CplK.CS) : AOk j X cl q fin σ es vs x first jn one fpc nx tJ sc0 ent c0 [] ra := by
  intro j0 st c pre post o hw ho
  exact absurd hw.symm ho

theorem mayLe_joinMM_left (a b : St) : MayLe a (joinMM a b) := fun c h ↦ by simp only [joinMM, bit_lor, h, Bool.true_or]
theorem mayLe_joinMM_right (a b : St) : MayLe b (joinMM a b) := fun c h ↦ by simp only [joinMM, bit_lor, h, Bool.or_true]
theorem weak_joinMM {a b : St} (h : Weak (joinMM a b) fin) : Weak b fin := ⟨h.gr, h.bad, h.tbl⟩

/-- **An arm and the next ones**, not chained out: each arm but the last jumps to the join. -/
theorem arm_cons (S : SEnv j X cl q fin σ es vs) (x : V) (first jn one fpc tJ : ℕ) (sc0 : Scope) (ent : St)
    (c0 : CplK.CS) (a : List Stmt) (as : List (List Stmt)) (ra : St × CplK.CS → St × CplK.CS)
    (ras : ℕ → St × CplK.CS → St × CplK.CS) (hblk : BOk j X q.acs fin σ es vs ra a) (mA : MonoW ra) (eAw : EndW ra)
    (pAw : EndP ra) (hras : AOk j X cl q fin σ es vs x first jn one fpc [] tJ sc0 ent c0 as ras)
    (mras : ∀ j0 st c, Grows c.base st → st.pc ≤ c.base.pc →
      Mono c st (ras j0 (st, c)).2 (ras j0 (st, c)).1 ∧ (ras j0 (st, c)).1.pc ≤ (ras j0 (st, c)).2.base.pc)
    (wras : ∀ j0 st c, MayLe ent st → Weak st (ras j0 (st, c)).1 ∧ MayLe ent (ras j0 (st, c)).1) :
    AOk j X cl q fin σ es vs x first jn one fpc [] tJ sc0 ent c0 (a :: as)
      (fun j0 ↦ aConsH H X cl q.fs (coreOf j).params.length first jn one fpc [] sc0 ent c0 j0 a as ra ras) := by
  intro j0 st c pre post o hw ho hes hret hnm hb hpc hent hc0 hac _ hW hok hpcR
  dsimp only [JoinAt] at hpcR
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
      intro Ps Dk κ L fp kfps hdr ck M hsc0 _ _ _
      dsimp only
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
        · exact Or.inl ⟨hd.1, done_ret eqA hWA S.nofail hd.2⟩
        · exact Or.inr ⟨he, by show _ = reg X fp tJ; rw [(at_reg pqA).mp hr', ← hpcR]; rfl⟩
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
      intro Ps Dk κ L fp kfps hdr ck M hsc0 hone hjn hfpc
      dsimp only
      obtain ⟨r, ca, hr, hbd, hd⟩ := rA L fp kfps hdr ck M
        (by rw [show (open1 sF).sc = sF.sc from rfl, hFsc]; exact hsc0) _ ((at_reg rfl).mpr rfl)
      rw [show (open1 sF).pc = st.pc by rw [← hFpc]; rfl] at hr
      have hb1 : ∀ op, ((H).armIn c0 c).cnt.f op + kS ck (calls pre).length op + ca op ≤
          qA.2.cnt.f op + kS ck (calls (pre ++ o.evs)).length op + costW q.acs σ a op := fun op ↦ by
        have h1 := hbd op
        rw [congrFun heIn op, hcnt hWA op] at h1
        exact h1
      rcases hd with hd | ⟨he, hr', -⟩
      · refine ⟨r, ca, hr, fun op ↦ ?_, Or.inl ⟨hd.1, done_ret eqA hWA S.nofail hd.2⟩⟩
        have := hb1 op; have := hJE op; have := mR.cnt op
        show _ ≤ Eff qR.2 qR.1 op + _ + _
        rw [costArms_pick hx, hw0]
        omega
      · have hr' := (at_reg pqA).mp hr'
        subst hr'
        have hJ := jumpsTo_go (pc := X.entry + sA.pc) (by rw [ofK_one]; exact one_ne_zero) (inK_ofK 1) hone hjn hfpc
        have rJ := run_jump S.code (Sfx.of_grows hWJ.gr S.sfx) hJ (S.ownPut M hWJ.gr)
        refine ⟨_, _, (hr.trans rJ).congrD (List.append_nil _), fun op ↦ ?_, Or.inr ⟨he, rfl⟩⟩
        have := hb1 op; have := hJE op; have := mR.cnt op
        show _ ≤ Eff qR.2 qR.1 op + _ + _
        have : spanC sA (put (.jump one jn fpc) sA) op = spanC sA sJ op := rfl
        rw [costArms_pick hx, hw0]
        simp only [Pi.add_apply]
        omega
    · simp only [hx, ↓reduceIte] at hw
      obtain ⟨gR, k, t, hxk, htbl, hrun⟩ := hras (j0 + 1) sJ ((H).armOut sA sJ c0 c qA.2) pre post o
        (by rw [← hw]) ho hes hret hnm (by rw [hOb]; exact Grows.refl _) (by rw [hOb]) hmJ
        (fun op ↦ (hc0 op).trans (hOcnt op)) (by rw [armOut_ac, hac, List.tail_drop]) trivial
        (by rw [hqR]; exact hWR) (by rw [hqR]; exact hokR) (by rw [hqR]; exact hpcR)
      rw [hqR] at gR htbl hrun
      refine ⟨gR.mono (MayLe.refl _) (mayLe_joinMM_right _ _), k, t, hxk, htbl, ?_⟩
      intro Ps Dk κ L fp kfps hdr ck M h1 h2 h3 h4
      rw [costArms_skip hx]
      exact hrun L fp kfps hdr ck M h1 h2 h3 h4


/-- Past an arm, one chain cell fewer. -/
theorem armOut_pend {np : ℕ} (sA sJ : St) (c0 r a : CplK.CS) :
    ((hooks X cl np q).armOut sA sJ c0 r a).pend = r.pend - 1 := by
  simp only [hooks]; rcases r.ac with _ | ⟨b, bs⟩ <;> rfl

/-- Past an arm, the running `pend` passed `pendOk`. -/
theorem armOut_pendOk {np : ℕ} {sA sJ : St} {c0 r a : CplK.CS} (h : ((hooks X cl np q).armOut sA sJ c0 r a).ok = true) :
    CplK.pendOk r.pend = true := by
  revert h
  simp only [hooks]
  rcases r.ac with _ | ⟨b, bs⟩ <;> simp only [Bool.and_eq_true] <;> intro h
  · exact h.2
  · exact h.1.2

theorem pend_two {p : ℕ} (h : CplK.pendOk p = true) (h0 : p ≠ 0) : 2 ≤ p := by
  simp only [CplK.pendOk, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at h; omega

theorem chainCk_spec {nm : ℕ} {ch : ℕ × ℕ × List ℕ × ℕ × ℕ} {en2 xn b : ℕ} (h : chainCk cl q nm ch en2 xn b = true) :
    (∀ t ∈ ch.2.2.1, t = en2) ∧ ch.2.2.2.2 = b ∧ cl (V.n ch.2.2.2.1) = xn ∧ vOk cl q (V.n ch.2.2.2.1) = true ∧
      selN nm (V.n ch.2.2.2.1) = true := by
  simp only [chainCk, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **A chained arm and the next ones**: each arm ends reading the next selector's slot of the next
table into the chain's target cell `en2` and jumping there (`FrameHolds.chain`, `B2C.tbl_armWord`). -/
theorem arm_cons_chain (S : SEnv j X cl q fin σ es vs) (x : V) (first jn one fpc en2 xn nf : ℕ) (rest : List ℕ)
    (tJ : ℕ) (sc0 : Scope) (ent : St) (c0 : CplK.CS) (a : List Stmt) (as : List (List Stmt))
    (ra : St × CplK.CS → St × CplK.CS) (ras : ℕ → St × CplK.CS → St × CplK.CS)
    (hblk : BOk j X q.acs fin σ es vs ra a) (mA : MonoW ra) (eAw : EndW ra) (pAw : EndP ra)
    (hras : AOk j X cl q fin σ es vs x first jn one fpc (en2 :: xn :: nf :: rest) tJ sc0 ent c0 as ras)
    (mras : ∀ j0 st c, Grows c.base st → st.pc ≤ c.base.pc →
      Mono c st (ras j0 (st, c)).2 (ras j0 (st, c)).1 ∧ (ras j0 (st, c)).1.pc ≤ (ras j0 (st, c)).2.base.pc)
    (wras : ∀ j0 st c, MayLe ent st → Weak st (ras j0 (st, c)).1 ∧ MayLe ent (ras j0 (st, c)).1) :
    AOk j X cl q fin σ es vs x first jn one fpc (en2 :: xn :: nf :: rest) tJ sc0 ent c0 (a :: as)
      (fun j0 ↦ aConsH H X cl q.fs (coreOf j).params.length first jn one fpc (en2 :: xn :: nf :: rest) sc0 ent c0 j0
        a as ra ras) := by
  intro j0 st c pre post o hw ho hes hret hnm hb hpc hent hc0 hac hch hW hok _
  obtain ⟨ch, hchf, hxv, hen2, hck, hpd, hpd0⟩ := hch
  obtain ⟨hts, hbase, hyc, hyok, hysel⟩ := chainCk_spec hck
  unfold aConsH at hW hok ⊢
  dsimp only at hW hok ⊢
  generalize hF : ({ fork sc0 ent st with tbl := (Nat.add first j0, .pc st.pc) :: st.tbl } : St) = sF at hW hok ⊢
  have hFpc : sF.pc = st.pc := by rw [← hF]; rfl
  have hFsc : sF.sc = sc0 := by rw [← hF]; rfl
  have hFmay : sF.may = ent.may := by rw [← hF]; rfl
  have hFtbl : (first + j0, Imm.pc st.pc) ∈ sF.tbl := by rw [← hF]; exact List.mem_cons_self
  have hFgr : Grows st sF := by rw [← hF]; exact Keeps.grows ⟨rfl, rfl⟩
  have gb : Grows ((H).armIn c0 c).base (open1 sF) := hb.trans (hFgr.trans (adv_open1 _).gr)
  obtain ⟨mqA, aqA⟩ := mA (open1 sF) ((H).armIn c0 c) gb
  have eqA := eAw (open1 sF) ((H).armIn c0 c)
  have pqA := pAw (open1 sF) ((H).armIn c0 c)
  generalize hqA : ra (open1 sF, (H).armIn c0 c) = qA at mqA aqA eqA pqA hW hok ⊢
  have aFA : Adv (open1 sF) qA.1 := aqA
  have heIn : Eff ((H).armIn c0 c) (open1 sF) = ((H).armIn c0 c).cnt.f := funext fun op ↦
    eff_base (c := (H).armIn c0 c) (show (open1 sF).pc ≤ c.base.pc by rw [show (open1 sF).pc = sF.pc from rfl, hFpc]; exact hpc) op
  have hmayF : MayLe ent (open1 sF) := fun x h ↦ by rw [show (open1 sF).may = sF.may from rfl, hFmay]; exact h
  have hwa : walkArms σ x j0 (a :: as) = if σ x = ofK (addressOfIndex j0) then Memory.walk σ a
      else walkArms σ x (j0 + 1) as := rfl
  rw [hwa] at hw
  have hcnt : ∀ (hWA : Weak qA.1 fin) op, Eff qA.2 qA.1 op = qA.2.cnt.f op := fun hWA op ↦
    eff_base (endW_pc eqA hWA S.nofail) op
  have hw0 : ∀ op, armW (armRaw q.acs x.idx) j0 op = (c.ac.headD []).getD (opIdx op) 0 := fun op ↦ by
    rw [armW_eq, hac]; rfl
  set sA := nest sF qA.1 with hsA
  set sS := put (.slot xn nf en2) sA with hsS
  set sJ := put (.jump one en2 fpc) sS with hsJ
  have aAJ : Adv qA.1 sJ := ((adv_nest _ _).trans (adv_put _ _)).trans (adv_put _ _)
  have hmJ : MayLe ent sJ := fun z h ↦ aAJ.may z (aFA.may z (hmayF z h))
  obtain ⟨hOb, hOok, hOcnt⟩ := armOut_spec X cl _ q sA sJ c0 c qA.2
  by_cases hx : σ x = ofK (addressOfIndex j0)
  · simp only [hx, ↓reduceIte] at hw
    -- the arm taken, whatever pair `P` the arms' walk ends at past it
    have key : ∀ P : St × CplK.CS, Weak sJ fin → ((H).armOut sA sJ c0 c qA.2).ok = true → MayLe sJ P.1 →
        TblLe sJ P.1 → (∀ op, Eff ((H).armOut sA sJ c0 c qA.2) sJ op ≤ Eff P.2 P.1 op) →
        Good j ent P.1 o.evs ∧ ∃ k t, σ x = ofK (addressOfIndex k) ∧ (first + k, Imm.pc t) ∈ P.1.tbl ∧
          ArmRun j X σ es vs one jn fpc (en2 :: xn :: nf :: rest) tJ sc0 c0 pre o P
            (costArms q.acs σ x (armRaw q.acs x.idx) j0 (a :: as)) t := by
      intro P hWJ hokO hmP htP heP
      have hWA : Weak qA.1 fin := Weak.ofAdv aAJ hWJ
      have IH := hblk (open1 sF) ((H).armIn c0 c) pre post o hw ho hes hret gb hnm (by rw [hqA]; exact hWA)
        (by rw [hqA]; exact hOok hokO)
      rw [hqA] at IH
      obtain ⟨-, gA, rA⟩ := IH
      -- the arm's target cell is the chain's: `pendOk` puts arm `j0` within the chain's cells
      have h2 := pend_two (armOut_pendOk hokO) hpd0
      have hlt : j0 < ch.2.2.1.length := by omega
      have hts0 : ch.2.2.1[j0]? = some en2 := by
        rw [List.getElem?_eq_getElem hlt, hts _ (List.getElem_mem hlt)]
      have hchf' : q.chains.find? (fun ch ↦ Nat.beq ch.2.1 x.idx) = some ch := hchf
      have hmem : ch ∈ (plumbOf j).chains := by rw [← S.chains]; exact List.mem_of_find?_eq_some hchf'
      have hidx : ch.2.1 = x.idx := by
        have := List.find?_some hchf'
        exact Nat.eq_of_beq_eq_true this
      have hxk : σ (V.n ch.2.1) = ofK (addressOfIndex j0) := by rw [hidx, ← hxv]; exact hx
      refine ⟨gA.mono hmayF fun z h ↦ hmP z (aAJ.may z h), j0, st.pc, hx,
        htP.mem (aAJ.tbl.mem (aFA.tbl.mem ((adv_open1 sF).tbl.mem hFtbl))), ?_⟩
      intro Ps Dk κ L fp kfps hdr ck M hsc0 hone _ hfpc
      obtain ⟨r, ca, hr, hbd, hd⟩ := rA L fp kfps hdr ck M
        (by rw [show (open1 sF).sc = sF.sc from rfl, hFsc]; exact hsc0) _ ((at_reg rfl).mpr rfl)
      rw [show (open1 sF).pc = st.pc by rw [← hFpc]; rfl] at hr
      have hb1 : ∀ op, ((H).armIn c0 c).cnt.f op + kS ck (calls pre).length op + ca op ≤
          qA.2.cnt.f op + kS ck (calls (pre ++ o.evs)).length op + costW q.acs σ a op := fun op ↦ by
        have h1 := hbd op
        rw [congrFun heIn op, hcnt hWA op] at h1
        exact h1
      have hJE : ∀ op, c0.cnt.f op + (qA.2.cnt.f op + spanC sA sJ op) ≤
          Eff ((H).armOut sA sJ c0 c qA.2) sJ op + ((H).armIn c0 c).cnt.f op + (c.ac.headD []).getD (opIdx op) 0 :=
        fun op ↦ by
          have h2 := armOut_le X cl _ q sA sJ c0 c qA.2 hokO hc0 op
          rw [spanAdd_f] at h2
          have h3 := cnt_le_eff ((H).armOut sA sJ c0 c qA.2) sJ op
          omega
      rcases hd with hd | ⟨he, hr', hscA⟩
      · refine ⟨r, ca, hr, fun op ↦ ?_, Or.inl ⟨hd.1, done_ret eqA hWA S.nofail hd.2⟩⟩
        have := hb1 op; have := hJE op; have := heP op
        rw [costArms_pick hx, hw0]
        omega
      · have hr' := (at_reg pqA).mp hr'
        subst hr'
        -- the slot: the next selector's word of the next table, into `en2`
        obtain ⟨e, pc, hye, hjt, hen⟩ := M.frame.chain ch hmem j0 en2 hts0 hxk
        obtain ⟨hfind, hltj⟩ := tbl_slot M.jt M.tab hjt
        have hwe : armWord σ ch.2.2.2.1 ch.2.2.2.2 = ofK (addressOfIndex pc) := tbl_armWord hye hfind hltj
        obtain ⟨hyv, hym⟩ := selN_mem hnm hysel
        have hy := vread S M (named_of_pre hym (by rw [hes, List.append_assoc])) hyok
        rw [hyc, hye] at hy
        obtain ⟨e2, ef⟩ := inF_spec hen2
        have hen' : L.read (addressOfIndex fp * addressOfIndex en2) = some (ofK (addressOfIndex pc)) := by
          rw [rd_add', hen e2 (by rw [← S.fs]; exact ef), hwe]
        have hslot : L.read ((ofK (addressOfIndex e)).limb 0 * addressOfIndex (X.tblBase + nf)) =
            some (ofK (addressOfIndex pc)) := by
          rw [limb_ofK0, gmul, show e + (X.tblBase + nf) = ch.2.2.2.2 + e by rw [hbase]; omega]
          exact M.jt _ _ hjt
        have gJ : Grows sJ fin := hWJ.gr
        have gS : Grows sS fin := (grows_put _ _).trans gJ
        have sAS : Seg X L fp Ps sA sS 0 := seg_put S.code (Sfx.of_grows gS S.sfx) (by intro _ _ _ h; cases h)
          fun _ ↦ ⟨_, _, hy, inK_ofK _, hen', hslot⟩
        obtain ⟨rS, -⟩ := sAS hscA (S.ownP M gS)
        have hJ := jumpsTo_go (pc := X.entry + sS.pc) (by rw [ofK_one]; exact one_ne_zero) (inK_ofK 1) hone hen' hfpc
        have rJ := run_jump S.code (Sfx.of_grows gJ S.sfx) hJ (S.ownPut M gJ)
        refine ⟨_, _, ((hr.trans rS).trans rJ).congrD (by simp), fun op ↦ ?_, Or.inr ⟨he, ?_⟩⟩
        · have := hb1 op; have := hJE op; have := heP op
          have hsp : spanC sA sJ op = spanC sA sS op + spanC sS sJ op :=
            spanC_trans (grows_put _ _) (grows_put _ _) op
          have : spanC sS (put (.jump one en2 fpc) sS) op = spanC sS sJ op := rfl
          rw [costArms_pick hx, hw0]
          simp only [Pi.add_apply, Pi.zero_apply]
          omega
        · -- it lands at the arm the next selector picks
          intro k t hk ht
          obtain ⟨hfind', hlt'⟩ := tbl_slot M.jt M.tab ht
          have hyk : σ (V.n ch.2.2.2.1) = ofK (addressOfIndex k) :=
            hye.trans (Option.some.inj (hy.symm.trans hk))
          have hwt := tbl_armWord hyk hfind' hlt'
          rw [← hbase, hwe] at hwt
          show (⟨addressOfIndex pc, addressOfIndex fp⟩ : Registers K) = ⟨addressOfIndex (X.entry + t), addressOfIndex fp⟩
          rw [ofK_injective hwt]
    rcases as with _ | ⟨a1, as⟩
    · dsimp only [List.isEmpty, Bool.cond_true] at hW hok ⊢
      exact key (sJ, (H).armOut sA sJ c0 c qA.2) hW hok (MayLe.refl _) (TblLe.refl _) fun _ ↦ le_refl _
    · dsimp only [List.isEmpty, Bool.cond_false] at hW hok ⊢
      obtain ⟨mR, -⟩ := mras (j0 + 1) sJ ((H).armOut sA sJ c0 c qA.2) (by rw [hOb]; exact Grows.refl _) (by rw [hOb])
      obtain ⟨wR, -⟩ := wras (j0 + 1) sJ ((H).armOut sA sJ c0 c qA.2) hmJ
      generalize ras (j0 + 1) (sJ, (H).armOut sA sJ c0 c qA.2) = qR at mR wR hW hok ⊢
      exact key (joinMM sJ qR.1, qR.2) (wR.trans (weak_joinMM hW)) (mR.ok hok) (mayLe_joinMM_left _ _) wR.tbl mR.cnt
  · simp only [hx, ↓reduceIte] at hw
    rcases as with _ | ⟨a1, as⟩
    · exact absurd hw.symm ho
    dsimp only [List.isEmpty, Bool.cond_false] at hW hok ⊢
    obtain ⟨mR, -⟩ := mras (j0 + 1) sJ ((H).armOut sA sJ c0 c qA.2) (by rw [hOb]; exact Grows.refl _) (by rw [hOb])
    obtain ⟨wR, -⟩ := wras (j0 + 1) sJ ((H).armOut sA sJ c0 c qA.2) hmJ
    generalize hqR : ras (j0 + 1) (sJ, (H).armOut sA sJ c0 c qA.2) = qR at mR wR hW hok ⊢
    have h2 := pend_two (armOut_pendOk (mR.ok hok)) hpd0
    obtain ⟨gR, k, t, hxk, htbl, hrun⟩ := hras (j0 + 1) sJ ((H).armOut sA sJ c0 c qA.2) pre post o
      (by rw [← hw]) ho hes hret hnm (by rw [hOb]; exact Grows.refl _) (by rw [hOb]) hmJ
      (fun op ↦ (hc0 op).trans (hOcnt op)) (by rw [armOut_ac, hac, List.tail_drop])
      ⟨ch, hchf, hxv, hen2, hck, by rw [armOut_pend]; omega, by rw [armOut_pend]; omega⟩
      (by rw [hqR]; exact weak_joinMM hW) (by rw [hqR]; exact hok) trivial
    rw [hqR] at gR htbl hrun
    refine ⟨gR.mono (MayLe.refl _) (mayLe_joinMM_right _ _), k, t, hxk, htbl, ?_⟩
    intro Ps Dk κ L fp kfps hdr ck M h1 h2 h3 h4
    rw [costArms_skip hx]
    exact hrun L fp kfps hdr ck M h1 h2 h3 h4

theorem armOk_spec {x : V} {en base : ℕ} (h : armOk q x en base = true) : (x.idx, en, base) ∈ q.arms := by
  unfold armOk at h
  obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [← h1, ← h2, ← h3]
  exact ha

theorem pop_chain_eq {st st0 : St} {s : Site} (h : pop st = (s, st0)) : st0.chain = st.chain := by
  unfold pop at h; split at h <;> cases h <;> rfl

/-- **A `match` on its path**, from its arms': its header, emitted or, chained into, the previous
`match`'s pending jump, lands at the arm the selector picks; its arms end at the join or, chained out,
at the next `match`'s pending jump. -/
theorem stm_match (S : SEnv j X cl q fin σ es vs) (x : V) (arms : List (List Stmt))
    (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → CplK.CS → ℕ → St × CplK.CS → St × CplK.CS)
    (hA : ∀ first jn one fpc tJ sc0 ent c0, AOk j X cl q fin σ es vs x first jn one fpc [] tJ sc0 ent c0 arms
      (fun j0 ↦ ra first jn one fpc [] sc0 ent c0 j0))
    (hAc : ∀ first jn one fpc en2 xn nf rest tJ sc0 ent c0, AOk j X cl q fin σ es vs x first jn one fpc
      (en2 :: xn :: nf :: rest) tJ sc0 ent c0 arms (fun j0 ↦ ra first jn one fpc (en2 :: xn :: nf :: rest) sc0 ent c0 j0))
    (mA : MonoA ra)
    (wA : ∀ first jn one fpc nx sc0 ent c0 j0 st c, MayLe ent st →
      Weak st (ra first jn one fpc nx sc0 ent c0 j0 (st, c)).1)
    (pA : ∀ first jn one fpc nx sc0 ent c0 j0 st c, c.pend = 0 →
      (ra first jn one fpc nx sc0 ent c0 j0 (st, c)).2.pend = 0)
    (pP : ∀ first jn one fpc nx sc0 ent c0 j0 st c, c.pend ≠ 0 →
      (ra first jn one fpc nx sc0 ent c0 j0 (st, c)).2.ok = true → (ra first jn one fpc nx sc0 ent c0 j0 (st, c)).2.pend ≠ 0)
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
  -- the header: from where the path stands, through the jump table, to the arm `k` the selector picks
  have hH : Grows st2 fin → matchOk X cl q s c.pend c.nm x = true →
      ∀ {Ps : Registers K → Prop} {Dk : ℕ → List (Registers K → Prop)} {κ : ℕ} (L : MemoryImage κ) (fp' : ℕ)
        (kfps : List ℕ) (hdr : Parameters.E × Parameters.E)
        (ck : List (Opcode → ℕ)), MEnv j L fp' σ es vs kfps hdr ck Ps Dk → ScOk X L fp' st.sc →
        ∀ r0, At X L fp' (st, c) r0 →
      ScOk X L fp' st1.sc ∧ L.read (addressOfIndex fp' * addressOfIndex one) = some (ofK 1) ∧
        L.read (addressOfIndex fp' * addressOfIndex jn) = some (ofK (addressOfIndex (X.entry + tJ))) ∧
        L.read (addressOfIndex fp' * addressOfIndex fp) = some (ofK (addressOfIndex fp')) ∧
        ∀ k t, σ x = ofK (addressOfIndex k) → glob.jt.get (X.tblBase + s.tbl + k) = some (X.entry + t) →
          ∃ cH : Opcode → ℕ, RunT guestProgram L Ps [] r0 (reg X fp' t) cH ∧ ∀ op, cH op ≤ spanC st st2 op := by
    intro gE hmok Ps Dk κ L fp' kfps hdr ck M hsc r0 h0
    simp only [matchOk, Bool.and_eq_true] at hmok
    obtain ⟨⟨hxok, hsel⟩, hm2⟩ := hmok
    obtain ⟨hxv, hxm⟩ := selN_mem hnm hsel
    have hxn : x ∈ namedOf (coreOf j).params es vs := named_of_pre hxm (by rw [hes, List.append_assoc])
    have hx := vread S M hxn hxok
    have hS := statOk_of (L := L) (fp := fp') S.stat fun p hp' h2 hf ↦ M.frame.stat p hp' h2 (S.fs ▸ hf)
    have g1 : Grows st1 fin := a2.gr.trans gE
    have s1 : plumbsOk X q s.pre = true → Seg X L fp' Ps st st1 0 := fun hpre ↦ by
      rw [← hst1]
      exact seg_trans0 (adv_pop' hp).gr (adv_plumbsS _ _ _).gr
        (Seg.keeps ⟨hp'.1, hp'.2.1⟩ fun h ↦ by rw [hp'.2.2.1]; exact h)
        (seg_plumbsS S.code S.sfx S.nofail hS ⟨_, M.frame.hdr0⟩ hpre (hst1 ▸ g1))
    unfold matchHead at hm
    cases h2f : Nat.beq (Nat.land s.form 2) 2 <;>
      simp only [h2f, Bool.cond_true, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hm hm2
    · -- emitted: the join's offset, the slot read, the jump into the arm
      obtain ⟨⟨hpend, hpre⟩, hcells⟩ := hm2
      have hpend : c.pend = 0 := Nat.eq_of_beq_eq_true hpend
      rcases hcs : s.cells with _ | ⟨jn', _ | ⟨en, _ | ⟨fp'', _ | ⟨one', cs⟩⟩⟩⟩ <;>
        rcases hts : s.tgts with _ | ⟨tJ', ts⟩ <;> rw [hcs, hts] at hm hcells <;> dsimp only at hm hcells <;>
        try (cases hm; done)
      obtain ⟨hjn', hfp', hone', htJ', rfl⟩ : jn' = jn ∧ fp'' = fp ∧ one' = one ∧ tJ' = tJ ∧ _ := by
        simpa only [Option.some.injEq, Prod.mk.injEq] using hm
      subst jn' fp'' one' tJ'
      have hcells' : (statImm X q jn (.pc tJ) = true ∧ inF q en = true) ∧
          armOk q x en (Nat.add X.tblBase s.tbl) = true := by simpa only [Bool.and_eq_true] using hcells
      obtain ⟨⟨hjn, hen⟩, harm⟩ := hcells'
      set S2 := need (selOk X st1.sc st1.pc (cl x) arms.length s.sel) 46
        (need (fpOk X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) 40 st1) with hS2
      set S3 := put (.set jn (.pc tJ)) S2 with hS3
      set S4 := put (.slot (cl x) s.tbl en) S3 with hS4
      have g4 : Grows S4 fin := (grows_put _ _).trans gE
      have g3 : Grows S3 fin := (grows_put _ _).trans g4
      have g2 : Grows S2 fin := (grows_put _ _).trans g3
      have g40 : Grows (need (fpOk X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) 40 st1) fin :=
        (grows_need _ _ _).trans g2
      rw [(at_reg hpend).mp h0]
      obtain ⟨r1, hsc1⟩ := s1 hpre hsc (S.ownP M g1)
      have h40 := need_true g40 S.nofail
      simp only [Bool.and_eq_true] at h40
      have hfp := fpOk_sound hsc1 (S.hm M) h40.1.1
      have hone := holds_sound hsc1 h40.1.2
      rw [imm_one, ← rd_add', ← ofK_one] at hone
      rw [← rd_add'] at hfp
      have hjn' := statImm_sound S.code.pows hS hjn
      rw [← rd_add'] at hjn'
      refine ⟨hsc1, hone, hjn', hfp, fun k t hxk hjt ↦ ?_⟩
      obtain ⟨hfind, hlt⟩ := tbl_slot M.jt M.tab hjt
      have harmw : armWord σ x.idx (X.tblBase + s.tbl) = ofK (addressOfIndex (X.entry + t)) :=
        tbl_armWord (by rw [← hxv]; exact hxk) hfind hlt
      obtain ⟨e2, ef⟩ := inF_spec hen
      have hen' : L.read (addressOfIndex fp' * addressOfIndex en) = some (ofK (addressOfIndex (X.entry + t))) := by
        rw [rd_add', ← harmw]
        exact M.frame.arm _ (by rw [← S.arms]; exact armOk_spec harm) e2 (by rw [← S.fs]; exact ef)
      rw [hxk] at hx
      have hslot : L.read ((ofK (addressOfIndex k)).limb 0 * addressOfIndex (X.tblBase + s.tbl)) =
          some (ofK (addressOfIndex (X.entry + t))) := by
        rw [limb_ofK0, gmul, show k + (X.tblBase + s.tbl) = X.tblBase + s.tbl + k by omega]
        exact M.jt _ _ hjt
      have s14 : Seg X L fp' Ps st1 S4 0 :=
        seg_trans0 ((adv_need _ _ _).trans (adv_need _ _ _)).gr ((adv_put _ _).trans (adv_put _ _)).gr
          (seg_trans0 (adv_need _ _ _).gr (adv_need _ _ _).gr (seg_need g40 S.nofail) (seg_need g2 S.nofail)) <|
        seg_trans0 (adv_put _ _).gr (adv_put _ _).gr
          (seg_put S.code (Sfx.of_grows g3 S.sfx) noJump_set fun _ ↦ hjn') <|
          seg_put S.code (Sfx.of_grows g4 S.sfx) (by intro _ _ _ h; cases h) fun _ ↦
            ⟨_, _, hx, inK_ofK _, hen', hslot⟩
      obtain ⟨r14, -⟩ := s14 hsc1 (S.ownP M g4)
      have hJ := jumpsTo_go (pc := X.entry + S4.pc) (by rw [ofK_one]; exact one_ne_zero) (inK_ofK 1) hone hen' hfp
      have rJ := run_jump S.code (Sfx.of_grows gE S.sfx) hJ (S.ownPut M gE)
      refine ⟨_, (r1.trans r14).trans rJ, fun op ↦ ?_⟩
      have g14 : Grows st1 S4 := (((adv_need _ _ _).trans (adv_need _ _ _)).trans
        ((adv_put _ _).trans (adv_put _ _))).gr
      have h4 : spanC st (put (.jump one en fp) S4) op =
          spanC st st1 op + spanC st1 S4 op + spanC S4 (put (.jump one en fp) S4) op := by
        rw [spanC_trans a1.gr (g14.trans (grows_put _ _)), spanC_trans g14 (grows_put _ _) op]
        omega
      simp only [Pi.add_apply, Pi.zero_apply]
      omega
    · -- chained into: the previous `match`'s arms jump through this one's table
      split at hm
      next jn' fp'' one' tJ' xc nf hch1 =>
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : jn' = jn ∧ fp'' = fp ∧ one' = one ∧ tJ' = tJ ∧ _ := by
          simpa only [Option.some.injEq, Prod.mk.injEq] using hm
        have g46 := gE
        rw [need_eq g46 S.nofail] at g46
        have h47 := need_true g46 S.nofail
        rw [need_eq g46 S.nofail] at g46
        have h43 := need_true g46 S.nofail
        simp only [Bool.and_eq_true, Nat.beq_eq] at h43
        have hpre0 : s.pre = [] := List.isEmpty_iff.mp h47
        have hchain : st.chain = st1.chain := by
          rw [← hst1, hpre0, ← pop_chain_eq hp]
          exact need_chain.symm
        have hpend : c.pend ≠ 0 := fun h ↦ by simp [h] at hm2
        simp only [At, hpend, ↓reduceIte] at h0
        unfold PendAt at h0
        rw [hchain, hch1] at h0
        obtain ⟨hone, hjn, hfpc, hgo⟩ := h0
        obtain ⟨-, hsc1⟩ := s1 (by rw [hpre0]; rfl) hsc (S.ownP M g1)
        refine ⟨hsc1, hone, hjn, hfpc, fun k t hxk hjt ↦ ⟨0, ?_, fun _ ↦ Nat.zero_le _⟩⟩
        rw [hgo k t (by rw [← h43.1, hx, hxk]) (by rw [← h43.2]; exact hjt)]
        exact RunT.refl _
      next => cases hm
  have hmo : ∀ nx, (ra s.tbl jn one fp nx st1.sc st2 ((H).matchIn x st st2 c) 0 (st2, (H).matchIn x st st2 c)).2.ok =
      true → matchOk X cl q s c.pend c.nm x = true ∧ (chainStep X cl q s c.nm x).1 = true := fun nx h ↦ by
    have := (mA _ _ _ _ _ _ _ _ _ st2 ((H).matchIn x st st2 c) (Grows.refl _) (le_refl _)).1.ok h
    simp only [hooks, Bool.and_eq_true] at this
    rw [hp] at this
    exact ⟨this.1.2, this.2⟩
  have hc2cnt : ∀ op, ((H).matchIn x st st2 c).cnt.f op = Eff c st op + spanC st st2 op := fun op ↦ by
    simp only [hooks, Eff]; rw [spanAdd_f, spanC_trans hb (a1.trans a2).gr]; omega
  have hcost : cost1 q.acs σ (.match_ x arms) = costArms q.acs σ x (armRaw q.acs x.idx) 0 arms := by
    simp only [cost1]
  have hc2b : ((H).matchIn x st st2 c).base = st2 := rfl
  have hnm2 : NmOk (coreOf j).params pre ((H).matchIn x st st2 c).nm := hnm
  generalize hc2 : (H).matchIn x st st2 c = c2 at hmo hc2cnt hc2b hnm2 hW hok ⊢
  have gc2 : Grows c2.base st2 := by rw [hc2b]; exact Grows.refl _
  have lc2 : st2.pc ≤ c2.base.pc := by rw [hc2b]
  cases hf1 : Nat.beq (Nat.land s.form 1) 1 <;> rw [hf1] at hW hok
  · -- not chained out: the arms join at `tJ`
    dsimp only at hW hok ⊢
    have hc2p : c2.pend = 0 := by rw [← hc2]; simp only [hooks, hp, chainStep, hf1, Bool.cond_false]
    obtain ⟨mE, -⟩ := mA s.tbl jn one fp [] st1.sc st2 c2 0 st2 c2 gc2 lc2
    have wE := wA s.tbl jn one fp [] st1.sc st2 c2 0 st2 c2 (MayLe.refl _)
    have pE := pA s.tbl jn one fp [] st1.sc st2 c2 0 st2 c2 hc2p
    have hmok := (hmo [] hok).1
    generalize hqE : ra s.tbl jn one fp [] st1.sc st2 c2 0 (st2, c2) = qE at mE wE pE hW hok ⊢
    have aER : Adv qE.1 (need (Nat.beq qE.1.pc tJ) 41 { qE.1 with sc := st1.sc }) :=
      Adv.trans (b := { qE.1 with sc := st1.sc }) (adv_same rfl rfl rfl rfl rfl) (adv_need _ _ _)
    have hWE : Weak qE.1 fin := Weak.ofAdv aER hW
    have hpcQ : qE.1.pc = tJ := Nat.eq_of_beq_eq_true (need_true hW.gr S.nofail)
    have hpcR : (need (Nat.beq qE.1.pc tJ) 41 { qE.1 with sc := st1.sc }).pc = tJ := by
      rw [need_eq hW.gr S.nofail]; exact hpcQ
    obtain ⟨gE, k, t, hxk, htbl, hrun⟩ := hA s.tbl jn one fp tJ st1.sc st2 c2 0 st2 c2 pre post o hw ho hes hret hnm2
      gc2 lc2 (MayLe.refl _) (fun _ ↦ le_refl _) (by rw [List.drop_zero, ← hc2]; rfl) trivial
      (by dsimp only; rw [hqE]; exact hWE) (by dsimp only; rw [hqE]; exact hok)
      (by dsimp only; rw [hqE]; exact hpcQ)
    dsimp only at gE htbl hrun
    rw [hqE] at gE htbl hrun
    refine ⟨fun e _ ↦ hnm.mono e, gE.mono (fun z h ↦ (a1.trans a2).may z h) aER.may, ?_⟩
    intro Ps Dk κ L fp' kfps hdr ck M hsc r0 h0
    obtain ⟨hsc1, hone, hjn, hfp, hgo⟩ := hH (wE.gr.trans hWE.gr) hmok L fp' kfps hdr ck M hsc r0 h0
    obtain ⟨pc, hsl, hjt⟩ := S.tbl _ (hW.tbl.mem (aER.tbl.mem htbl))
    have hpc : pc = X.entry + t := (Option.some.inj hsl).symm
    subst hpc
    obtain ⟨cH, rH, hcH⟩ := hgo k t hxk (by rw [Nat.add_assoc]; exact hjt)
    obtain ⟨r, ca, hr, hbd, hd⟩ := hrun L fp' kfps hdr ck M hsc1 hone hjn hfp
    refine ⟨r, _, rH.trans hr, fun op ↦ ?_, ?_⟩
    · have h1 := hbd op
      have h3 := hc2cnt op
      have h4 := hcH op
      rw [need_eq hW.gr S.nofail]
      show _ ≤ Eff qE.2 qE.1 op + _ + _
      rw [hcost]
      simp only [Pi.add_apply]
      omega
    · rcases hd with hd | ⟨he, hr'⟩
      · exact Or.inl ⟨hd.1, Or.inl hd.2⟩
      · have hr' : r = reg X fp' tJ := hr'
        have hpF : ((H).matchOut c qE.2).pend = 0 := pE
        exact Or.inr ⟨he, (at_reg hpF).mpr (by rw [hr', hpcR]), by rw [need_eq hW.gr S.nofail]; exact hsc1⟩
  · -- chained out: each arm jumps through the next `match`'s table
    revert hW hok
    rcases hsch : s.chain with _ | ⟨en2, _ | ⟨xn, _ | ⟨nf, rest⟩⟩⟩ <;> dsimp only <;> intro hW hok <;>
      try exact (push_fail_false hW.gr S.nofail).elim
    obtain ⟨hmok, hcs⟩ := hmo (en2 :: xn :: nf :: rest) hok
    obtain ⟨hxv, -⟩ := selN_mem hnm (by simp only [matchOk, Bool.and_eq_true] at hmok; exact hmok.1.2)
    rcases hcho : chainOf q x with _ | ch
    · simp only [chainStep, hf1, hsch, hcho, Bool.cond_true] at hcs
      cases hcs
    simp only [chainStep, hf1, hsch, hcho, Bool.cond_true, Bool.and_eq_true] at hcs
    obtain ⟨hen2, hck⟩ := hcs
    have hc2p : c2.pend = ch.2.2.1.length + 1 := by
      rw [← hc2]; simp only [hooks, hp, chainStep, hf1, hsch, hcho, Bool.cond_true]
    obtain ⟨mE, -⟩ := mA s.tbl jn one fp (en2 :: xn :: nf :: rest) st1.sc st2 c2 0 st2 c2 gc2 lc2
    have wE := wA s.tbl jn one fp (en2 :: xn :: nf :: rest) st1.sc st2 c2 0 st2 c2 (MayLe.refl _)
    have pE := pP s.tbl jn one fp (en2 :: xn :: nf :: rest) st1.sc st2 c2 0 st2 c2 (by rw [hc2p]; omega)
    generalize hqE : ra s.tbl jn one fp (en2 :: xn :: nf :: rest) st1.sc st2 c2 0 (st2, c2) = qE at mE wE pE hW hok ⊢
    have aER : Adv qE.1 { qE.1 with sc := st1.sc, chain := [jn, fp, one, tJ, xn, nf] } := adv_same rfl rfl rfl rfl rfl
    have hWE : Weak qE.1 fin := Weak.ofAdv aER hW
    obtain ⟨gE, k, t, hxk, htbl, hrun⟩ := hAc s.tbl jn one fp en2 xn nf rest tJ st1.sc st2 c2 0 st2 c2 pre post o hw ho
      hes hret hnm2 gc2 lc2 (MayLe.refl _) (fun _ ↦ le_refl _) (by rw [List.drop_zero, ← hc2]; rfl)
      ⟨ch, hcho, hxv, hen2, by rw [← hc2]; exact hck, by rw [hc2p]; omega, by rw [hc2p]; omega⟩
      (by dsimp only; rw [hqE]; exact hWE) (by dsimp only; rw [hqE]; exact hok) trivial
    dsimp only at gE htbl hrun
    rw [hqE] at gE htbl hrun
    refine ⟨fun e _ ↦ hnm.mono e, gE.mono (fun z h ↦ (a1.trans a2).may z h) aER.may, ?_⟩
    intro Ps Dk κ L fp' kfps hdr ck M hsc r0 h0
    obtain ⟨hsc1, hone, hjn, hfp, hgo⟩ := hH (wE.gr.trans hWE.gr) hmok L fp' kfps hdr ck M hsc r0 h0
    obtain ⟨pc, hsl, hjt⟩ := S.tbl _ (hW.tbl.mem (aER.tbl.mem htbl))
    have hpc : pc = X.entry + t := (Option.some.inj hsl).symm
    subst hpc
    obtain ⟨cH, rH, hcH⟩ := hgo k t hxk (by rw [Nat.add_assoc]; exact hjt)
    obtain ⟨r, ca, hr, hbd, hd⟩ := hrun L fp' kfps hdr ck M hsc1 hone hjn hfp
    refine ⟨r, _, rH.trans hr, fun op ↦ ?_, ?_⟩
    · have h1 := hbd op
      have h3 := hc2cnt op
      have h4 := hcH op
      show _ ≤ Eff qE.2 qE.1 op + _ + _
      rw [hcost]
      simp only [Pi.add_apply]
      omega
    · rcases hd with hd | ⟨he, hend⟩
      · exact Or.inl ⟨hd.1, Or.inl hd.2⟩
      · -- the end: the next `match`'s pending jump
        refine Or.inr ⟨he, ?_, hsc1⟩
        have hpF : ((H).matchOut c qE.2).pend ≠ 0 := pE hok
        simp only [At, hpF, ↓reduceIte]
        exact ⟨hone, hjn, hfp, hend⟩

end

end
end LeanVM.Guest.Emit
