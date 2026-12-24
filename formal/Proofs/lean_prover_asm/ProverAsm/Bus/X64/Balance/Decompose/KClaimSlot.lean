module

public import ProverAsm.Bus.X64.Balance.Decompose.KClaimGrow
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.Balance.Stops
import ProverAsm.Bus.X64.Balance.Edge
import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `prove_balance`'s jobs loop: to the claim's slot

With room in the claims' buffer the code goes to the claim's slot (`cJw s`, 5241), the claims' end: from `cJs s` at
`κ = 0` (the point's copy dangling), from `cJp s` or from `cJg s` (`cJw_edge`). The edge writes nothing; the slot is
56 bytes of the claims' block, so new and born. The walks of `cJs s`, `cJa s`, `cJp s` and `cJg s` follow.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Contract.Bus.BalanceCallees (ColumnClaimGrowOneSpec columnClaimGrowOneLabel)

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **At the claim's slot**: room for one more claim, the slot (ghost 149) at the claims' end. -/
def JwF (s j : Nat) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  JgF m0 a s j r cs L g d ∧ g 149 = off (g 35) (56 * (g 36).toNat)

/-- **At the claim's slot** (`cJw s`). -/
def PJw (s j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSideG rt S σ0 m0 a s (fun r => jobsRun a r s j) claimsW jpW (sentJ a s j) (JwF m0 a s j)

end

/-- `JpF` reads memory only. -/
theorem JpF.dmem [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s j : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d d' : MachineData}
    (hd : d'.dmem = d.dmem) (h : JpF m0 a s j r cs L g d) : JpF m0 a s j r cs L g d' := by
  unfold JpF JmF JcF JbF PtF at *
  rw [hd]
  exact h

/-- `JpF` on ghosts that agree from 78 to 148. -/
theorem JpF.ghosts [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s j : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d : MachineData} (hs : s < 3)
    (hg : ∀ i, 78 ≤ i → i < 149 → g' i = g i) (h : JpF m0 a s j r cs L g d) : JpF m0 a s j r cs L g' d := by
  refine ⟨JmF.ghosts hs (fun i h1 h2 _ => hg i h1 h2) h.1, ?_⟩
  have h2 := h.2
  unfold PtF at h2 ⊢
  rw [hg 141 (by decide) (by decide), hg 147 (by decide) (by decide)]
  exact h2

/-- The claims' slot: `56` bytes past `len` claims. -/
theorem slot_eq (b x : BitVec 64) : b + x * BitVec.ofNat 64 56 = off b (56 * x.toNat) := by
  rw [off, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm]

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs}

/-- **Room for one more claim**: the claims' length (ghost 36) not their capacity (34). -/
theorem PSideG.room {s : Nat} {R : List E × E × List E → Script (List (Array BusForm) × List ColumnClaim)}
    {W : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {O : TrMod}
    {Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {d : MachineData} (hP : PSideG rt S σ0 m0 a s R claimsW W O Q g d)
    (hne : (g 36).toNat ≠ (g 34).toNat) : (g 36).toNat < (g 34).toNat := by
  obtain ⟨-, -, -, _, hPI⟩ := hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, cs, -, -, -, -, -, -, -, ⟨h36, h34, -⟩, -⟩ := hPI
  omega

/-- **`PJp` with room** is `PJg`. -/
theorem pjg_of_pjp {s j : Nat} {g : Nat → BitVec 64} {d : MachineData} (hP : PJp rt S σ0 m0 a s j g d)
    (hne : (g 36).toNat ≠ (g 34).toNat) : PJg rt S σ0 m0 a s j g d :=
  PSideG.script (fun _ _ _ h => h) (fun _ _ _ _ _ _ _ _ hq => ⟨hq, hP.room hne⟩) hP

/-- `PJp` in a state with the same memory and direction flag. -/
theorem PJp.same {s j : Nat} {g : Nat → BitVec 64} {d d' : MachineData} (hP : PJp rt S σ0 m0 a s j g d)
    (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : PJp rt S σ0 m0 a s j g d' :=
  PSideG.same (Q := JpF m0 a s j) (fun _ _ _ _ _ _ hd hq => JpF.dmem hd hq) hP hm hdf

end

theorem gOf_cons_ne [Kraken.Labels] {x i : Nat} {v : Sym} {σ : List (Nat × Sym)} (h : i ≠ x) (env : Env) :
    gOf ((x, v) :: σ) env i = gOf σ env i := by
  simp only [gOf, Cfg.sv, List.lookup, beq_false_of_ne h]

theorem gOf_cons_eq [Kraken.Labels] {x : Nat} {v : Sym} {σ : List (Nat × Sym)} (env : Env) :
    gOf ((x, v) :: σ) env x = v.eval env := by
  simp [gOf, Cfg.sv, List.lookup]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **To the claim's slot**: from a cut `A` of the jobs loop (no regions of its own), an edge that writes nothing,
its ghosts `sg` the slot (149) at the claims' end and the facts of `PJg s j` on ghosts `g1` that agree with them but
at 149; to `cJw s` with `PJw s j`. -/
theorem cJw_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s j : Nat} (hs : s < 3) {A : Cut2}
    (hArs : A.rs = c0.rs ++ []) (hlab : A.labels = c0.labels) (hborn : A.born = [])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st) {sg : List (Nat × Sym)} {Sy : SState}
    (hok : leafOk A (.edge (cJw s) 7 (some sg) (some [])) ⟨[], Sy, .at 5241⟩ = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cJw s).i))
    (hsg : ∀ q ∈ sg, 141 ≤ q.1) (h149 : gOf sg (A.envAt k g st.data) 149 = slotS.eval (A.envAt k g st.data))
    {g1 : Nat → BitVec 64} (hP : PJg rt S σ0 m0 a s j g1 st.data)
    (hg1 : ∀ i, i ≠ 149 → gOf sg (A.envAt k g st.data) i = g1 i) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJw s) (PJw rt S σ0 m0 a s j)
      (gOf sg (A.envAt k g st.data)) st' := by
  have hσ : sigmaOf A (cJw s) Sy = sg := (leafOk_edge_sigma (lf := ⟨[], Sy, .at 5241⟩) hok)
  have hws : Sy.mem = [] := leafOk_edge_ws (lf := ⟨[], Sy, .at 5241⟩) hok
  have hE : edgeB A (cJw s) 7 Sy = true := by
    unfold leafOk at hok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1.2
  unfold edgeB at hE
  rw [hσ] at hE
  simp only [Bool.and_eq_true] at hE
  obtain ⟨⟨⟨he, hcv⟩, -⟩, -⟩ := hE
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hws
  set env := A.envAt k g st.data with henv
  set g' := gOf sg env with hg'
  have glo : ∀ i, i < 141 → g' i = g i := fun i hi => sv_eval_of (fun q hq he => by have := hsg q hq; omega) _
  have g1lo : ∀ i, i < 141 → g1 i = g i := fun i hi => (hg1 i (by omega)).symm.trans (glo i hi)
  -- the claims' block, room in it
  obtain ⟨hdf0, hin0, hag0, ρ, hPI⟩ := id hP
  obtain ⟨hrt0, -, -, -, -, -, -, -, -, -, -, -, -, -, L0, -, -, -, hB0, ⟨h36, -⟩, -, -, -, hroom⟩ := id hPI
  have hcap0 : g1 34 ≠ 0 := fun he => by rw [he] at hroom; exact absurd hroom (by simp)
  have hxC : (g1 35, 56 * (g1 34).toNat) ∈ jpW g1 ++ claimsW g1 ++ L0 :=
    List.mem_append_left _ (List.mem_append_right _ (by simp only [claimsW, hcap0, ↓reduceIte,
      List.mem_singleton]))
  obtain ⟨-, hnbC, -⟩ := hB0.2 _ hxC
  have hslot : g' 149 = off (g1 35) (56 * (g1 36).toNat) := by
    rw [h149]
    show g 35 + g 36 * BitVec.ofNat 64 56 = _
    rw [← g1lo 35 (by decide), ← g1lo 36 (by decide)]
    exact slot_eq _ _
  have hnb7 : NewBlk (widen a σ0) m0 ρ st'.data (g' 149) 56 := by
    rw [hslot]
    exact (hnbC.sub (o := 56 * (g1 36).toNat) (n' := 56) (by omega) (by decide)).kept (by rw [hdm]; exact fun _ h => h)
  -- the regions below 7: `A`'s
  have hreg : ∀ r, r < 7 → ((cJw s).regions g')[r]? = (A.regions g)[r]? := fun r hr => by
    rw [Cut.regions_get, Cut.regions_get, show (cJw s).rs = c0.rs ++ [(149, 56)] from rfl, hArs,
      List.getElem?_append_left (by rw [c0_rs]; omega), List.getElem?_append_left (by rw [c0_rs]; omega), c0_rs]
    interval_cases r <;> simp [glo 17 (by decide), glo 5 (by decide), glo 18 (by decide), glo 19 (by decide),
      glo 20 (by decide), glo 21 (by decide), glo 22 (by decide)]
  have hb7 : ((cJw s).regions g')[7]? = some (g' 149, 56) := by
    rw [Cut.regions_get, show (cJw s).rs = c0.rs ++ [(149, 56)] from rfl, c0_rs]; rfl
  have hF : Fresh2 m0 st'.data (Out σ0 S pool wp T sc a m0) (cJw s) g' 7 := by
    refine fresh2_new (p := 7) (by rw [show (cJw s).rs = c0.rs ++ [(149, 56)] from rfl, c0_rs]; rfl)
      (by rw [show (cJw s).born = [7] from rfl]; exact List.mem_singleton_self _) hb7
      hnb7.1 hnb7.2.1 (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => (newW_out h hS hnb7 i hi).imp id
        Option.isNone_iff_eq_none.mp
    have hr2 : r2 < 7 := by
      rcases Nat.lt_or_ge r2 8 with h8 | h8
      · omega
      · rw [Cut.regions_get, List.getElem?_eq_none (by
          rw [show (cJw s).rs = c0.rs ++ [(149, 56)] from rfl, c0_rs]; simp; omega)] at hb2
        cases hb2
    rw [hreg r2 hr2] at hb2
    have hb2' : (A.envAt k g st.data).regions[r2]? = some (b2, n2) := hb2
    have hn2 : 0 < n2 := by
      have e := hb2
      rw [Cut.regions_get, hArs, c0_rs] at e
      interval_cases r2 <;> simp at e <;> omega
    exact apart_of_split (by decide) hn2 (P := fun q => (widen a σ0).own q ∨ Unm m0 q)
      (fun i hi => (hnb7.2.2 i hi).1) fun i hi => by
        obtain ⟨hm0, hno, -, -⟩ := jcut_bytes h hS hArs hlab hborn hA hb2' i hi
        exact not_srcW hm0 (fun ho => hno (.inl ho)) (fun hp => hno (.inr hp))
  -- the side's facts: memory as it was, the slot at the claims' end
  have hP' : PJw rt S σ0 m0 a s j g' st'.data := by
    refine PSideG.keep h (by omega) (PSideG.same (fun _ _ _ _ _ _ hd hq => ⟨JpF.dmem hd hq.1, hq.2⟩) hP hdm hm.df)
      (hm.df.trans hP.1) (by rw [hdm]; exact hP.2.1) (fun _ h => h) (fun _ h => h) (fun _ hne => absurd rfl hne)
      (fun i hi => hg1 i (by omega))
      (by rw [jpW, jpW, jobsW_ghosts (hg1 82 (by decide)) (hg1 84 (by decide)),
        ptW_ghosts (hg1 141 (by decide)) (hg1 147 (by decide))])
      (claimsW_ghosts (hg1 34 (by decide)) (hg1 35 (by decide))) fun _ _ _ _ _ _ _ hq => ?_
    obtain ⟨hJp, hr⟩ := hq
    refine ⟨⟨JpF.ghosts hs (fun i _ _ => hg1 i (by omega)) hJp, by
      rw [hg1 36 (by decide), hg1 34 (by decide)]; exact hr⟩, ?_⟩
    rw [hslot, hg1 35 (by decide), hg1 36 (by decide)]
  refine hA.next (σ := sg) (p := 7) (lim := limOf Sy) hm hpc he hF (fun q hq => ?_) (fun q hq => ?_)
    (fun x hx => ?_) hP'
  · simp only [show (cJw s).aliases = [(slotS, 7, 0)] from rfl, List.mem_singleton] at hq
    subst hq
    rw [cut_base (c := cJw s) (j := 149) (n := 56) rfl, BitVec.ofInt_ofNat, BitVec.add_zero, ← hg', h149]
    show g' 35 + g' 36 * BitVec.ofNat 64 56 = g 35 + g 36 * BitVec.ofNat 64 56
    rw [glo 35 (by decide), glo 36 (by decide)]
  · exact alignD_ok h hS (region0 (c := cJw s) rfl ((glo 17 (by decide)).trans (base17 hA))) q hq
  · rcases hx with hx | hx
    · refine .inl (covered_all (ex := []) (fun _ _ => rfl) ?_ hx)
      rw [List.all_eq_true] at hcv ⊢
      intro q hq
      have := hcv q hq
      simpa [coveredB, hborn] using this
    · exact .inr hx

omit [Host] in
theorem leafOk_edge_conds [Kraken.Labels] {A B : Cut2} {p : Nat} {σo : Option (List (Nat × Sym))}
    {wo : Option (List Write)} {cs cs' : List (SBool × Bool)} {Sy : SState} {t : Stop} :
    leafOk A (.edge B p σo wo) ⟨cs, Sy, t⟩ = leafOk A (.edge B p σo wo) ⟨cs', Sy, t⟩ := rfl

omit [Host] in
/-- The claims' room test: the claims' length (ghost 36) their capacity (34) or not. -/
theorem full_cond [Kraken.Labels] {env : Env} {v : Bool}
    (h : (SBool.cmp .eq .W64 (.var 36) (.var 34)).not.eval env = v) :
    (v = true → (env.vars 36).toNat ≠ (env.vars 34).toNat) ∧ (v = false → env.vars 36 = env.vars 34) :=
  ⟨fun hv => ne_of_cond (h.trans hv), fun hv => BitVec.eq_of_toNat_eq (eq_of_cond (h.trans hv))⟩

/-- **A quiet edge between cuts of the jobs loop with no regions of their own**: an edge that writes nothing, to
`B`, the facts `P'` there given the memory and the direction flag as they were. -/
theorem jq_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A B : Cut2}
    (hBrs : B.rs = c0.rs ++ []) (hBal : B.aliases = []) (hBbd : B.bounds = alignD) (hborn : A.born = [])
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st) {sg : List (Nat × Sym)} {Sy : SState} {i : Nat}
    (hok : leafOk A (.edge B 7 (some sg) (some [])) ⟨[], Sy, .at i⟩ = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hsg : ∀ q ∈ sg, 141 ≤ q.1)
    (hP : st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → P' (gOf sg (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B P' (gOf sg (A.envAt k g st.data)) st' := by
  have hσ : sigmaOf A B Sy = sg := leafOk_edge_sigma (lf := ⟨[], Sy, .at i⟩) hok
  have hws : Sy.mem = [] := leafOk_edge_ws (lf := ⟨[], Sy, .at i⟩) hok
  have hE : edgeB A B 7 Sy = true := by
    unfold leafOk at hok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1.2
  unfold edgeB at hE
  rw [hσ] at hE
  simp only [Bool.and_eq_true] at hE
  obtain ⟨⟨⟨he, hcv⟩, -⟩, -⟩ := hE
  have glo : ∀ j, j < 141 → gOf sg (A.envAt k g st.data) j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by have := hsg q hq; omega) _
  refine hA.next (σ := sg) (p := 7) (lim := limOf Sy) hm hpc he
    (fresh2_none (by rw [hBrs, c0_rs]; decide)) (fun q hq => by rw [hBal] at hq; cases hq)
    (fun q hq => by
      rw [hBbd] at hq
      exact alignD_ok h hS (region0 (c := B) (by rw [hBrs, c0_rs]; rfl) ((glo 17 (by decide)).trans (base17 hA))) q hq)
    (fun x hx => ?_) (hP (hm.dmem_eq_ro hA.wf hws) hm.df)
  rcases hx with hx | hx
  · refine .inl (covered_all (ex := []) (fun _ _ => rfl) ?_ hx)
    rw [List.all_eq_true] at hcv ⊢
    intro q hq
    have := hcv q hq
    simpa [coveredB, hborn] using this
  · exact .inr hx

/-- **`cJs s`'s walk**: `κ = 0`, the claims' room test (`cJz s`), the point's copy dangling; `κ > 0`,
`__rust_alloc` of the point's copy (`cJa s`). -/
theorem cJs_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hral : RustAllocSpec rt Sr) {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJs s) (PJs rt S σ0 m0 a s j) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJz s) (PJp rt S σ0 m0 a s j) g st) ∨
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJa s) (PJa rt S σ0 m0 a s j) g st)) st := by
  have hS : fsz ≤ S := by omega
  set env := (cJs s).envAt k g st.data with henv
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsB (cJs s).i (cJs s).S = some
      [⟨[(SBool.cmp .eq .W64 (.bin .and .W64 (.var 141) (.var 141)) (.lit 0), true)], S0, .at 5301⟩,
       ⟨[(SBool.cmp .eq .W64 (.bin .and .W64 (.var 141) (.var 141)) (.lit 0), false)], S1,
          .call rustAllocLabel 5291⟩] →
      cJsChk s S0 S1 = true → Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJz s) (PJp rt S σ0 m0 a s j) g st) ∨
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJa s) (PJa rt S σ0 m0 a s j) g st)) st :=
    fun hw hc => by
      simp only [cJsChk, Bool.and_eq_true] at hc
      obtain ⟨cZ, cA⟩ := hc
      have z : ∀ {v : Bool},
          (SBool.cmp .eq .W64 (.bin .and .W64 (.var 141) (.var 141)) (.lit 0)).eval env = v →
          decide (env.vars 141 = 0) = v := fun h => test0_eval.symm.trans h
      exact At2.walk hp hA hw ⟨trivial, rfl, trivial⟩
        ⟨fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, jq_edge h hS (A := cJs s) (B := cJz s) rfl rfl rfl rfl hA cZ hm hpc (by simp)
          fun hd hdf => PJp.same (pjp_of_pjs0 h hs hA.p (of_decide_eq_true (z hc'.1))
            (gOf_cons_eq (x := 147) (v := .lit 8) (σ := []) env)
            fun i hi => (gOf_cons_ne (v := .lit 8) (σ := []) hi env).trans (congrFun gOf_nil i)) hd hdf⟩),
         fun st1 hl => (cJs_alloc h hSr hral hs hA (leafOk_callTo_conds.trans cA) hl rfl
          (fun h0 => absurd (z hl.2.1.1) (by rw [show env.vars 141 = 0 from h0]; decide))).mono fun _ h => .inr h, trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cJs0 w_cJs0_ok
  · exact go w_cJs1 w_cJs1_ok
  · exact go w_cJs2 w_cJs2_ok

/-- **`cJa s`'s walk**: a null result, `handle_alloc_error`, an allocation failure, a stop; else `memcpy` of the point
(`cJp s`). -/
theorem cJa_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hcpy : MemcpySpec Sr) {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJa s) (PJa rt S σ0 m0 a s j) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJp s) (PJp rt S σ0 m0 a s j) g st) ∨
      AtStop st) st := by
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsB (cJa s).i (cJa s).S = some
      [⟨[(SBool.cmp .eq .W64 (.bin .and .W64 (.var 147) (.var 147)) (.lit 0), true)], S0, .at 5430⟩,
       ⟨[(SBool.cmp .eq .W64 (.bin .and .W64 (.var 147) (.var 147)) (.lit 0), false)], S1, .call "memcpy" 5298⟩] →
      cJaChk s S0 S1 = true → Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJp s) (PJp rt S σ0 m0 a s j) g st) ∨
        AtStop st) st :=
    fun {S0 S1} hw hc => by
      simp only [cJaChk, Bool.and_eq_true] at hc
      obtain ⟨cS, cM⟩ := hc
      have hrsp : S0.reg .rsp = some (.ptr 0 8) := by
        unfold leafOk at cS
        simp only [Bool.and_eq_true, beq_iff_eq] at cS
        exact cS.2
      exact At2.walk hp hA hw ⟨trivial, rfl, trivial⟩
        ⟨fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm hrsp (by decide) hpc).mono fun _ h => .inr h,
         fun st1 hl => (cJa_copy h hSr hcpy hs hA (leafOk_callTo_conds.trans cM) hl rfl
          (fun h0 => absurd (test0_eval.symm.trans hl.2.1.1) (by rw [show ((cJa s).envAt k g st.data).vars 147 = 0 from h0]; decide))).mono fun _ h => .inl h,
         trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cJa0 w_cJa0_ok
  · exact go w_cJa1 w_cJa1_ok
  · exact go w_cJa2 w_cJa2_ok

/-- **`cJp s`'s walk**: the claims' room test (`cJz s`). -/
theorem cJp_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s j : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hs : s < 3)
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJp s) (PJp rt S σ0 m0 a s j) g st) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJz s) (PJp rt S σ0 m0 a s j) g st) st := by
  have go : ∀ {S0 : SState}, run code jumpTargets cutsB (cJp s).i (cJp s).S = some [⟨[], S0, .at 5301⟩] →
      cJpChk s S0 = true → Eventually (step1 Host.exe) (fun st =>
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJz s) (PJp rt S σ0 m0 a s j) g st) st :=
    fun hw hc => At2.walk hp hA hw ⟨trivial, trivial⟩
      ⟨fun _ ⟨hm, _, hpc⟩ => .done _ ⟨_, jq_edge h hS (A := cJp s) (B := cJz s) rfl rfl rfl rfl hA hc hm hpc (by simp) fun hd hdf => by
        rw [gOf_nil]
        exact PJp.same hA.p hd hdf⟩, trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cJp0 w_cJp0_ok
  · exact go w_cJp1 w_cJp1_ok
  · exact go w_cJp2 w_cJp2_ok

/-- **`cJz s`'s walk**: room, the claim's slot (`cJw s`); the claims full, `grow_one` on them (`cJg s`) or a stop. -/
theorem cJz_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hgo : ColumnClaimGrowOneSpec rt Sr) {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJz s) (PJp rt S σ0 m0 a s j) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJw s) (PJw rt S σ0 m0 a s j) g st) ∨
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJg s) (PJg rt S σ0 m0 a s j) g st) ∨
      AtStop st) st := by
  have hS : fsz ≤ S := by omega
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsB (cJz s).i (cJz s).S = some
      [⟨[((SBool.cmp .eq .W64 (.var 36) (.var 34)).not, true)], S0, .at 5241⟩,
       ⟨[((SBool.cmp .eq .W64 (.var 36) (.var 34)).not, false)], S1, .call columnClaimGrowOneLabel 5307⟩] →
      cJzChk s S0 S1 = true → Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJw s) (PJw rt S σ0 m0 a s j) g st) ∨
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJg s) (PJg rt S σ0 m0 a s j) g st) ∨
        AtStop st) st :=
    fun hw hc => by
      simp only [cJzChk, Bool.and_eq_true] at hc
      obtain ⟨cW, cG⟩ := hc
      exact At2.walk hp hA hw ⟨trivial, rfl, trivial⟩
        ⟨fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cJw_edge h hS hs (A := cJz s) rfl rfl rfl hA cW hm hpc (by simp)
          (gOf_cons_eq (x := 149) (v := slotS) (σ := []) _) (pjg_of_pjp hA.p ((full_cond hc'.1).1 rfl))
          fun i hi => (gOf_cons_ne (v := slotS) (σ := []) hi _).trans (congrFun gOf_nil i)⟩),
         fun st1 hl => (claims_grow h hSr hgo hs (A := cJz s) rfl rfl rfl
          (by simp [cJz, jCut, cD, loopW, slotW]) (by simp [cJz, jCut, cD, loopW, slotW]) (sg := [])
          (by simp) hA (by rw [gOf_nil]; exact hA.p) (leafOk_callTo_conds.trans cG) hl rfl
          ((full_cond hl.2.1.1).2 rfl)).mono fun _ h => h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)),
         trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cJz0 w_cJz0_ok
  · exact go w_cJz1 w_cJz1_ok
  · exact go w_cJz2 w_cJz2_ok

/-- **`cJg s`'s walk**: the claim's slot (`cJw s`). -/
theorem cJg_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s j : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJg s) (PJg rt S σ0 m0 a s j) g st) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJw s) (PJw rt S σ0 m0 a s j) g st) st := by
  have go : ∀ {S0 : SState}, run code jumpTargets cutsB (cJg s).i (cJg s).S = some [⟨[], S0, .at 5241⟩] →
      cJgChk s S0 = true → Eventually (step1 Host.exe) (fun st =>
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJw s) (PJw rt S σ0 m0 a s j) g st) st :=
    fun hw hc => by
      simp only [cJgChk] at hc
      exact At2.walk hp hA hw ⟨trivial, trivial⟩
        ⟨fun _ ⟨hm, _, hpc⟩ => .done _ ⟨_, cJw_edge h hS hs (A := cJg s) rfl rfl rfl hA hc hm hpc (by simp)
          (gOf_cons_eq (x := 149) (v := slotS) (σ := []) _) hA.p
          fun i hi => (gOf_cons_ne (v := slotS) (σ := []) hi _).trans (congrFun gOf_nil i)⟩, trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cJg0 w_cJg0_ok
  · exact go w_cJg1 w_cJg1_ok
  · exact go w_cJg2 w_cJg2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
