module

public import ProverAsm.Keccak.X64.FirstNonce.Rounds
public import ProverAsm.Keccak.X64.FirstNonce.Arith

/-!
# `first_nonce`'s test on the machine

From the rounds' end the machine reaches the test with the count and the tested lanes
(`post_step`). At the test's lane `t` (`test_step`): the lane passes and the function returns the
batch's first nonce plus `t`; or it fails and the test goes on to the next lane; or it fails, the
last, and the next batch starts in the range; or past the range the function returns none.
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Keccak
open ProverAsm.Model.Keccak.Sponge ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64.Scalar (afterRounds afterRounds_succ afterRounds_24)
open ProverX64V3Clmul.Keccak.LanesFirstNonce
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

/-- `first_nonce` returned: at the return address, RSP past it, its contract's postcondition. -/
def Done [Host] (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FirstNoncePost m0 st.data

end

public section

theorem lookup_σT_lt (S : SState) : ∀ a < 62, (σT S).lookup a = none := by
  intro a ha
  refine lookup_none fun q hq => ?_
  simp only [σT, List.mem_cons, List.mem_map, List.mem_range] at hq
  rcases hq with rfl | ⟨l, -, rfl⟩ <;> simp only [rdiG, testG] <;> omega

theorem lookup_σN (S : SState) {a : Nat} (ha : a ≠ rdiG) : (σN S).lookup a = none :=
  lookup_none fun q hq => by simp only [σN, List.mem_singleton] at hq; subst hq; exact Ne.symm ha

theorem lookup_σX (S : SState) {a : Nat} (ha : a ≠ firstG) : (σX S).lookup a = none :=
  lookup_none fun q hq => by simp only [σX, List.mem_singleton] at hq; subst hq; exact Ne.symm ha

theorem keeps_σN (S : SState) : KeepsRegions (σN S) := by
  intro r hr
  exact lookup_σN S (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp only [rdiG]; omega)

theorem keeps_σX (S : SState) : KeepsRegions (σX S) := by
  intro r hr
  exact lookup_σX S (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp only [firstG]; omega)

/-- The count from the stop and the first nonce. -/
theorem nT_eq {m0 : MachineData} {g : Nat → BitVec 64} (hs : g 2 = reg m0 .rcx) :
    nT m0 g = min (g 2 - g firstG).toNat 4 := by
  rw [nT, toNat_min4, hs]
  rfl

/-- The batch's first nonce below the stop: some lanes to test. -/
theorem nT_pos {m0 : MachineData} {g : Nat → BitVec 64} (hs : g 2 = reg m0 .rcx)
    (hlt : firstOf g < stopOf m0) : 0 < nT m0 g := by
  have h : (g firstG).toNat < (g 2).toNat := by rw [hs]; exact UInt64.lt_iff_toNat_lt.mp hlt
  rw [nT_eq hs, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  omega

theorem node_test (p t : Nat) : node p (24 + t) = test t := by
  simp only [node, show ¬24 + t = 0 by omega, show ¬24 + t ≤ 22 by omega,
    show ¬24 + t = 23 by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem node_batch (p : Nat) : node p 0 = batch p := rfl

/-- The count less 8 is zero at the batch's last lane. -/
theorem rdi_last {m : Nat} (h1 : 1 ≤ m) (h4 : m ≤ 4) :
    (BitVec.ofNat 64 (8 * m) - BitVec.ofNat 64 8 == 0#64) = decide (m = 1) := by
  obtain rfl | rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  all_goals decide

theorem rdi_sub {n t : Nat} (h : t + 1 < n) (h4 : n ≤ 4) :
    BitVec.ofNat 64 (8 * (n - t)) - BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * (n - (t + 1))) := by
  have : (n - t = 2 ∧ n - (t + 1) = 1) ∨ (n - t = 3 ∧ n - (t + 1) = 2) ∨
      (n - t = 4 ∧ n - (t + 1) = 3) := by omega
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

theorem nT_le {m0 : MachineData} {g : Nat → BitVec 64} : nT m0 g ≤ 4 := by
  rw [nT, toNat_min4]; omega

/-- The next batch's first nonce below the stop: 4 more. -/
theorem sat4_toNat {f s : UInt64} (h : saturatingAdd f 4 < s) :
    (saturatingAdd f 4).toNat = f.toNat + 4 := by
  have hs := s.toNat_lt
  rw [UInt64.lt_iff_toNat_lt] at h
  by_cases hn : f.toNat + 4 < 2 ^ 64
  · have : (f + Nat.toUInt64 4).toNat = f.toNat + 4 := by
      rw [UInt64.toNat_add, show (Nat.toUInt64 4).toNat = 4 from rfl]
      omega
    simp only [saturatingAdd, hn, ↓reduceIte, this]
  · simp only [saturatingAdd, hn, ↓reduceIte] at h
    rw [show (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 from rfl] at h
    omega

theorem tested_beq (a : UInt64) (b : BitVec 64) :
    (a.toBitVec &&& b == 0#64) = (a &&& UInt64.ofBitVec b == 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toBitVec_inj]
  simp

section
variable [Host] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **From the rounds' end the test**. -/
theorem post_step {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    (hp : Placed code k) (hst : StackOk m0 firstNonceStack)
    (hA : At2 k m0 24 Out0 H0 post (fact m0 23) g st) :
    Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 (test 0) (fact m0 24) g' st' ∧
      μ m0 24 g' st'.data < μ m0 23 g st.data) st := by
  obtain ⟨hB, hR, -⟩ := hA.p
  have hR := hR (by omega) (by omega)
  have hs : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  refine At2.walkR hlift hp hA (main_in rfl rfl rfl hst hA hB.base) wP (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ =>
    .done _ ⟨gOf (σT wP.S0) (post.envAt k g st.data), ?_, ?_⟩, trivial⟩
  · replace hm : Match (post.envAt k g st.data) wP.S0 st'.data := hm
    replace hpc : st'.pc = Host.addrOf (k + (test 0).i) := hpc
    have hfirst : gOf (σT wP.S0) (post.envAt k g st.data) firstG = g firstG :=
      gOf_keep (lookup_σT_lt _ _ (by decide))
    have hf : firstOf (gOf (σT wP.S0) (post.envAt k g st.data)) = firstOf g := by
      rw [firstOf, hfirst]; rfl
    have hbase := base_step_same rfl hst hB hA.wf hm (writes_of_edge chkP.1)
      (fun a ha _ => lookup_σT_lt wP.S0 a ha) (lookup_σT_lt wP.S0 _ (by decide))
    refine mainEdge (S := wP.S0) hA hm hpc chkP.1 rfl (fun _ h => h) rfl rfl rfl (keeps_σT _) (fun q hq => by cases hq)
      ⟨hbase, fun h => by omega, fun _ => ?_⟩ hB.al
    have hn : nT m0 (gOf (σT wP.S0) (post.envAt k g st.data)) = nT m0 g := by rw [nT, nT, hf]
    refine ⟨by rw [hn]; exact nT_pos hs hB.lt, ?_, fun l hl => ?_, fun l hl => by omega⟩
    · rw [hn, gOf, sv, show (σT wP.S0).lookup rdiG = some ((wP.S0.reg .rdi).getD (.lit 0)) from by
        simp [σT]]
      rw [Option.getD_some, chkPrdi, Option.getD_some, eval_rdiP, nT_eq hs, Nat.sub_zero]
      rfl
    · rw [gOf, ← eval_toNF, NF.eq_of_beq (chkP.2 l hl), hf]
      have h := rel_testNF (E := post.envAt k g st.data) (l := l) ((hR l hl).2 rfl)
      refine h.trans ?_
      have hl22 : lanes4 g l = afterRounds (stOf m0 g l) 22 := (hR l hl).1
      rw [show (post.envAt k g st.data).vars = g from rfl, hl22,
        ← afterRounds_succ _ (by decide), ← afterRounds_succ _ (by decide), afterRounds_24]
      simp [tested, stOf, Keccak.lane]
  · have hf : firstOf (gOf (σT wP.S0) (post.envAt k g st.data)) = firstOf g := by
      rw [firstOf, gOf_keep (lookup_σT_lt _ _ (by decide))]; rfl
    simp only [μ, hf]
    omega


/-- **A return**: from a cut after the prologue, at the return address with the contract's answer,
memory the entry's outside the stack. -/
theorem ret_done (hst : StackOk m0 firstNonceStack) {c : Cut2} (hc : c.rs = rsM)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 24 Out0 H0 c P g st)
    (hF : StackFrame m0 st.data) (hdf : st.data.df = false) (h23 : g 23 = alignedBase m0)
    {S : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    {lim : List (Nat × Nat × Nat)} (hok : exitOk 24 c.toCut S (.var 16) lim = true)
    (hlim : ∀ a, InLim (c.envAt k g st.data) lim a → InLim (c.envAt k g st.data) limF a)
    (hans : Answer m0 st'.data) : Done m0 st' := by
  obtain ⟨h1, h2, h3, -⟩ := At2.exit hA hm hpc hok
  have hw : writesWithin S lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hreg : (c.envAt k g st.data).regions[7]? = some (alignedBase m0, 2624) := by
    rw [Cut.envAt, regions_main hc, ← h23]
    rfl
  have hF' := stackFrame_step hF ((hm.sameOutside_within hA.wf hw).mono (hlim ·)) hreg hst
  exact ⟨h1, h2, hans, ⟨fun p hp => hF' p fun h => hp (.inr h), h3⟩, hm.df.trans hdf⟩

/-- The lane test at the test's lane `t`, on the model. -/
theorem eval_cT_tested {t : Nat} (ht : t < 4) {E : Env} (hv : E.vars = g)
    (hT : ∀ l < 4, g (testG l) = (tested m0 (firstOf g) l).toBitVec) (h8 : g 8 = reg m0 .r8) :
    (cT t).eval E = (tested m0 (firstOf g) t &&& maskOf m0 == 0) := by
  rw [eval_cT, hv, hT t ht, h8, tested_beq]
  rfl

/-- The lane test and the count's test at the test's lane `t`, on the model. -/
theorem test_conds {t : Nat} (ht : t < 4) (hT : TestF m0 t g) (h8 : g 8 = reg m0 .r8) {E : Env}
    (hv : E.vars = g) :
    (cT t).eval E = (tested m0 (firstOf g) t &&& maskOf m0 == 0) ∧
      cZ.eval E = !decide (nT m0 g - t = 1) := by
  refine ⟨eval_cT_tested ht hv hT.2.2.1 h8, ?_⟩
  rw [eval_cZ, hv, hT.2.1, rdi_last (by have := hT.1; omega) (by have := hT.1; have := nT_le (m0 := m0) (g := g); omega)]

omit [Host] in
/-- The lanes before `t` and `t` failed. -/
theorem fail_le {t : Nat} (hT : TestF m0 t g) (hnp : (tested m0 (firstOf g) t &&& maskOf m0 == 0) = false) :
    ∀ l ≤ t, tested m0 (firstOf g) l &&& maskOf m0 ≠ 0 := by
  intro l hl
  rcases Nat.lt_or_eq_of_le hl with hl | rfl
  · exact hT.2.2.2 l hl
  · simpa using hnp

/-- **The lane passes**: the function returns the batch's first nonce plus `t`. -/
theorem found_leaf (hst : StackOk m0 firstNonceStack) {t : Nat} (ht : t < 4)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 24 Out0 H0 (test t) P g st)
    (hB : Base m0 g st.data) (hT : TestF m0 t g) (h8 : g 8 = reg m0 .r8) {st' : MachineState}
    (hm : Match ((test t).envAt k g st.data) (sT t 0) st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((test t).envAt k g st.data)))
    (hc : (cT t).eval ((test t).envAt k g st.data) = true) : Done m0 st' := by
  obtain ⟨⟨hx, hrax, hrdx⟩, -⟩ := chkT t ht
  rw [(test_conds ht hT h8 rfl).1] at hc
  have hres := res_found hB.pos hB.lt hT.1 hT.2.2.2 (beq_iff_eq.mp hc)
  refine ret_done hst rfl hA hB.frame hB.df hB.base hm hpc hx (fun _ h => h) ?_
  unfold Answer
  rw [firstPassing_eq hB.pos, hB.res, hres]
  refine ⟨?_, ?_⟩
  · rw [NativeRustcX64.reg, hm.regs .rax _ hrax]
    rfl
  · rw [NativeRustcX64.reg, hm.regs .rdx _ hrdx, eval_foundS]
    simp only [firstOf, UInt64.toBitVec_add]
    rfl

/-- **The lane fails, more to test**: the next lane. -/
theorem next_leaf (hst : StackOk m0 firstNonceStack) {t : Nat} (ht : t < 4)
    (hA : At2 k m0 24 Out0 H0 (test t) (fact m0 (24 + t)) g st) (hB : Base m0 g st.data)
    (hT : TestF m0 t g) (h8 : g 8 = reg m0 .r8) {st' : MachineState}
    (hm : Match ((test t).envAt k g st.data) (sT t 1) st'.data)
    (hpc : st'.pc = Host.addrOf (k + (test (t + 1)).i))
    (hz : cZ.eval ((test t).envAt k g st.data) = true)
    (hnp : (cT t).eval ((test t).envAt k g st.data) = false) :
    At2 k m0 24 Out0 H0 (test (t + 1)) (fact m0 (24 + (t + 1)))
      (gOf (σN (sT t 1)) ((test t).envAt k g st.data)) st' ∧
    μ m0 (24 + (t + 1)) (gOf (σN (sT t 1)) ((test t).envAt k g st.data)) st'.data <
      μ m0 (24 + t) g st.data := by
  obtain ⟨h1, h2⟩ := test_conds ht hT h8 (E := (test t).envAt k g st.data) rfl
  rw [h2] at hz
  rw [h1] at hnp
  have hn4 : nT m0 g ≤ 4 := nT_le
  have hlt : t + 1 < nT m0 g := by have := hT.1; simp at hz; omega
  obtain ⟨hok, hrdiS⟩ := (chkT t ht).2.1 (by omega)
  have hkeep : ∀ a, a ≠ rdiG → gOf (σN (sT t 1)) ((test t).envAt k g st.data) a = g a :=
    fun a ha => gOf_keep (lookup_σN _ ha)
  have hf : firstOf (gOf (σN (sT t 1)) ((test t).envAt k g st.data)) = firstOf g := by
    rw [firstOf, hkeep firstG (by decide)]
    rfl
  have hn : nT m0 (gOf (σN (sT t 1)) ((test t).envAt k g st.data)) = nT m0 g := by
    rw [nT, nT, hf]
  have hbase := base_step_same (σ := σN (sT t 1)) rfl hst hB hA.wf hm (writes_of_edge hok)
    (fun a ha _ => lookup_σN _ (by simp only [rdiG]; omega)) (lookup_σN _ (by decide))
  refine ⟨mainEdge (S := sT t 1) hA hm hpc hok rfl (fun _ h => h) rfl rfl rfl (keeps_σN _)
    (fun q hq => by cases hq) ⟨hbase, fun h => by omega, fun _ => ?_⟩ hB.al, ?_⟩
  · rw [show 24 + (t + 1) - 24 = t + 1 by omega]
    refine ⟨by rw [hn]; exact hlt, ?_, fun l hl => ?_, fun l hl => ?_⟩
    · rw [hn, gOf, sv, show (σN (sT t 1)).lookup rdiG = some (((sT t 1).reg .rdi).getD (.lit 0)) from by
        simp [σN]]
      rw [Option.getD_some, hrdiS, Option.getD_some, eval_rdiN]
      show g rdiG - _ = _
      rw [hT.2.1, rdi_sub hlt hn4]
    · rw [hkeep _ (by simp only [testG, rdiG]; omega), hf]
      exact hT.2.2.1 l hl
    · rw [hf]
      exact fail_le hT hnp l (by omega)
  · simp only [μ, hf]
    omega

/-- **The batch's last lane fails**, the next batch in the range: its head, the first nonce 4
more. -/
theorem batch_leaf (hst : StackOk m0 firstNonceStack) {t : Nat} (ht : t < 4)
    (hA : At2 k m0 24 Out0 H0 (test t) (fact m0 (24 + t)) g st) (hB : Base m0 g st.data)
    (hT : TestF m0 t g) (h8 : g 8 = reg m0 .r8) (hs : g 2 = reg m0 .rcx) {st' : MachineState}
    (hm : Match ((test t).envAt k g st.data) (sT t 2) st'.data)
    (hpc : st'.pc = Host.addrOf (k + (batch (posOf m0)).i))
    (hcB : cB.eval ((test t).envAt k g st.data) = true)
    (hz : cZ.eval ((test t).envAt k g st.data) = false)
    (hnp : (cT t).eval ((test t).envAt k g st.data) = false) :
    At2 k m0 24 Out0 H0 (batch (posOf m0)) (fact m0 0)
      (gOf (σX (sT t 2)) ((test t).envAt k g st.data)) st' ∧
    μ m0 0 (gOf (σX (sT t 2)) ((test t).envAt k g st.data)) st'.data < μ m0 (24 + t) g st.data := by
  obtain ⟨h1, h2⟩ := test_conds ht hT h8 (E := (test t).envAt k g st.data) rfl
  rw [h2] at hz
  rw [h1] at hnp
  have hlast : nT m0 g = t + 1 := by have := hT.1; simp at hz; omega
  have hnext := res_next hB.pos hB.lt hlast (fail_le hT hnp)
  have hlt : saturatingAdd (firstOf g) 4 < stopOf m0 := by
    rw [eval_cB] at hcB
    rw [stopOf, ← hs]
    exact of_decide_eq_true hcB
  have hok := (chkT t ht).2.2.1 (posOf m0) hB.pos
  have hkeep : ∀ a, a ≠ firstG → gOf (σX (sT t 2)) ((test t).envAt k g st.data) a = g a :=
    fun a ha => gOf_keep (lookup_σX _ ha)
  have hf : firstOf (gOf (σX (sT t 2)) ((test t).envAt k g st.data)) =
      saturatingAdd (firstOf g) 4 := by
    rw [firstOf, gOf, sv, show (σX (sT t 2)).lookup firstG = some (((sT t 2).reg .rdx).getD (.lit 0)) from by
      simp [σX]]
    rw [Option.getD_some, (chkT t ht).2.2.2.1, Option.getD_some, eval_nxtS]
    simp only [UInt64.ofBitVec_toBitVec]
    rfl
  have hbase := base_step (σ := σX (sT t 2)) rfl hst hB hA.wf hm (writes_of_edge hok)
    (fun a _ ha => lookup_σX _ ha) (by rw [hf]; exact hlt) (by rw [hf, hB.res, hnext])
  refine ⟨mainEdge (S := sT t 2) hA hm hpc hok rfl (fun _ h => h) rfl rfl rfl (keeps_σX _) (fun q hq => ?_)
    ⟨hbase, fun h => by omega, fun h => by omega⟩ hB.al, ?_⟩
  · simp only [batch, mkCut, List.mem_singleton] at hq
    subst hq
    have hr : ((batch (posOf m0)).envAt k (gOf (σX (sT t 2)) ((test t).envAt k g st.data))
        st'.data).regions[7]? = some (gOf (σX (sT t 2)) ((test t).envAt k g st.data) 23, 2624) := by
      rw [Cut.envAt, regions_main rfl]
      rfl
    dsimp only
    rw [Env.base_eq hr]
    show gOf (σX (sT t 2)) ((test t).envAt k g st.data) r9G = _
    rw [hkeep _ (by decide), hkeep _ (by decide), hB.r9,
      show (896 + 32 * (posOf m0 : Int)) = ((896 + 32 * posOf m0 : Nat) : Int) by omega,
      BitVec.ofInt_natCast]
  · have h1 := sat4_toNat hlt
    have h2 := UInt64.lt_iff_toNat_lt.mp hlt
    have h3 := UInt64.lt_iff_toNat_lt.mp hB.lt
    simp only [μ, hf]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hB.lt)]
    omega

/-- **The batch's last lane fails, past the range**: the function returns none. -/
theorem none_leaf (hst : StackOk m0 firstNonceStack) {t : Nat} (ht : t < 4)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 24 Out0 H0 (test t) P g st)
    (hB : Base m0 g st.data) (hT : TestF m0 t g) (h8 : g 8 = reg m0 .r8) (hs : g 2 = reg m0 .rcx)
    {st' : MachineState} (hm : Match ((test t).envAt k g st.data) (sT t 3) st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((test t).envAt k g st.data)))
    (hcB : cB.eval ((test t).envAt k g st.data) = false)
    (hz : cZ.eval ((test t).envAt k g st.data) = false)
    (hnp : (cT t).eval ((test t).envAt k g st.data) = false) : Done m0 st' := by
  obtain ⟨h1, h2⟩ := test_conds ht hT h8 (E := (test t).envAt k g st.data) rfl
  rw [h2] at hz
  rw [h1] at hnp
  have hlast : nT m0 g = t + 1 := by have := hT.1; simp at hz; omega
  have hge : ¬saturatingAdd (firstOf g) 4 < stopOf m0 := by
    rw [eval_cB] at hcB
    rw [stopOf, ← hs]
    exact of_decide_eq_false hcB
  obtain ⟨-, -, -, -, hx, hrax⟩ := chkT t ht
  refine ret_done hst rfl hA hB.frame hB.df hB.base hm hpc hx (fun _ h => h) ?_
  unfold Answer
  rw [firstPassing_eq hB.pos, hB.res, res_next hB.pos hB.lt hlast (fail_le hT hnp), res_stop hge]
  rw [NativeRustcX64.reg, hm.regs .rax _ hrax]
  rfl

/-- **The test at lane `t`**: the lane passes and the function returns it; or the next lane; or
the next batch, its first nonce 4 more; or the range is done and the function returns none. -/
theorem test_step {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    {t : Nat} (ht : t < 4) (hp : Placed code k) (hst : StackOk m0 firstNonceStack)
    (hA : At2 k m0 24 Out0 H0 (test t) (fact m0 (24 + t)) g st) :
    Eventually tr (fun st' => Done m0 st' ∨ ∃ j' g',
      At2 k m0 24 Out0 H0 (node (posOf m0) j') (fact m0 j') g' st' ∧
        μ m0 j' g' st'.data < μ m0 (24 + t) g st.data) st := by
  obtain ⟨hB, -, hT⟩ := hA.p
  replace hT : TestF m0 t g := by simpa using hT (by omega)
  have hs : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have h8 : g 8 = reg m0 .r8 := hA.fixed.regs .r8
  refine At2.walkR hlift hp hA (main_in rfl rfl rfl hst hA hB.base) (runT t ht) (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, hc, hpc⟩ =>
    .done _ (.inl (found_leaf hst ht hA hB hT h8 hm hpc hc.1)), fun st' ⟨hm, hc, hpc⟩ =>
    .done _ (.inr ⟨_, _, by rw [node_test]; exact next_leaf hst ht hA hB hT h8 hm hpc hc.1 hc.2.1⟩),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨0, _, by
      rw [node_batch]; exact batch_leaf hst ht hA hB hT h8 hs hm hpc hc.1 hc.2.1 hc.2.2.1⟩),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl (none_leaf hst ht hA hB hT h8 hs hm hpc hc.1 hc.2.1
      hc.2.2.1)), trivial⟩

end

end

end ProverAsm.Keccak.X64.FirstNonce
