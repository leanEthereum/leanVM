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

/-- `first_nonce` returned: at the return address, its contract's postcondition. -/
def Done [Host] (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ FirstNoncePost m0 st.data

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

section
variable [Host] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **From the rounds' end the test**. -/
theorem post_step (hp : Placed code k) (hst : StackOk m0 firstNonceStack)
    (hA : At2 k m0 24 Out0 H0 post (fact m0 23) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 24 Out0 H0 (test 0) (fact m0 24) g' st' ∧
      μ m0 24 g' st'.data < μ m0 23 g st.data) st := by
  obtain ⟨hB, hR, -⟩ := hA.p
  have hR := hR (by omega) (by omega)
  have hs : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  refine At2.walk hp hA wP (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ =>
    .done _ ⟨gOf (σT wP.S0) (post.envAt k g st.data), ?_, ?_⟩, trivial⟩
  · replace hm : Match (post.envAt k g st.data) wP.S0 st'.data := hm
    replace hpc : st'.pc = Host.addrOf (k + (test 0).i) := hpc
    have hfirst : gOf (σT wP.S0) (post.envAt k g st.data) firstG = g firstG :=
      gOf_keep (lookup_σT_lt _ _ (by decide))
    have hf : firstOf (gOf (σT wP.S0) (post.envAt k g st.data)) = firstOf g := by
      rw [firstOf, hfirst]; rfl
    have hbase := base_step_same rfl hst hB hA.wf hm (writes_of_edge chkP.1)
      (fun a ha _ => lookup_σT_lt wP.S0 a ha) (lookup_σT_lt wP.S0 _ (by decide))
    refine mainEdge (S := wP.S0) hA hm hpc chkP.1 rfl rfl rfl rfl rfl (keeps_σT _) (fun q hq => by cases hq)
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

end

end

end ProverAsm.Keccak.X64.FirstNonce
