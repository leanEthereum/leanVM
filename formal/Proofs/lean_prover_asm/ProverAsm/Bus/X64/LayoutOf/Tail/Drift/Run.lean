module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Drift.Cuts
import ProverAsm.Bus.X64.LayoutOf.Tail.Drift.Kit
import ProverAsm.Heavy

/-!
# `drift::sort` on 108 pairs in order

`runTo`: the function finds one run, merges nothing, returns, and writes nothing outside its stack. It uses 784 bytes
of stack, and calls no function.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Drift

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverX64V3Clmul.Verifier.SortByClosure03

@[expose] public section

/-- The symbol. -/
def runLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable5drift4sortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSBW_7sort_b\
    yNCINvXs1o_NtNtNtB18_11collections5btree3mapINtB1U_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIterator\
    BW_E9from_iterINtNtNtB2R_8adapters3zip3ZipINtNtNtB18_3vec9into_iter8IntoIterjEIB4b_yEEE0E0ECs2L9M1WNSt1a_8ver\
    ifier"

/-- 108 pairs at RDI, their keys `ks` in order. -/
def Pairs (ks : List Nat) (m : MachineData) : Prop :=
  (reg m .rsi).toNat = 108 ∧ ks.length = 108 ∧ ks.Pairwise (· < ·) ∧
    ∀ i (h : i < ks.length), UsizeAt m.dmem (off (reg m .rdi) (16 * i)) ks[i]

/-- **The contract of `drift::sort` on 108 pairs in order.** -/
def RunTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ ks : List Nat, CTo Stp rt S runLabel (fun m ↦ objAt m [(.rdi, 1728)]) (fun _ ↦ []) [] (fun _ m ↦ Pairs ks m)
    fun _ came _ ↦ came = []

end

public section

/-- No key is less than the one before it. -/
theorem desc_false [Kraken.Labels] {env : Env} {ks : List Nat} (hn : ks.length = 108) (hs : ks.Pairwise (· < ·))
    (hk : ∀ i (h : i < ks.length), ((Sym.load 1 (16 * i) 8).eval env).toNat = ks[i]) {c : SBool × Bool}
    (hc : c.1.eval env = c.2) (hd : desc c = true) : False := by
  have key : ∀ a b : Nat, a = b + 16 ∧ b % 16 = 0 ∧ a < 1728 →
      (SBool.cmp .ult .W64 (.load 1 a 8) (.load 1 b 8)).eval env = true → False := fun a b ⟨h1, h2, h3⟩ h ↦ by
    have e1 := hk (b / 16) (by omega)
    have e2 := hk (b / 16 + 1) (by omega)
    rw [show 16 * (b / 16) = b by omega] at e1
    rw [show 16 * (b / 16 + 1) = a by omega] at e2
    have h' : ((Sym.load 1 a 8).eval env).toNat < ((Sym.load 1 b 8).eval env).toNat := by
      simp only [SBool.eval, CmpOp.apply, low_W64] at h
      exact of_decide_eq_true h
    rw [e1, e2] at h'
    have := List.pairwise_iff_getElem.mp hs (b / 16) (b / 16 + 1) (by omega) (by omega) (Nat.lt_succ_self _)
    omega
  unfold desc at hd
  split at hd
  · exact key _ _ (of_decide_eq_true hd) hc
  · refine key _ _ (of_decide_eq_true hd) ?_
    simp only [SBool.eval, Bool.not_eq_false'] at hc ⊢
    exact hc
  · cases hd

theorem runTo [Host] {Stp : MachineState → Prop} {rt : Runtime} {S k : Nat} (hp : Placed code k) (hS : 784 ≤ S) :
    RunTo Stp rt S := by
  intro ks σ m ⟨h, hl, hn, hs, hk⟩
  rw [show Kraken.label! runLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨r0, C⟩ := h.pm (F := 784) (wl := []) hS fun _ h ↦ nomatch h
  have hob : ObjOk (Pm.mk rt S 784 σ m [] [] r0) [(.rdi, 1728)] [] := h.obj fun _ h ↦ nomatch h
  have hA := AtO.start (k := k) (syms := []) (ret := 0) (ro := [1]) (cs := []) (bd := []) (P := fun _ _ ↦ True) C hob
    (fun _ h ↦ nomatch h) (by simp [CstOk]) (by simp) (by show 8 ≤ 784; decide)
    fun _ _ ↦ trivial
  have hA : AtO (Pm.mk rt S 784 σ m [] [] r0) k 2 [] e1 (fun _ ↦ []) (fun _ _ ↦ True) _ _ :=
    AtO.learnReg hA (r := .rsi) (v := .lit 108) (by
      apply BitVec.eq_of_toNat_eq
      rw [hl]
      rfl)
  -- the division's results
  let q := udivW .W64 (BitVec.ofNat 64 4611686018427388011) (BitVec.ofNat 64 108)
  let r := umodW .W64 (BitVec.ofNat 64 4611686018427388011) (BitVec.ofNat 64 108)
  have hA := At2.update (j := 40) (x := q) hA (by decide) (by decide) freeE.1 (fun _ ↦ Iff.rfl) hA.p
  have hA := At2.update (j := 41) (x := r) hA (by decide) (by decide) freeE.2 (fun _ ↦ Iff.rfl) hA.p
  refine Eventually.bind (p := fun st1 ↦ ∃ g', AtO (Pm.mk rt S 784 σ m [] [] r0) k 2 [] cD (fun _ ↦ [])
    (fun _ _ ↦ True) g' st1) ?_ fun st1 ⟨g', hD⟩ ↦ ?_
  · refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wE ⟨trivial, trivial⟩
      ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨d, pc⟩ := st1
    obtain rfl : pc = Host.addrOf (k + 19) := hpc
    have e1 : d.regs.get64 .rax = BitVec.ofNat 64 4611686018427388011 := hm.regs .rax _ rgE.1
    have e2 : d.regs.get64 .rsi = BitVec.ofNat 64 108 := hm.regs .rsi _ rgE.2.1
    have e3 : d.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx _ rgE.2.2
    refine (step_div (w := .W64) (r := .rsi) (i := 40) (j := 41) (.inr rfl) (placed_infix hp (i := 19) rfl) hm
      (by rw [e3]; rfl) (by rw [e2]; decide) (by rw [e1, e2]; rfl) (by rw [e1, e2]; rfl)).mono fun st2 ⟨hpc2, hm2⟩ ↦ ?_
    exact ⟨_, AtO.edge (B := cD) (P' := fun _ _ ↦ True) (bl' := fun _ ↦ []) C hA hm2 hpc2 okE ckE fun _ H ↦ H⟩
  · obtain ⟨-, σ1, H⟩ := hD.p
    have hb : (cD.envAt k g' st1.data).base 1 = reg m .rdi :=
      (Env.base_eq (env := cD.envAt k g' st1.data) (n := 1728) rfl).trans (hD.fixed.regs .rdi)
    have hkey : ∀ i (h : i < ks.length), ((Sym.load 1 (16 * i) 8).eval (cD.envAt k g' st1.data)).toNat = ks[i] :=
      fun i hi ↦ load_of hb (ObjOk.word (b := (reg m .rdi, 1728)) hob rfl H (List.mem_singleton_self _)
        (by show 16 * i + 8 ≤ 1728; omega) (hk i hi))
    have hc := ckD
    unfold leavesOk at hc
    split at hc
    swap
    · cases hc
    rename_i lv hw
    have hc := List.all_eq_true.mp hc
    refine At2.walk hp hD hw (allOf_of_forall fun lf hl ↦ ?_) (allOf_of_forall fun lf hl st2 ⟨hm, hcs, hpc⟩ ↦ ?_) <;>
      have h := hc lf hl
    · unfold chk at h
      split at h
      · rename_i e
        rw [e]
        trivial
      · rename_i e
        rw [e]
        trivial
      · cases h
    · unfold chk at h
      split at h
      · rename_i t e
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, hck⟩ := h
        rw [e] at hpc
        obtain ⟨a1, a2, σ2, E, -⟩ := AtO.ret C hD hm hpc hck
        exact .done _ (.inl ⟨a1, a2, σ2, [], E, rfl⟩)
      · obtain ⟨c, hc, hd⟩ := List.any_eq_true.mp h
        exact (desc_false hn hs hkey (mem_of_allOf hcs hc) hd).elim
      · cases h

end

#guard_axioms runTo

end ProverAsm.Bus.X64.LayoutOf.Tail.Drift
