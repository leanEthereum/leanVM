module

public import ProverAsm.Bus.X64.LayoutTables.ESquare.Entry
public import ProverAsm.Bus.X64.LayoutTables.ESquare.Arith
public import ProverAsm.Bus.X64.LayoutTables.FieldSym

/-!
# `E::square`: from the last load to the return

The walk from `ld` (`w`, in `Entry`) spreads the third limb (`shld`, `shrd` and masks, the last masks in vector
lanes), reduces the three pairs and stores the limbs at `out`; its checks (`limb0_check` to `limb2_check`) give
each stored word over the entry's values (`eval_back`), the limbs of `x * x` (`limbs_sq`). `esquare_spec`:
`E::square` meets `ESquareSpec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.ESquare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.ESquare
open NativeRustcVm.Field (reduce spread)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {m0 : MachineData} {x : E}

/-- A stored word from its check: the reference's value over the entry's, the loads as variables. -/
theorem eval_back {g : Nat → BitVec 64} (hv : GOk σLd [] (entry.envAt k (g0 m0) m0) g) {d : MachineData}
    {s ref : Sym} (h : (back s).map (Lin.checkN 200 · ref) = some true) :
    s.eval (ld.envAt k g d) = ref.eval (ldEnv (entry.envAt k (g0 m0) m0) 1 30) := by
  obtain ⟨t, ht, hc⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨e, he, hl⟩ := Option.bind_eq_some_iff.mp ht
  rw [← Lin.eval_norm]
  refine (eval_substV _ (fun j => hv j rfl) he).trans ?_
  rw [← eval_ldVars _ hl]
  exact Lin.eval_eq_of_checkN _ hc

/-- **From the last load to the return**: `x * x` at `out`. -/
theorem ld_step (hp : Placed code k) (hpre : ESquarePre S x m0) (hS : 48 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 NoOut NoH ld (PLd S k m0) g st) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ESquarePost S x m0 st.data) st := by
  obtain ⟨hdf, hsame, hv⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := ld.envAt k g st.data
  let E0 := entry.envAt k (g0 m0) m0
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc exit_ok
  have hoO := hpre.2.2.2.2.1
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [← hA.fixed.base]
    exact (BitVec.add_sub_cancel _ _).symm
  have hr0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    show some (g 17, 56) = _
    rw [h17]
  have hr2 : env.regions[2]? = some (reg m0 .rdi, 24) := by
    show some (g 5, 24) = _
    rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  have hb1 : E0.base 1 = reg m0 .rsi := by
    show ((E0.regions[1]?).map (·.1)).getD 0 = _
    rw [entry_regions]; rfl
  have hw : writesWithin w.S0 [(0, 0, 48), (2, 0, 24)] = true := by
    have h := exit_ok
    simp only [exitOk, Bool.and_eq_true] at h
    exact h.2
  have hx : ∀ j : Fin 3, (ldEnv E0 1 30).vars (30 + j.val) = (x.limb j).lane.toBitVec := fun j => by
    rw [ldEnv_var]
    exact load_limb hb1 hpre.2.2.1 j
  have hx0 : (ldEnv E0 1 30).vars 30 = x.c0.lane.toBitVec := hx 0
  have hx1 : (ldEnv E0 1 30).vars 31 = x.c1.lane.toBitVec := hx 1
  have hx2 : (ldEnv E0 1 30).vars 32 = x.c2.lane.toBitVec := hx 2
  obtain ⟨hq0, hq1, hq2⟩ := limbs_sq x
  have hv0 : (storeT 0).eval env = (x * x).c0.lane.toBitVec := by
    rw [eval_back hv limb0_check, eval_redS _ _ _ (by simp only [eval_spreadS]; exact spread_shr63 _)]
    simp only [eval_spreadS, hiS, xS, Sym.eval, Lin.shr_apply _ (show 32 < 64 by decide)]
    rw [hx0]
    exact hq0
  have hv1 : (storeT 8).eval env = (x * x).c1.lane.toBitVec := by
    rw [eval_back hv limb1_check, eval_redS _ _ _ (by simp only [eval_spreadS]; exact spread_shr63 _)]
    simp only [eval_spreadS, hiS, xS, Sym.eval, Lin.shr_apply _ (show 32 < 64 by decide)]
    rw [hx2]
    exact hq1
  have hv2 : (storeT 16).eval env = (x * x).c2.lane.toBitVec := by
    rw [eval_back hv limb2_check, eval_redS _ _ _ (by
      simp only [xorS, Sym.eval, Lin.xor_apply, eval_spreadS, BitVec.ushiftRight_xor_distrib,
        spread_shr63, BitVec.xor_zero])]
    simp only [xorS, eval_spreadS, hiS, xS, Sym.eval, Lin.xor_apply, Lin.shr_apply _ (show 32 < 64 by decide)]
    rw [hx1, hx2]
    exact hq2
  refine .done _ ⟨h1, h2, h3, esAt_of_limbs hoO.1 fun j => ?_, ?_, (hm.df).trans hdf⟩
  · match j with
    | 0 => exact limb_at hm hr2 (j := 0) store0 hv0
    | 1 => exact limb_at hm hr2 (j := 1) store1 hv1
    | 2 => exact limb_at hm hr2 (j := 2) store2 hv2
  · refine (hsame.trans (hm.sameOutside_within hA.wf hw)).mono fun a h => h.elim .inr fun h => ?_
    obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inr (frame_scratch hpre hS hr0 ⟨_, List.mem_singleton.mpr rfl, b, sz, hb, ha1, ha2⟩)
    · have hb' : env.regions[2]? = some (b, sz) := hb
      rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have hnw := hoO.1
      unfold NoWrap at hnw
      simp only at ha1 ha2
      refine .inl ?_
      rw [inRange_iff hnw]
      omega

/-- **`<verifier::field::E>::square` meets its contract**, with 48 bytes of stack. -/
theorem esquare_spec (hp : Placed code k) (hS : 48 ≤ S) : ESquareSpec S := by
  intro x m0 hpre
  have hl : Kraken.label! eSquareLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  exact Eventually.bind (entry_step hp hpre hS) fun st ⟨g, hA⟩ => ld_step hp hpre hS hA

end

end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.ESquare.esquare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms esquare_spec

end ProverAsm.Bus.X64.LayoutTables.ESquare
