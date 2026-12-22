module

public import ProverAsm.Bus.X64.LayoutTables.ESquare.Facts
public import ProverAsm.Bus.X64.LayoutTables.ESquare.Arith
public import ProverAsm.Bus.X64.LayoutTables.FieldSym
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.LinNorm
public meta import ProverAsm.Bus.X64.LayoutTables.FieldSym
public meta import ProverAsm.Bus.X64.LayoutTables.ESquare.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.ESquare

/-!
# `E::square`: the walk to the return

One walk from the entry (`w`) loads the limbs of `x`, spreads each (`shld`, `shrd` and masks, the
last masks in vector lanes), reduces the three pairs and stores the limbs at `out`. With the loads as
variables 30 to 32 (`ldVars`), each stored word is, by `Lin.checkN`, `redS` of its pair
(`limb0_check` to `limb2_check`): `c0` spread, `c2` spread, and the sum of `c1` and `c2` spread,
which are the limbs of `x * x` (`limbs_sq`). `esquare_spec`: `E::square` meets `ESquareSpec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.ESquare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.ESquare
open NativeRustcVm.Field (reduce spread)

set_option Elab.async false

@[expose] public section

sym_walk w := run code (jumpTable code) [] entry.i entry.S

/-- The word the walk stores at `out`'s offset `off`. -/
def storeT (off : Nat) : Sym := ((findWrite 1 off w.S0.mem).map (·.1)).getD (.lit 0)

theorem store0 : ∀ t < 8, findWrite 1 (0 + t) w.S0.mem = some (storeT 0, t) := by decide +kernel

theorem store1 : ∀ t < 8, findWrite 1 (8 + t) w.S0.mem = some (storeT 8, t) := by decide +kernel

theorem store2 : ∀ t < 8, findWrite 1 (16 + t) w.S0.mem = some (storeT 16, t) := by decide +kernel

/-- Limb `j` of `x`, loaded: variable `30 + j`. -/
def xS (j : Nat) : Sym := .var (30 + j)

/-- `a >> 32`. -/
def hiS (a : Sym) : Sym := .bin .shr .W64 a (.lit 32)

/-- **Limb 0**: `c0` squared. -/
theorem limb0_check :
    (ldVars 2 30 (storeT 0)).map (Lin.checkN 200 · (redS (spreadS (xS 0)) (spreadS (hiS (xS 0))))) =
      some true := by
  decide +kernel

/-- **Limb 1**: `c2` squared. -/
theorem limb1_check :
    (ldVars 2 30 (storeT 8)).map (Lin.checkN 200 · (redS (spreadS (xS 2)) (spreadS (hiS (xS 2))))) =
      some true := by
  decide +kernel

/-- **Limb 2**: `c1` squared plus `c2` squared. -/
theorem limb2_check :
    (ldVars 2 30 (storeT 16)).map (Lin.checkN 200 · (redS (xorS (spreadS (xS 1)) (spreadS (xS 2)))
      (xorS (spreadS (hiS (xS 1))) (spreadS (hiS (xS 2)))))) = some true := by
  decide +kernel

/-- The return: to the return address, the callee-saved registers restored, the writes the frame's
and `out`'s. -/
theorem exit_ok : exitOk 48 entry.toCut w.S0 (.var 16) [(0, 0, 48), (1, 0, 24)] = true := by decide +kernel

section
variable [Host] {k S : Nat} {m0 : MachineData} {x : E}

/-- A stored word from its check: the reference's value with the loads as variables. -/
theorem eval_store {env : Env} {s ref : Sym} (h : (ldVars 2 30 s).map (Lin.checkN 200 · ref) = some true) :
    s.eval env = ref.eval (ldEnv env 2 30) := by
  obtain ⟨t, ht, hc⟩ := Option.map_eq_some_iff.mp h
  rw [← eval_ldVars env ht]
  exact Lin.eval_eq_of_checkN _ hc

/-- **`<verifier::field::E>::square` meets its contract**, with 48 bytes of stack. -/
theorem esquare_spec (hp : Placed code k) (hS : 48 ≤ S) : ESquareSpec S := by
  intro x m0 hpre
  have hl : Kraken.label! eSquareLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have hA := At2.entry2b (k := k) (Out := NoOut) (H := NoH) (P := fun _ _ => True)
    (entry_wf hpre hS) (entry_words hpre) (fun _ _ _ _ _ _ h => h) (entry_bounds hpre) trivial
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) w ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := entry.envAt k (g0 m0) m0
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc exit_ok
  have hoO := hpre.2.2.2.2.1
  have hr0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by rw [entry_regions]; rfl
  have hr1 : env.regions[1]? = some (reg m0 .rdi, 24) := by rw [entry_regions]; rfl
  have hb2 : env.base 2 = reg m0 .rsi := by
    show ((env.regions[2]?).map (·.1)).getD 0 = _
    rw [entry_regions]; rfl
  have hw : writesWithin w.S0 [(0, 0, 48), (1, 0, 24)] = true := by
    have h := exit_ok
    simp only [exitOk, Bool.and_eq_true] at h
    exact h.2
  have hx : ∀ j : Fin 3, (ldEnv env 2 30).vars (30 + j.val) = (x.limb j).lane.toBitVec := fun j => by
    rw [ldEnv_var]
    exact load_limb hb2 hpre.2.2.1 j
  have hx0 : (ldEnv env 2 30).vars 30 = x.c0.lane.toBitVec := hx 0
  have hx1 : (ldEnv env 2 30).vars 31 = x.c1.lane.toBitVec := hx 1
  have hx2 : (ldEnv env 2 30).vars 32 = x.c2.lane.toBitVec := hx 2
  obtain ⟨hq0, hq1, hq2⟩ := limbs_sq x
  have hv0 : (storeT 0).eval env = (x * x).c0.lane.toBitVec := by
    rw [eval_store limb0_check, eval_redS _ _ _ (by simp only [eval_spreadS]; exact spread_shr63 _)]
    simp only [eval_spreadS, hiS, xS, Sym.eval, Lin.shr_apply _ (show 32 < 64 by decide)]
    rw [hx0]
    exact hq0
  have hv1 : (storeT 8).eval env = (x * x).c1.lane.toBitVec := by
    rw [eval_store limb1_check, eval_redS _ _ _ (by simp only [eval_spreadS]; exact spread_shr63 _)]
    simp only [eval_spreadS, hiS, xS, Sym.eval, Lin.shr_apply _ (show 32 < 64 by decide)]
    rw [hx2]
    exact hq1
  have hv2 : (storeT 16).eval env = (x * x).c2.lane.toBitVec := by
    rw [eval_store limb2_check, eval_redS _ _ _ (by
      simp only [xorS, Sym.eval, Lin.xor_apply, eval_spreadS, BitVec.ushiftRight_xor_distrib,
        spread_shr63, BitVec.xor_zero])]
    simp only [xorS, eval_spreadS, hiS, xS, Sym.eval, Lin.xor_apply, Lin.shr_apply _ (show 32 < 64 by decide)]
    rw [hx1, hx2]
    exact hq2
  refine .done _ ⟨h1, h2, h3, esAt_of_limbs hoO.1 fun j => ?_, ?_, hm.df⟩
  · match j with
    | 0 => exact limb_at hm hr1 (j := 0) store0 hv0
    | 1 => exact limb_at hm hr1 (j := 1) store1 hv1
    | 2 => exact limb_at hm hr1 (j := 2) store2 hv2
  · refine (hm.sameOutside_within hA.wf hw).mono fun a h => ?_
    obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inr (frame_scratch hpre hS hr0 ⟨_, List.mem_singleton.mpr rfl, b, sz, hb, ha1, ha2⟩)
    · have hb' : env.regions[1]? = some (b, sz) := hb
      rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have hnw := hoO.1
      unfold NoWrap at hnw
      simp only at ha1 ha2
      refine .inl ?_
      rw [inRange_iff hnw]
      omega

end

end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.ESquare.esquare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms esquare_spec

end ProverAsm.Bus.X64.LayoutTables.ESquare
