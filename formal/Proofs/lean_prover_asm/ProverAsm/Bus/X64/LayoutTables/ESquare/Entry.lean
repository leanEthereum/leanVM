module

public import ProverAsm.Bus.X64.LayoutTables.ESquare.Facts
public import ProverAsm.Bus.X64.LayoutTables.FieldSym
public meta import ProverAsm.Bus.X64.LayoutTables.FieldSym
public meta import Elf.X64.Sym.LinNorm
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.ESquare.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.ESquare

/-!
# `E::square`: the walks and their checks; from the entry to the last load

The walk from the entry (`wEntry`) pushes, loads the limbs of `x` and spreads the first two, and stops at `ld`
(directive 89), after the load of the third. The edge names the registers' values ghosts 19 to 27 (`σLd`); `out`
is new there (`fresh_out`). `PLd` keeps those values, as `GOk` over the entry's environment, for the walk after.

The walk from `ld` to the return (`w`) is here too: its stored words' checks (`limb0_check` to `limb2_check`)
read the entry walk's values, and a check reads walk states of its own module only. Each stored word, its ghosts
replaced by those values (`substV` by `σLd`, after `Lin.norm` reads the double shifts) and the loads of `x` as
variables 30 to 32 (`ldVars`, `back`), is by `Lin.checkN` `Lin.reduceShortS` of its pair: `c0` spread, `c2` spread, and
the sum of `c1` and `c2` spread.
-/

namespace ProverAsm.Bus.X64.LayoutTables.ESquare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.ESquare

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [89]

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The ghosts at `ld`: the registers' values. -/
def σLd : List (Nat × Sym) := ldRegs.map fun p => (p.2, (wEntry.S0.reg p.1).getD (.lit 0))

/-- The edge's check. -/
theorem ld_edge : edgeOk2 σLd entry ld 2 wEntry.S0 [(0, 0, 48)] = true := by decide +kernel

/-- The frame's writes are `ld`'s dirty range. -/
theorem ld_covered : ([(0, 0, 48)] : List (Nat × Nat × Nat)).all (covered σLd [] entry ld) = true := by
  decide +kernel

/-! ## The walk from `ld`, checked here with the entry walk's values -/

sym_walk w := run code (jumpTable code) cuts ld.i ld.S

/-- The word the walk stores at `out`'s offset `off`. -/
def storeT (off : Nat) : Sym := ((findWrite 2 off w.S0.mem).map (·.1)).getD (.lit 0)

theorem store0 : ∀ t < 8, findWrite 2 (0 + t) w.S0.mem = some (storeT 0, t) := by decide +kernel

theorem store1 : ∀ t < 8, findWrite 2 (8 + t) w.S0.mem = some (storeT 8, t) := by decide +kernel

theorem store2 : ∀ t < 8, findWrite 2 (16 + t) w.S0.mem = some (storeT 16, t) := by decide +kernel

/-- A word at `ld` over the entry's values, the loads of `x` (region 1 there) as variables 30 to 32. -/
def back (s : Sym) : Option Sym := (substV σLd (Lin.norm s)).bind (ldVars 1 30)

/-- Limb `j` of `x`, loaded: variable `30 + j`. -/
def xS (j : Nat) : Sym := .var (30 + j)

/-- `a >> 32`. -/
def hiS (a : Sym) : Sym := .bin .shr .W64 a (.lit 32)

/-- **Limb 0**: `c0` squared. -/
theorem limb0_check :
    (back (storeT 0)).map (Lin.checkN 200 · (Lin.reduceShortS (Lin.spreadS (xS 0)) (Lin.spreadS (hiS (xS 0))))) =
      some true := by
  decide +kernel

/-- **Limb 1**: `c2` squared. -/
theorem limb1_check :
    (back (storeT 8)).map (Lin.checkN 200 · (Lin.reduceShortS (Lin.spreadS (xS 2)) (Lin.spreadS (hiS (xS 2))))) =
      some true := by
  decide +kernel

/-- **Limb 2**: `c1` squared plus `c2` squared. -/
theorem limb2_check :
    (back (storeT 16)).map (Lin.checkN 200 · (Lin.reduceShortS (xorS (Lin.spreadS (xS 1)) (Lin.spreadS (xS 2)))
      (xorS (Lin.spreadS (hiS (xS 1))) (Lin.spreadS (hiS (xS 2)))))) = some true := by
  decide +kernel

/-- The return: to the return address, the callee-saved registers restored, the writes the frame's
and `out`'s. -/
theorem exit_ok : exitOk 48 ld.toCut w.S0 (.var 16) [(0, 0, 48), (2, 0, 24)] = true := by decide +kernel


section
variable [Host] {k S : Nat} {m0 : MachineData} {x : E}

/-- At `ld`: the direction flag kept, memory changed only on the scratch stack, the ghosts `σLd`'s over the
entry's environment. -/
def PLd (S k : Nat) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  d.df = m0.df ∧ SameOutside m0.dmem d.dmem (scratch m0 S) ∧ GOk σLd [] (entry.envAt k (g0 m0) m0) g

/-- **`out`, new at `ld`**: data memory, apart from the frame and the constant. -/
theorem fresh_out (hpre : ESquarePre S x m0) (hS : 48 ≤ S) {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (h5 : g' 5 = reg m0 .rdi) (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48)
    (h18 : g' 18 = cst) : Fresh2 m0 d NoOut ld g' 2 := by
  have hoO := hpre.2.2.2.2.1
  have hmO : Mapped m0.dmem (reg m0 .rdi) 24 := hpre.2.2.2.1
  intro r hr b n hb
  have hlt := regions_lt (B := ld.toCut) hb
  have hl : ld.rs.length = 3 := rfl
  obtain rfl : r = 2 := by omega
  rw [Cut.regions_get] at hb
  simp only [ld, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [h5]
  refine ⟨fun i hi => hk _ (hmO i hi), hoO.1, fun r2 b2 n2 hne hb2 _ => ?_, fun _ _ _ h => h,
    fun h => by simp [ld] at h⟩
  have hlt2 := regions_lt (B := ld.toCut) hb2
  rw [Cut.regions_get] at hb2
  have hl3 : ld.rs.length = 3 := rfl
  match r2, hlt2, hne with
  | 0, _, _ =>
    simp only [ld, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [h17]
    exact (out_apart hpre hS).1
  | 1, _, _ =>
    simp only [ld, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [h18]
    exact (out_apart hpre hS).2
  | _ + 2, hlt2, hne => omega

/-- **From the entry to the last load.** -/
theorem entry_step (hp : Placed code k) (hpre : ESquarePre S x m0) (hS : 48 ≤ S) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 NoOut NoH ld (PLd S k m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := At2.entry2b (k := k) (Out := NoOut) (H := NoH) (P := fun _ d => d.df = m0.df)
    (entry_wf hpre hS) (entry_words hpre) (fun _ _ _ _ _ _ h => h) (entry_bounds hpre) rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := entry.envAt k (g0 m0) m0
  have h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by rw [entry_regions]; rfl
  have h17 : gOf σLd env 17 = rspOf m0 - BitVec.ofNat 64 48 := by
    show g0 m0 17 = _
    rw [g0, entryG_low (by decide)]; rfl
  have h5 : gOf σLd env 5 = reg m0 .rdi := by
    show g0 m0 5 = _
    rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 48 .rdi
  have h18 : gOf σLd env 18 = cst := g0_18 (m0 := m0)
  refine .done _ ⟨_, hA.next (B := ld) hm hpc (σ := σLd) (p := 2) (lim := [(0, 0, 48)]) ld_edge
    (fresh_out hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) h5 h17 h18) (fun q hq => by cases hq) ?_
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) ld_covered (h.elim id False.elim)))
    ⟨hm.df.trans hA.p, ?_, fun _ _ => rfl⟩⟩
  · intro q hq
    simp only [ld, alignW, alignFactAt, List.mem_singleton] at hq
    subst hq
    show (BinOp.apply .and .W64 ((ld.envAt k (gOf σLd env) st'.data).base 1 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 15)).toNat < 1
    have hb : (ld.envAt k (gOf σLd env) st'.data).base 1 = cst := h18
    rw [and15_toNat, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hb]
    have hal : cst.toNat % Statement.tableAlign ".LCPI1161_0" = 0 := (cst_at hpre).2.2
    have : Statement.tableAlign ".LCPI1161_0" = 16 := by decide
    rw [this] at hal
    omega
  · exact (hm.sameOutside_within (entry_wf hpre hS) (lim := [(0, 0, 48)]) (by decide +kernel)).mono
      fun a h => frame_scratch hpre hS h0 h

end

end

end ProverAsm.Bus.X64.LayoutTables.ESquare
