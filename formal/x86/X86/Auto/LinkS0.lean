module

public import X86.Auto.LinkCallK
public import X86.Auto.PerTurn
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof: the turn's invariants, `Mem::at`

Turn `t`'s model, step by step (`mA` .. `mE`, `ExecScalarsLinkModel`'s `lkA` .. `lkE`), the invariants of its cuts
(`IA` .. `IK`), and the call of `Mem::at`. Each step is written once for both turns (`per_turn`: cuts, walks and
decisions `cXₜ`, the turn `tₜ`, its named values `gₜ(j)`, 20 apart; the turn's key `a` in RSI at turn 0, `b` in RDX at
turn 1); `mOf` is irreducible from the first step on (turn 1's `link1` is not unfolded).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

/-! ## The turn's model -/

/-- After `Mem::at` and the state byte. -/
def mA (m : MachineData) (t : Nat) : MemW := lkA (mOf m t) (xOf m t)
/-- The chain. -/
def iOf (m : MachineData) (t : Nat) : Nat := lkI (mA m t) (xOf m t)
/-- After `get_or_insert`. -/
def mB (m : MachineData) (t : Nat) : MemW := lkB (mA m t) (xOf m t)
/-- After a new chain. -/
def mC (m : MachineData) (t : Nat) : MemW := lkC (mB m t) (iOf m t)
/-- The new edge. -/
def eOf (m : MachineData) (t : Nat) : Nat := (mC m t).ned
/-- After the edge pushed. -/
def mD (m : MachineData) (t : Nat) : MemW := lkD (mC m t) (yOf m t)
/-- After the chain's head or its last edge's next. -/
def mE (m : MachineData) (t : Nat) : MemW := lkE (mD m t) (iOf m t) (eOf m t)

theorem mA_nch (m : MachineData) (t : Nat) : (mA m t).nch = (mOf m t).nch := lkA_nch _ _
theorem mA_ned (m : MachineData) (t : Nat) : (mA m t).ned = (mOf m t).ned := lkA_ned _ _
theorem mA_links (m : MachineData) (t : Nat) : (mA m t).links = (mOf m t).links := lkA_links _ _
theorem mA_chains (m : MachineData) (t : Nat) : (mA m t).chains = (mOf m t).chains := lkA_chains _ _
theorem mA_edges (m : MachineData) (t : Nat) : (mA m t).edges = (mOf m t).edges := lkA_edges _ _

theorem trunc_toNat (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

variable [AllocModel]

/-! ## The invariants (turn `t`, named values `gv t j`) -/

/-- Back from `Mem::at`: the cell. -/
def IA (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ef m (MOf m) d ((mOf m t).ensure (xOf m t)) ∧ g (gv t 21) = cellAddr d.dmem (MOf m) (xOf m t) ∧
    xOf m t / 65536 < lenAt d.dmem (MOf m)

/-- The cell carved. -/
def IC (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IA t m g d ∧ g (gv t 22) = g (gv t 21)

/-- The state byte written. -/
def IJ (t : Nat) (m : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop := Ef m (MOf m) d (mA m t)

variable [XHostV] {k : Nat} {m : MachineData}

omit [AllocModel] in
/-- A register a leaf holds as the header's address. -/
theorem regM {O : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState} (hA : At2H k (E0 m) 96 O A P g st)
    (hr1 : A.rs[1]? = some (5, 144)) (hm : Match (A.envAt k g st.data) S st1.data) {r : Reg64} {o : Int}
    (h : S.reg r = some (.ptr 1 o)) : st1.data.regs.get64 r = reg m .rdi + BitVec.ofInt 64 o := by
  have hb : (A.envAt k g st.data).regions[1]? = some (g 5, 144) := by
    show (A.regions g)[1]? = _
    rw [Cut.regions_get, hr1]
    rfl
  rw [hm.regs r _ h]
  show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 o = _
  have e5 : g 5 = reg m .rdi := hA.fixed.regs .rdi
  rw [Env.base_eq hb, e5]

/-! ## `Mem::at(x)` -/

attribute [local irreducible] mOf

per_turn [0, 1] shift 20 with [xg := [4, 3], xr := [.rsi, .rdx]] in
/-- At the call of `Mem::at`: the `Mem` so far, RDI the header, ESI the cell. -/
theorem preₜ {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : Pre m)
    (hA : At2H k (E0 m) 96 (OA m ++ J) cHₜ (IH tₜ m) g st) (hm : Match (cHₜ.envAt k g st.data) wHₜ.S0 st1.data) :
    Ef m (MOf m) st1.data (mOf m tₜ) ∧ st1.data.regs.get64 .rdi = reg m .rdi ∧
      (reg st1.data .rsi).toNat = xOf m tₜ := by
  have hdi := regM hA rfl hm (r := .rdi) (o := 0) (by decide +kernel)
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hdi
  refine ⟨Ef.walk hpre.1.memAt hA.p (hm.sameOutside_within hA.wf (writesWithin_limOf _))
    (fun q h => inLimWin hpre hA rfl (by decide +kernel) h) (hm.kept hA.wf), hdi, ?_⟩
  unfold reg
  have e4 : g xg = reg m xr := hA.fixed.regs xr
  rw [hm.regs .rsi (.un .trunc .W32 (.var xg)) (by decide +kernel), ev_un, trunc_toNat, ev_var, vars_envAt, e4]
  rfl

per_turn [0, 1] shift 20 in
/-- **`Mem::at(a)`**: from the head, back with the cell's address. -/
theorem stepHₜ (hp : Placed code k) (hpre : Pre m) (hat : AtSpec) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hA : At2H k (E0 m) 96 (OA m ++ J) cHₜ (IH tₜ m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cAₜ (IA tₜ m) g st) st := by
  have hM := hpre.1.memAt
  refine hA.walk hp wHₜ (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callOJ hA hJ (allocWin hpre) hat (σ0 := []) (res := [(.rax, gₜ(21))]) (resM := [])
       (clim := [(0, 0, 8), (1, 0, 144)]) atOkₜ rfl (K := stack + cW) (Nat.le_refl _) ?_ ?_ st1 hl).mono
       fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h⟩
     · intro st1 hm _ _ hdf hr _ _ _ _
       obtain ⟨he1, hdi, hsi⟩ := preₜ hpre hA hm
       refine ⟨?_, ?_⟩
       · unfold reg
         rw [hdi]
         exact Ef.callAt hM he1 hdf hr
       · rw [hsi]
         exact Nat.mod_lt _ (by decide)
     · intro st1 st2 hm hfoot hq
       obtain ⟨he2, hlt, hrax, hregs⟩ := hq
       have hr := At2H.rsp_call hA hm (by decide +kernel : frameCall cHₜ.toCut wHₜ.S0 96 = true)
       obtain ⟨he1, hdi, hsi⟩ := preₜ hpre hA hm
       have hdi' : reg st1.data .rdi = MOf m := hdi
       rw [hdi', hsi, he1.dec] at he2
       rw [hdi', hsi] at hlt hrax
       obtain ⟨c1, c2, c3, c4⟩ := callFrame hpre hA rfl rfl rfl (by decide +kernel) hfoot he1 hr he2 hregs
       refine ⟨c1, c2, c3, c4, Ef.call hM he1 hr he2, ?_, hlt⟩
       show gCH [] [(.rax, gₜ(21))] [] cHₜ cAₜ _ _ st2.data gₜ(21) = _
       rw [gCH_res]
       exact hrax)

end

end X86.Auto.Link
