module

public import X86.Auto.RoundEntry
public import X86.Auto.RoundCalls1
public import X86.Auto.VcL
public import X86.Auto.CallKit
public import X86.Auto.LinkCall
public meta import X86.Auto.RoundWalks
public meta import X86.Sym

/-!
# `Sumcheck::round`: the invariants and the entry's step
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- Back from `inv` (cut 1): `r.inv()` in RAX:RDX, `value + zero` in RBP:R14 (`None`). -/
def I1 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = rspOf m + BitVec.ofNat 64 8 ∧ someOf m = false ∧ g 20 = (invR m).1 ∧ g 21 = (invR m).2 ∧
    g 28 = v0 m ^^^ z0 m ∧ g 29 = v1 m ^^^ z1 m ∧ Ps m (t0 m) [] d.dmem ∧ SameOn m.dmem d.dmem (selfOf m, 40)

/-- At the join (cut 3): the numerator of `c1` in RAX:RDX, `infinity`'s high half in RCX. -/
def I3 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = rspOf m + BitVec.ofNat 64 8 ∧ g 31 = i1 m ∧ c1lo m = g 30 ^^^ i0 m ∧ c1hi m = g 32 ^^^ i1 m ∧
    Ps m (t0 m) [] d.dmem ∧ SameOn m.dmem d.dmem (selfOf m, 40)

def AtC1 (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 112 (OA m ++ J) c1 (I1 m) g st

def AtC3 (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 112 (OA m ++ J) c3 (I3 m) g st

omit [AllocModel] in
/-- The tag test at region `r` (`one`) as the model's. -/
theorem tagS {env : Env} {r : Nat} (h : env.load r 0 4 = wordN m.dmem (oneP m) 4) :
    (SBool.not (SBool.cmp .eq .W32 (.load r 0 4) (.lit 1))).eval env = !someOf m := by
  show (!(CmpOp.apply .eq .W32 (env.load r 0 4) ((Sym.lit 1).eval env))) = _
  rw [h]
  rfl

/-- **The entry**, to the join (`Some`) or back from `inv` (`None`). -/
theorem entryE (hp : Placed code k)
    (hinv : Spec (Labels.label X86.Code.F.Inv_26c87f07.sym) X86.Auto.FInv.Pre X86.Pilot.F128Inv.Post)
    (hv : PreV m) :
    Eventually stepX (fun st => AtC1 k m st ∨ AtC3 k m st) ⟨m, Host.addrOf k⟩ := by
  have hX : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cE.regions (entryA m 112 8))[r]? = some (b, n) →
      ∀ a, InRange b n a → ¬XB m a := fun r b n hb a ha => by
    have hr : cE.regions (entryA m 112 8) = entryCellsA m 112 8 regs := rfl
    rw [hr, entryCells_eq] at hb
    have g := geo hv
    have h0 := g.h0
    have hw0 := g.w0
    have hW := g.hW
    have hnw : NoWrap (W 760 m) (stack + 792) := by unfold NoWrap; omega_only [hw0, hW, h0]
    have stk : ∀ {c : Rng}, Wi c (W 760 m, stack + 792) → In c a → ¬XB m a := fun hc hin =>
      xbOut hv (.inl ⟨0, rfl, by decide, by decide⟩) (in_wi hc hnw hin)
    have e1 : (rspOf m - BitVec.ofNat 64 112).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
    have e2 : (rspOf m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [hw0])
    rcases r with _ | _ | _ | _ | r <;> simp at hb
    · obtain ⟨rfl, rfl⟩ := hb
      exact stk (c := (rspOf m - BitVec.ofNat 64 112, 120)) (by show Within _ _ _ _; unfold Within; omega_only [e1,
          hW, h0, hw0]) ha
    · obtain ⟨rfl, rfl⟩ := hb
      exact xbOut hv (c := (selfOf m, 40)) (.inl ⟨2, rfl, by decide, by decide⟩) ha
    · obtain ⟨rfl, rfl⟩ := hb
      exact stk (c := (rspOf m + BitVec.ofNat 64 8, 24)) (by show Within _ _ _ _; unfold Within; omega_only [e2, hW,
          h0, hw0]) ha
    · obtain ⟨rfl, rfl⟩ := hb
      exact xbOut hv (c := (oneP m, 24)) (.inr (by simp [ro])) ha
  have hXr : ∀ i < 8, ¬XB m (rspOf m + BitVec.ofNat 64 i) := fun i hi => by
    have g := geo hv
    have h0 := g.h0
    have hw0 := g.w0
    have hW := g.hW
    refine xbOut hv (.inl ⟨0, rfl, by decide, by decide⟩) (c := (W 760 m, stack + 792)) ?_
    show InRange _ _ _
    rw [inRange_iff (by omega_only [hw0, hW, h0]), toNat_add_ofNat _ _ (by omega_only [hw0, hi])]
    omega_only [hW, h0, hi]
  have hE := At2H.erase (entryAt (k := k) hv) hX hXr (fun x hx => nomatch hx)
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves
    cut (
      auto_toL hE c3 (I3 m) [I3, c1lo, c1hi, i1, o0, o1, z0, z1, i0, l30, l48, l416, hsome, hPs.1] with bS pre (
        dsimp only at hm hc
        have hS := entrySep hv
        rw [entryCells_eq] at hS
        have hmA : Mapped m.dmem (rspOf m + BitVec.ofNat 64 8) 24 := hS.map (rspOf m + BitVec.ofNat 64 8, 24) (by simp)
        have hmO : Mapped m.dmem (oneP m) 24 := hS.map (oneP m, 24) (by simp)
        have hr3 : (cE.regions (entryA m 112 8))[2]? = some (rspOf m + BitVec.ofNat 64 8, 24) := by
          rw [cE_reg]; rfl
        have hr4 : (cE.regions (entryA m 112 8))[3]? = some (oneP m, 24) := by rw [cE_reg]; rfl
        have l30 := ev_load (k := k) (c := cE.toCut) (g := entryA m 112 8) (d := m) (o := 0) hr3 hmA (by decide)
        have l48 := ev_load (k := k) (c := cE.toCut) (g := entryA m 112 8) (d := m) (o := 8) hr4 hmO (by decide)
        have l416 := ev_load (k := k) (c := cE.toCut) (g := entryA m 112 8) (d := m) (o := 16) hr4 hmO (by decide)
        have l04 := ev_loadN (k := k) (c := cE.toCut) (g := entryA m 112 8) (d := m) (o := 0) (w := 4) hr4 hmO
          (by decide)
        have hsome : someOf m = true := by
          have h1 : (SBool.not (SBool.cmp .eq .W32 (.load 3 0 4) (.lit 1))).eval (cE.envAt k (entryA m 112 8) m) =
              false := hc.1
          have h2 : (cE.envAt k (entryA m 112 8) m).load 3 0 4 = wordN m.dmem (oneP m) 4 := by
            have := l04
            rw [BitVec.add_zero] at this
            exact this
          rw [tagS h2] at h1
          simpa using h1
        have hPs := psLeaf2 hv (ps_zero hv) (At2H.leafFr hE rfl hm (by decide +kernel)) (hm.kept hE.wf)
        skip)
      · unfold entryA; simp
      · simp only [ite_true, BinOp.apply, low_W64, ext_W64]
        rfl
      · simp only [ite_true, BinOp.apply, low_W64, ext_W64]
        rfl
      · exact .inr ⟨xJ m (XB m), J1.xJ, _, hB⟩)
    call (
      refine fun st1 hl => (At2H.callOJ hE J1.xJ (allocWin hv) hinv (σ0 := b1) (res := [(.rax, 20), (.rdx, 21)])
        (resM := []) (clim := [(0, 0, 8)]) okE1 rfl (K := 184) (by omega) ?_ ?_ st1 hl).mono
        fun st2 ⟨J', hJ', h⟩ => .inl ⟨J', hJ', _, h⟩
      · intro st1 hm hk hfoot hdf hrsp hK0 hWm hWn hWg
        have hps1 := psLeaf2 hv (ps_zero hv) (At2H.leafFr hE rfl hm (by decide +kernel)) (hm.kept hE.wf)
        exact invPre hv hps1.1 hrsp hK0 hWm hWn
      · intro st1 st2 hm hfoot hq
        have hps1 := psLeaf2 hv (ps_zero hv) (At2H.leafFr hE rfl hm (by decide +kernel)) (hm.kept hE.wf)
        have hrsp0 := At2H.rsp_call hE hm (by decide +kernel : frameCall cE.toCut wE.S0 112 = true)
        have hrsp : rspOf st1.data = R 112 m := hrsp0
        obtain ⟨hps2, hself2⟩ := invPost hv hps1.1 hrsp hq
        refine ⟨hq.2.2.1.mono fun a h => .inr (.inl h), hq.2.2.2.1, fun q _ h => hq.2.2.2.2.1 q h, hq.2.2.2.2.2, ?_⟩
        have hS := entrySep hv
        rw [entryCells_eq] at hS
        have hmA : Mapped m.dmem (rspOf m + BitVec.ofNat 64 8) 24 := hS.map (rspOf m + BitVec.ofNat 64 8, 24) (by simp)
        have hmS : Mapped m.dmem (selfOf m) 40 := hS.map (selfOf m, 40) (by simp)
        have hr1 : (cE.regions (entryA m 112 8))[1]? = some (selfOf m, 40) := by rw [cE_reg]; rfl
        have hr3 : (cE.regions (entryA m 112 8))[2]? = some (rspOf m + BitVec.ofNat 64 8, 24) := by
          rw [cE_reg]; rfl
        have l38 := ev_load (k := k) (c := cE.toCut) (g := entryA m 112 8) (d := m) (o := 8) hr3 hmA (by decide)
        have l316 := ev_load (k := k) (c := cE.toCut) (g := entryA m 112 8) (d := m) (o := 16) hr3 hmA (by decide)
        have l124 := ev_load (k := k) (c := cE.toCut) (g := entryA m 112 8) (d := m) (o := 24) hr1 hmS (by decide)
        have l132 := ev_load (k := k) (c := cE.toCut) (g := entryA m 112 8) (d := m) (o := 32) hr1 hmS (by decide)
        have l38' : (cE.envAt k (entryA m 112 8) m).load 2 8 8 = word m.dmem (rspOf m + BitVec.ofNat 64 8 +
            BitVec.ofNat 64 8) := l38
        have l316' : (cE.envAt k (entryA m 112 8) m).load 2 16 8 = word m.dmem (rspOf m + BitVec.ofNat 64 8 +
            BitVec.ofNat 64 16) := l316
        reg_of hm .rdi as hdi
        reg_of hm .rsi as hsi
        have hr0 : X86.Pilot.Round.r0 m = word m.dmem (rspOf m + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) := by
          unfold X86.Pilot.Round.r0
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hr1' : X86.Pilot.Round.r1 m = word m.dmem (rspOf m + BitVec.ofNat 64 8 + BitVec.ofNat 64 16) := by
          unfold X86.Pilot.Round.r1
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hsome : someOf m = false := by
          have h1 : (SBool.not (SBool.cmp .eq .W32 (.load 3 0 4) (.lit 1))).eval (cE.envAt k (entryA m 112 8) m) =
              true := hl.2.1.1
          have hr4 : (cE.regions (entryA m 112 8))[3]? = some (oneP m, 24) := by rw [cE_reg]; rfl
          have hmO : Mapped m.dmem (oneP m) 24 := hS.map (oneP m, 24) (by simp)
          have l04 := ev_loadN (k := k) (c := cE.toCut) (g := entryA m 112 8) (d := m) (o := 0) (w := 4) hr4 hmO
            (by decide)
          have h2 : (cE.envAt k (entryA m 112 8) m).load 3 0 4 = wordN m.dmem (oneP m) 4 := by
            have := l04
            rw [BitVec.add_zero] at this
            exact this
          rw [tagS h2] at h1
          simpa using h1
        have hrax : st2.data.regs.get64 .rax = (invR m).1 := by
          have := hq.1
          unfold X86.Pilot.F128Inv.c0Of X86.Pilot.F128Inv.c1Of at this
          rw [hdi, hsi] at this
          change _ = (F128Inv.invF128 ((cE.envAt k (entryA m 112 8) m).load 2 8 8)
            ((cE.envAt k (entryA m 112 8) m).load 2 16 8)).1 at this
          rw [l38', l316', ← hr0, ← hr1'] at this
          exact this
        have hrdx : st2.data.regs.get64 .rdx = (invR m).2 := by
          have := hq.2.1
          unfold X86.Pilot.F128Inv.c0Of X86.Pilot.F128Inv.c1Of at this
          rw [hdi, hsi] at this
          change _ = (F128Inv.invF128 ((cE.envAt k (entryA m 112 8) m).load 2 8 8)
            ((cE.envAt k (entryA m 112 8) m).load 2 16 8)).2 at this
          rw [l38', l316', ← hr0, ← hr1'] at this
          exact this
        have hself : SameOn m.dmem st2.data.dmem (selfOf m, 40) := fun a ha => (hself2 a ha).trans (hps1.2 a ha)
        auto_vcl [I1, hps2, hsome, hrax, hrdx, l124, l132, hself, v0, v1, z0, z1]
        all_goals first | rfl | (simp only [BinOp.apply, low_W64, ext_W64]; rfl))

end

end

end X86.Auto.Rnd
