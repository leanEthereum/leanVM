module

public import X86.Auto.ViewPieces
public import X86.Auto.ViewCall
public import X86.Auto.RulesE
public meta import Lean.Elab.Tactic
public meta import X86.Auto.Tac
public import X86.Pilot.Memcpy
public import X86.Pilot.FsAbsorb
public import X86.Pilot.Permute

/-!
# `memcpy`, `absorb` and `keccak_f`: their positional preconditions from views

Each callee's `Pre` (`Mapped`, `NoWrap`, `Apart` per pair) from one `Sep` over its cells, as `FirstNonce.preV`:
`memcpy` (destination and red zone owned, source read-only), `FiatShamirState::absorb` (`self` and its stack owned, the
round constants read-only), `keccak_f` (the lanes and its stack owned, the round constants read-only). A caller builds
the `Sep` by `Sep.sub` or `Sep.pieces`. At a call leaf, `At2H.argFr` reads a frame pointer argument from the frame's
base, `sub_off` a window below it, `At2H.knownN` bytes the cut's template knows, `reg_is hm r t as h` a register as
a given term (`reg_of` without evaluating it).
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

theorem sub_off (x : BitVec 64) {a b : Nat} (h : b ≤ a) :
    x + BitVec.ofNat 64 a - BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section
variable [XHostV] {k fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
  {d : MachineData}

/-- **A frame pointer at a leaf**: `ptr 0 o` is the frame's base plus `o`. -/
theorem At2H.argFr (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S d) {sz : Nat}
    (hr : A.rs[0]? = some (17, sz)) (q : Reg64) (o : Nat) (h : S.reg q = some (.ptr 0 (o : Nat))) :
    reg d q = fb m0 fsz + BitVec.ofNat 64 o := by
  rw [At2H.argP hm hr q o h, At2H.frameBase hA]

/-- **Bytes a cut's template knows** (a word `w` of `A.words`, its first `n` bytes), as its value. -/
theorem At2H.knownN (hA : At2H k m0 fsz O A P g st) {w : Write} (hw : w ∈ A.words) {j sz : Nat}
    (hr : A.rs[w.r]? = some (j, sz)) {n : Nat} (hn : n ≤ w.n) :
    wordN st.data.dmem (g j + BitVec.ofNat 64 w.off) n =
      BitVec.ofNat 64 ((w.v.eval (A.envAt k g st.data)).toNat % 2 ^ (8 * n)) := by
  have hb : (A.envAt k g st.data).regions[w.r]? = some (g j, sz) := by
    show (A.regions g)[w.r]? = _
    rw [Cut.regions_get, hr]
    rfl
  have hk := hA.m.known w hw
  rw [Env.base_eq hb] at hk
  unfold wordN
  rw [loadInt_of_get? _ _ n (fun i => byteOf (w.v.eval (A.envAt k g st.data)) (0 + i)) fun i hi => by
    rw [Nat.zero_add, ← add_ofNat_add]; exact hk i (by omega)]
  rw [ofBytes_byteOf, Option.getD_some, BitVec.ofInt_natCast, Nat.mul_zero, Nat.pow_zero, Nat.div_one]

/-- **A word a cut's template knows**, as its value. -/
theorem At2H.knownW (hA : At2H k m0 fsz O A P g st) {w : Write} (hw : w ∈ A.words) {j sz : Nat}
    (hr : A.rs[w.r]? = some (j, sz)) (h8 : w.n = 8) :
    word st.data.dmem (g j + BitVec.ofNat 64 w.off) = w.v.eval (A.envAt k g st.data) := by
  have h := At2H.knownN hA hw hr (n := 8) (by omega)
  rw [show (8 * 8 : Nat) = 64 from rfl, Nat.mod_eq_of_lt (BitVec.isLt _), BitVec.ofNat_toNat,
    BitVec.setWidth_eq] at h
  exact h

end

section
variable [AllocModel]

/-- The two owned cells of a `Sep`, both nonempty, apart. -/
theorem Sep.apOwn2 {d : DataMem} {x y : Rng} {ro : List Rng} (h : Sep d [x, y] ro) (hx : 0 < x.2) (hy : 0 < y.2) :
    Apart x.1 x.2 y.1 y.2 :=
  (h.ap_own (i := 0) (j := 1) rfl rfl (by decide)).apart hx hy

/-- An owned and a read-only cell of a `Sep` with one read-only cell, both nonempty, apart. -/
theorem Sep.apRo {d : DataMem} {own : List Rng} {x y : Rng} (h : Sep d own [y]) (hx : x ∈ own) (h1 : 0 < x.2)
    (h2 : 0 < y.2) : Apart y.1 y.2 x.1 x.2 :=
  h.apart_ro hx (List.mem_singleton_self _) h1 h2

variable [XHostV] {m : MachineData}

omit [XHostV] in
/-- **`memcpy`'s precondition from views.** -/
theorem memcpyPreV (hS : Sep m.dmem [(Pilot.Memcpy.dst m, Pilot.Memcpy.len m), (Pilot.Memcpy.zone m, 48)]
    [(Pilot.Memcpy.src m, Pilot.Memcpy.len m)]) (hl : 0 < Pilot.Memcpy.len m) (hal : (rspOf m).toNat % 16 = 8)
    (hdf : m.df = false) : Pilot.Memcpy.Pre m := by
  have c1 := hS.cell (c := (Pilot.Memcpy.dst m, Pilot.Memcpy.len m)) (by simp)
  have c2 := hS.cell (c := (Pilot.Memcpy.zone m, 48)) (by simp)
  have c3 := hS.cell (c := (Pilot.Memcpy.src m, Pilot.Memcpy.len m)) (by simp)
  exact ⟨c1.1, c1.2.1, c3.1, c3.2.1, (hS.apRo (x := (Pilot.Memcpy.dst m, _)) List.mem_cons_self hl hl).symm, c2.1,
    c2.2.1, hS.apOwn2 hl (by dsimp only; omega),
    hS.apRo (x := (Pilot.Memcpy.zone m, 48)) (by simp) (by dsimp only; omega) hl, hal, hdf⟩

/-- **`absorb`'s precondition from views.** -/
theorem absorbPreV (hS : Sep m.dmem [(Pilot.FsAbsorb.selfOf m, 232), (Pilot.FsAbsorb.F m, 344)] [(tbl rcL, 192)])
    (hrc : BytesAt m.dmem (tbl rcL) rcBytes) (hg : word m.dmem (Pilot.FsAbsorb.selfOf m) = 0)
    (hn : Pilot.FsAbsorb.nOf m ≤ 5) (hsp : 336 ≤ (rspOf m).toNat) : Pilot.FsAbsorb.Pre m := by
  have c1 := hS.cell (c := (Pilot.FsAbsorb.selfOf m, 232)) (by simp)
  have c2 := hS.cell (c := (Pilot.FsAbsorb.F m, 344)) (by simp)
  have c3 := hS.cell (c := (tbl rcL, 192)) (by simp)
  exact ⟨hg, hn, c1.1, c1.2.1, hsp, c2.1, c2.2.1, hS.apOwn2 (by dsimp only; omega) (by dsimp only; omega), hrc,
    c3.2.1, hS.apRo (x := (Pilot.FsAbsorb.selfOf m, 232)) (by simp) (by dsimp only; omega) (by dsimp only; omega),
    hS.apRo (x := (Pilot.FsAbsorb.F m, 344)) (by simp) (by dsimp only; omega) (by dsimp only; omega)⟩

/-- **`keccak_f`'s precondition from views.** -/
theorem permutePreV (hS : Sep m.dmem [(Pilot.KeccakF.a m, 200), (Pilot.Permute.G m, 296)] [(tbl rcL, 192)])
    (hrc : BytesAt m.dmem (tbl rcL) rcBytes) (hsp : 288 ≤ (rspOf m).toNat) : Pilot.Permute.Pre m := by
  have c1 := hS.cell (c := (Pilot.KeccakF.a m, 200)) (by simp)
  have c2 := hS.cell (c := (Pilot.Permute.G m, 296)) (by simp)
  have c3 := hS.cell (c := (tbl rcL, 192)) (by simp)
  exact ⟨c1.1, c1.2.1, hsp, c2.1, c2.2.1, hS.apOwn2 (by dsimp only; omega) (by dsimp only; omega), hrc, c3.2.1,
    hS.apRo (x := (Pilot.KeccakF.a m, 200)) (by simp) (by dsimp only; omega) (by dsimp only; omega),
    hS.apRo (x := (Pilot.Permute.G m, 296)) (by simp) (by dsimp only; omega) (by dsimp only; omega)⟩

end

end

open Lean Meta Elab Tactic in
/-- `reg_is hm r t as h`: `h : d.regs.get64 r = t.eval env` (`hm : Match env S d`), `S.reg r = some t` checked by the
kernel; `t` given, as a named term (`winT`) its evaluation lemma rewrites. -/
elab "reg_is " hm:term:max r:term:max t:term:max " as " h:ident : tactic => withMainContext do
  let hmE ← elabTerm hm none
  let ty ← whnfR (← instantiateMVars (← inferType hmE))
  unless ty.isAppOfArity ``Match 4 do throwError "reg_is: not a Match{indentExpr ty}"
  let rE ← elabTerm r (mkConst ``Reg64)
  let tE ← elabTerm t (mkConst ``Sym)
  let q := mkApp2 (mkConst ``SState.reg) ty.getAppArgs[2]! rE
  let pf := mkAppN (mkConst ``Match.regs) (ty.getAppArgs ++ #[hmE, rE, tE, ← kernEq q (← mkAppM ``Option.some #[tE])])
  let g ← getMainGoal
  let (_, g') ← (← g.assert h.getId (← inferType pf) pf).intro1P
  replaceMainGoal [g']

end X86.Auto.V
