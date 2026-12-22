module

public import ProverAsm.Whir.X64.RecDrain.Prod
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.RecDrain.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

/-!
# The trampoline: a row's product in `.LBB677_8`

The slot holds a value. From the loop's head (`h8`) to its first lookup (`l18`): the row's product's
coefficients (`h8_step`); to its second (`l28`): `c0, c1` reduced but for `z` (`l18_step`).
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64.Coarsen (rsp_sub RtAt unm_of_kept)
open ProverAsm.Whir.X64.FoldRows (lw0 lw1 lw2 getD_of_lt σL2 mask1 red_but_z shuf_spill vecOk_setWidth
  nib_lt shr64 tabV spill)
open ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

set_option Elab.async false

@[expose] public section

sym_walk w8 := run code (jumpTable code) cuts h8.i h8.S

sym_walk wL18 := run code (jumpTable code) cuts l18.i l18.S

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (P : Prm) (c : Claim)

/-- **At `.LBB677_8`'s first lookup**: the row's product's coefficients. -/
abbrev P18 : (Nat → BitVec 64) → MachineData → Prop := PIn rt σ0 m0 P c (Sl8 m0 P c) Red3

/-- **At its second**: `c0, c1` reduced but for `z`. -/
abbrev P28 : (Nat → BitVec 64) → MachineData → Prop := PIn rt σ0 m0 P c (Sl8 m0 P c) Z3

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {P : Prm} {c : Claim} {σ0 : RtState}
  {m0 : MachineData}

/-- Row `j` of chunk `t` is a row of `p` and of `eq`. -/
theorem row_lt (hpre : Pre rt S P c σ0 m0) {g : Nat → BitVec 64} {t j : Nat} (hRw : Rw P c g t j) :
    chunkLo t + j < P.p.length ∧ chunkLo t + j < P.eq.length := by
  have hle := (inv_rows hpre.2.2.2.2.2.2.1).1
  have := hRw.1
  unfold rowsOf chunkHi at this
  omega

/-- **The row's limbs** as a walk from a cut with the rows' regions loads them. -/
theorem row_limbs (hpre : Pre rt S P c σ0 m0) {env : Env} (hkr : KeptR σ0 S m0 P c env.mem0)
    {g : Nat → BitVec 64} {t j : Nat} (hRw : Rw P c g t j) (hRB : RowB P g t j)
    (h10 : env.regions[10]? = some (g 52, 24)) (h11 : env.regions[11]? = some (g 53, 24)) :
    let x := P.p.getD (chunkLo t + j) 0
    let y := P.eq.getD (chunkLo t + j) 0
    (env.load 10 0 8 = lw0 x ∧ env.load 10 8 8 = lw1 x ∧ env.load 10 16 8 = lw2 x) ∧
      env.load 11 0 8 = lw0 y ∧ env.load 11 8 8 = lw1 y ∧ env.load 11 16 8 = lw2 y := by
  obtain ⟨hi, hie⟩ := row_lt hpre hRw
  obtain ⟨hesp, hese⟩ := es_rows hpre hkr
  rw [hRB.1] at h10
  rw [hRB.2] at h11
  simp only [getD_of_lt hi, getD_of_lt hie]
  exact ⟨⟨row_limb hesp hi h10 0, row_limb hesp hi h10 1, row_limb hesp hi h10 2⟩,
    row_limb hese hie h11 0, row_limb hese hie h11 1, row_limb hese hie h11 2⟩

/-- **The row's product**: its coefficients. -/
theorem h8_step (hp : Placed code k) (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S m0) noH h8 (P8 rt σ0 m0 P c) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 112 (Out σ0 S m0) noH l18 (P18 rt σ0 m0 P c) g' st') st := by
  obtain ⟨⟨hdf, ⟨σ1, hrt, hlive⟩, hb⟩, t, j, hLp, hRw, hRB, hSl, hAcc, -⟩ := hA.p
  have hc : Std0 h8 = true := by decide +kernel
  have hkr := keptR hpre hS hA hc hb (by decide +kernel)
  set E0 := h8.envAt k g st.data with hE0
  obtain ⟨⟨p0, p1, p2⟩, e0, e1, e2⟩ := row_limbs (env := E0) hpre hkr hRw hRB rfl rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w8 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have g60 : ∀ i < 60, gOf σ18 E0 i = g i := fun i hi => gOf_lt (by decide) hi
  obtain ⟨hLp', hRw', hRB', hAcc', hb'⟩ := front_keep g60 hLp hRw hRB hAcc hb
  exact .done _ ⟨_, hA.next (B := l18) hm hpc (σ := σ18) (p := 10) (lim := []) (by decide +kernel)
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      fun h => h.elim)
    ⟨⟨(df_leaf hm).trans hdf, ⟨σ1, rtAt_lim hpre hS hA hc hb hm (lim := []) (by decide +kernel)
        (by decide) hrt, hlive⟩, hb'⟩, t, j, hLp', hRw', hRB', sl8_keep (fun i hi => g60 i (by omega)) hSl, hAcc',
      n8_c0 p0 p1 p2 e0 e1 e2, n8_c1 p0 p1 p2 e0 e1 e2, n_c2 p0 p1 p2 e0 e1 e2⟩⟩

/-- **The first lookup**: `c0, c1` reduced but for `z`. -/
theorem l18_step (hp : Placed code k) (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S m0) noH l18 (P18 rt σ0 m0 P c) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 112 (Out σ0 S m0) noH l28 (P28 rt σ0 m0 P c) g' st') st := by
  obtain ⟨⟨hdf, ⟨σ1, hrt, hlive⟩, hb⟩, t, j, hLp, hRw, hRB, hSl, hAcc, h0, h1, h2⟩ := hA.p
  have hc : Std0 l18 = true := by decide +kernel
  set E0 := l18.envAt k g st.data with hE0
  have hv6 : VecOk E0 mask1 ((st.data.zmms.get512 .mm6).setWidth 128) :=
    vecOk_setWidth (hA.m.vregs .mm6 mask1 rfl)
  have hsh : ∀ j : Nat, j < 2 → ∀ x : BitVec 64, (vlaneAt mask1 j).eval E0 = x >>> 60 →
      (shufLaneSym tabV mask1 j).eval E0 = spill (x >>> 60) := fun j hj x hx =>
    shuf_spill hv6 hj ((hv6 j (by omega)).trans hx) (nib_lt x)
  have hs0 := hsh 0 (by decide) (g 62) (shr64 _ (by decide))
  have hs1 := hsh 1 (by decide) (g 63) (shr64 _ (by decide))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wL18 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have g60 : ∀ i < 60, gOf σL2 E0 i = g i := fun i hi => gOf_lt (by decide) hi
  obtain ⟨hLp', hRw', hRB', hAcc', hb'⟩ := front_keep g60 hLp hRw hRB hAcc hb
  exact .done _ ⟨_, hA.next (B := l28) hm hpc (σ := σL2) (p := 10) (lim := []) (by decide +kernel)
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      fun h => h.elim)
    ⟨⟨(df_leaf hm).trans hdf, ⟨σ1, rtAt_lim hpre hS hA hc hb hm (lim := []) (by decide +kernel)
        (by decide) hrt, hlive⟩, hb'⟩, t, j, hLp', hRw', hRB', sl8_keep (fun i hi => g60 i (by omega)) hSl, hAcc',
      (red_but_z (lo := .var 64) (hi := .var 62) hs0).trans h0,
      (red_but_z (lo := .var 65) (hi := .var 63) hs1).trans h1, h2⟩⟩

end

end

end ProverAsm.Whir.X64.RecDrain
