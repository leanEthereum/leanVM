module

public import ProverAsm.Layout.X64.Build.D1
public import ProverAsm.Layout.X64.Build.S2BCuts
import all Kraken.X64.Semantics

/-!
# `split_stack` (S2): the `vbroadcasti128` at 940

The symbolic executor does not run `vbroadcasti128` (`stepAvx` has no case for it). Kraken's semantics
reads the 128-bit source and writes it to both halves of the 256-bit destination, so one step from a state
whose source reads as the lanes `[a, b]` reaches the next directive, the destination's lanes `[a, b, a, b]`
(`step_bcast128`). At 940 it loads `.LCPI325_1` (`8, 0`) into YMM0: `c940_step` goes from `c940` to `c941`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- **`vbroadcasti128`'s lanes**: the source's two, twice. -/
theorem vecOk_bcast128 {a b : Sym} {x : BitVec 128} (hx : VecOk env [a, b] x) :
    VecOk env [a, b, a, b] (BitVec.ofLanes .W256 .W128 (fun _ => x) (by decide)) := by
  intro j hj
  have hj4 : j < 4 := by have : 64 * j < 256 := hj; omega
  rw [lane64_lane128, lane_ofLanes .W256 .W128 _ _ (j / 2) (by show j / 2 < 256 / 128; omega)]
  rw [← lane64_eq_lane, hx (j % 2) (by omega)]
  interval_cases j <;> rfl

end

section
variable [Host] {env : Env} {S S' : SState} {m : MachineData} {k : Nat}

/-- **`vbroadcasti128 src, dst`** (64-bit addresses), its source read as `[a, b]`: one step to the next directive,
the destination `[a, b, a, b]`. -/
theorem step_bcast128 {dst : AvxDst .W256} {src : AvxRegOrMem .W128}
    (hk : [Kraken.Directive.instr (.avx .W64 .W256 (.vbroadcasti128 dst src))].IsInfixAt Host.prog k) (hwf : env.WFRo)
    (hm : Match env S m) {a b : Sym} (hr : S.readV src = some [a, b])
    (hw : S.writeV dst [a, b, a, b] = some S') :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧ Match env S' st.data)
      ⟨m, Host.addrOf k⟩ := by
  refine Eventually.step1 (Host.eventually_of_interpE (env := env) hk ?_)
  simp only [Directive.interp, Instr.interp, AvxOperation.interp]
  exact hm.readV hwf hr _ fun x hx => hm.writeV hwf hw (vecOk_bcast128 hx) _ fun _ hm' => ⟨rfl, hm'⟩

end

/-! ## At 940 -/

/-- The source at 940: `.LCPI325_1`, RIP-relative. -/
def bc940 : AvxRegOrMem .W128 :=
  .mem { base := some .rip, idx := none, disp := .sub (.label ".LCPI325_1") .after_current_instruction }

theorem code940 : ProverX64V3Clmul.Prove.CpuProveExecution.code[940]? = some (.instr (.avx .W64 .W256 (.vbroadcasti128 (.avx (.ymm .mm0)) bc940))) := by
  decide +kernel

theorem read940 : c940.S.readV bc940 = some [.lit 8, .lit 0] := by decide +kernel

/-- `c940`'s state with YMM0 `.LCPI325_1` twice. -/
def S941 : SState := c940.S.setVReg .mm0 (mkLanes 4 (vlaneAt [.lit 8, .lit 0, .lit 8, .lit 0]))

theorem write940 : c940.S.writeV (w := .W256) (.avx (.ymm .mm0)) [.lit 8, .lit 0, .lit 8, .lit 0] = some S941 := rfl

theorem edge940 : edgeOk2 [] c940 c941 c940.rs.length S941 [] = true := by decide +kernel

theorem c941_aliases : c941.aliases = aliasD ++ alC := rfl

theorem c941_bounds : c941.bounds = boundsD := List.append_nil _

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : ProverAsm.Statement.Commit.X64.Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **From `c940`**, `vbroadcasti128` to `c941`: the state `S941` describes the machine after it, in `c940`'s
environment; `P'` there. -/
theorem c940_step (hp : Placed code k)
    (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hA : At2 k m0 8 Out H c940 P g st) (h87 : g 87 = addrOf ".LCPI325_0")
    (hP : ∀ st' : MachineState, Match (c940.envAt k g st.data) S941 st'.data → P' g st'.data) :
    Eventually (step1 Host.exe) (At2 k m0 8 Out H c941 P' g) st := by
  rcases st with ⟨d, pc⟩
  have e : pc = Host.addrOf (k + 940) := hA.pc
  subst e
  refine (step_bcast128 (placed_infix hp code940) hA.wf hA.m read940 write940).mono fun st' ⟨hpc, hm⟩ => ?_
  have hal := hA.m.aliases (.label ".LCPI325_1") (rD + 2) 0 rfl
  have hg : gOf [] (c940.envAt k g d) = g := rfl
  have h2 := At2.next (σ := []) (B := c941) (P' := P') (p := c940.rs.length) (lim := []) (H' := H) hA hm hpc edge940
    (fresh2_none (Nat.le_refl _))
    (fun q hq => by
      rw [c941_aliases] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact aliasD_at hA (rest := (rsB rsWin).drop rD) rfl (by decide +kernel) (B := c941)
          (rest' := (rsB rsWin).drop rD) rfl (fun _ _ => rfl) h87 _ q hq
      · rw [List.mem_singleton.mp hq]
        exact hal)
    (boundsD_at h hA (B := c941) rfl rfl c941_bounds rfl h87 _)
    (fun _ hq => hq.imp (fun hq => by rwa [List.append_nil] at hq) id) (by rw [hg]; exact hP st' hm)
  rwa [hg] at h2

end

end

end ProverAsm.Layout.X64.Build
