module

public import ProverX64V3Clmul.KeccakGkr.Prove.Contract
public import ProverAsm.Model.Bus.Balance.ScriptLaws

/-!
# `Witness::prove`'s script, run in pieces

`drive_bind`: running `s.bind k` runs `s`, then `k` of its value. `layers_step`: the layer loop from
step `i` runs layer `i`, then the loop from `i + 1`. With them the loop's invariant (the script left
to run completes the model's) passes from one iteration to the next (`Cont.step`) and, at its end,
is `open`'s (`Cont.done`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open LeanVM.Prover LeanVM.Protocol.Compile
open ProverAsm.Model.Bus.Balance (script_bind_assoc)

public section

/-- **Running a sequence**: `s`, then `k` of its value. -/
theorem drive_bind {α β : Type} (s : Script α) (k : α → Script β) :
    ∀ (sp : Sponge) (pf : List UInt8), drive (s.bind k) sp pf =
      (drive s sp pf).bind fun r ↦ drive (k r.1) r.2.1 r.2.2 := by
  induction s with
  | ret a => intro sp pf; rfl
  | send x k' ih => intro sp pf; exact ih _ _
  | sample k' ih => intro sp pf; exact ih _ _ _
  | grind k' => intro sp pf; rfl
  | commit w k' => intro sp pf; rfl
  | query k' => intro sp pf; rfl

/-- The layer loop from step `i`, `n` steps: layer `i`, then the rest. -/
theorem layers_step (pl : Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      Script LeanVM.Protocol.Verifier.KeccakClaim) (i n : Nat)
    (cl : LeanVM.Protocol.Verifier.KeccakClaim) :
    ProverAsm.Model.KeccakGkr.layersM pl (List.range' i (n + 1)) cl =
      (pl i cl).bind fun c ↦ ProverAsm.Model.KeccakGkr.layersM pl (List.range' (i + 1) n) c := rfl

/-- **The script left to run completes the model's**: from claim `cl` at step `i` of `d`, the
layers left and then `k`, run from the sponge `sp` and the proof `pf`, give what the whole script
`whole` gives from `sp0`, `pf0`. -/
def Cont {β : Type} (pl : Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      Script LeanVM.Protocol.Verifier.KeccakClaim)
    (k : LeanVM.Protocol.Verifier.KeccakClaim → Script β) (whole : Script β) (sp0 : Sponge)
    (pf0 : List UInt8) (d i : Nat) (cl : LeanVM.Protocol.Verifier.KeccakClaim) (sp : Sponge)
    (pf : List UInt8) : Prop :=
  ∀ r, drive ((ProverAsm.Model.KeccakGkr.layersM pl (List.range' i (d - i)) cl).bind k) sp pf =
    some r → drive whole sp0 pf0 = some r

variable {β : Type} {pl : Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    Script LeanVM.Protocol.Verifier.KeccakClaim}
  {k : LeanVM.Protocol.Verifier.KeccakClaim → Script β} {whole : Script β} {sp0 : Sponge}
  {pf0 : List UInt8} {d i : Nat} {cl cl' : LeanVM.Protocol.Verifier.KeccakClaim}
  {sp sp' : Sponge} {pf pf' : List UInt8}

/-- **The invariant from its definition**: the layers left and then `k` complete `whole`. -/
theorem Cont.intro
    (h : ∀ r, drive ((ProverAsm.Model.KeccakGkr.layersM pl (List.range' i (d - i)) cl).bind k) sp
      pf = some r → drive whole sp0 pf0 = some r) :
    Cont pl k whole sp0 pf0 d i cl sp pf := h

/-- **One layer**: layer `i` run to the claim `cl'`, the loop continues from `i + 1`. -/
theorem Cont.step (h : Cont pl k whole sp0 pf0 d i cl sp pf) (hi : i < d)
    (hl : drive (pl i cl) sp pf = some (cl', sp', pf')) :
    Cont pl k whole sp0 pf0 d (i + 1) cl' sp' pf' := by
  intro r hr
  refine h r ?_
  obtain ⟨n, hn⟩ : ∃ n, d - i = n + 1 := ⟨d - i - 1, by omega⟩
  have hn' : d - (i + 1) = n := by omega
  rw [hn'] at hr
  rw [hn, layers_step, script_bind_assoc, drive_bind, hl]
  exact hr

/-- **The loop's end**: at step `d` only `k` is left. -/
theorem Cont.done (h : Cont pl k whole sp0 pf0 d d cl sp pf) :
    ∀ r, drive (k cl) sp pf = some r → drive whole sp0 pf0 = some r := by
  intro r hr
  refine h r ?_
  rw [Nat.sub_self]
  exact hr

end

end ProverX64V3Clmul.KeccakGkr.Prove
