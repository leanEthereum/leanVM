module

public import ProverAsm.Keccak.X64.HashMany.RemDigest
public import ProverAsm.Keccak.X64.HashMany.TailWords
public import ProverAsm.Keccak.X64.Scalar
public import ProverAsm.Keccak.X64.HashManyIn
public import ProverAsm.Heavy

/-!
# `hash_many_from_state_uninit`'s contract

`hash_many_spec`: the ingested code placed on the host meets `HashManySpec S` (`Contract/Keccak`),
given `keccak_f`'s and `memcpy`'s contracts (`HashManyCallees S`). The prologue (`prologue_spec`)
and the head (`head_spec`) lead to a group's head or to the remainder's; from there the cuts are a
table (`node`, `facts`, each with `NoNew`), each step strictly decreasing `μ`:

- a group `G` at stage `s`: `n·W + 2 + (NG − G)·W − s`, `W = 3·(len / 136) + 10` the stages of a
  group, `n` the digests, `NG` the groups; the stages are the group's head `0`, block `b`'s three
  cuts `1 + 3b` to `3 + 3b`, then the tail's `3·(len / 136) + 1` to `+ 9`;
- the remainder's head: `n·W + 1`;
- input `i` of the remainder at stage `s`: `(n − i)·W − s`, the stages the input's head `0`, block
  `b`'s three cuts `1 + 3b` to `3 + 3b`, the tail's `3·(len / 136) + 1` to `+ 7`.

The groups' counter is ghost 30, the group's blocks' 50; the remainder's input is ghost 70, its
block's offset 72. The steps' conclusions say how each moves.

Each step runs under any `tr` the run goes under (`Run`: each instruction within `hashManyRd` and
`hashManyWr`, the callees' contracts as calls of a run under `tr`); `hash_many_run` is the run.

- `hash_many_spec`: `tr` the machine's step, the callees' contracts `HashManyCallees`;
- `hash_many_spec_placed`: `keccak_f`'s contract is its proof's (`keccakF_correct`), with `keccak_f`
  placed;
- `hash_many_specIn`: `tr` the confined step (`step0In`), `keccak_f` placed and run confined
  (`keccakF_specIn`), `memcpy` one `LeafCallIn` step (`HashManySpecIn`).
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The cuts. -/
def node : Nat → Cut2
  | 0 => groupC | 1 => blockC | 2 => fullC | 3 => backC | 4 => tailC | 5 => partC | 6 => p1C
  | 7 => mcC 1 | 8 => mcC 2 | 9 => mcC 3 | 10 => mcC 4 | 11 => padC | 12 => tlC | 13 => remC
  | 14 => iC | 15 => bC | 16 => kP | 17 => kC | 18 => tC | 19 => tM | 20 => mC | 21 => pC
  | 22 => fP | 23 => dC | _ => oC

/-- The stages a group or an input of the remainder goes through. -/
def W (m0 : MachineData) : Nat := 3 * (lenN m0 / 136) + 10

/-- A cut's stage in its group or input: the blocks' from their counters (ghost 50, ghost 72 the
block's offset). -/
def stage (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) : Nat :=
  match j with
  | 0 => 0 | 1 => 1 + 3 * (g 50).toNat | 2 => 2 + 3 * (g 50).toNat | 3 => 3 + 3 * (g 50).toNat
  | 4 => 3 * (lenN m0 / 136) + 1 | 5 => 3 * (lenN m0 / 136) + 2 | 6 => 3 * (lenN m0 / 136) + 3
  | 7 => 3 * (lenN m0 / 136) + 4 | 8 => 3 * (lenN m0 / 136) + 5 | 9 => 3 * (lenN m0 / 136) + 6
  | 10 => 3 * (lenN m0 / 136) + 7 | 11 => 3 * (lenN m0 / 136) + 8 | 12 => 3 * (lenN m0 / 136) + 9
  | 13 => 0 | 14 => 0
  | 15 => 1 + 3 * ((g 72).toNat / 136) | 16 => 2 + 3 * ((g 72).toNat / 136)
  | 17 => 3 + 3 * ((g 72).toNat / 136)
  | 18 => 3 * (lenN m0 / 136) + 1 | 19 => 3 * (lenN m0 / 136) + 2 | 20 => 3 * (lenN m0 / 136) + 3
  | 21 => 3 * (lenN m0 / 136) + 4 | 22 => 3 * (lenN m0 / 136) + 5 | 23 => 3 * (lenN m0 / 136) + 6
  | _ => 3 * (lenN m0 / 136) + 7

/-- The measure. -/
def μ (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  if j ≤ 12 then outLenN m0 / 32 * W m0 + 2 + (outLenN m0 / 128 - (g 30).toNat) * W m0 - stage m0 j g
  else if j = 13 then outLenN m0 / 32 * W m0 + 1
  else (outLenN m0 / 32 - (g 70).toNat) * W m0 - stage m0 j g

section
variable [Kraken.Labels]

/-- The cuts' facts, without `NoNew`. -/
def facts (m0 : MachineData) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => GroupP m0 | 1 => BlockP m0 | 2 => FullP m0 | 3 => BackP m0 | 4 => TailP m0
  | 5 => PartP m0 | 6 => P1P m0 | 7 => McP 1 m0 | 8 => McP 2 m0 | 9 => McP 3 m0 | 10 => McP 4 m0
  | 11 => PadP m0 | 12 => TlP m0 | 13 => RemP m0 | 14 => IP m0 | 15 => BP m0 | 16 => KPP m0
  | 17 => KCP m0 | 18 => TP m0 | 19 => TMP m0 | 20 => MCP m0 | 21 => PCP m0 | 22 => FPP m0
  | 23 => DCP m0 | _ => OCP m0

/-- The cuts' facts. -/
def fact (m0 : MachineData) (j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => facts m0 j g d ∧ NoNew m0 d

end

/-! ## The counters -/

theorem stage_big (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) :
    stage m0 (j + 24) g = 3 * (lenN m0 / 136) + 7 := rfl

theorem toNat_of_eq {x : BitVec 64} {n : Nat} (hx : x = BitVec.ofNat 64 n) (h : n < 2 ^ 64) :
    x.toNat = n := by
  rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem lenN_lt (m0 : MachineData) : lenN m0 < 2 ^ 64 := (reg m0 .rdx).isLt

theorem outLenN_lt (m0 : MachineData) : outLenN m0 < 2 ^ 64 := (reg m0 .r9).isLt

section
variable {m0 : MachineData} {g : Nat → BitVec 64} {d : MachineData}

theorem g30_of {G : Nat} (h : GroupAt m0 g G) (hG : G < outLenN m0 / 128) : (g 30).toNat = G :=
  toNat_of_eq h.1 (by have := outLenN_lt m0; omega)

theorem g50_of {G b : Nat} (h : BlockAt m0 g G b) (hb : 136 * (b + 1) ≤ lenN m0) :
    (g 50).toNat = b :=
  toNat_of_eq h.1 (by have := lenN_lt m0; omega)

theorem g70_of {i : Nat} (h : InAt m0 g i) :
    outLenN m0 / 128 * 4 ≤ (g 70).toNat ∧ (g 70).toNat < outLenN m0 / 32 := by
  obtain ⟨h0, h1, h70, -⟩ := h
  rw [toNat_of_eq h70 (by have := outLenN_lt m0; omega)]
  exact ⟨h0, h1⟩

theorem g72_of {b : Nat} (h : g 72 = BitVec.ofNat 64 (136 * b)) (hb : 136 * (b + 1) ≤ lenN m0) :
    (g 72).toNat % 136 = 0 ∧ (g 72).toNat + 136 ≤ lenN m0 := by
  rw [toNat_of_eq h (by have := lenN_lt m0; omega)]
  omega

/-- A group's cut: its group's counter, and the blocks'. -/
theorem grp {j : Nat} (hj : j ≤ 12) (h : facts m0 j g d) :
    (g 30).toNat < outLenN m0 / 128 ∧
      ((j = 1 ∨ j = 2 ∨ j = 3) → 136 * ((g 50).toNat + 1) ≤ lenN m0) := by
  match j, hj, h with
  | 0, _, h | 4, _, h =>
    obtain ⟨-, -, -, G, hG, hGA, -⟩ := h
    exact ⟨by rw [g30_of hGA hG]; exact hG, fun h => absurd h (by decide)⟩
  | 1, _, h | 2, _, h | 3, _, h =>
    obtain ⟨-, -, -, G, b, hG, hGA, -, hb, hBA, -⟩ := h
    exact ⟨by rw [g30_of hGA hG]; exact hG, fun _ => by rw [g50_of hBA hb]; exact hb⟩
  | 5, _, h =>
    obtain ⟨-, -, -, G, hG, hGA, -⟩ := h
    exact ⟨by rw [g30_of hGA hG]; exact hG, fun h => absurd h (by decide)⟩
  | 6, _, h | 7, _, h | 8, _, h | 9, _, h | 10, _, h | 11, _, h =>
    obtain ⟨G, ⟨-, -, -, -, ⟨hG, hGA, -⟩, -⟩, -⟩ := h
    exact ⟨by rw [g30_of hGA hG]; exact hG, fun h => absurd h (by decide)⟩
  | 12, _, h =>
    obtain ⟨-, -, -, -, G, hG, hGA, -⟩ := h
    exact ⟨by rw [g30_of hGA hG]; exact hG, fun h => absurd h (by decide)⟩

/-- An input's cut: its counter, and its block's offset. -/
theorem rem {j : Nat} (hj : 14 ≤ j) (h : facts m0 j g d) :
    (outLenN m0 / 128 * 4 ≤ (g 70).toNat ∧ (g 70).toNat < outLenN m0 / 32) ∧
      ((j = 15 ∨ j = 16 ∨ j = 17) → (g 72).toNat % 136 = 0 ∧ (g 72).toNat + 136 ≤ lenN m0) := by
  match j, hj, h with
  | 0, hj, _ | 1, hj, _ | 2, hj, _ | 3, hj, _ | 4, hj, _ | 5, hj, _ | 6, hj, _ | 7, hj, _
  | 8, hj, _ | 9, hj, _ | 10, hj, _ | 11, hj, _ | 12, hj, _ | 13, hj, _ => exact absurd hj (by decide)
  | 14, _, h | 18, _, h =>
    obtain ⟨-, -, i, hI, -⟩ := h
    exact ⟨g70_of hI, fun h => absurd h (by decide)⟩
  | 15, _, h =>
    obtain ⟨-, -, i, b, hI, -, hb, h72, -⟩ := h
    exact ⟨g70_of hI, fun _ => g72_of h72 hb⟩
  | 16, _, h | 17, _, h =>
    obtain ⟨i, b, ⟨-, -, -, hI, -, hb, h72, -⟩, -⟩ := h
    exact ⟨g70_of hI, fun _ => g72_of h72 hb⟩
  | 19, _, h | 20, _, h | 21, _, h | 22, _, h | 23, _, h | j + 24, _, h =>
    obtain ⟨i, ⟨-, -, -, hI, -⟩, -⟩ := h
    exact ⟨g70_of hI, fun h => by omega⟩

theorem stage_grp {j : Nat} (hj : j ≤ 12) (h : facts m0 j g d) : stage m0 j g < W m0 := by
  have hb := (grp hj h).2
  unfold W
  match j, hj, hb with
  | 0, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _
  | 12, _, _ => simp only [stage]; omega
  | 1, _, hb | 2, _, hb | 3, _, hb => have := hb (by decide); simp only [stage]; omega

theorem stage_rem {j : Nat} (hj : 14 ≤ j) (h : facts m0 j g d) : stage m0 j g < W m0 := by
  have hb := (rem hj h).2
  unfold W
  match j, hj, hb with
  | 0, hj, _ | 1, hj, _ | 2, hj, _ | 3, hj, _ | 4, hj, _ | 5, hj, _ | 6, hj, _ | 7, hj, _
  | 8, hj, _ | 9, hj, _ | 10, hj, _ | 11, hj, _ | 12, hj, _ | 13, hj, _ => exact absurd hj (by decide)
  | 14, _, _ | 18, _, _ | 19, _, _ | 20, _, _ | 21, _, _ | 22, _, _ | 23, _, _ =>
    simp only [stage]; omega
  | 15, _, hb | 16, _, hb | 17, _, hb => have := hb (by decide); simp only [stage]; omega
  | j + 24, _, _ => rw [stage_big]; omega

end

/-! ## The measure's steps -/

section
variable {m0 : MachineData} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-- A step within a group. -/
theorem dec_grp {j j' : Nat} (hj : j ≤ 12) (hj' : j' ≤ 12) (hG : g' 30 = g 30)
    (hGlt : (g 30).toNat < outLenN m0 / 128) (hs : stage m0 j g < stage m0 j' g')
    (hb : stage m0 j' g' < W m0) : μ m0 j' g' d' < μ m0 j g d := by
  have hW := Nat.le_mul_of_pos_left (W m0) (show 0 < outLenN m0 / 128 - (g 30).toNat by omega)
  unfold μ
  rw [ite_eq_left hj, ite_eq_left hj', hG]
  omega

/-- A step within an input of the remainder. -/
theorem dec_rem {j j' : Nat} (hj : 14 ≤ j) (hj' : 14 ≤ j') (hI : g' 70 = g 70)
    (hIlt : (g 70).toNat < outLenN m0 / 32) (hs : stage m0 j g < stage m0 j' g')
    (hb : stage m0 j' g' < W m0) : μ m0 j' g' d' < μ m0 j g d := by
  have hW := Nat.le_mul_of_pos_left (W m0) (show 0 < outLenN m0 / 32 - (g 70).toNat by omega)
  unfold μ
  rw [ite_eq_right (show ¬j' ≤ 12 by omega), ite_eq_right (show ¬j' = 13 by omega), ite_eq_right (show ¬j ≤ 12 by omega),
    ite_eq_right (show ¬j = 13 by omega), hI]
  omega

/-- From a group's last cut to the next group's head. -/
theorem dec_group_next (hG : (g' 30).toNat = (g 30).toNat + 1)
    (hGlt : (g' 30).toNat < outLenN m0 / 128) : μ m0 0 g' d' < μ m0 12 g d := by
  have e : (outLenN m0 / 128 - (g 30).toNat) * W m0 =
      (outLenN m0 / 128 - (g' 30).toNat) * W m0 + W m0 := by
    rw [← Nat.succ_mul]; congr 1; omega
  have s12 : stage m0 12 g = 3 * (lenN m0 / 136) + 9 := rfl
  have s0 : stage m0 0 g' = 0 := rfl
  have hW : W m0 = 3 * (lenN m0 / 136) + 10 := rfl
  unfold μ
  rw [ite_eq_left (show (0 : Nat) ≤ 12 by decide), ite_eq_left (show (12 : Nat) ≤ 12 by decide), s12, s0]
  omega

/-- From a group's last cut to the remainder's head. -/
theorem dec_group_rem (hGlt : (g 30).toNat < outLenN m0 / 128) : μ m0 13 g' d' < μ m0 12 g d := by
  have hW' := Nat.le_mul_of_pos_left (W m0) (show 0 < outLenN m0 / 128 - (g 30).toNat by omega)
  have s12 : stage m0 12 g = 3 * (lenN m0 / 136) + 9 := rfl
  have hW : W m0 = 3 * (lenN m0 / 136) + 10 := rfl
  unfold μ
  rw [ite_eq_right (show ¬(13 : Nat) ≤ 12 by decide), ite_eq_left (show (13 : Nat) = 13 from rfl),
    ite_eq_left (show (12 : Nat) ≤ 12 by decide), s12]
  omega

/-- From the remainder's head to its first input's. -/
theorem dec_rem_in : μ m0 14 g' d' < μ m0 13 g d := by
  have := Nat.mul_le_mul_right (W m0) (Nat.sub_le (outLenN m0 / 32) (g' 70).toNat)
  unfold μ
  rw [ite_eq_right (show ¬(14 : Nat) ≤ 12 by decide), ite_eq_right (show ¬(14 : Nat) = 13 by decide),
    ite_eq_right (show ¬(13 : Nat) ≤ 12 by decide), ite_eq_left (show (13 : Nat) = 13 from rfl)]
  omega

/-- From an input's last cut to the next input's head. -/
theorem dec_in_next {j : Nat} (hj : 24 ≤ j) (hI : (g' 70).toNat = (g 70).toNat + 1)
    (hIlt : (g 70).toNat < outLenN m0 / 32) : μ m0 14 g' d' < μ m0 j g d := by
  have e : (outLenN m0 / 32 - (g 70).toNat) * W m0 =
      (outLenN m0 / 32 - (g' 70).toNat) * W m0 + W m0 := by
    rw [← Nat.succ_mul]; congr 1; omega
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 24 := ⟨j - 24, by omega⟩
  have s0 : stage m0 14 g' = 0 := rfl
  have hW : W m0 = 3 * (lenN m0 / 136) + 10 := rfl
  unfold μ
  rw [ite_eq_right (show ¬(14 : Nat) ≤ 12 by decide), ite_eq_right (show ¬(14 : Nat) = 13 by decide),
    ite_eq_right (show ¬j + 24 ≤ 12 by omega), ite_eq_right (show ¬j + 24 = 13 by omega), s0, stage_big]
  omega

end

/-! ## The steps -/

section
variable [Host] {k S : Nat} {m0 : MachineData}

theorem split {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (h : At2 k m0 48 (Out S m0) (outH m0) (node j) (fact m0 j) g st) :
    At2 k m0 48 (Out S m0) (outH m0) (node j) (facts m0 j) g st ∧ NoNew m0 st.data :=
  At2.of_and h

theorem join {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (h : At2 k m0 48 (Out S m0) (outH m0) (node j) (facts m0 j) g st) (hn : NoNew m0 st.data) :
    At2 k m0 48 (Out S m0) (outH m0) (node j) (fact m0 j) g st :=
  At2.and_fact h hn

/-- **Each cut's step.** -/
theorem cut_step {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 48 (Out S m0) (outH m0) (node j) (fact m0 j) g st) :
    Eventually tr (fun st' => Done S m0 st' ∨ ∃ j' g',
      At2 k m0 48 (Out S m0) (outH m0) (node j') (fact m0 j') g' st' ∧
        μ m0 j' g' st'.data < μ m0 j g st.data) st := by
  obtain ⟨hA, hn⟩ := split hA
  match j, hA with
  | 0, hA =>
    have hG := (grp (by decide) hA.p).1
    refine (group_spec hR hp hpre hA hn).monoR fun st' h => .inr (h.elim
      (fun ⟨g', h, hn', e⟩ => ⟨1, g', join h hn', ?_⟩) fun ⟨g', h, hn', e⟩ => ⟨4, g', join h hn', ?_⟩)
    · exact dec_grp (by decide) (by decide) e hG (by simp only [stage]; omega) (stage_grp (by decide) h.p)
    · exact dec_grp (by decide) (by decide) e hG (by simp only [stage]; omega) (stage_grp (by decide) h.p)
  | 1, hA =>
    have hG := (grp (by decide) hA.p).1
    exact (block_spec hR hp hpre hA hn).monoR fun st' ⟨h, hn'⟩ => .inr ⟨2, g, join h hn',
      dec_grp (by decide) (by decide) rfl hG (by simp only [stage]; omega) (stage_grp (by decide) h.p)⟩
  | 2, hA =>
    have hG := (grp (by decide) hA.p).1
    exact (full_back hR hp hpre hA hn).monoR fun st' ⟨h, hn'⟩ => .inr ⟨3, g, join h hn',
      dec_grp (by decide) (by decide) rfl hG (by simp only [stage]; omega) (stage_grp (by decide) h.p)⟩
  | 3, hA =>
    have hG := (grp (by decide) hA.p).1
    have hb := (grp (by decide) hA.p).2 (by decide)
    have hL := lenN_lt m0
    refine (back_spec hR hp hpre hA hn).monoR fun st' h => .inr (h.elim
      (fun ⟨g', h, hn', e, e50⟩ => ⟨1, g', join h hn', ?_⟩)
      fun ⟨g', h, hn', e⟩ => ⟨4, g', join h hn', ?_⟩)
    · have h50 : (g' 50).toNat = (g 50).toNat + 1 := by
        rw [e50]; exact toNat_add_ofNat _ _ (by omega)
      exact dec_grp (by decide) (by decide) e hG (by simp only [stage]; omega)
        (stage_grp (by decide) h.p)
    · exact dec_grp (by decide) (by decide) e hG (by simp only [stage]; omega)
        (stage_grp (by decide) h.p)
  | 4, hA =>
    have hG := (grp (by decide) hA.p).1
    exact (words_spec hR hp hpre hA hn).monoR fun st' ⟨g', h, hn', e⟩ => .inr ⟨5, g', join h hn',
      dec_grp (by decide) (by decide) e hG (by simp only [stage]; omega) (stage_grp (by decide) h.p)⟩
  | 5, hA =>
    have hG := (grp (by decide) hA.p).1
    exact (part_head hR hp hpre hA hn).monoR fun st' ⟨g', h, hn', e⟩ => .inr ⟨6, g', join h hn',
      dec_grp (by decide) (by decide) e hG (by simp only [stage]; omega) (stage_grp (by decide) h.p)⟩
  | 6, hA =>
    have hG := (grp (by decide) hA.p).1
    refine (p1_step hR hp hpre hA hn).monoR fun st' h => .inr (h.elim
      (fun ⟨g', h, hn', e⟩ => ⟨11, g', join h hn', ?_⟩)
      fun ⟨g', h, hn', e⟩ => ⟨7, g', join h hn', ?_⟩)
    · exact dec_grp (by decide) (by decide) e hG (by simp only [stage]; omega) (stage_grp (by decide) h.p)
    · exact dec_grp (by decide) (by decide) e hG (by simp only [stage]; omega) (stage_grp (by decide) h.p)
  | 7, hA =>
    have hG := (grp (by decide) hA.p).1
    exact (mc_step (j := 1) hR hp hpre (by decide) (by decide) hA hn).monoR
      fun st' ⟨g', h, hn', e⟩ => .inr ⟨8, g', join h hn', dec_grp (by decide) (by decide) e hG
        (by simp only [stage]; omega) (stage_grp (by decide) h.p)⟩
  | 8, hA =>
    have hG := (grp (by decide) hA.p).1
    exact (mc_step (j := 2) hR hp hpre (by decide) (by decide) hA hn).monoR
      fun st' ⟨g', h, hn', e⟩ => .inr ⟨9, g', join h hn', dec_grp (by decide) (by decide) e hG
        (by simp only [stage]; omega) (stage_grp (by decide) h.p)⟩
  | 9, hA =>
    have hG := (grp (by decide) hA.p).1
    exact (mc_step (j := 3) hR hp hpre (by decide) (by decide) hA hn).monoR
      fun st' ⟨g', h, hn', e⟩ => .inr ⟨10, g', join h hn', dec_grp (by decide) (by decide) e hG
        (by simp only [stage]; omega) (stage_grp (by decide) h.p)⟩
  | 10, hA =>
    have hG := (grp (by decide) hA.p).1
    exact (mc4_step hR hp hpre hA hn).monoR fun st' ⟨g', h, hn', e⟩ => .inr ⟨11, g', join h hn',
      dec_grp (by decide) (by decide) e hG (by simp only [stage]; omega) (stage_grp (by decide) h.p)⟩
  | 11, hA =>
    have hG := (grp (by decide) hA.p).1
    exact (pad_step hR hp hpre hA hn).monoR fun st' ⟨g', h, hn', e⟩ => .inr ⟨12, g', join h hn',
      dec_grp (by decide) (by decide) e hG (by simp only [stage]; omega) (stage_grp (by decide) h.p)⟩
  | 12, hA =>
    have hG := (grp (by decide) hA.p).1
    have hO := outLenN_lt m0
    refine (tl_next hR hp hpre hA hn).monoR fun st' h => .inr (h.elim
      (fun ⟨g', h, hn', e⟩ => ⟨0, g', join h hn', ?_⟩) fun ⟨g', h, hn'⟩ => ⟨13, g', join h hn', ?_⟩)
    · have hG' := (grp (j := 0) (by decide) h.p).1
      exact dec_group_next (by rw [e]; exact toNat_add_ofNat _ _ (by omega)) hG'
    · exact dec_group_rem hG
  | 13, hA =>
    exact (rem_spec hR hp hpre hA hn).monoR fun st' h => h.imp_right fun ⟨g', h, hn'⟩ =>
      ⟨14, g', join h hn', dec_rem_in⟩
  | 14, hA =>
    have hI := (rem (by decide) hA.p).1.2
    refine (in_spec hR hp hpre hA hn).monoR fun st' h => .inr (h.elim
      (fun ⟨g', h, hn', e⟩ => ⟨15, g', join h hn', ?_⟩)
      fun ⟨g', h, hn', e⟩ => ⟨18, g', join h hn', ?_⟩)
    · exact dec_rem (by decide) (by decide) e hI (by simp only [stage]; omega) (stage_rem (by decide) h.p)
    · exact dec_rem (by decide) (by decide) e hI (by simp only [stage]; omega) (stage_rem (by decide) h.p)
  | 15, hA =>
    have hI := (rem (by decide) hA.p).1.2
    exact (bk_spec hR hp hpre hA hn).monoR fun st' ⟨g', h, hn', e, e72⟩ => .inr ⟨16, g', join h hn',
      dec_rem (by decide) (by decide) e hI (by simp only [stage, e72]; omega)
        (stage_rem (by decide) h.p)⟩
  | 16, hA =>
    have hI := (rem (by decide) hA.p).1.2
    exact (kp_spec hR hp hpre hA hn).monoR fun st' ⟨g', h, hn', e, e72⟩ => .inr ⟨17, g', join h hn',
      dec_rem (by decide) (by decide) e hI (by simp only [stage, e72]; omega)
        (stage_rem (by decide) h.p)⟩
  | 17, hA =>
    have hI := (rem (by decide) hA.p).1.2
    have hb := (rem (by decide) hA.p).2 (by decide)
    have hL := lenN_lt m0
    refine (kc_spec hR hp hpre hA hn).monoR fun st' h => .inr (h.elim
      (fun ⟨g', h, hn', e, e72⟩ => ⟨15, g', join h hn', ?_⟩)
      fun ⟨g', h, hn', e⟩ => ⟨18, g', join h hn', ?_⟩)
    · have h72 : (g' 72).toNat = (g 72).toNat + 136 := by
        rw [e72, BitVec.add_comm]; exact toNat_add_ofNat _ _ (by omega)
      exact dec_rem (by decide) (by decide) e hI (by simp only [stage, h72]; omega)
        (stage_rem (by decide) h.p)
    · exact dec_rem (by decide) (by decide) e hI (by simp only [stage]; omega)
        (stage_rem (by decide) h.p)
  | 18, hA =>
    have hI := (rem (by decide) hA.p).1.2
    exact (tm_spec hR hp hpre hA hn).monoR fun st' ⟨g', h, hn', e⟩ => .inr ⟨19, g', join h hn',
      dec_rem (by decide) (by decide) e hI (by simp only [stage]; omega) (stage_rem (by decide) h.p)⟩
  | 19, hA =>
    have hI := (rem (by decide) hA.p).1.2
    exact (cp_spec hR hp hpre hA hn).monoR fun st' ⟨g', h, hn', e⟩ => .inr ⟨20, g', join h hn',
      dec_rem (by decide) (by decide) e hI (by simp only [stage]; omega) (stage_rem (by decide) h.p)⟩
  | 20, hA =>
    have hI := (rem (by decide) hA.p).1.2
    exact (mp_spec hR hp hpre hA hn).monoR fun st' ⟨g', h, hn', e⟩ => .inr ⟨21, g', join h hn',
      dec_rem (by decide) (by decide) e hI (by simp only [stage]; omega) (stage_rem (by decide) h.p)⟩
  | 21, hA =>
    have hI := (rem (by decide) hA.p).1.2
    exact (pf_spec hR hp hpre hA hn).monoR fun st' ⟨g', h, hn', e⟩ => .inr ⟨22, g', join h hn',
      dec_rem (by decide) (by decide) e hI (by simp only [stage]; omega) (stage_rem (by decide) h.p)⟩
  | 22, hA =>
    have hI := (rem (by decide) hA.p).1.2
    exact (fd_spec hR hp hpre hA hn).monoR fun st' ⟨g', h, hn', e⟩ => .inr ⟨23, g', join h hn',
      dec_rem (by decide) (by decide) e hI (by simp only [stage]; omega) (stage_rem (by decide) h.p)⟩
  | 23, hA =>
    have hI := (rem (by decide) hA.p).1.2
    exact (do_spec hR hp hpre hA hn).monoR fun st' ⟨g', h, hn', e⟩ => .inr ⟨24, g', join h hn',
      dec_rem (by decide) (by decide) e hI (by simp only [stage]; omega) (stage_rem (by decide) h.p)⟩
  | j + 24, hA =>
    have hI := (rem (by omega) hA.p).1.2
    have hO := outLenN_lt m0
    exact (oi_spec hR hp hpre hA hn).monoR fun st' h => h.imp_right fun ⟨g', h, hn', e⟩ =>
      ⟨14, g', join h hn', dec_in_next (by omega)
        (by rw [e]; exact toNat_add_ofNat _ _ (by omega)) hI⟩

/-- **`hash_many_from_state_uninit`'s run under any `tr` it goes under** (`Run`): from its entry,
in a state `HashManyPre` describes, the machine returns as `HashManyPost` says. -/
theorem hash_many_run {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0) :
    Eventually tr (Done S m0) ⟨m0, Kraken.label! hashManySym⟩ := by
  rw [show Kraken.label! hashManySym = Host.addrOf (k + 0) from hp.label (j := 0) rfl, Nat.add_zero]
  refine (prologue_spec hR hp hpre).bindR fun st ⟨g, hA, hn⟩ =>
    (head_spec hR hp hpre hA hn).bindR fun st' h => ?_
  rcases h with ⟨g', h, hn'⟩ | ⟨g', h, hn'⟩
  · exact Cfg.spec2R node (fun _ => outH m0) (fact m0) (μ m0)
      (fun j g st hA => cut_step hR hp hpre j g st hA) (j := 0) (join h hn')
  · exact Cfg.spec2R node (fun _ => outH m0) (fact m0) (μ m0)
      (fun j g st hA => cut_step hR hp hpre j g st hA) (j := 13) (join h hn')

/-- **`hash_many_from_state_uninit` meets its contract**, given `keccak_f`'s and `memcpy`'s. -/
theorem hash_many_spec (hp : Placed code k) (hc : HashManyCallees S) : HashManySpec S :=
  fun _ hpre => hash_many_run ⟨fun _ _ h => Kraken.Effects.AllAcc.all h,
    fun m h => hc.1 m h.1, fun m h => hc.2 m ⟨h.1, h.2.1, h.2.2.1⟩⟩ hp hpre

/-- **`hash_many_from_state_uninit`'s contract, `keccak_f` placed**: from `memcpy`'s contract. -/
theorem hash_many_spec_placed (hp : Placed code k) {kf : Nat}
    (hpf : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf) (hmc : ProverAsm.Runtime.MemcpySpec S) :
    HashManySpec S :=
  hash_many_spec hp ⟨Scalar.keccakF_correct hpf, hmc⟩

/-- **`hash_many_from_state_uninit` meets its contract, its accesses confined**, `keccak_f` placed:
each step within `hashManyRd` and `hashManyWr`, a call of `keccak_f` its confined run
(`keccakF_specIn`), a call of `memcpy` one `LeafCallIn` step. -/
theorem hash_many_specIn (hp : Placed code k) {kf : Nat}
    (hpf : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf) : HashManySpecIn S :=
  fun _ hb _ hpre => hash_many_run ⟨fun _ _ h => .inl (step1Acc_iff.mp h),
    fun m ⟨h, hRd, hWr⟩ => (Scalar.keccakF_specIn hpf m h).of_imp fun _ _ h' =>
      .inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono hRd hWr (step1Acc_iff.mpr h'))),
    memcpy_specR hb⟩ hp hpre

end

end

#guard_axioms hash_many_spec
#guard_axioms hash_many_spec_placed
#guard_axioms hash_many_specIn

end ProverAsm.Keccak.X64.HashMany
