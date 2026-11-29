module

public import X86.Pilot.NC4BodySteps11
public import X86.Pilot.NC4BodySteps8
public import X86.Pilot.NC4BodySteps9

/-!
# `skip::sums`' fold body (`New_call_4`), stage 2 joined: `block_sums`' loops

From 117 to the end of `block_sums`' loops (367): for each row `r` and step `z`, the five runs (`qloop`), the weights,
the mixed points' 130 turns (`tloop`), the rows holding the XOR of every step's products (`rowAcc`).
-/

namespace X86.Pilot.NC4BodyStage2

open X86.Sym X86.Code.F.New_call_4 X86.Pilot.NC4Model X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2
open X86.Pilot.NC4BodyModel3 X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyModel5 X86.Pilot.NC4BodyWalks2
open X86.Pilot.NC4BodySteps6 X86.Pilot.NC4BodySteps7 X86.Pilot.NC4BodySteps8 X86.Pilot.NC4BodySteps9
open X86.Pilot.NC4BodySteps10 X86.Pilot.NC4BodySteps11

@[expose] public section

/-- Block row `t`'s word `w` after the first `n` steps (row `n / 8`, step `n % 8`). -/
def rowAcc (m : MachineData) (j n : Nat) : Nat → Nat → BitVec 64 :=
  fun t w => if t < 130 then xs n (fun u => contribRow m j (u / 8) (u % 8) t w) else 0

theorem rowAcc_zero (m : MachineData) (j : Nat) : (fun _ _ => (0 : BitVec 64)) = rowAcc m j 0 := by
  funext t w
  unfold rowAcc xs
  split <;> rfl

theorem rowAcc_succ (m : MachineData) (j : Nat) {r z : Nat} (hz : z < 8) :
    rowMix m j r z (rowAcc m j (8 * r + z)) 130 = rowAcc m j (8 * r + z + 1) := by
  funext t w
  unfold rowMix rowAcc
  by_cases ht : t < 130
  · simp only [ht, ite_true]
    rw [show xs (8 * r + z + 1) (fun u => contribRow m j (u / 8) (u % 8) t w) =
      xs (8 * r + z) (fun u => contribRow m j (u / 8) (u % 8) t w) ^^^
        contribRow m j ((8 * r + z) / 8) ((8 * r + z) % 8) t w from rfl,
      show (8 * r + z) / 8 = r by omega, show (8 * r + z) % 8 = z by omega]
  · simp only [ht, ite_false]

section
variable [Host]

/-- **The five runs** of step `z` of row `r`. -/
theorem qloop {k : Nat} (hp : Placed code k) (her : Spec (Labels.label erL) EmbedRun.Pre EmbedRun.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) (hb : BP2 m) {i j r z : Nat} (ht : TP2 m j) {ra : Nat → Nat → BitVec 64}
    (st : MachineState) (hH : H144 k c m i j r z 0 ra st) : Eventually (step1 Host.exe) (H190 k c m i j r z ra) st :=
  Sym.loop (Q := H190 k c m i j r z ra) (fun n st => ∃ q, H144 k c m i j r z q ra st ∧ n = 5 - q)
    (fun _ st ⟨q, hQ, hn⟩ => Eventually.bind (qstep hp her hpre hb ht st hQ) fun st1 h1 =>
      Eventually.mono (pstep hp hpre st1 h1) fun _ h => h.elim
        (fun h' => .inr ⟨5 - (q + 1), by have := hQ.lq; have := h'.lq; omega, q + 1, h', rfl⟩) .inl)
    ⟨0, hH, rfl⟩

/-- **The mixed points' turns** up to the last. -/
theorem tloop {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb : BP4 m)
    {i j r z : Nat} {ra : Nat → Nat → BitVec 64} (st : MachineState) (hH : H254 k c m i j r z ra 0 st) :
    Eventually (step1 Host.exe) (H254 k c m i j r z ra 129) st :=
  Sym.loop (Q := H254 k c m i j r z ra 129) (fun n st => ∃ t < 129, H254 k c m i j r z ra t st ∧ n = 129 - t)
    (fun _ st ⟨t, ht, hT, hn⟩ => Eventually.mono (mstepA hp hpre hb st hT ht) fun st' h' => by
      by_cases h9 : t + 1 = 129
      · rw [h9] at h'
        exact .inl h'
      · exact .inr ⟨129 - (t + 1), by omega, t + 1, by omega, h', rfl⟩)
    ⟨0, by decide, hH, rfl⟩

/-- **A step** of `block_sums`' loops: its runs, weights and mixed points, on to the next step, row or the end. -/
theorem zstep {k : Nat} (hp : Placed code k) (her : Spec (Labels.label erL) EmbedRun.Pre EmbedRun.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {c : Cf} {m : MachineData} (hpre : Pre m)
    (hb2 : BP2 m) (hb3 : BP3 m) (hb4 : BP4 m) {i j r z : Nat} (ht : TP2 m j) (st : MachineState)
    (hH : H126 k c m i j r z (rowAcc m j (8 * r + z)) st) :
    Eventually (step1 Host.exe) (fun st' => (z < 7 ∧ H126 k c m i j r (z + 1) (rowAcc m j (8 * r + z + 1)) st') ∨
      (z = 7 ∧ r < 4 ∧ H120 k c m i j (r + 1) (rowAcc m j (8 * r + z + 1)) st') ∨
      (z = 7 ∧ r = 4 ∧ H367 k c m i j (rowAcc m j (8 * r + z + 1)) st')) st := by
  have hz := hH.lz
  rw [← rowAcc_succ m j hz]
  exact Eventually.bind (s126 hp hpre st hH) fun st1 h1 => Eventually.bind (qloop hp her hpre hb2 ht st1 h1)
    fun st2 h2 => Eventually.bind (wstep hp hmc hpre hb3 st2 h2) fun st3 h3 =>
      Eventually.bind (s251 hp hpre st3 h3) fun st4 h4 => Eventually.bind (tloop hp hpre hb4 st4 h4)
        fun st5 h5 => mstepB hp hpre hb4 st5 h5

/-- **`block_sums`' loops**: from 117 to 367, the rows holding every step's products. -/
theorem loops {k : Nat} (hp : Placed code k) (her : Spec (Labels.label erL) EmbedRun.Pre EmbedRun.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {c : Cf} {m : MachineData} (hpre : Pre m)
    (hb2 : BP2 m) (hb3 : BP3 m) (hb4 : BP4 m) {i j : Nat} (ht : TP2 m j) (st : MachineState)
    (hM : M117 k c m i j st) : Eventually (step1 Host.exe) (H367 k c m i j (rowAcc m j 40)) st := by
  refine Eventually.bind (s117 hp hpre st hM) fun st1 h1 => ?_
  rw [rowAcc_zero m j] at h1
  refine Eventually.bind (s120 hp hpre st1 h1) fun st2 h2 => ?_
  exact Sym.loop (Q := H367 k c m i j (rowAcc m j 40))
    (fun n st => ∃ r z, H126 k c m i j r z (rowAcc m j (8 * r + z)) st ∧ n = 40 - (8 * r + z))
    (fun _ st ⟨r, z, hH, hn⟩ => by
      have hr := hH.lr
      have hz := hH.lz
      refine Eventually.bind (zstep hp her hmc hpre hb2 hb3 hb4 ht st hH) fun st' h' => ?_
      rcases h' with ⟨hz7, h'⟩ | ⟨hz7, hr4, h'⟩ | ⟨hz7, hr4, h'⟩
      · exact .done _ (.inr ⟨40 - (8 * r + (z + 1)), by omega, r, z + 1, h', rfl⟩)
      · rw [show 8 * r + z + 1 = 8 * (r + 1) + 0 by omega] at h'
        exact Eventually.mono (s120 hp hpre st' h') fun st'' h'' =>
          .inr ⟨40 - (8 * (r + 1) + 0), by omega, r + 1, 0, h'', rfl⟩
      · subst hz7
        subst hr4
        exact .done _ (.inl h'))
    ⟨0, 0, h2, rfl⟩

end

end

end X86.Pilot.NC4BodyStage2
