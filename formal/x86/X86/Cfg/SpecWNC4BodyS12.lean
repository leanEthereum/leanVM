module

public import X86.Cfg.SpecWNC4Body3
public import X86.Pilot.NC4BodyStage2

/-!
# `skip::sums`' fold body, every step's writes confined: the first loops joined
-/

namespace X86.Pilot.NC4BodyStage1

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4BodyModel
open X86.Pilot.NC4BodyWalks1 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps4 X86.Pilot.NC4BodySteps5

@[expose] public section

section
variable [XHostV]

/-- **Stage 1**: from task `j`'s head to 117. -/
theorem toM117W {k : Nat} (hp : Placed code k)
  (hls : SpecW (Labels.label lsL) LayerState.Pre LayerState.Wt LayerState.Post)
    (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post) {c : Cf} {m : MachineData} (hpre : Pre m)
    (hb : BP1 m) {i j : Nat} (ht : TP m j) (st : MachineState) (hT : T48 k c m i j st) :
    Eventually (X86.wstep (Wt m)) (M117 k c m i j) st :=
  Eventually.bindW (zstep0W hp hpre st hT) fun st1 h1 =>
    Eventually.bindW
      (Sym.loop (tr := wstep (Wt m)) (Q := V81 k c m i j) (fun n st => ∃ t, Z61 k c m i j t st ∧ n = 130 - t)
      (fun _ st ⟨t, hZ, hn⟩ => Eventually.monoW (zturnW hp hpre st hZ) fun _ h => h.elim
        (fun hZ' => .inr ⟨130 - (t + 1), by have := hZ.lt; have := hZ'.lt; omega, t + 1, hZ', rfl⟩) .inl)
      ⟨0, h1, rfl⟩) fun st2 h2 =>
      Eventually.bindW (vstepW hp hls hpre hb ht st2 h2) fun st3 h3 => lstepW hp hms hpre hb st3 h3

end

end

end X86.Pilot.NC4BodyStage1

namespace X86.Pilot.NC4BodyStage2

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Model X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2
open X86.Pilot.NC4BodyModel3 X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyModel5 X86.Pilot.NC4BodyWalks2
open X86.Pilot.NC4BodySteps6 X86.Pilot.NC4BodySteps7 X86.Pilot.NC4BodySteps8 X86.Pilot.NC4BodySteps9
open X86.Pilot.NC4BodySteps10 X86.Pilot.NC4BodySteps11

@[expose] public section

section
variable [XHostV]

/-- **The five runs** of step `z` of row `r`. -/
theorem qloopW {k : Nat} (hp : Placed code k) (her : SpecW (Labels.label erL) EmbedRun.Pre EmbedRun.Wt EmbedRun.Post)
  {c : Cf}
    {m : MachineData} (hpre : Pre m) (hb : BP2 m) {i j r z : Nat} (ht : TP2 m j) {ra : Nat → Nat → BitVec 64}
    (st : MachineState) (hH : H144 k c m i j r z 0 ra st) : Eventually (X86.wstep (Wt m)) (H190 k c m i j r z ra) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := H190 k c m i j r z ra) (fun n st => ∃ q, H144 k c m i j r z q ra st ∧ n = 5 - q)
    (fun _ st ⟨q, hQ, hn⟩ => Eventually.bindW (qstepW hp her hpre hb ht st hQ) fun st1 h1 =>
      Eventually.monoW (pstepW hp hpre st1 h1) fun _ h => h.elim
        (fun h' => .inr ⟨5 - (q + 1), by have := hQ.lq; have := h'.lq; omega, q + 1, h', rfl⟩) .inl)
    ⟨0, hH, rfl⟩

/-- **The mixed points' turns** up to the last. -/
theorem tloopW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb : BP4 m)
    {i j r z : Nat} {ra : Nat → Nat → BitVec 64} (st : MachineState) (hH : H254 k c m i j r z ra 0 st) :
    Eventually (X86.wstep (Wt m)) (H254 k c m i j r z ra 129) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := H254 k c m i j r z ra 129)
    (fun n st => ∃ t < 129, H254 k c m i j r z ra t st ∧ n = 129 - t)
    (fun _ st ⟨t, ht, hT, hn⟩ => Eventually.monoW (mstepAW hp hpre hb st hT ht) fun st' h' => by
      by_cases h9 : t + 1 = 129
      · rw [h9] at h'
        exact .inl h'
      · exact .inr ⟨129 - (t + 1), by omega, t + 1, by omega, h', rfl⟩)
    ⟨0, by decide, hH, rfl⟩

/-- **A step** of `block_sums`' loops: its runs, weights and mixed points, on to the next step, row or the end. -/
theorem zstepW {k : Nat} (hp : Placed code k) (her : SpecW (Labels.label erL) EmbedRun.Pre EmbedRun.Wt EmbedRun.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {c : Cf} {m : MachineData} (hpre : Pre m)
    (hb2 : BP2 m) (hb3 : BP3 m) (hb4 : BP4 m) {i j r z : Nat} (ht : TP2 m j) (st : MachineState)
    (hH : H126 k c m i j r z (rowAcc m j (8 * r + z)) st) :
    Eventually (X86.wstep (Wt m)) (fun st' => (z < 7 ∧ H126 k c m i j r (z + 1) (rowAcc m j (8 * r + z + 1)) st') ∨
      (z = 7 ∧ r < 4 ∧ H120 k c m i j (r + 1) (rowAcc m j (8 * r + z + 1)) st') ∨
      (z = 7 ∧ r = 4 ∧ H367 k c m i j (rowAcc m j (8 * r + z + 1)) st')) st := by
  have hz := hH.lz
  rw [← rowAcc_succ m j hz]
  exact Eventually.bindW (s126W hp hpre st hH) fun st1 h1 => Eventually.bindW (qloopW hp her hpre hb2 ht st1 h1)
    fun st2 h2 => Eventually.bindW (wstepW hp hmc hpre hb3 st2 h2) fun st3 h3 =>
      Eventually.bindW (s251W hp hpre st3 h3) fun st4 h4 => Eventually.bindW (tloopW hp hpre hb4 st4 h4)
        fun st5 h5 => mstepBW hp hpre hb4 st5 h5

/-- **`block_sums`' loops**: from 117 to 367, the rows holding every step's products. -/
theorem loopsW {k : Nat} (hp : Placed code k) (her : SpecW (Labels.label erL) EmbedRun.Pre EmbedRun.Wt EmbedRun.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {c : Cf} {m : MachineData} (hpre : Pre m)
    (hb2 : BP2 m) (hb3 : BP3 m) (hb4 : BP4 m) {i j : Nat} (ht : TP2 m j) (st : MachineState)
    (hM : M117 k c m i j st) : Eventually (X86.wstep (Wt m)) (H367 k c m i j (rowAcc m j 40)) st := by
  refine Eventually.bindW (s117W hp hpre st hM) fun st1 h1 => ?_
  rw [rowAcc_zero m j] at h1
  refine Eventually.bindW (s120W hp hpre st1 h1) fun st2 h2 => ?_
  exact Sym.loop (tr := wstep (Wt m)) (Q := H367 k c m i j (rowAcc m j 40))
    (fun n st => ∃ r z, H126 k c m i j r z (rowAcc m j (8 * r + z)) st ∧ n = 40 - (8 * r + z))
    (fun _ st ⟨r, z, hH, hn⟩ => by
      have hr := hH.lr
      have hz := hH.lz
      refine Eventually.bindW (zstepW hp her hmc hpre hb2 hb3 hb4 ht st hH) fun st' h' => ?_
      rcases h' with ⟨hz7, h'⟩ | ⟨hz7, hr4, h'⟩ | ⟨hz7, hr4, h'⟩
      · exact .done _ (.inr ⟨40 - (8 * r + (z + 1)), by omega, r, z + 1, h', rfl⟩)
      · rw [show 8 * r + z + 1 = 8 * (r + 1) + 0 by omega] at h'
        exact Eventually.monoW (s120W hp hpre st' h') fun st'' h'' =>
          .inr ⟨40 - (8 * (r + 1) + 0), by omega, r + 1, 0, h'', rfl⟩
      · subst hz7
        subst hr4
        exact .done _ (.inl h'))
    ⟨0, 0, h2, rfl⟩

end

end

end X86.Pilot.NC4BodyStage2
