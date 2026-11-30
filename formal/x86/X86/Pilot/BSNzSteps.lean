module

public import X86.Pilot.BSNzDefs

/-!
# `deferred::bytecode_sums`: the nonzero point's branch, its steps and their composition

One step per walk and callee between the cuts of `BSNzDefs` (`NzSteps`); `nonzeroOk_of` composes them into
`NonzeroOk`, the XOR loop (`xorLoop`), the blocks loop (`blocksLoop`) and the result loop (`resLoop`) by `Sym.loop`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Deferred_bytecode_sums

@[expose] public section

variable [AllocModel] [XHost] (k D : Nat)

/-- The common hypotheses of a step. -/
def Hyp : Prop := Placed code k ∧ Calls D

/-- **`eq_table_serial(point[10..])`** (22 to 38). -/
def Nz22 : Prop := Hyp k D → ∀ m, Pre D m → ∀ st, N22 k m st → Eventually stepX (fun st' => ∃ e, A38 k D m e st') st

/-- **`from_iter`, the weights** (38 to 50). -/
def Nz38 : Prop := Hyp k D → ∀ m, Pre D m → ∀ e st, A38 k D m e st →
  Eventually stepX (fun st' => ∃ w, A50 k D m e w st') st

/-- **`free` of the eq block** (50 to 54), or the division if it has no block (68). -/
def Nz50 : Prop := Hyp k D → ∀ m, Pre D m → ∀ e w st, A50 k D m e w st →
  Eventually stepX (fun st' => A54 k D m w st' ∨ D68 k D m w st') st

/-- **To the division** (54 to 68). -/
def Nz54 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w st, A54 k D m w st → Eventually stepX (D68 k D m w) st

/-- **The division, the closures, `__rust_alloc` of the blocks' slots** (68 to 88). -/
def Nz68 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w st, D68 k D m w st →
  Eventually stepX (fun st' => ∃ bb, A88 k D m w bb st') st

/-- **`dispatch` of `New_call_15`** (88 to 104). -/
def Nz88 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w bb st, A88 k D m w bb st →
  Eventually stepX (fun st' => ∃ sp, A104 k D m w bb sp st') st

/-- **`from_elem(1024)`, the accumulator** (104 to 110). -/
def Nz104 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w bb sp st, A104 k D m w bb sp st →
  Eventually stepX (fun st' => ∃ a, A110 k D m w bb sp a st') st

/-- **To the blocks loop** (110 to 113). -/
def Nz110 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w bb sp a st, A110 k D m w bb sp a st →
  Eventually stepX (L113 k D m w bb sp a 0) st

/-- **A block's head** (113 to 123). -/
def Nz113 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w bb sp a b st, L113 k D m w bb sp a b st →
  Eventually stepX (I123 k D m w bb sp a b 0) st

/-- **A slot's XOR** (123 to 123), or the block's last, then `free(sp b)` (137). -/
def Nz123 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w bb sp a b t st, I123 k D m w bb sp a b t st →
  Eventually stepX (fun st' => I123 k D m w bb sp a b (t + 1) st' ∨ A137 k D m w bb sp a b st') st

/-- **The next block** (137 to 113), or the last, then `free(bb)` (143). -/
def Nz137 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w bb sp a b st, A137 k D m w bb sp a b st →
  Eventually stepX (fun st' => L113 k D m w bb sp a (b + 1) st' ∨ A143 k D m w a st') st

/-- **`__rust_alloc` of the result** (143 to 150). -/
def Nz143 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w a st, A143 k D m w a st →
  Eventually stepX (fun st' => ∃ r, A150 k D m w a r st') st

/-- **`reserve(1024)`** (150 to 200). -/
def Nz150 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w a r st, A150 k D m w a r st → Eventually stepX (A200 k D m w a r) st

/-- **To the result loop** (200 to 217). -/
def Nz200 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w a r st, A200 k D m w a r st →
  Eventually stepX (L217 k D m w a r 0) st

/-- **`try_map`, element `t`** (217 to 221). -/
def Nz217 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w a r t st, L217 k D m w a r t st →
  Eventually stepX (A221 k D m w a r t) st

/-- **The element's store** (221 to 217), or the last, then `free(a)` (235). -/
def Nz221 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w a r t st, A221 k D m w a r t st →
  Eventually stepX (fun st' => L217 k D m w a r (t + 1) st' ∨ A235 k D m w r st') st

/-- **`out` written, `free` of the weights block** (235 to 244). -/
def Nz235 : Prop := Hyp k D → ∀ m, Pre D m → ∀ w r st, A235 k D m w r st → Eventually stepX (A244 k D m r) st

/-- **The return** (244). -/
def Nz244 : Prop := Hyp k D → ∀ m, Pre D m → ∀ r st, A244 k D m r st → Eventually stepX (Done D m) st

/-- **The nonzero branch's steps.** -/
structure NzSteps : Prop where
  s22 : Nz22 k D
  s38 : Nz38 k D
  s50 : Nz50 k D
  s54 : Nz54 k D
  s68 : Nz68 k D
  s88 : Nz88 k D
  s104 : Nz104 k D
  s110 : Nz110 k D
  s113 : Nz113 k D
  s123 : Nz123 k D
  s137 : Nz137 k D
  s143 : Nz143 k D
  s150 : Nz150 k D
  s200 : Nz200 k D
  s217 : Nz217 k D
  s221 : Nz221 k D
  s235 : Nz235 k D
  s244 : Nz244 k D

variable {k D}

/-- **The XOR loop**: from slot `t` of block `b`, to the block's `free`. -/
theorem xorLoop (hs : NzSteps k D) (hh : Hyp k D) {m : MachineData} (hpre : Pre D m) {w bb a : BitVec 64}
    {sp : Nat → BitVec 64} {b t : Nat} {st : MachineState} (h : I123 k D m w bb sp a b t st) :
    Eventually stepX (A137 k D m w bb sp a b) st :=
  Sym.loop (Q := A137 k D m w bb sp a b) (fun n st => ∃ t, n = 1024 - t ∧ I123 k D m w bb sp a b t st)
    (fun _ st ⟨t, hn, ht⟩ => Eventually.mono (hs.s123 hh m hpre w bb sp a b t st ht) fun _ h' =>
      h'.elim (fun h' => .inr ⟨_, by have := ht.tl; have := h'.tl; omega, t + 1, rfl, h'⟩) .inl) ⟨t, rfl, h⟩

/-- **The blocks loop**: from block `b`'s head, to `free(bb)`'s return. -/
theorem blocksLoop (hs : NzSteps k D) (hh : Hyp k D) {m : MachineData} (hpre : Pre D m) {w bb a : BitVec 64}
    {sp : Nat → BitVec 64} {b : Nat} {st : MachineState} (h : L113 k D m w bb sp a b st) :
    Eventually stepX (A143 k D m w a) st :=
  Sym.loop (Q := A143 k D m w a) (fun n st => ∃ b, n = nB m - b ∧ L113 k D m w bb sp a b st)
    (fun _ st ⟨b, hn, hb⟩ => Eventually.bind (hs.s113 hh m hpre w bb sp a b st hb) fun st1 h1 =>
      Eventually.bind (xorLoop hs hh hpre h1) fun st2 h2 =>
        Eventually.mono (hs.s137 hh m hpre w bb sp a b st2 h2) fun _ h' =>
          h'.elim (fun h' => .inr ⟨_, by have := hb.lt; have := h'.lt; omega, b + 1, rfl, h'⟩) .inl) ⟨b, rfl, h⟩

/-- **The result loop**: from element `t`, to `free(a)`'s return. -/
theorem resLoop (hs : NzSteps k D) (hh : Hyp k D) {m : MachineData} (hpre : Pre D m) {w a r : BitVec 64} {t : Nat}
    {st : MachineState} (h : L217 k D m w a r t st) : Eventually stepX (A235 k D m w r) st :=
  Sym.loop (Q := A235 k D m w r) (fun n st => ∃ t, n = 1024 - t ∧ L217 k D m w a r t st)
    (fun _ st ⟨t, hn, ht⟩ => Eventually.bind (hs.s217 hh m hpre w a r t st ht) fun st1 h1 =>
      Eventually.mono (hs.s221 hh m hpre w a r t st1 h1) fun _ h' =>
        h'.elim (fun h' => .inr ⟨_, by have := ht.lt; have := h'.lt; omega, t + 1, rfl, h'⟩) .inl) ⟨t, rfl, h⟩

/-- **The nonzero branch from its steps.** -/
theorem nonzeroOk_of (hs : NzSteps k D) : NonzeroOk k D := fun hp hc m hpre st h => by
  have hh : Hyp k D := ⟨hp, hc⟩
  refine Eventually.bind (hs.s22 hh m hpre st h) fun st1 ⟨e, h1⟩ => ?_
  refine Eventually.bind (hs.s38 hh m hpre e st1 h1) fun st2 ⟨w, h2⟩ => ?_
  refine Eventually.bind (hs.s50 hh m hpre e w st2 h2) fun st3 h3 => ?_
  refine Eventually.bind (h3.elim (hs.s54 hh m hpre w st3) fun h => .done _ h) fun st4 h4 => ?_
  refine Eventually.bind (hs.s68 hh m hpre w st4 h4) fun st5 ⟨bb, h5⟩ => ?_
  refine Eventually.bind (hs.s88 hh m hpre w bb st5 h5) fun st6 ⟨sp, h6⟩ => ?_
  refine Eventually.bind (hs.s104 hh m hpre w bb sp st6 h6) fun st7 ⟨a, h7⟩ => ?_
  refine Eventually.bind (hs.s110 hh m hpre w bb sp a st7 h7) fun st8 h8 => ?_
  refine Eventually.bind (blocksLoop hs hh hpre h8) fun st9 h9 => ?_
  refine Eventually.bind (hs.s143 hh m hpre w a st9 h9) fun st10 ⟨r, h10⟩ => ?_
  refine Eventually.bind (hs.s150 hh m hpre w a r st10 h10) fun st11 h11 => ?_
  refine Eventually.bind (hs.s200 hh m hpre w a r st11 h11) fun st12 h12 => ?_
  refine Eventually.bind (resLoop hs hh hpre h12) fun st13 h13 => ?_
  exact Eventually.bind (hs.s235 hh m hpre w r st13 h13) fun st14 h14 => hs.s244 hh m hpre r st14 h14

end

end X86.Pilot.BS
