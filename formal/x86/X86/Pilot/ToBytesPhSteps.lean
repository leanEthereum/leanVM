module

public import X86.Pilot.ToBytesPhCuts2

/-!
# `write_phase`: the steps between its cuts, and the phase from them

`PSteps` states each straight-line step between the phase's cuts (a walk, at most a few calls); `phase_of_steps`
proves `Steps.phase` from them by the loops' measures, the inner loops first.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.ToBytesSort

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The phase's steps.** -/
structure PSteps (k : Nat) : Prop where
  ph0 : ∀ m, Pre m → ∀ p st, A102 k m p st → Eventually (stepX) (fun st' => ∃ c q, A131 k m p 0 c q st') st
  ins : ∀ m, Pre m → ∀ p i c q st, A131 k m p i c q st → Eventually (stepX)
    (fun st' => (∃ b s, A145 k m p i c q b s st') ∨ A156 k m p i c q st' ∨ A161 k m p i c q 0 st') st
  bs1 : ∀ m, Pre m → ∀ p i c q b s st, A145 k m p i c q b s st → Eventually (stepX)
    (fun st' => (∃ b' s', s' < s ∧ A145 k m p i c q b' s' st') ∨ A156 k m p i c q st') st
  fin1 : ∀ m, Pre m → ∀ p i c q st, A156 k m p i c q st → Eventually (stepX)
    (fun st' => (∃ pos, A161 k m p i c q pos st') ∨ A131 k m p (i + 1) c q st' ∨ A191 k m p c q st') st
  insert : ∀ m, Pre m → ∀ p i c q pos st, A161 k m p i c q pos st → Eventually (stepX)
    (fun st' => ∃ c' q', A131 k m p (i + 1) c' q' st' ∨ A191 k m p c' q' st') st
  z0 : ∀ m, Pre m → ∀ p c q st, A191 k m p c q st → Eventually (stepX)
    (fun st' => A203 k m p c q 0 st' ∨ A215 k m p c q st') st
  tw0 : ∀ m, Pre m → ∀ p c q j st, A203 k m p c q j st → Eventually (stepX)
    (fun st' => A203 k m p c q (j + 1) st' ∨ A215 k m p c q st') st
  z1 : ∀ m, Pre m → ∀ p c q st, A215 k m p c q st → Eventually (stepX)
    (fun st' => A223 k m p c q 0 st' ∨ A251 k m p c q st') st
  zo : ∀ m, Pre m → ∀ p c q t st, A223 k m p c q t st → Eventually (stepX)
    (fun st' => A234 k m p c q t 0 st' ∨ A223 k m p c q (t + 1) st' ∨ A251 k m p c q st') st
  zi : ∀ m, Pre m → ∀ p c q t j st, A234 k m p c q t j st → Eventually (stepX)
    (fun st' => A234 k m p c q t (j + 1) st' ∨ A223 k m p c q (t + 1) st' ∨ A251 k m p c q st') st
  s251 : ∀ m, Pre m → ∀ p c q st, A251 k m p c q st → Eventually (stepX) (A266 k m p c q 0) st
  idx : ∀ m, Pre m → ∀ p c q i st, A266 k m p c q i st → Eventually (stepX)
    (fun st' => A266 k m p c q (i + 1) st' ∨ A284 k m p c q st') st
  hdr : ∀ m, Pre m → ∀ p c q st, A284 k m p c q st → Eventually (stepX) (A314 k m p c q 0) st
  lo : ∀ m, Pre m → ∀ p c q j st, A314 k m p c q j st → Eventually (stepX)
    (fun st' => A328 k m p c q j (zerosOf m p) st' ∨ A314 k m p c q (j + 1) st' ∨ A343 k m p c q st') st
  li : ∀ m, Pre m → ∀ p c q j w st, A328 k m p c q j w st → Eventually (stepX)
    (fun st' => A328 k m p c q j (w + 1) st' ∨ A314 k m p c q (j + 1) st' ∨ A343 k m p c q st') st
  s343 : ∀ m, Pre m → ∀ p c q st, A343 k m p c q st → Eventually (stepX)
    (fun st' => A351 k m p c q 0 st' ∨ A501 k m p c q st') st
  lv : ∀ m, Pre m → ∀ p c q l st, A351 k m p c q l st → Eventually (stepX)
    (fun st' => ∃ nb, A382 k m p c q l nb 0 st') st
  col : ∀ m, Pre m → ∀ p c q l nb i st, A382 k m p c q l nb i st → Eventually (stepX)
    (fun st' => A382 k m p c q l nb (i + 1) st' ∨ A411 k m p c q l nb 0 st' ∨ A430 k m p c q l nb 0 st') st
  scan : ∀ m, Pre m → ∀ p c q l nb j st, A411 k m p c q l nb j st → Eventually (stepX)
    (fun st' => A411 k m p c q l nb (j + 1) st' ∨ (∃ r, A485 k m p c q l nb r st') ∨ A430 k m p c q l nb 0 st') st
  cmp : ∀ m, Pre m → ∀ p c q l nb r st, A485 k m p c q l nb r st → Eventually (stepX)
    (fun st' => A485 k m p c q l nb (r + 1) st' ∨ A430 k m p c q l nb 0 st') st
  nd : ∀ m, Pre m → ∀ p c q l nb t st, A430 k m p c q l nb t st → Eventually (stepX)
    (fun st' => (∃ b s, A442 k m p c q l nb t b s st') ∨ A453 k m p c q l nb t st') st
  bs2 : ∀ m, Pre m → ∀ p c q l nb t b s st, A442 k m p c q l nb t b s st → Eventually (stepX)
    (fun st' => (∃ b' s', s' < s ∧ A442 k m p c q l nb t b' s' st') ∨ A453 k m p c q l nb t st') st
  fin2 : ∀ m, Pre m → ∀ p c q l nb t st, A453 k m p c q l nb t st → Eventually (stepX)
    (fun st' => A430 k m p c q l nb (t + 1) st' ∨ A466 k m p c q l nb st') st
  s466 : ∀ m, Pre m → ∀ p c q l nb st, A466 k m p c q l nb st → Eventually (stepX)
    (fun st' => A351 k m p c q (l + 1) st' ∨ A501 k m p c q st') st
  s501 : ∀ m, Pre m → ∀ p c q st, A501 k m p c q st → Eventually (stepX)
    (fun st' => A102 k m (p + 1) st' ∨ A513 k m st') st

omit [AllocModel] in
/-- A loop whose turns raise a counter below a bound: its exit. -/
theorem upLoop {Q : MachineState → Prop} {I : Nat → MachineState → Prop} (bound : Nat)
    (hlt : ∀ j st, I j st → j < bound)
    (turn : ∀ j st, I j st → Eventually (stepX) (fun st' => I (j + 1) st' ∨ Q st') st) :
    ∀ j st, I j st → Eventually (stepX) Q st := by
  intro j st h
  refine loop (fun N st => ∃ j, N = bound - j ∧ I j st) (fun N st ⟨j, hN, hA⟩ => ?_) ⟨j, rfl, h⟩
  refine Eventually.mono (turn j st hA) fun st' h' => ?_
  rcases h' with h' | h'
  · have := hlt j st hA
    have := hlt (j + 1) st' h'
    exact .inr ⟨bound - (j + 1), by omega, j + 1, rfl, h'⟩
  · exact .inl h'

omit [AllocModel] in
/-- A loop whose turns shrink a size: its exit. -/
theorem downLoop {Q : MachineState → Prop} {I : Nat → MachineState → Prop}
    (turn : ∀ s st, I s st → Eventually (stepX) (fun st' => (∃ s', s' < s ∧ I s' st') ∨ Q st') st) :
    ∀ s st, I s st → Eventually (stepX) Q st := by
  intro s st h
  refine loop I (fun N st hA => ?_) h
  refine Eventually.mono (turn N st hA) fun st' h' => ?_
  rcases h' with ⟨s', hs, h'⟩ | h'
  · exact .inr ⟨s', hs, h'⟩
  · exact .inl h'

/-- **The phase from its steps.** -/
theorem phase_of_steps {k : Nat} (hs : PSteps k) (m : MachineData) (hpre : Pre m) (p : Nat) (st : MachineState)
    (h : A102 k m p st) : Eventually (stepX) (fun st' => A102 k m (p + 1) st' ∨ A513 k m st') st := by
  -- The insertion.
  have hB1 : ∀ i c q b s st, A145 k m p i c q b s st → Eventually (stepX) (A156 k m p i c q) st :=
    fun i c q b s st h => downLoop (I := fun s st => ∃ b, A145 k m p i c q b s st)
      (fun s st ⟨b, h⟩ => Eventually.mono (hs.bs1 m hpre p i c q b s st h) fun st' h' => h'.elim
        (fun ⟨b', s', hs', h'⟩ => .inl ⟨s', hs', b', h'⟩) .inr) s st ⟨b, h⟩
  have hIns : ∀ i c q st, A131 k m p i c q st → Eventually (stepX) (fun st' => ∃ c q, A191 k m p c q st') st := by
    intro i c q st h
    refine upLoop (I := fun i st => ∃ c q, A131 k m p i c q st) (phN m p) (fun i st ⟨_, _, h⟩ => h.hi)
      (fun i st ⟨c, q, h⟩ => ?_) i st ⟨c, q, h⟩
    have h161 : ∀ pos st, A161 k m p i c q pos st → Eventually (stepX)
        (fun st' => (∃ c q, A131 k m p (i + 1) c q st') ∨ ∃ c q, A191 k m p c q st') st :=
      fun pos st h => Eventually.mono (hs.insert m hpre p i c q pos st h) fun st' ⟨c', q', h'⟩ =>
        h'.elim (fun h' => .inl ⟨c', q', h'⟩) fun h' => .inr ⟨c', q', h'⟩
    have h156 : ∀ st, A156 k m p i c q st → Eventually (stepX)
        (fun st' => (∃ c q, A131 k m p (i + 1) c q st') ∨ ∃ c q, A191 k m p c q st') st :=
      fun st h => Eventually.bind (hs.fin1 m hpre p i c q st h) fun st' h' => by
        rcases h' with ⟨pos, h'⟩ | h' | h'
        · exact h161 pos st' h'
        · exact .done _ (.inl ⟨c, q, h'⟩)
        · exact .done _ (.inr ⟨c, q, h'⟩)
    refine Eventually.bind (hs.ins m hpre p i c q st h) fun st' h' => ?_
    rcases h' with ⟨b, s, h'⟩ | h' | h'
    · exact Eventually.bind (hB1 i c q b s st' h') h156
    · exact h156 st' h'
    · exact h161 0 st' h'
  -- The zeros.
  have hTw : ∀ c q j st, A203 k m p c q j st → Eventually (stepX) (A215 k m p c q) st :=
    fun c q => upLoop (path m p (dAt m p 0)).leaf.length (fun _ _ h => h.hj) fun j st h => hs.tw0 m hpre p c q j st h
  have hZi : ∀ c q t j st, A234 k m p c q t j st →
      Eventually (stepX) (fun st' => A223 k m p c q (t + 1) st' ∨ A251 k m p c q st') st :=
    fun c q t => upLoop (path m p (dAt m p (t + 1))).leaf.length (fun _ _ h => h.hj) fun j st h =>
      Eventually.mono (hs.zi m hpre p c q t j st h) fun st' h' => h'.elim .inl fun h' => .inr h'
  have hZo : ∀ c q t st, A223 k m p c q t st → Eventually (stepX) (A251 k m p c q) st :=
    fun c q => upLoop (dN m p) (fun _ _ h => by have := h.ht; omega) fun t st h =>
      Eventually.bind (hs.zo m hpre p c q t st h) fun st' h' => by
        rcases h' with h' | h' | h'
        · exact hZi c q t 0 st' h'
        · exact .done _ (.inl h')
        · exact .done _ (.inr h')
  have hZ : ∀ c q st, A191 k m p c q st → Eventually (stepX) (A251 k m p c q) st := fun c q st h =>
    Eventually.bind (hs.z0 m hpre p c q st h) fun st1 h1 =>
      Eventually.bind (h1.elim (hTw c q 0 st1) (fun h => .done _ h)) fun st2 h2 =>
        Eventually.bind (hs.z1 m hpre p c q st2 h2) fun st3 h3 => h3.elim (hZo c q 0 st3) (fun h => .done _ h)
  -- The positions and the leaves.
  have hIdx : ∀ c q i st, A266 k m p c q i st → Eventually (stepX) (A284 k m p c q) st :=
    fun c q => upLoop (phN m p) (fun _ _ h => h.hi) fun i st h => hs.idx m hpre p c q i st h
  have hLi : ∀ c q j w st, A328 k m p c q j w st →
      Eventually (stepX) (fun st' => A314 k m p c q (j + 1) st' ∨ A343 k m p c q st') st :=
    fun c q j => upLoop (path m p (dAt m p j)).leaf.length (fun _ _ h => h.hw) fun w st h =>
      Eventually.mono (hs.li m hpre p c q j w st h) fun st' h' => h'.elim .inl fun h' => .inr h'
  have hLo : ∀ c q j st, A314 k m p c q j st → Eventually (stepX) (A343 k m p c q) st :=
    fun c q => upLoop (dN m p) (fun _ _ h => h.hj) fun j st h =>
      Eventually.bind (hs.lo m hpre p c q j st h) fun st' h' => by
        rcases h' with h' | h' | h'
        · exact hLi c q j _ st' h'
        · exact .done _ (.inl h')
        · exact .done _ (.inr h')
  -- The levels.
  have hCol : ∀ c q l nb i st, A382 k m p c q l nb i st →
      Eventually (stepX) (fun st' => A411 k m p c q l nb 0 st' ∨ A430 k m p c q l nb 0 st') st :=
    fun c q l nb => upLoop (dN m p) (fun _ _ h => h.hi) fun i st h =>
      Eventually.mono (hs.col m hpre p c q l nb i st h) fun st' h' => h'.elim .inl fun h' => .inr h'
  have hCmp : ∀ c q l nb r st, A485 k m p c q l nb r st → Eventually (stepX) (A430 k m p c q l nb 0) st :=
    fun c q l nb => upLoop (dN m p) (fun _ _ h => h.hr) fun r st h => hs.cmp m hpre p c q l nb r st h
  have hScan : ∀ c q l nb j st, A411 k m p c q l nb j st → Eventually (stepX) (A430 k m p c q l nb 0) st :=
    fun c q l nb => upLoop (dN m p) (fun _ _ h => by have := h.hj; omega) fun j st h =>
      Eventually.bind (hs.scan m hpre p c q l nb j st h) fun st' h' => by
        rcases h' with h' | ⟨r, h'⟩ | h'
        · exact .done _ (.inl h')
        · exact Eventually.mono (hCmp c q l nb r st' h') fun _ h => .inr h
        · exact .done _ (.inr h')
  have hB2 : ∀ c q l nb t b s st, A442 k m p c q l nb t b s st → Eventually (stepX) (A453 k m p c q l nb t) st :=
    fun c q l nb t b s st h => downLoop (I := fun s st => ∃ b, A442 k m p c q l nb t b s st)
      (fun s st ⟨b, h⟩ => Eventually.mono (hs.bs2 m hpre p c q l nb t b s st h) fun st' h' => h'.elim
        (fun ⟨b', s', hs', h'⟩ => .inl ⟨s', hs', b', h'⟩) .inr) s st ⟨b, h⟩
  have hNd : ∀ c q l nb t st, A430 k m p c q l nb t st → Eventually (stepX) (A466 k m p c q l nb) st :=
    fun c q l nb => upLoop (nodesOf m p l).length (fun _ _ h => h.ht) fun t st h =>
      Eventually.bind (hs.nd m hpre p c q l nb t st h) fun st' h' => by
        refine Eventually.bind (h'.elim (fun ⟨b, s, h'⟩ => hB2 c q l nb t b s st' h') (fun h => .done _ h))
          fun st'' h'' => hs.fin2 m hpre p c q l nb t st'' h''
  have hLv : ∀ c q l st, A351 k m p c q l st → Eventually (stepX) (A501 k m p c q) st :=
    fun c q => upLoop (heightOf m p) (fun _ _ h => h.hl) fun l st h =>
      Eventually.bind (hs.lv m hpre p c q l st h) fun st1 ⟨nb, h1⟩ =>
        Eventually.bind (hCol c q l nb 0 st1 h1) fun st2 h2 =>
          Eventually.bind (h2.elim (hScan c q l nb 0 st2) (fun h => .done _ h)) fun st3 h3 =>
            Eventually.bind (hNd c q l nb 0 st3 h3) fun st4 h4 => hs.s466 m hpre p c q l nb st4 h4
  -- The phase.
  refine Eventually.bind (hs.ph0 m hpre p st h) fun st1 ⟨c0, q0, h1⟩ => ?_
  refine Eventually.bind (hIns 0 c0 q0 st1 h1) fun st2 ⟨c, q, h2⟩ => ?_
  refine Eventually.bind (hZ c q st2 h2) fun st3 h3 => ?_
  refine Eventually.bind (hs.s251 m hpre p c q st3 h3) fun st4 h4 => ?_
  refine Eventually.bind (hIdx c q 0 st4 h4) fun st5 h5 => ?_
  refine Eventually.bind (hs.hdr m hpre p c q st5 h5) fun st6 h6 => ?_
  refine Eventually.bind (hLo c q 0 st6 h6) fun st7 h7 => ?_
  refine Eventually.bind (hs.s343 m hpre p c q st7 h7) fun st8 h8 => ?_
  refine Eventually.bind (h8.elim (hLv c q 0 st8) (fun h => .done _ h)) fun st9 h9 => ?_
  exact hs.s501 m hpre p c q st9 h9

end

end

end X86.Pilot.ToBytes
