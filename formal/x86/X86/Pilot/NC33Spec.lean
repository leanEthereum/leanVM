module

public import X86.Pilot.NC33S2d

/-!
# `Lanes::fold`'s pool task: the contract

The steps joined: the loops over a coefficient index by induction on the turns left, a chunk's arm by its variant,
the chunks by `Sym.loop` on the chunks left.
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks

@[expose] public section

section
variable [Host]

/-- The callees' contracts. -/
structure Callees : Prop where
  row : Spec (Labels.label rowL) WhirRow.Pre WhirRow.Post
  row8 : Spec (Labels.label row8L) WhirRow8.Pre WhirRow8.Post
  xat : Spec (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Post
  xat8 : Spec (Labels.label xat8L) XmulXAt.Pre XmulXAt.Post
  mul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post
  mbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS
  red : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post

variable {k : Nat} (hp : Placed code k) (hc : Callees) {m : MachineData} (hpre : Pre m) {i : Nat}
include hp hpre

/-! ## The `F128` arm -/

include hc in
theorem xloop : ∀ d j, d = 7 - j → j ≤ 7 → ∀ st, P56 k m i j st → Eventually (step1 Host.exe) (P65 k m i 0) st := by
  intro d
  induction d with
  | zero =>
    intro j hd hj st hP
    obtain rfl : j = 7 := by omega
    exact sXL hp hpre st hP
  | succ d ih =>
    intro j hd hj st hP
    exact Eventually.bind (sX hp hc.xat hpre (by omega) st hP) fun st' h => ih (j + 1) (by omega) (by omega) st' h

include hc in
theorem loop1 : ∀ d j, d = 7 - j → j ≤ 7 → ∀ st, P65 k m i j st → Eventually (step1 Host.exe) (P88 k m i) st := by
  intro d
  induction d with
  | zero =>
    intro j hd hj st hP
    obtain rfl : j = 7 := by omega
    exact Eventually.bind (sAL hp hc.row hpre st hP) fun st' h =>
      h.elim (fun h => .done _ h) fun h => sBL hp hc.row hpre st' h
  | succ d ih =>
    intro j hd hj st hP
    exact Eventually.bind (sA hp hpre (by omega) st hP) fun st' h => h.elim
      (fun h => ih (j + 1) (by omega) (by omega) st' h)
      fun h => Eventually.bind (sB hp hpre (by omega) st' h) fun st'' h' => ih (j + 1) (by omega) (by omega) st'' h'

theorem loop2 : ∀ d j, d = 7 - j → j ≤ 7 → ∀ st, P130 k m i j st →
    Eventually (step1 Host.exe) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st := by
  intro d
  induction d with
  | zero =>
    intro j hd hj st hP
    obtain rfl : j = 7 := by omega
    exact Eventually.bind (sA2L hp hpre st hP) fun st' h =>
      h.elim (fun h => .done _ (.inl h)) fun h => h.elim (fun h => .done _ (.inr h)) fun h => sB2L hp hpre st' h
  | succ d ih =>
    intro j hd hj st hP
    exact Eventually.bind (sA2 hp hpre (by omega) st hP) fun st' h => h.elim
      (fun h => ih (j + 1) (by omega) (by omega) st' h)
      fun h => Eventually.bind (sB2 hp hpre (by omega) st' h) fun st'' h' => ih (j + 1) (by omega) (by omega) st'' h'

include hc in
/-- **A chunk over `F128`.** -/
theorem chunkF (st : MachineState) (hP : P47 k m i st) :
    Eventually (step1 Host.exe) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st :=
  Eventually.bind (s47 hp hc.xat hpre st hP) fun s1 h1 =>
  Eventually.bind (xloop hp hc hpre 7 0 rfl (by decide) s1 h1) fun s2 h2 =>
  Eventually.bind (loop1 hp hc hpre 7 0 rfl (by decide) s2 h2) fun s3 h3 =>
  Eventually.bind (s88 hp hc.mul hpre s3 h3) fun s4 h4 =>
  Eventually.bind (s95 hp hc.mul hpre s4 h4) fun s5 h5 =>
  Eventually.bind (s99 hp hc.red hpre s5 h5) fun s6 h6 =>
  Eventually.bind (s127 hp hpre s6 h6) fun s7 h7 => loop2 hp hpre 7 0 rfl (by decide) s7 h7

/-! ## The `F64` arm -/

include hc in
theorem yloop : ∀ d j, d = 7 - j → j ≤ 7 → ∀ st, P177 k m i j st → Eventually (step1 Host.exe) (P182 k m i 0) st := by
  intro d
  induction d with
  | zero =>
    intro j hd hj st hP
    obtain rfl : j = 7 := by omega
    exact sYL hp hpre st hP
  | succ d ih =>
    intro j hd hj st hP
    exact Eventually.bind (sY hp hc.xat8 hpre (by omega) st hP) fun st' h => ih (j + 1) (by omega) (by omega) st' h

include hc in
theorem loop3 : ∀ d j, d = 7 - j → j ≤ 7 → ∀ st, P182 k m i j st → Eventually (step1 Host.exe) (P201 k m i) st := by
  intro d
  induction d with
  | zero =>
    intro j hd hj st hP
    obtain rfl : j = 7 := by omega
    exact Eventually.bind (sA3L hp hc.row8 hpre st hP) fun st' h =>
      h.elim (fun h => .done _ h) fun h => sB3L hp hc.row8 hpre st' h
  | succ d ih =>
    intro j hd hj st hP
    exact Eventually.bind (sA3 hp hpre (by omega) st hP) fun st' h => h.elim
      (fun h => ih (j + 1) (by omega) (by omega) st' h)
      fun h => Eventually.bind (sB3 hp hpre (by omega) st' h) fun st'' h' => ih (j + 1) (by omega) (by omega) st'' h'

theorem loop4 : ∀ d j, d = 7 - j → j ≤ 7 → ∀ st, P245 k m i j st →
    Eventually (step1 Host.exe) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st := by
  intro d
  induction d with
  | zero =>
    intro j hd hj st hP
    obtain rfl : j = 7 := by omega
    exact Eventually.bind (sA4L hp hpre st hP) fun st' h =>
      h.elim (fun h => .done _ (.inl h)) fun h => h.elim (fun h => .done _ (.inr h)) fun h => sB4L hp hpre st' h
  | succ d ih =>
    intro j hd hj st hP
    exact Eventually.bind (sA4 hp hpre (by omega) st hP) fun st' h => h.elim
      (fun h => ih (j + 1) (by omega) (by omega) st' h)
      fun h => Eventually.bind (sB4 hp hpre (by omega) st' h) fun st'' h' => ih (j + 1) (by omega) (by omega) st'' h'

include hc in
/-- **A chunk over `F64`.** -/
theorem chunkS (st : MachineState) (hP : P169 k m i st) :
    Eventually (step1 Host.exe) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st :=
  Eventually.bind (s169 hp hc.xat8 hpre st hP) fun s1 h1 =>
  Eventually.bind (yloop hp hc hpre 7 0 rfl (by decide) s1 h1) fun s2 h2 =>
  Eventually.bind (loop3 hp hc hpre 7 0 rfl (by decide) s2 h2) fun s3 h3 =>
  Eventually.bind (s201 hp hc.mbu hpre s3 h3) fun s4 h4 =>
  Eventually.bind (s209 hp hc.mbu hpre s4 h4) fun s5 h5 =>
  Eventually.bind (s214 hp hc.red hpre s5 h5) fun s6 h6 =>
  Eventually.bind (s242 hp hpre s6 h6) fun s7 h7 => loop4 hp hpre 7 0 rfl (by decide) s7 h7

include hc in
/-- **A chunk**: its head, its arm. -/
theorem chunk (st : MachineState) (hH : H23 k m i st) :
    Eventually (step1 Host.exe) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st :=
  Eventually.bind (head hp hpre st hH) fun s1 h1 => h1.elim
    (fun h => Eventually.bind (armF hp hc.row hpre s1 h) fun s2 h2 => chunkF hp hc hpre s2 h2)
    fun h => Eventually.bind (armS hp hc.row8 hpre s1 h) fun s2 h2 => chunkS hp hc hpre s2 h2

end

/-- **The contract**: placed anywhere, the task writes each of its chunks `G + alpha F + beta X F`. -/
theorem spec [Host] {k : Nat} (hp : Placed code k) (hc : Callees) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with hH | hX
  · exact Sym.loop (Q := Ret m) (fun n st => ∃ i, n = eOf m - i ∧ H23 k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.bind (chunk hp hc hpre st hH) fun st' h => h.elim
        (fun hH' => .done _ (.inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩))
        fun hX => Eventually.mono (exit hp hpre st' hX) fun _ h => .inl h)
      ⟨sOf m, rfl, hH⟩
  · exact exit hp hpre st hX

end

end X86.Pilot.NC33Model
