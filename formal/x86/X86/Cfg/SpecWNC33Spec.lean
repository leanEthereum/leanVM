module

public import X86.Pilot.NC33Spec
public import X86.Cfg.SpecWNC33S2

/-!
# `Lanes::fold`'s pool task, every step's writes confined: the contract

`spec`'s joins over `wstep (Wt m)`, the callees' contracts confined (`CalleesW`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks

@[expose] public section

section
variable [XHostV]

/-- The callees' confined contracts. -/
structure CalleesW : Prop where
  row : SpecW (Labels.label rowL) WhirRow.Pre WhirRow.Wt WhirRow.Post
  row8 : SpecW (Labels.label row8L) WhirRow8.Pre WhirRow8.Wt WhirRow8.Post
  xat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post
  xat8 : SpecW (Labels.label xat8L) XmulXAt.Pre XmulXAt.Wt XmulXAt.Post
  mul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post
  mbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS
  red : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post

section
variable {k : Nat} (hp : Placed code k) (hc : CalleesW) {m : MachineData} (hpre : Pre m) {i : Nat}
include hp hpre

include hc in
theorem xloopW : ∀ d j, d = 7 - j → j ≤ 7 → ∀ st, P56 k m i j st → Eventually (wstep (Wt m)) (P65 k m i 0) st := by
  intro d
  induction d with
  | zero =>
    intro j hd hj st hP
    obtain rfl : j = 7 := by omega
    exact sXLW hp hpre st hP
  | succ d ih =>
    intro j hd hj st hP
    exact Eventually.bindW (sXW hp hc.xat hpre (by omega) st hP) fun st' h => ih (j + 1) (by omega) (by omega) st' h

include hc in
theorem loop1W : ∀ d j, d = 7 - j → j ≤ 7 → ∀ st, P65 k m i j st → Eventually (wstep (Wt m)) (P88 k m i) st := by
  intro d
  induction d with
  | zero =>
    intro j hd hj st hP
    obtain rfl : j = 7 := by omega
    exact Eventually.bindW (sALW hp hc.row hpre st hP) fun st' h =>
      h.elim (fun h => .done _ h) fun h => sBLW hp hc.row hpre st' h
  | succ d ih =>
    intro j hd hj st hP
    exact Eventually.bindW (sAW hp hpre (by omega) st hP) fun st' h => h.elim
      (fun h => ih (j + 1) (by omega) (by omega) st' h)
      fun h => Eventually.bindW (sBW hp hpre (by omega) st' h) fun st'' h' => ih (j + 1) (by omega) (by omega) st'' h'

theorem loop2W : ∀ d j, d = 7 - j → j ≤ 7 → ∀ st, P130 k m i j st →
    Eventually (wstep (Wt m)) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st := by
  intro d
  induction d with
  | zero =>
    intro j hd hj st hP
    obtain rfl : j = 7 := by omega
    exact Eventually.bindW (sA2LW hp hpre st hP) fun st' h =>
      h.elim (fun h => .done _ (.inl h)) fun h => h.elim (fun h => .done _ (.inr h)) fun h => sB2LW hp hpre st' h
  | succ d ih =>
    intro j hd hj st hP
    exact Eventually.bindW (sA2W hp hpre (by omega) st hP) fun st' h => h.elim
      (fun h => ih (j + 1) (by omega) (by omega) st' h)
      fun h => Eventually.bindW (sB2W hp hpre (by omega) st' h) fun st'' h' => ih (j + 1) (by omega) (by omega) st'' h'

include hc in
/-- **A chunk over `F128`.** -/
theorem chunkFW (st : MachineState) (hP : P47 k m i st) :
    Eventually (wstep (Wt m)) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st :=
  Eventually.bindW (s47W hp hc.xat hpre st hP) fun s1 h1 =>
  Eventually.bindW (xloopW hp hc hpre 7 0 rfl (by decide) s1 h1) fun s2 h2 =>
  Eventually.bindW (loop1W hp hc hpre 7 0 rfl (by decide) s2 h2) fun s3 h3 =>
  Eventually.bindW (s88W hp hc.mul hpre s3 h3) fun s4 h4 =>
  Eventually.bindW (s95W hp hc.mul hpre s4 h4) fun s5 h5 =>
  Eventually.bindW (s99W hp hc.red hpre s5 h5) fun s6 h6 =>
  Eventually.bindW (s127W hp hpre s6 h6) fun s7 h7 => loop2W hp hpre 7 0 rfl (by decide) s7 h7

/-! ## The `F64` arm -/

include hc in
theorem yloopW : ∀ d j, d = 7 - j → j ≤ 7 → ∀ st, P177 k m i j st → Eventually (wstep (Wt m)) (P182 k m i 0) st := by
  intro d
  induction d with
  | zero =>
    intro j hd hj st hP
    obtain rfl : j = 7 := by omega
    exact sYLW hp hpre st hP
  | succ d ih =>
    intro j hd hj st hP
    exact Eventually.bindW (sYW hp hc.xat8 hpre (by omega) st hP) fun st' h => ih (j + 1) (by omega) (by omega) st' h

include hc in
theorem loop3W : ∀ d j, d = 7 - j → j ≤ 7 → ∀ st, P182 k m i j st → Eventually (wstep (Wt m)) (P201 k m i) st := by
  intro d
  induction d with
  | zero =>
    intro j hd hj st hP
    obtain rfl : j = 7 := by omega
    exact Eventually.bindW (sA3LW hp hc.row8 hpre st hP) fun st' h =>
      h.elim (fun h => .done _ h) fun h => sB3LW hp hc.row8 hpre st' h
  | succ d ih =>
    intro j hd hj st hP
    exact Eventually.bindW (sA3W hp hpre (by omega) st hP) fun st' h => h.elim
      (fun h => ih (j + 1) (by omega) (by omega) st' h)
      fun h => Eventually.bindW (sB3W hp hpre (by omega) st' h) fun st'' h' => ih (j + 1) (by omega) (by omega) st'' h'

theorem loop4W : ∀ d j, d = 7 - j → j ≤ 7 → ∀ st, P245 k m i j st →
    Eventually (wstep (Wt m)) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st := by
  intro d
  induction d with
  | zero =>
    intro j hd hj st hP
    obtain rfl : j = 7 := by omega
    exact Eventually.bindW (sA4LW hp hpre st hP) fun st' h =>
      h.elim (fun h => .done _ (.inl h)) fun h => h.elim (fun h => .done _ (.inr h)) fun h => sB4LW hp hpre st' h
  | succ d ih =>
    intro j hd hj st hP
    exact Eventually.bindW (sA4W hp hpre (by omega) st hP) fun st' h => h.elim
      (fun h => ih (j + 1) (by omega) (by omega) st' h)
      fun h => Eventually.bindW (sB4W hp hpre (by omega) st' h) fun st'' h' => ih (j + 1) (by omega) (by omega) st'' h'

include hc in
/-- **A chunk over `F64`.** -/
theorem chunkSW (st : MachineState) (hP : P169 k m i st) :
    Eventually (wstep (Wt m)) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st :=
  Eventually.bindW (s169W hp hc.xat8 hpre st hP) fun s1 h1 =>
  Eventually.bindW (yloopW hp hc hpre 7 0 rfl (by decide) s1 h1) fun s2 h2 =>
  Eventually.bindW (loop3W hp hc hpre 7 0 rfl (by decide) s2 h2) fun s3 h3 =>
  Eventually.bindW (s201W hp hc.mbu hpre s3 h3) fun s4 h4 =>
  Eventually.bindW (s209W hp hc.mbu hpre s4 h4) fun s5 h5 =>
  Eventually.bindW (s214W hp hc.red hpre s5 h5) fun s6 h6 =>
  Eventually.bindW (s242W hp hpre s6 h6) fun s7 h7 => loop4W hp hpre 7 0 rfl (by decide) s7 h7

include hc in
/-- **A chunk**: its head, its arm. -/
theorem chunkW (st : MachineState) (hH : H23 k m i st) :
    Eventually (wstep (Wt m)) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st :=
  Eventually.bindW (headW hp hpre st hH) fun s1 h1 => h1.elim
    (fun h => Eventually.bindW (armFW hp hc.row hpre s1 h) fun s2 h2 => chunkFW hp hc hpre s2 h2)
    fun h => Eventually.bindW (armSW hp hc.row8 hpre s1 h) fun s2 h2 => chunkSW hp hc hpre s2 h2

end

/-- **The contract**: placed anywhere, the task writes each of its chunks `G + alpha F + beta X F`, every
step writing only the task's chunks and its stack. -/
theorem specW {k : Nat} (hp : Placed code k) (hc : CalleesW) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => ?_
  rcases h with hH | hX
  · exact Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (fun n st => ∃ i, n = eOf m - i ∧ H23 k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.bindW (chunkW hp hc hpre st hH) fun st' h => h.elim
        (fun hH' => .done _ (.inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩))
        fun hX => Eventually.monoW (exitW hp hpre st' hX) fun _ h => .inl h)
      ⟨sOf m, rfl, hH⟩
  · exact exitW hp hpre st hX

end

end

end X86.Pilot.NC33Model
