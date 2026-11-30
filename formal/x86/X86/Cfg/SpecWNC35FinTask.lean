module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinTask

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35FinTask`

`cloop`, `ploop`, `jloop`, `xloop`, `nloop`, `wloop`, `ring`, `bloop`, `finishOk` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35FinTask

open X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35FinDefs
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- The steps, together. -/
structure StepsW (k : Nat) : Prop where
  s600 : S600W k
  s612 : S612W k
  s633 : S633W k
  s649 : S649W k
  s702 : S702W k
  s724 : S724W k
  s735 : S735W k
  s760 : S760W k
  s775 : S775W k
  s782 : S782W k
  s809 : S809W k
  s818 : S818W k
  s835 : S835W k

variable {k : Nat} (hs : StepsW k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc}
  {rc rp : BitVec 64}
include hs hpre hP

/-- **A pattern's claims**: from claim `i`'s head to the next pattern's head or the claims' end. -/
theorem cloopW {p i : Nat} (st : MachineState) (h : C649 k m t d0 A rc rp p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C633 k m t d0 A rc rp (p + 1) st' ∨ C702 k m t d0 A
        rc rp st') st :=
  Sym.loop (fun n st => ∃ i, n = pcN m p - i ∧ C649 k m t d0 A rc rp p i st)
    (fun _ st ⟨i, hn, h⟩ => Eventually.monoWX (hs.s649 m hpre hP t d0 A rc rp p i st h) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := h.ilt; have := h'.ilt; omega, i + 1, rfl, h'⟩) .inl)
    ⟨i, rfl, h⟩

/-- **The claims**: from pattern `p`'s head to the claims' end. -/
theorem ploopW {p : Nat} (st : MachineState) (h : C633 k m t d0 A rc rp p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (C702 k m t d0 A rc rp) st :=
  Sym.loop (fun n st => ∃ p, n = paN m - p ∧ C633 k m t d0 A rc rp p st)
    (fun _ st ⟨p, hn, h⟩ => Eventually.bindWX (hs.s633 m hpre hP t d0 A rc rp p st h) fun st' h' => by
      have hp := h.lt
      rcases h' with h' | h' | h'
      · exact Eventually.monoWX (cloopW hs hpre hP st' h') fun st'' h'' =>
          h''.elim (fun h'' => .inr ⟨_, by have := h''.lt; omega, p + 1, rfl, h''⟩) .inl
      · exact .done _ (.inr ⟨_, by have := h'.lt; omega, p + 1, rfl, h'⟩)
      · exact .done _ (.inl h'))
    ⟨p, rfl, h⟩

/-- **The reductions**: from sum `j`'s head to the slices' copy. -/
theorem jloopW {b j : Nat} (st : MachineState) (h : C735 k m t d0 A rc rp b j st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (C760 k m t d0 A rc rp b) st :=
  Sym.loop (fun n st => ∃ j, n = 8 - j ∧ C735 k m t d0 A rc rp b j st)
    (fun _ st ⟨j, hn, h⟩ => Eventually.monoWX (hs.s735 m hpre hP t d0 A rc rp b j st h) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := h.jlt; have := h'.jlt; omega, j + 1, rfl, h'⟩) .inl)
    ⟨j, rfl, h⟩

/-- **A slice's bits**: from the inner head to the next slice's head or the table's copy. -/
theorem xloopW {b n : Nat} {lo hi : BitVec 64} (st : MachineState) (h : C782 k m t d0 A rc rp b n lo hi st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C775 k m t d0 A rc rp b (n + 1) st' ∨ C809 k m t d0 A
        rc rp b st') st :=
  Sym.loop (fun v st => ∃ lo hi, v = hi.toNat * 2 ^ 64 + lo.toNat ∧ C782 k m t d0 A rc rp b n lo hi st)
    (fun _ st ⟨lo, hi, hv, h⟩ => Eventually.monoWX (hs.s782 m hpre hP t d0 A rc rp b n lo hi st h) fun st' h' => by
      rcases h' with ⟨lo', hi', hlt, h'⟩ | h' | h'
      · exact .inr ⟨_, by rw [hv]; exact hlt, lo', hi', rfl, h'⟩
      · exact .inl (.inl h')
      · exact .inl (.inr h'))
    ⟨lo, hi, rfl, h⟩

/-- **The transposition**: from slice `n`'s head to the table's copy. -/
theorem nloopW {b n : Nat} (st : MachineState) (h : C775 k m t d0 A rc rp b n st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (C809 k m t d0 A rc rp b) st :=
  Sym.loop (fun v st => ∃ n, v = 64 - n ∧ C775 k m t d0 A rc rp b n st)
    (fun _ st ⟨n, hv, h⟩ => Eventually.bindWX (hs.s775 m hpre hP t d0 A rc rp b n st h) fun st' h' => by
      have hn := h.nlt
      rcases h' with ⟨lo, hi, h'⟩ | h' | h'
      · exact Eventually.monoWX (xloopW hs hpre hP st' h') fun st'' h'' =>
          h''.elim (fun h'' => .inr ⟨_, by have := h''.nlt; omega, n + 1, rfl, h''⟩) .inl
      · exact .done _ (.inr ⟨_, by have := h'.nlt; omega, n + 1, rfl, h'⟩)
      · exact .done _ (.inl h'))
    ⟨n, rfl, h⟩

/-- **The ring's row loop**: from term `w`'s head to the next ring's head or the row's end. -/
theorem wloopW {b w : Nat} (st : MachineState) (h : C818 k m t d0 A rc rp b w st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C724 k m t d0 A rc rp (b + 1) st' ∨ C835 k m t d0 A
        rc rp st') st :=
  Sym.loop (fun v st => ∃ w, v = 129 - w ∧ C818 k m t d0 A rc rp b w st)
    (fun _ st ⟨w, hv, h⟩ => Eventually.monoWX (hs.s818 m hpre hP t d0 A rc rp b w st h) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := h.wlt; have := h'.wlt; omega, w + 1, rfl, h'⟩) .inl)
    ⟨w, rfl, h⟩

/-- **A ring**: from its head to the next ring's head or the row's end. -/
theorem ringW {b : Nat} (st : MachineState) (h : C724 k m t d0 A rc rp b st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C724 k m t d0 A rc rp (b + 1) st' ∨ C835 k m t d0 A
        rc rp st') st :=
  Eventually.bindWX (hs.s724 m hpre hP t d0 A rc rp b st h) fun st1 h1 =>
    Eventually.bindWX (jloopW hs hpre hP st1 h1) fun st2 h2 =>
      Eventually.bindWX (hs.s760 m hpre hP t d0 A rc rp b st2 h2) fun st3 h3 =>
        Eventually.bindWX (nloopW hs hpre hP st3 h3) fun st4 h4 =>
          Eventually.bindWX (hs.s809 m hpre hP t d0 A rc rp b st4 h4) fun st5 h5 => by
            rcases h5 with h5 | h5 | h5
            · exact wloopW hs hpre hP st5 h5
            · exact .done _ (.inl h5)
            · exact .done _ (.inr h5)

/-- **The rings**: from ring `b`'s head to the row's end. -/
theorem bloopW {b : Nat} (st : MachineState) (h : C724 k m t d0 A rc rp b st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (C835 k m t d0 A rc rp) st :=
  Sym.loop (fun v st => ∃ b, v = rgN m - b ∧ C724 k m t d0 A rc rp b st)
    (fun _ st ⟨b, hv, h⟩ => Eventually.monoWX (ringW hs hpre hP st h) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := h.lt; have := h'.lt; omega, b + 1, rfl, h'⟩) .inl)
    ⟨b, rfl, h⟩

omit hpre hP in
/-- **`finish` and the frees**, from the steps. -/
theorem finishOkW : FinishOkW k := fun m hpre hP t d0 A st h =>
  Eventually.bindWX (hs.s600 m hpre hP t d0 A st h) fun st1 ⟨rc, rp, h1⟩ =>
    Eventually.bindWX (hs.s612 m hpre hP t d0 A rc rp st1 h1) fun st2 h2 =>
      Eventually.bindWX (h2.elim (ploopW hs hpre hP st2) (fun h2 => .done _ h2)) fun st3 h3 =>
        Eventually.bindWX (hs.s702 m hpre hP t d0 A rc rp st3 h3) fun st4 h4 =>
          Eventually.bindWX (h4.elim (bloopW hs hpre hP st4) (fun h4 => .done _ h4)) fun st5 h5 =>
            hs.s835 m hpre hP t d0 A rc rp st5 h5

end

end X86.Pilot.NC35FinTask

end
