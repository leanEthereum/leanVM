module

public import X86.Pilot.NC35FinDefs

/-!
# `Terms::project`'s pool task (`New_call_35`): `finish` from its steps

`FinishOk` from the steps between `finish`'s cuts (`NC35FinDefs`): the claims' loops (`cloop`, `ploop`), the
reductions (`jloop`), the transposition's loops (`xloop`, `nloop`), the row loop (`wloop`), a ring (`ring`), the rings'
loop (`bloop`).
-/

namespace X86.Pilot.NC35FinTask

open X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35FinDefs

@[expose] public section

variable [AllocModel] [Host]

/-- The steps, together. -/
structure Steps (k : Nat) : Prop where
  s600 : S600 k
  s612 : S612 k
  s633 : S633 k
  s649 : S649 k
  s702 : S702 k
  s724 : S724 k
  s735 : S735 k
  s760 : S760 k
  s775 : S775 k
  s782 : S782 k
  s809 : S809 k
  s818 : S818 k
  s835 : S835 k

variable {k : Nat} (hs : Steps k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc}
  {rc rp : BitVec 64}
include hs hpre hP

/-- **A pattern's claims**: from claim `i`'s head to the next pattern's head or the claims' end. -/
theorem cloop {p i : Nat} (st : MachineState) (h : C649 k m t d0 A rc rp p i st) :
    Eventually (step1 Host.exe) (fun st' => C633 k m t d0 A rc rp (p + 1) st' ∨ C702 k m t d0 A rc rp st') st :=
  Sym.loop (fun n st => ∃ i, n = pcN m p - i ∧ C649 k m t d0 A rc rp p i st)
    (fun _ st ⟨i, hn, h⟩ => Eventually.mono (hs.s649 m hpre hP t d0 A rc rp p i st h) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := h.ilt; have := h'.ilt; omega, i + 1, rfl, h'⟩) .inl)
    ⟨i, rfl, h⟩

/-- **The claims**: from pattern `p`'s head to the claims' end. -/
theorem ploop {p : Nat} (st : MachineState) (h : C633 k m t d0 A rc rp p st) :
    Eventually (step1 Host.exe) (C702 k m t d0 A rc rp) st :=
  Sym.loop (fun n st => ∃ p, n = paN m - p ∧ C633 k m t d0 A rc rp p st)
    (fun _ st ⟨p, hn, h⟩ => Eventually.bind (hs.s633 m hpre hP t d0 A rc rp p st h) fun st' h' => by
      have hp := h.lt
      rcases h' with h' | h' | h'
      · exact Eventually.mono (cloop hs hpre hP st' h') fun st'' h'' =>
          h''.elim (fun h'' => .inr ⟨_, by have := h''.lt; omega, p + 1, rfl, h''⟩) .inl
      · exact .done _ (.inr ⟨_, by have := h'.lt; omega, p + 1, rfl, h'⟩)
      · exact .done _ (.inl h'))
    ⟨p, rfl, h⟩

/-- **The reductions**: from sum `j`'s head to the slices' copy. -/
theorem jloop {b j : Nat} (st : MachineState) (h : C735 k m t d0 A rc rp b j st) :
    Eventually (step1 Host.exe) (C760 k m t d0 A rc rp b) st :=
  Sym.loop (fun n st => ∃ j, n = 8 - j ∧ C735 k m t d0 A rc rp b j st)
    (fun _ st ⟨j, hn, h⟩ => Eventually.mono (hs.s735 m hpre hP t d0 A rc rp b j st h) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := h.jlt; have := h'.jlt; omega, j + 1, rfl, h'⟩) .inl)
    ⟨j, rfl, h⟩

/-- **A slice's bits**: from the inner head to the next slice's head or the table's copy. -/
theorem xloop {b n : Nat} {lo hi : BitVec 64} (st : MachineState) (h : C782 k m t d0 A rc rp b n lo hi st) :
    Eventually (step1 Host.exe) (fun st' => C775 k m t d0 A rc rp b (n + 1) st' ∨ C809 k m t d0 A rc rp b st') st :=
  Sym.loop (fun v st => ∃ lo hi, v = hi.toNat * 2 ^ 64 + lo.toNat ∧ C782 k m t d0 A rc rp b n lo hi st)
    (fun _ st ⟨lo, hi, hv, h⟩ => Eventually.mono (hs.s782 m hpre hP t d0 A rc rp b n lo hi st h) fun st' h' => by
      rcases h' with ⟨lo', hi', hlt, h'⟩ | h' | h'
      · exact .inr ⟨_, by rw [hv]; exact hlt, lo', hi', rfl, h'⟩
      · exact .inl (.inl h')
      · exact .inl (.inr h'))
    ⟨lo, hi, rfl, h⟩

/-- **The transposition**: from slice `n`'s head to the table's copy. -/
theorem nloop {b n : Nat} (st : MachineState) (h : C775 k m t d0 A rc rp b n st) :
    Eventually (step1 Host.exe) (C809 k m t d0 A rc rp b) st :=
  Sym.loop (fun v st => ∃ n, v = 64 - n ∧ C775 k m t d0 A rc rp b n st)
    (fun _ st ⟨n, hv, h⟩ => Eventually.bind (hs.s775 m hpre hP t d0 A rc rp b n st h) fun st' h' => by
      have hn := h.nlt
      rcases h' with ⟨lo, hi, h'⟩ | h' | h'
      · exact Eventually.mono (xloop hs hpre hP st' h') fun st'' h'' =>
          h''.elim (fun h'' => .inr ⟨_, by have := h''.nlt; omega, n + 1, rfl, h''⟩) .inl
      · exact .done _ (.inr ⟨_, by have := h'.nlt; omega, n + 1, rfl, h'⟩)
      · exact .done _ (.inl h'))
    ⟨n, rfl, h⟩

/-- **The ring's row loop**: from term `w`'s head to the next ring's head or the row's end. -/
theorem wloop {b w : Nat} (st : MachineState) (h : C818 k m t d0 A rc rp b w st) :
    Eventually (step1 Host.exe) (fun st' => C724 k m t d0 A rc rp (b + 1) st' ∨ C835 k m t d0 A rc rp st') st :=
  Sym.loop (fun v st => ∃ w, v = 129 - w ∧ C818 k m t d0 A rc rp b w st)
    (fun _ st ⟨w, hv, h⟩ => Eventually.mono (hs.s818 m hpre hP t d0 A rc rp b w st h) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := h.wlt; have := h'.wlt; omega, w + 1, rfl, h'⟩) .inl)
    ⟨w, rfl, h⟩

/-- **A ring**: from its head to the next ring's head or the row's end. -/
theorem ring {b : Nat} (st : MachineState) (h : C724 k m t d0 A rc rp b st) :
    Eventually (step1 Host.exe) (fun st' => C724 k m t d0 A rc rp (b + 1) st' ∨ C835 k m t d0 A rc rp st') st :=
  Eventually.bind (hs.s724 m hpre hP t d0 A rc rp b st h) fun st1 h1 =>
    Eventually.bind (jloop hs hpre hP st1 h1) fun st2 h2 =>
      Eventually.bind (hs.s760 m hpre hP t d0 A rc rp b st2 h2) fun st3 h3 =>
        Eventually.bind (nloop hs hpre hP st3 h3) fun st4 h4 =>
          Eventually.bind (hs.s809 m hpre hP t d0 A rc rp b st4 h4) fun st5 h5 => by
            rcases h5 with h5 | h5 | h5
            · exact wloop hs hpre hP st5 h5
            · exact .done _ (.inl h5)
            · exact .done _ (.inr h5)

/-- **The rings**: from ring `b`'s head to the row's end. -/
theorem bloop {b : Nat} (st : MachineState) (h : C724 k m t d0 A rc rp b st) :
    Eventually (step1 Host.exe) (C835 k m t d0 A rc rp) st :=
  Sym.loop (fun v st => ∃ b, v = rgN m - b ∧ C724 k m t d0 A rc rp b st)
    (fun _ st ⟨b, hv, h⟩ => Eventually.mono (ring hs hpre hP st h) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := h.lt; have := h'.lt; omega, b + 1, rfl, h'⟩) .inl)
    ⟨b, rfl, h⟩

omit hpre hP in
/-- **`finish` and the frees**, from the steps. -/
theorem finishOk : FinishOk k := fun m hpre hP t d0 A st h =>
  Eventually.bind (hs.s600 m hpre hP t d0 A st h) fun st1 ⟨rc, rp, h1⟩ =>
    Eventually.bind (hs.s612 m hpre hP t d0 A rc rp st1 h1) fun st2 h2 =>
      Eventually.bind (h2.elim (ploop hs hpre hP st2) (fun h2 => .done _ h2)) fun st3 h3 =>
        Eventually.bind (hs.s702 m hpre hP t d0 A rc rp st3 h3) fun st4 h4 =>
          Eventually.bind (h4.elim (bloop hs hpre hP st4) (fun h4 => .done _ h4)) fun st5 h5 =>
            hs.s835 m hpre hP t d0 A rc rp st5 h5

end

end X86.Pilot.NC35FinTask
