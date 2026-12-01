module

public import X86.Cfg.SpecWNC5A
public import X86.Cfg.SpecWNC5B

/-!
# `keccak_gkr::open::slices`' pool task (`New_call_5`), every step's writes confined: the contract

The pilot's loops and contract over \`wstep (Wt m)\`, the callees' confined contracts (\`CalleesW\`).
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_a0181791 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- The callees' contracts. -/
structure CalleesW : Prop where
  mc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post
  t64 : SpecW (Labels.label t64L) Transpose64.Pre Transpose64.Wt Transpose64.Post

variable {k : Nat} (hp : Placed code k) (hc : CalleesW) {m : MachineData} (hpre : Pre m)
include hp hpre

include hc in
theorem gloopW {j c i : Nat} : ∀ d t, d = 63 - t → t ≤ 63 → ∀ st, P111 k m j c i t st →
    Eventually (wstep (Wt m)) (P123 k m j c i) st := by
  intro d
  induction d with
  | zero =>
    intro t hd ht st hP
    obtain rfl : t = 63 := by omega
    exact Eventually.bindW (sALW hp hc.mc hpre st hP) fun st' h =>
      h.elim (fun h => sBLW hp hc.mc hpre st' h) fun h => .done _ h
  | succ d ih =>
    intro t hd ht st hP
    exact Eventually.bindW (sAW hp hpre (by omega) st hP) fun st' h => h.elim
      (fun h => ih (t + 1) (by omega) (by omega) st' h)
      fun h => Eventually.bindW (sBW hp hpre (by omega) st' h) fun st'' h' => ih (t + 1) (by omega) (by omega) st'' h'

theorem rloopW {j c i : Nat} : ∀ d r, d = 63 - r → r ≤ 63 → ∀ st, P143 k m j c i r st →
    Eventually (wstep (Wt m)) (P90 k m j c i) st := by
  intro d
  induction d with
  | zero =>
    intro r hd hr st hP
    exact Eventually.bindW (sRW hp hpre st hP) fun st' h =>
      h.elim (fun h => absurd h.hr (by omega)) fun h => .done _ h
  | succ d ih =>
    intro r hd hr st hP
    exact Eventually.bindW (sRW hp hpre st hP) fun st' h =>
      h.elim (fun h => ih (r + 1) (by omega) (by omega) st' h) fun h => .done _ h

include hc in
/-- **An instance**: its words gathered, copied, transposed, copied, folded into its output. -/
theorem instW {j c i : Nat} (st : MachineState) (hP : P96 k m j c i st) :
    Eventually (wstep (Wt m)) (P90 k m j c i) st :=
  Eventually.bindW (s96W hp hpre st hP) fun s1 h1 =>
  Eventually.bindW (gloopW hp hc hpre 63 0 rfl (by decide) s1 h1) fun s2 h2 =>
  Eventually.bindW (s123W hp hc.t64 hpre s2 h2) fun s3 h3 =>
  Eventually.bindW (s125W hp hc.mc hpre s3 h3) fun s4 h4 =>
  Eventually.bindW (s130W hp hpre s4 h4) fun s5 h5 => rloopW hp hpre 63 0 rfl (by decide) s5 h5

include hc in
/-- **A fold chunk**: its instances. -/
theorem chunkW {j c : Nat} (st : MachineState) (hP : P83 k m j c st) :
    Eventually (wstep (Wt m)) (fun st' => P83 k m j (c + 1) st' ∨ P30 k m j st') st :=
  Eventually.bindW (s83W hp hpre st hP) fun s1 h1 =>
    Sym.loop (tr := wstep (Wt m)) (Q := fun st' => P83 k m j (c + 1) st' ∨ P30 k m j st') (fun n st => ∃ i, n = 16 - i
        ∧ P96 k m j c i st)
      (fun _ st ⟨i, hn, hI⟩ => Eventually.bindW (instW hp hc hpre st hI) fun st' h =>
        Eventually.monoW (s90W hp hpre st' h) fun st'' h' => h'.elim
          (fun h' => .inr ⟨16 - (i + 1), by have := hI.inn.hi; omega, i + 1, rfl, h'⟩) fun h' => .inl h')
      ⟨0, rfl, h1⟩

include hc in
/-- **A slot**: its fold chunks, to its latch. -/
theorem slotW {j : Nat} (st : MachineState) (hH : H37 k m j st) : Eventually (wstep (Wt m)) (P30 k m j) st :=
  Eventually.bindW (s37W hp hpre st hH) fun s1 h1 => h1.elim
    (fun h => Sym.loop (tr := wstep (Wt m)) (Q := P30 k m j) (fun n st => ∃ c, n = fN m - c ∧ P83 k m j c st)
      (fun _ st ⟨c, hn, hP⟩ => Eventually.monoW (chunkW hp hc hpre st hP) fun st' h' => h'.elim
        (fun h' => .inr ⟨fN m - (c + 1), by have := hP.hc; omega, c + 1, rfl, h'⟩) fun h' => .inl h')
      ⟨0, rfl, h⟩)
    fun h => .done _ h

end

/-- **The contract**: placed anywhere, the task adds to every value of its slots the folds of its gathered and
transposed words. -/
theorem specW [XHostV] {k : Nat} (hp : Placed code k) (hc : CalleesW) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => ?_
  rcases h with hH | hX
  · refine Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (fun n st => ∃ j, n = eOf m - j ∧ H37 k m j st)
      (fun _ st ⟨j, hn, hH⟩ => Eventually.bindW (slotW hp hc hpre st hH) fun st' h =>
        Eventually.bindW (s30W hp hpre st' h) fun st'' h' => h'.elim
          (fun h' => .done _ (.inr ⟨eOf m - (j + 1), by have := hH.lt; omega, j + 1, rfl, h'⟩))
          fun hX => Eventually.monoW (exitW hp hpre st'' hX) fun _ h => .inl h)
      ⟨sOf m, rfl, hH⟩
  · exact exitW hp hpre st hX

end

end X86.Pilot.NC5Model
