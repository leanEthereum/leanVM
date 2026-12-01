module

public import X86.Pilot.GFrHi0
public import X86.Pilot.GFrTail3

/-!
# `grind_from` for nonzero bits: the contract

The least passing nonce `n0` at least `from` (`exists_least`); the setup (`setup1` to `setup4`); below ten bits the
batch loop (`Sym.loop` over `loTurn`, measure `n0 / 64 + 1 - b`), else the first window and the window loop
(`hiFirst1`, `hiFirst2`, `Sym.loop` over `hiTurn1`, `hiTurn2`, measure `n0 / 64 + 1 - w`); then the tail
(`tail1` to `tail3`).
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ProverTr X86.Pilot.GrindN X86.Code.F.Grind_from_836b3d50

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The least passing nonce at least `from`, below `2 ^ 64 - 1`. -/
theorem least {K D : Nat} {m : MachineData} (h : Pre K D m) :
    ∃ n0, IsNonce (tIn m) (bitsOf m) (frmOf m) n0 ∧ n0 + 1 < 2 ^ 64 := by
  obtain ⟨n, h1, h2, h3⟩ := h.ex
  obtain ⟨k0, ⟨hk1, hk2⟩, hk3⟩ := exists_least (fun j => frmOf m ≤ j ∧ passes (tIn m) (bitsOf m) j) n n
    (Nat.le_refl _) ⟨h1, h3⟩
  have hkn : k0 ≤ n := Classical.byContradiction fun hc => hk3 n (by omega) ⟨h1, h3⟩
  exact ⟨k0, ⟨hk1, by omega, hk2, fun j hj1 hj2 hp => hk3 j hj2 ⟨hj1, hp⟩⟩, by omega⟩

/-- **`grind_from`'s contract** for `0 < bits < 64`: placed anywhere, given its callees' contracts (`memcpy`,
`absorb`, `first_nonce`, `keccak_f`, and `fold_reduce`'s with an exact frame) and the task's label below `2 ^ 32`. -/
theorem spec {K D k : Nat} (hp : Placed code k) (hx : ExtFs)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hab : Spec (Labels.label absL) FsAbsorb.Pre FsAbsorb.Post)
    (hfn : Spec (Labels.label fnL) FirstNonce.Pre FirstNonce.Post)
    (hfr : Spec (Labels.label frL) (FoldReduce.Pre D) (FRPost D))
    (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post) :
    Spec (Host.addrOf k) (Pre K D) (GFPost K) := by
  intro m h
  obtain ⟨n0, hl, hn0⟩ := least h
  have hle : frmOf m / 64 ≤ n0 / 64 := Nat.div_le_div_right hl.1
  have tail : ∀ st, T76 K k m n0 st → Eventually stepX (Ret K m) st := fun st hT =>
    Eventually.bind (tail1 hp hab h hT) fun _ h1 => Eventually.bind (tail2 hp hkf h h1) fun _ h2 =>
      tail3 hp h hl h2
  have hiLoop : ∀ w st, HHead K k m n0 w st → st.data.regs.fsBase = m.regs.fsBase →
      Eventually stepX (T76 K k m n0) st := fun w st hH hf =>
    Sym.loop (I := fun n s => ∃ w', n = n0 / 64 + 1 - w' ∧ HHead K k m n0 w' s ∧
        s.data.regs.fsBase = m.regs.fsBase) (Q := T76 K k m n0)
      (fun _ _ ⟨w', hn, hH', hf'⟩ => Eventually.mono (eventually_fs hx (Eventually.bind
        (hiTurn1 hp hx hz hfr h hl hn0 hH' hf') fun _ hA => hiTurn2 hp hfn h hl hn0 hA)) fun _ ⟨h', hf2⟩ =>
        h'.elim (fun h2 => by
          have := hH'.le
          have hw := (win_tab ⟨bitsOf m, bits64 h⟩ hH'.b10).2.2.2.1
          simp only at hw
          exact .inr ⟨n0 / 64 + 1 - (w' + Wn (bitsOf m)), by omega, _, rfl, h2, hf2.trans hf'⟩) .inl) ⟨w, rfl, hH, hf⟩
  refine bindFs hx (setup1 hp hmc h) fun _ h1 f1 => bindFs hx (setup2 hp hab h h1) fun _ h2 f2 =>
    bindFs hx (setup3 hp hmc h h2) fun _ h3 f3 => bindFs hx (setup4 hp h hl h3) fun st4 h4 f4 => ?_
  have hf4 : st4.data.regs.fsBase = m.regs.fsBase := f4.trans (f3.trans (f2.trans f1))
  rcases h4 with hL | hF0
  · refine Eventually.bind (Sym.loop (I := fun n s => ∃ b, n = n0 / 64 + 1 - b ∧ LHead K k m n0 b s)
      (Q := T76 K k m n0) (fun _ _ ⟨b, hn, hH'⟩ => Eventually.mono (loTurn hp hfn h hl hn0 hH') fun _ h' =>
        h'.elim (fun h2 => by have := hH'.le; exact .inr ⟨n0 / 64 + 1 - (b + 1), by omega, _, rfl, h2⟩) .inl)
      ⟨_, rfl, hL⟩) tail
  · refine bindFs hx (hiFirst1 hz hfr h hl hn0 hF0 hf4) fun _ hA f5 => ?_
    refine bindFs hx (hiFirst2 hp hfn h hl hn0 hA) fun st5 h5 f6 => ?_
    rcases h5 with hH | hT
    · exact Eventually.bind (hiLoop _ _ hH (f6.trans (f5.trans hf4))) tail
    · exact tail _ hT

end

end

end X86.Pilot.GFr
