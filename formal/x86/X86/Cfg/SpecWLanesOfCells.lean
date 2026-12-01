module

public import X86.Pilot.LanesOfCells
public import X86.Cfg.SpecWKit

/-!
# `keccak::lanes_of_cells`, every step's writes confined: the output alone

The pilot's walk over `wstep (Wt m)`, `Wt m` the output (its leaf's `writesWithin`).
-/

namespace X86.Pilot.LanesOfCells

open X86.Sym X86.Code.F.Keccak_lanes_of_cells_4e45055c

@[expose] public section

section
variable [XHostV]

/-- What every step may write: the output. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := InRange (outOf m) 200

/-- **The contract**: placed anywhere, `lanes_of_cells` places each lane from its cell. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have hb : m.regs.get64 .rsi = BitVec.ofNat 64 (oddOf m).toNat := by
    have := hpre.odd
    apply BitVec.eq_of_toNat_eq
    unfold oddOf
    rcases (show (m.regs.get64 .rsi).toNat = 0 ∨ (m.regs.get64 .rsi).toNat = 1 by omega) with h | h <;> rw [h] <;> rfl
  have hok : pOk (oddOf m) = true := by cases oddOf m; exact p_ok.1; exact p_ok.2
  have hsrc : ∀ l < 25, ∀ o, laneSrc (oddOf m) l = some o → o + 8 ≤ 208 := by
    intro l hl o ho
    have h := src_ok
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    have h' := (by cases oddOf m; exact h.1 l hl; exact h.2 l hl : (laneSrc (oddOf m) l).all (· + 8 ≤ 208) = true)
    rw [ho] at h'
    simpa using h'
  unfold pOk at hok
  split at hok
  next lf hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
    obtain ⟨⟨⟨⟨⟨hstop, hw⟩, hsp⟩, hcs⟩, hww⟩, hreg⟩ := hok
    have hmapT : Mapped m.dmem lab 832 := fun i hi => by
      rw [hpre.tAt i (by rw [cellBytes_length]; exact hi)]
      rfl
    let E := Env.ofMachine m [(outOf m, 200), (cellsOf m, 208), (rspOf m, 8), (lab, 832)] (fun _ => 0) 0
    have hwf : E.WF := Env.wf_of ⟨⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.cMap, hpre.cNw⟩, ⟨hpre.kMap, hpre.kNw⟩,
      ⟨hmapT, hpre.tNw⟩, trivial⟩ (by simp [E, hpre.oc, hpre.ok, hpre.ot, hpre.ck, hpre.ct, hpre.kt])
    have hm : Match E (P (oddOf m)) m := by
      have h0 : Match E (init [200, 208, 8, 832] [(.rdi, .ptr 0 0), (.rdx, .ptr 1 0), (.rsp, .ptr 2 0),
          (.rsi, .lit (oddOf m).toNat)] [(tL, 3)]) m :=
        match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
          ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
          hb, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
      exact h0.withKnownTable (r := 3) hpre.tAt cellKnown_ok
    refine walk_thenW hp hlf hwf ⟨by simp only [hstop]; trivial, trivial⟩
      ⟨written_box hww (lo := 0) (hi := 200) (r := 0) rfl (by decide)
        (fun a h1 h2 => inRange_of_nat hpre.oNw (by omega) (by omega)), trivial⟩ rfl hm
      ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
    rw [hstop] at hpc'
    obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 2) (sz := 8) rfl hpre.kMap (by decide) rfl hsp hpc'
    refine ⟨hpcR, hspR, fun l hl => ?_, ?_, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
    · rw [hm'.word hwf (r := 0) (o := 8 * l) (sz := 200) (by rw [hreg]; rfl) rfl (by omega), hw l hl]
      unfold laneSym
      split
      · rename_i o ho
        exact load_eq (r := 1) rfl hpre.cMap (hsrc l hl o ho)
      · rfl
    · have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 200) (lo := 0) (hi := 200) rfl hpre.oNw (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
  next => exact absurd hok Bool.false_ne_true

end

end

end X86.Pilot.LanesOfCells
