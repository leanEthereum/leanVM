module

public import X86.Pilot.KeccakInputsTask
public import X86.Cfg.SpecWMemcpy
public import X86.Cfg.SpecWLanesOfCells

/-!
# The keccak inputs' pool task (`New_call_19`), every step's writes confined

The pilot's steps over `wstep (Wt m)`, `Wt m` its `Post`'s frame: the range's slots and the frame below the return
address. Every walk writes the frame (fresh `allWithin` decisions, `covG0`); the first `memcpy` and
`lanes_of_cells` write the frame (`inG`), the second `memcpy` item `i`'s slot (`inSlot`).
-/

namespace X86.Pilot.KeccakInputsTask

open X86.Sym X86.Code.F.New_call_8c44fde2 X86.Pilot.KeccakInputsWalks

@[expose] public section

theorem wE_w : allWithin (run code jumps [21] 0 S0) [(0, 0, 584)] = true := by decide +kernel
theorem wO_w : allWithin (run code jumps [47] 21 SO) [(0, 0, 584)] = true := by decide +kernel
theorem wA_w : ∀ c < 13, allWithin (wA c) [(0, 0, 584)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [47, 65] 57 SB) [(0, 0, 584)] = true := by decide +kernel
theorem wC_w : ∀ c < 13, allWithin (wC c) [(0, 0, 584)] = true := by decide +kernel
theorem wD_w : allWithin (run code jumps [] 81 SF) [(0, 0, 584)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [] 85 SF) [(0, 0, 584)] = true := by decide +kernel
theorem wF_w : allWithin (run code jumps [21] 89 SF) [(0, 0, 584)] = true := by decide +kernel

section
variable [XHostV]

/-- What every step may write: the range's slots, the frame below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (outR m) (outN m) p ∨ InRange (G m) 584 p

theorem covG0 {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (G m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (G m).toNat + 584) : Wt m a :=
  .inr (inRange_of_nat (hpre.kNw.mono (by decide)) (by omega) h2)

/-- Bytes `[o, o + n)` of the frame, below the return address. -/
theorem inG {m : MachineData} (hpre : Pre m) {o n : Nat} (hle : o + n ≤ 584) {q : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 o) n q) : Wt m q :=
  .inr (h.widen0 hle (hpre.kNw.mono (by decide)))

/-- Item `i`'s slot. -/
theorem inSlot {m : MachineData} (hpre : Pre m) {i : Nat} (hge : sOf m ≤ i) (hlt : i < eOf m) {q : BitVec 64}
    (h : InRange (outOf m + BitVec.ofNat 64 (200 * i)) 200 q) : Wt m q := by
  rw [← slot_eq hge] at h
  exact .inl (h.widen0 (by unfold outN; omega) hpre.oNw)

/-- **The first `memcpy`**: the gathered cells to `G + 120`. -/
theorem m1StepW (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {k : Nat} {m : MachineData}
    (hpre : Pre m)
    {i : Nat} (st : MachineState) (hA : AtM1 k m i st) :
    Eventually (wstep (Wt m)) (fun st' => AfterM1 k m i st') st := by
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Labels.label "memcpy" := hA.pc
  subst hpc
  have hfx := hA.fix
  have hkp := hfx.kept
  have hkG : Mapped d.dmem (G m) 592 := hpre.kMap.of_kept hkp
  have hle : i ≤ eOf m := Nat.le_of_lt hA.lt
  have hzone : Memcpy.zone d = G m + BitVec.ofNat 64 0 := by
    unfold Memcpy.zone
    rw [show rspOf d = _ from hA.rsp, BitVec.add_sub_cancel, BitVec.add_zero]
  have hdst : Memcpy.dst d = G m + BitVec.ofNat 64 120 := hA.rdi
  have hsrc : Memcpy.src d = G m + BitVec.ofNat 64 328 := hA.rsi
  have hlen : Memcpy.len d = 208 := by unfold Memcpy.len; rw [show reg d .rdx = _ from hA.rdx]; rfl
  have hpreC : Memcpy.Pre d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdst, hlen]; exact hkG.shift (by decide)
    · rw [hdst, hlen]; exact hpre.kNw.shift (by decide) (by decide)
    · rw [hsrc, hlen]; exact hkG.shift (by decide)
    · rw [hsrc, hlen]; exact hpre.kNw.shift (by decide) (by decide)
    · rw [hdst, hsrc, hlen]; exact apG hpre (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hzone]; exact hkG.shift (by decide)
    · rw [hzone]; exact hpre.kNw.shift (by decide) (by decide)
    · rw [hdst, hzone, hlen]; exact apG hpre (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hsrc, hzone, hlen]; exact apG hpre (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [show rspOf d = _ from hA.rsp]; exact al40 hpre
    · rw [hA.df]; exact hpre.df
  refine Eventually.monoW (eventually_wstep_mono (fun q h => h.elim
      (fun h => inG hpre (o := 120) (n := 208) (by decide) (by rwa [hdst, hlen] at h))
      fun h => inG hpre (o := 0) (n := 40) (by decide) (by rwa [hzone] at h)) (hmc d hpreC)) fun st' ⟨hpc', hsp', hb,
          _, hfr, hsv⟩ => ?_
  rw [hdst, hsrc, hlen] at hb
  rw [hdst, hlen, hzone] at hfr
  have hmS : Mapped d.dmem (G m + BitVec.ofNat 64 328) 208 := hkG.shift (by decide)
  have hmD : Mapped st'.data.dmem (G m + BitVec.ofNat 64 120) 208 := (hkG.of_kept hsv.2.1).shift (by decide)
  refine ⟨hpc'.trans hA.ret, hsp'.trans (by rw [show rspOf d = _ from hA.rsp, BitVec.add_assoc]; rfl),
    TR.saved ⟨hA.ge, hA.lt, hA.r12, hA.r13, hA.rbx, hA.rbp, hA.r14, hA.r15, hA.df⟩ hsv, fun c hc => ?_,
    fix_step hpre hle hfx (fun p h => ?_) hfr hsv.2.1⟩
  · have e1 := word_of_bytesOf hb hmS hmD (o := 16 * c) (by omega)
    have e2 := word_of_bytesOf hb hmS hmD (o := 16 * c + 8) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at e1 e2
    rw [show 120 + 16 * c = 120 + 16 * c from rfl, e1, show 128 + 16 * c = 120 + (16 * c + 8) by omega, e2,
      show 328 + 16 * c = 328 + 16 * c from rfl, show 328 + (16 * c + 8) = 336 + 16 * c by omega]
    exact hA.buf c hc
  · rcases h with h | h
    · exact free_hi hpre (by decide) (by decide) h
    · exact free_lo hpre (by decide) h

end

end

end X86.Pilot.KeccakInputsTask
