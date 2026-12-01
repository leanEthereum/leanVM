module

public import X86.Auto.PSVKit
public import X86.Pilot.Sample

/-!
# `ProverState::sample` (`Sample_373eccbb`): the contract as views

`sample(&mut self)`: no challenge held (the state's first word zero), so the duplex permutes the state, zeroes the
rate's lanes and the pending count, and returns the permuted state's first two lanes (`sampleT`, `chal t i`).
`PreV t xs`: `self` holding `t` and the stream `xs` as views over the stack (`keccak_f`'s frame, the return slot
included) and `self`'s 256 bytes, the round constants read-only. `PostV t xs`: `self` holding `sampleT t` and the
stream unchanged (`PSAt`), its first 232 bytes and the stack below the return slot written (`VecMov`), the challenge
in RAX:RDX, `Saved`. Both bridged from the kept classic contract (`Sample.Pre`/`Post`): no new walk.
-/

namespace X86.Auto.SampleV

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Pilot.ProverTr X86.Auto.V
open X86.Model.Keccak
open X86.Pilot.Sample (selfOf stOf F L)
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)

@[expose] public section

/-- The transcript after a sample: permuted, the rate's lanes and the count zeroed. -/
def sampleT (t : T) : T := ⟨fun j => if j < 16 then 0 else (lane (keccakF1600 (stT t)) j).toBitVec, 0⟩

/-- The challenge's limb `i`: the permuted state's lane `i`. -/
def chal (t : T) (i : Nat) : BitVec 64 := (lane (keccakF1600 (stT t)) i).toBitVec

section
variable [XHostV] [AllocModel]

/-- The owned cells: the stack with the return slot, `self`. -/
def own (m : MachineData) : List Rng := [(F m, 312), (selfOf m, 256)]

/-- The read-only cells: the round constants. -/
def ro : List Rng := [(tbl rcL, 192)]

/-- **The precondition as views.** -/
structure PreV (t : T) (xs : List (List (BitVec 64))) (m : MachineData) : Prop where
  ps : PSV m.dmem (own m) ro (selfOf m) t xs
  sp : 304 ≤ (rspOf m).toNat
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes

/-- **The postcondition as views.** -/
structure PostV (t : T) (xs : List (List (BitVec 64))) (m m' : MachineData) : Prop where
  ps : PSAt m'.dmem (selfOf m) (sampleT t) xs
  mov : VecMov m.dmem m'.dmem (vS (selfOf m)) 16 [(selfOf m, 232), (F m, 304)]
  rax : reg m' .rax = chal t 0
  rdx : reg m' .rdx = chal t 1
  saved : Saved m m'

variable {t : T} {xs : List (List (BitVec 64))} {m m' : MachineData}

theorem PreV.toClassic (h : PreV t xs m) : Sample.Pre m := by
  have hS := h.ps.sepO
  have cF := hS.cell (c := (F m, 312)) (by simp [own])
  have cS := hS.cell (c := (selfOf m, 256)) (by simp [own])
  have cR := hS.cell (c := (tbl rcL, 192)) (by simp [ro])
  have hSF := (hS.ap_own (i := 1) (j := 0) rfl rfl (by decide)).apart (by dsimp only; omega) (by dsimp only; omega)
  have hRS := hS.apart_ro (x := (selfOf m, 256)) (y := (tbl rcL, 192)) (by simp [own]) (by simp [ro])
    (by dsimp only; omega) (by dsimp only; omega)
  have hRF := hS.apart_ro (x := (F m, 312)) (y := (tbl rcL, 192)) (by simp [own]) (by simp [ro])
    (by dsimp only; omega) (by dsimp only; omega)
  exact ⟨fun i hi => cS.1 i (by dsimp only; omega), cS.2.1.mono (show 232 ≤ 256 by decide), h.sp, cF.1, cF.2.1,
    hSF.mono (show 232 ≤ 256 by decide) (Nat.le_refl _), h.rcAt, cR.2.1,
    hRS.mono (Nat.le_refl _) (show 232 ≤ 256 by decide), hRF⟩

/-- The permuted lanes: the views' transcript. -/
theorem lanes_eq (h : PreV t xs m) : L m = keccakF1600 (stT t) := by
  unfold L lanesAt stT
  refine congrArg _ (congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_))
  show word m.dmem (selfOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * j.val)) = t.ln j.val
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.ps.ps.tr.1 j.val j.isLt

theorem postV (h : PreV t xs m) (hq : Sample.Post m m') : PostV t xs m m' := by
  have hV := h.ps
  have hS := hV.sepO
  have cS := hS.cell (c := (selfOf m, 256)) (by simp [own])
  have cF := hS.cell (c := (F m, 312)) (by simp [own])
  have hs0 : (selfOf m).toNat + 256 ≤ 2 ^ 64 := cS.2.1
  have htag : Sample.tagOf m % 2 = 0 := by
    have hb := byteOf_word (fun i hi => cS.1 i (by dsimp only; omega)) hV.ps.ground (i := 0) (by decide)
    rw [show selfOf m + BitVec.ofNat 64 0 = selfOf m from BitVec.add_zero _] at hb
    unfold Sample.tagOf
    rw [hb]
    decide
  obtain ⟨hg, -, hpost, hsv⟩ := hq
  obtain ⟨hax, hdx, hlo, hhi, hcnt, hfr⟩ := hpost htag
  have hSF : Ap (selfOf m, 256) (F m, 312) := hS.ap_own (i := 1) (j := 0) rfl rfl (by decide)
  have hout : ∀ a, In (selfOf m, 256) a ∨ (∃ c ∈ blkCells m.dmem (vS (selfOf m)) 16, In c a) →
      ¬ InRange (F m) 304 a := fun a ha h' => by
    have hF' : In (F m, 312) a :=
      in_wi (c' := (F m, 304)) (c := (F m, 312)) ⟨Nat.le_refl _, by dsimp only; omega⟩ cF.2.1 h'
    rcases ha with ha | ⟨c, hc, ha⟩
    · exact not_in_ap hSF cS.2.1 cF.2.1 ha hF'
    · exact hV.sep.notBlk (c := (F m, 312)) (by simp [own]) hF' ⟨c, hc, ha⟩
  have hv : SameOn m.dmem m'.dmem (vS (selfOf m), 24) := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := in_off_eq ha
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have ha' : In (selfOf m, 256) (selfOf m + BitVec.ofNat 64 (232 + i)) := in_off _ (by dsimp only at hi; omega)
    refine hfr _ fun h' => h'.elim (fun h' => ?_) (hout _ (.inl ha'))
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by dsimp only at hi; omega)] at h'
    omega
  have hB : ∀ c ∈ blkCells m.dmem (vS (selfOf m)) 16, SameOn m.dmem m'.dmem c := fun c hc a ha =>
    hfr a fun h' => h'.elim (fun h' => hV.sep.notBlk (c := (selfOf m, 256)) (by simp [own])
      (in_wi (c' := (selfOf m, 232)) (c := (selfOf m, 256))
      ⟨Nat.le_refl _, by dsimp only; omega⟩ cS.2.1 h') ⟨c, hc, ha⟩)
      (hout a (.inr ⟨c, hc, ha⟩))
  have hfr' : SameOutside m.dmem m'.dmem fun a => ∃ c ∈ [(selfOf m, 232), (F m, 304)], In c a :=
    hfr.mono fun a h' => h'.elim (fun h' => ⟨_, List.mem_cons_self .., h'⟩) fun h' => ⟨(F m, 304), by simp, h'⟩
  have hfoot : ∀ c ∈ [(selfOf m, 232), (F m, 304)], NoWrap c.1 c.2 ∧ Apart c.1 c.2 base size := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨cS.2.1.mono (show 232 ≤ 256 by decide), cS.2.2.mono (show 232 ≤ 256 by decide) (Nat.le_refl _)⟩
    · exact ⟨cF.2.1.mono (show 304 ≤ 312 by decide), cF.2.2.mono (show 304 ≤ 312 by decide) (Nat.le_refl _)⟩
  have hl := MallocKit.live_eq hfr' fun i hi ⟨c, hc, h'⟩ =>
    not_in_apart (hfoot c hc).1 base_nw (hfoot c hc).2 h' (DispatchKit.inRange_self base_nw hi)
  obtain ⟨hvec, hit⟩ := hV.ps.stream hv hB hl hsv.2.1
  have hL := lanes_eq h
  have hax' : reg m' .rax = chal t 0 := by
    unfold chal
    rw [← hL]
    exact hax
  have hdx' : reg m' .rdx = chal t 1 := by
    unfold chal
    rw [← hL]
    exact hdx
  have hn : word m'.dmem (selfOf m + BitVec.ofNat 64 224) = BitVec.ofNat 64 (sampleT t).n := hcnt
  have hm := VecMov.ofSame (e := 16) hfr' hsv.2.1 hv hl
  refine ⟨⟨hg, ⟨fun j hj => ?_, hn⟩, Nat.zero_le _, hvec, hit⟩, hm, hax', hdx', hsv⟩
  have e : selfOf m + BitVec.ofNat 64 (24 + 8 * j) = stOf m + BitVec.ofNat 64 (8 * j) := by
    unfold stOf
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e]
  by_cases hj16 : j < 16
  · rw [hlo j hj16]
    simp [sampleT, hj16]
  · rw [hhi j (by omega) hj, hL]
    simp [sampleT, hj16]

end

end

end X86.Auto.SampleV
