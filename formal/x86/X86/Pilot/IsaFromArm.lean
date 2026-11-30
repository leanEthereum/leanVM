module

public import X86.Pilot.IsaFromArmKit

/-!
# `Program::from`: an arm

From the instruction loop's head at `pc` (`AtH`): the dispatch through `.LJTI86_0` on the tag `t` (the table's words
from the loaded image, `jt_img`), arm `t`'s walk `wA t` to the `g_pow` loop's head at exponent 0 (`AtG`): the
exponents, the words, the next instruction and the row in the frame (`Steps.arm`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Code X86.Code.F.From

@[expose] public section

section
variable [XHost]

/-- **`.LJTI86_0`'s words**: entry `t` arm `t`'s label. -/
theorem jt_img {m : MachineData} (h : ImageLoaded m) :
    ∀ t < 6, _root_.X86.word m.dmem (jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (armLab t)).toBitVec := by
  intro t ht
  have hd := Loaded.dirsAt h (l := jtL)
    (ds := .label jtL :: (List.range 6).map fun t => .word 8 (.label (armLab t))) (by decide +kernel)
  have := ImageFacts.DirsAt.words (ls := (List.range 6).map armLab) (by rw [List.map_map]; exact hd) t
    (by simpa using ht)
  simpa [jtT] using this

variable [AllocModel]

/-- **An arm.** -/
theorem arm {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {P : BitVec 64} {pc : Nat}
    {st : MachineState} (hA : AtH k m P pc st) : Eventually (stepX) (AtG k m P pc 0) st := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have hB := g.hB
  have h0 := g.h0
  have b16 := g.b16
  have hlt := hA.lt
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, -⟩ := Pre.fr0 hpre hk
  have pn := hpre.prog.nw
  have pk := hpre.prog.k
  have jk := hpre.jt.k
  have jp := hpre.jP
  unfold NoWrap at pn
  unfold Apart at pk jk jp
  have h40 : 40 * pc + 40 ≤ 40 * nOf m := by omega
  have haN : (opA m pc).toNat = (progP m).toNat + 40 * pc := toNat_add_ofNat _ _ (by omega_only [pn, h40])
  have iM0 : Mapped m.dmem (opA m pc) 40 := hpre.prog.map.shift (o := 40 * pc) h40
  have iM : Mapped st.data.dmem (opA m pc) 40 := iM0.of_kept hk
  have iN : NoWrap (opA m pc) 40 := hpre.prog.nw.shift h40 (by decide)
  have jM : Mapped st.data.dmem jtT 48 := hpre.jt.map.of_kept hk
  have jN := hpre.jt.nw
  let E := Env.ofMachine st.data [(B G m, 464), (opA m pc, 40), (jtT, 48)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨iM, iN⟩, ⟨jM, jN⟩] [hK, hB, h0, pk, jk, jp, haN, h40]
  -- The instruction, as at the entry.
  have inX : ∀ i < 40, ¬Xk m (opA m pc + BitVec.ofNat 64 i) := fun i hi => by
    unfold opA
    rw [← add_ofNat_add]
    exact src_notX hpre hpre.prog (by omega_only [hi, h40])
  have hW : ∀ o w, o + w ≤ 40 → wordN st.data.dmem (opA m pc + BitVec.ofNat 64 o) w =
      wordN m.dmem (opA m pc + BitVec.ofNat 64 o) w := fun o w ho => hM.fr.wordN fun j hj hx => by
    rw [← add_ofNat_add] at hx
    exact inX (o + j) (by omega) hx
  have hW8 : ∀ o, o + 8 ≤ 40 → _root_.X86.word st.data.dmem (opA m pc + BitVec.ofNat 64 o) =
      _root_.X86.word m.dmem (opA m pc + BitVec.ofNat 64 o) := fun o ho => hM.fr.word fun j hj hx => by
    rw [← add_ofNat_add] at hx
    exact inX (o + j) (by omega) hx
  have ldN : ∀ o w, o + w ≤ 40 → E.load 1 o w = wordN m.dmem (opA m pc + BitVec.ofNat 64 o) w := fun o w ho =>
    (load_eqN (r := 1) rfl iM ho).trans (hW o w ho)
  have bL : ∀ j < 4, E.load 1 j 1 = BitVec.ofNat 64 (byteAt m.dmem (opA m pc) j) := fun j hj => by
    rw [ldN j 1 (by omega)]
    exact (ofNat_toNat64 _).symm
  have bLt : ∀ j < 4, byteAt m.dmem (opA m pc) j < 256 := fun j hj => wordN1_lt (iM0.shift (by omega))
  have ok := hpre.ops pc hlt
  generalize ht : byteAt m.dmem (opA m pc) 0 = t at bL bLt
  have ht6 : t < 6 := ht ▸ ok.tag
  obtain ⟨hcnt, hexp⟩ := parts_tag ht ht6
  have hcM : cntM m pc = cnt t := hcnt
  have hc2 := cnt_ge t
  -- The match.
  have hjt : _root_.X86.word st.data.dmem (jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (armLab t)).toBitVec :=
    (M1.word hpre hM hpre.jt (by omega)).trans (jt_img hpre.img t ht6)
  have hr13 : st.data.regs.get64 .r13 = opA m pc := hA.r13
  have h00 : Match E ((init [464, 40, 48] [(.rsp, .ptr 0 16), (.r13, .ptr 1 0)] [(".LJTI86_0", 2)]).withAlign 0 4)
      st.data := by
    match_with using [] [hA.rsp, hr13] [b16, hB, h0]
    exact Env.base_eq (b := jtT) (n := 48) rfl
  have hm : Match E (SA t) st.data := by
    unfold SA
    refine (h00.withKnownBytes fun i hi => ?_).withKnownBytes fun i hi => ?_
    · obtain rfl : i = 0 := by omega
      show st.data.dmem.get? (E.base 1 + BitVec.ofNat 64 (0 + 0)) = some (byteOf (BitVec.ofNat 64 t) 0)
      rw [Env.base_eq (b := opA m pc) (n := 40) rfl, ← ht]
      have h1 := get?_byteAt (iM.mono (n' := 1) (by decide))
      rwa [show byteAt st.data.dmem (opA m pc) 0 = byteAt m.dmem (opA m pc) 0 by unfold byteAt; rw [hW 0 1 (by decide)]]
        at h1
    · show st.data.dmem.get? (E.base 2 + BitVec.ofNat 64 (8 * t + i)) =
        some (byteOf (Labels.label (armLab t)).toBitVec i)
      rw [Env.base_eq (b := jtT) (n := 48) rfl, add_ofNat_add, get?_of_word (jM.shift (by omega)) hi, hjt]
  obtain ⟨⟨c1, S1, s1⟩, hw, hok⟩ := a_some ht6
  unfold aLeaf at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩, r8⟩, r9⟩, r10⟩, r11⟩, r12⟩, r13⟩, r14⟩ := hok
  subst r1 r2
  refine walk_then hp hw hwf ⟨trivial, trivial⟩ hA.ip hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hw1 : ∀ o, o + 8 ≤ 464 → _root_.X86.word st1.data.dmem (B G m + BitVec.ofNat 64 o) =
      (loadSym S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 464) (by rw [r14]; rfl) rfl ho
  refine ⟨hpc1, hlt, by omega, (reg_of hm1 r3).trans (eval_ptr rfl 16),
    (reg_all hm1 r6 (q := .r12) (by simp)).trans hA.r12, reg_of hm1 r4, by rw [hcM]; exact reg_of hm1 r5,
    (reg_all hm1 r6 (q := .r14) (by simp)).trans hA.r14, (reg_all hm1 r6 (q := .r15) (by simp)).trans hA.r15,
    fun s hs => ?_, fun s hs => ?_, fun q hq => ?_, ?_, ?_, ?_, fun s hs => ?_,
    M1.walk hpre hM hm1 hwf r13 rfl (by decide) (by simp [wordsAvoid, ws1, pushW, hdrW])⟩
  · -- the exponents are `u32`s
    rw [hcM] at hs
    show (parts (opAt m.dmem (opA m pc))).1.getD s 0 < 2 ^ 32
    rw [hexp s hs]
    split
    · omega
    · exact wordN4_lt (iM0.shift (by omega))
  · -- the exponents in the frame
    rw [hcM] at hs
    rw [wordN_match hm1 hwf (r := 0) (o := 84 + 4 * s) (n := 4) (by rw [r14]; rfl) rfl (by omega) (by decide),
      beq_iff_eq.mp (List.all_eq_true.mp r10 s (List.mem_range.mpr (by omega)))]
    show (expS t s).eval E = BitVec.ofNat 64 ((parts (opAt m.dmem (opA m pc))).1.getD s 0)
    rw [hexp s hs]
    unfold expS
    by_cases h0s : s = 0
    · simp only [h0s, ite_true]
      rfl
    · simp only [h0s, ite_false, show s < cnt t from hs]
      show E.load 1 (4 * s) 4 = _
      rw [ldN (4 * s) 4 (by omega)]
      exact (ofNat_toNat64 _).symm
  · -- the words
    rw [hw1 (wOff q) (by have := wOff_rng q; omega),
      beq_iff_eq.mp (List.all_eq_true.mp r11 q (List.mem_range.mpr hq)),
      wdS_eval (bL 1 (by decide)) (bL 2 (by decide)) (bL 3 (by decide)) (bLt 1 (by decide)) (bLt 2 (by decide))
        (bLt 3 (by decide)) ((load_eq (r := 1) rfl iM (by decide)).trans (hW8 8 (by decide)))
        ((load_eq (r := 1) rfl iM (by decide)).trans (hW8 16 (by decide))) ht6 hq]
    exact (wd_tag ok ht hq).symm
  · rw [hw1 48 (by decide), r9, hcM,
      show ((144 : Int) + 8 * (cnt t : Int)) = ((144 + 8 * cnt t : Nat) : Int) by omega, eval_ptr rfl]
  · rw [hw1 64 (by decide), r8]
    refine (eval_ptr rfl 40).trans ?_
    unfold opA
    rw [← add_ofNat_add, Nat.mul_succ]
  · rw [hw1 136 (by decide), r7]
    exact hA.rsi
  · rw [hw1 (144 + 8 * s) (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp r12 s (List.mem_range.mpr hs))]
    simp only [Nat.not_lt_zero, ite_false]
    rfl

end

end

end X86.Pilot.IsaFrom
