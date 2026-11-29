module

public import X86.Pilot.NC5Gather

/-!
# `keccak_gkr::open::slices`' pool task: the gathered words' reads and the first copy

`sB`: word `t`'s read (the word a region of its own, inside the slot's words); `sAL`, `sBL`: word 63's head and read,
then the first copy (`gcall`), back at 123 with the 64 words in `transpose64`'s buffer.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_5 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

section
variable [Host]

/-- **The first copy**, from the gather's last leaf: the 64 words in `transpose64`'s buffer. -/
theorem gcall {k : Nat} (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData}
    (hpre : Pre m) {j c i : Nat} {env : Env} {st : MachineState} (hcf : CallFrame m (Fb m) (wsC m j c) st.data)
    (hI : In m j c i st) (hC : Cur m st.data.dmem j c i 0)
    (hg : ∀ t < 64, word st.data.dmem (Fb m + BitVec.ofNat 64 (128 + 8 * t)) = gw m j c i t)
    (hpc : Stop.Ok env k st (.call "memcpy" 123)) (hsp : rspOf st.data = Fb m)
    (hdi : st.data.regs.get64 .rdi = Fb m + BitVec.ofNat 64 688)
    (hsi : st.data.regs.get64 .rsi = Fb m + BitVec.ofNat 64 128)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 512) (h14 : st.data.regs.get64 .r14 = Fb m + BitVec.ofNat 64 688) :
    Eventually (step1 Host.exe) (P123 k m j c i) st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  refine mc_step hmc hpre hcf hpc hsp (o := 688) (os := 128) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) hdi hsi hdx fun st2 hpc2 hsp2 hcs hcf2 hf2 hb => ?_
  have h688 : (Fb m + BitVec.ofNat 64 688).toNat = (Fb m).toNat + 688 := toNat_add_ofNat _ _ (by omega)
  have h40 : (Fb m - BitVec.ofNat 64 40).toNat = (Fb m).toNat - 40 := toNat_below (by omega)
  obtain ⟨hI2, hC2⟩ := In.after hpre hI hcf2 (hcs .rbx rfl) (hcs .rbp rfl) (hcs .r13 rfl) (hcs .r15 rfl) hf2
    fun p hp => by
      rcases hp with h | h
      · rw [inRange_iff (by omega), h688] at h; omega
      · rw [inRange_iff (by omega), h40] at h; omega
  obtain ⟨hmF1, -⟩ := mapF hpre hcf.kept
  obtain ⟨hmF2, -⟩ := mapF hpre hcf2.kept
  refine .done _ ⟨hpc2, hsp2, hI2, hC2 _ _ _ hC, (hcs .r14 rfl).trans h14, fun t ht => ?_⟩
  have e := word_of_bytesOf hb
    (frame_part hmF1 (by unfold NoWrap; omega) (Kept.refl _) (o := 128) (n := 512) (by omega) (by decide)).1
    (frame_part hmF2 (by unfold NoWrap; omega) (Kept.refl _) (o := 688) (n := 512) (by omega) (by decide)).1
    (o := 8 * t) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at e
  rw [e, hg t ht]

/-- Word `t`'s place in the slot's words, as numbers, and its value. -/
theorem elemW {m : MachineData} (hpre : Pre m) {j c i t : Nat} (hge : sOf m ≤ j) (hlt : j < eOf m)
    (hin : 1024 * c + i + 16 * t < nN m) :
    let el := wP m j + BitVec.ofNat 64 (8 * (1024 * c + i + 16 * t))
    el.toNat = (wP m (sOf m)).toNat + (8 * nN m * (j - sOf m) + 8 * (1024 * c + i + 16 * t)) ∧
      8 * nN m * (j - sOf m) + 8 * nN m ≤ 8 * nN m * (eOf m - sOf m) ∧
      gw m j c i t = word m.dmem el := by
  intro el
  refine ⟨wP_nat hpre hge hlt (by omega), by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega), ?_⟩
  unfold gw
  rw [show 16 * (64 * c + t) + i = 1024 * c + i + 16 * t by omega]
  simp only [hin, ↓reduceIte]
  rfl

/-- **A word's read, before the last.** -/
theorem sB {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c i t : Nat} (ht : t < 63)
    (st : MachineState) (hP : P102 k m j c i t st) : Eventually (step1 Host.exe) (P111 k m j c i (t + 1)) st := by
  obtain ⟨l0, hw, hok⟩ := wB_some (t := t) (by omega)
  simp only [ht, ↓reduceIte] at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨r0, hl1⟩ := hok
  unfold nextLeaf at hl1
  ok_split hl1 with s1 k1 ax1 cx1 dx1 sp1 v1 ww1
  have hI := hP.inn
  have hk := hI.cf.kept
  have hge := hI.ge
  have hlt := hI.lt
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hin := hP.hin
  obtain ⟨he1, he2, he3⟩ := elemW hpre hge hlt hin
  have w1 := hpre.wNw
  have w2 := hpre.wK
  have w3 := hpre.wO
  have o1 := hpre.oNw
  unfold NoWrap at w1 o1 hnF
  unfold Apart at w2 w3
  have hmE : Mapped st.data.dmem (wP m j + BitVec.ofNat 64 (8 * (1024 * c + i + 16 * t))) 8 :=
    (mapped_sub hpre.wMap hpre.wNw (by omega) (by omega)).of_kept hk
  let E := Env.ofMachine st.data [(Fb m, 1256), (wP m j + BitVec.ofNat 64 (8 * (1024 * c + i + 16 * t)), 8)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SB t) st.data := by
    have h0 : Match E (init [1256, 8] [(.rsp, .ptr 0 8), (.rdx, .lit t)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.rdx, trivial⟩ trivial trivial trivial
    exact h0.withAlias (x := .reg .rcx) (r := 1) (o := 0) (by
      show st.data.regs.get64 .rcx = _
      rw [hP.rcx, Env.base_eq (n := 8) rfl]
      simp)
  have hv : E.load 1 0 8 = gw m j c i t := by
    rw [load_eq (r := 1) rfl hmE (by decide), BitVec.add_zero, he3]
    exact keepRd hpre (j := j + 1) (by omega) hI.frame (by unfold NoWrap; omega) (by unfold Apart; omega)
      (by unfold Apart; omega)
  refine walk_then hp hw hwf (by simp only [AllOf, s1, Stop.RetOk, and_self]) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  rw [s1] at hpc1
  obtain ⟨hcf, hI1, hC1, hg1⟩ := gwalk hpre hP.ht hI hP.gath rfl hwf (by rw [beq_iff_eq.mp r0]; rfl) hm1 ww1
    (wavoid hP.ht) (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩)
    (by simp only [kept] at k1 ⊢; simp_all) (by rw [v1]; exact hv)
  refine ⟨hpc1, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8), hI1, hC1 _ _ _ hP.cur, by omega,
    hm1.regs .rdx _ dx1, (hm1.regs .rax _ ax1).trans ?_, (hm1.regs .rcx _ cx1).trans ?_, hg1⟩
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rax) = _
    rw [hP.rax, ax_eval, show 1024 * c + i + 16 * t + 16 = 1024 * c + i + 16 * (t + 1) by omega]
  · show BinOp.apply .sub .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 18446744073709551488) = _
    rw [hP.rcx, cx_eval, show 1024 * c + i + 16 * t + 16 = 1024 * c + i + 16 * (t + 1) by omega]

end

end

end X86.Pilot.NC5Model
