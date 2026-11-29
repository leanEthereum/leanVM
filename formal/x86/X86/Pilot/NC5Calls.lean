module

public import X86.Pilot.NC5Geo

/-!
# `keccak_gkr::open::slices`' pool task: the copies and the transpose

The gathered words copied into `transpose64`'s buffer (`mc_step`, at the gather's last walk), transposed (`s123`),
copied to the rows the fold reads (`s125`); then the fold's tables and the lookups per row (`s130`): eight, the
fold having eight tables or more.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_5 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

section
variable [Host]

/-- **A callee writing the frame below its words and the stack below it**: what an instance keeps. -/
theorem In.after {m : MachineData} (hpre : Pre m) {j c i : Nat} {st st' : MachineState} (hI : In m j c i st)
    (hcf : CallFrame m (Fb m) (wsC m j c) st'.data)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (h15 : st'.data.regs.get64 .r15 = st.data.regs.get64 .r15)
    {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → (T m).toNat ≤ p.toNat ∧ p.toNat < (Fb m).toNat + 1200) :
    In m j c i st' ∧ ∀ c' i' r', Cur m st.data.dmem j c' i' r' → Cur m st'.data.dmem j c' i' r' := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hge := hI.ge
  have hlt := hI.lt
  have o1 := hpre.oNw
  have o2 := hpre.oK
  unfold NoWrap at o1
  unfold Apart at o2
  have hm16 : 16384 * (j - sOf m) + 16384 ≤ 16384 * (eOf m - sOf m) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have h0 := oS_nat hpre hge hlt (o := 0) (by omega)
  rw [BitVec.add_zero] at h0
  refine ⟨⟨hbx.trans hI.rbx, hge, hlt, hI.hc, hI.hi, hcf, hbp.trans hI.rbp, h13.trans hI.r13, h15.trans hI.r15,
    DoneS.keep hpre (by omega) hI.done hf fun p hp => by have := hX p hp; omega,
    (hI.frame.trans hf).mono fun p hp => hp.elim id fun hp => .inr (by
      have := hX p hp
      unfold InRange
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega)⟩,
    fun c' i' r' hC => Cur.keep hpre hge hlt hC hf fun p hp => by have := hX p hp; omega⟩

/-- **A copy of 512 bytes within the frame** from a call leaf, RSP at the frame's base: the frame's words carried, the
copy, its frame (the destination and `memcpy`'s red zone below the frame). -/
theorem mc_step {k i : Nat} (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData}
    (hpre : Pre m) {ws : List (Nat × BitVec 64)} {env : Env} {st : MachineState} (hcf : CallFrame m (Fb m) ws st.data)
    (hpc : Stop.Ok env k st (.call "memcpy" i)) (hsp : rspOf st.data = Fb m) {o os : Nat}
    (hwo : wordsOff ws 1256 o 512 = true) (ho1 : 8 ≤ o) (ho2 : o + 512 ≤ 1200) (hs1 : 8 ≤ os) (hs2 : os + 512 ≤ 1200)
    (hap : o + 512 ≤ os ∨ os + 512 ≤ o) (hdi : st.data.regs.get64 .rdi = Fb m + BitVec.ofNat 64 o)
    (hsi : st.data.regs.get64 .rsi = Fb m + BitVec.ofNat 64 os) (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 512)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = Fb m + BitVec.ofNat 64 8 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → CallFrame m (Fb m) ws st'.data →
      SameOutside st.data.dmem st'.data.dmem
        (fun a => InRange (Fb m + BitVec.ofNat 64 o) 512 a ∨ InRange (Fb m - BitVec.ofNat 64 40) 40 a) →
      X86.bytesOf st'.data.dmem (Fb m + BitVec.ofNat 64 o) 512 =
        X86.bytesOf st.data.dmem (Fb m + BitVec.ofNat 64 os) 512 →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hk := hcf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have k1 := hpre.kNw
  unfold NoWrap at k1 hnF
  have hdst : Memcpy.dst st.data = Fb m + BitVec.ofNat 64 o := hdi
  have hsrc : Memcpy.src st.data = Fb m + BitVec.ofNat 64 os := hsi
  have hlen : Memcpy.len st.data = 512 := by
    show (st.data.regs.get64 .rdx).toNat = 512
    rw [hdx]
    rfl
  have hzone : Memcpy.zone st.data = Fb m - BitVec.ofNat 64 40 := by
    unfold Memcpy.zone
    rw [hsp]
  have hz : (Fb m - BitVec.ofNat 64 40).toNat = (Fb m).toNat - 40 := toNat_below (by omega)
  obtain ⟨hdm, hdn⟩ := frame_part hmF (by unfold NoWrap; omega) (Kept.refl _) (o := o) (n := 512) (by omega)
    (by decide)
  obtain ⟨hsm, hsn⟩ := frame_part hmF (by unfold NoWrap; omega) (Kept.refl _) (o := os) (n := 512) (by omega)
    (by decide)
  have hzm : Mapped st.data.dmem (Fb m - BitVec.ofNat 64 40) 48 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk
  have hfo := frame_nat (B := Fb m) (N := 1256) (o := o) (by unfold NoWrap; omega) (by omega)
  have hfs := frame_nat (B := Fb m) (N := 1256) (o := os) (by unfold NoWrap; omega) (by omega)
  have hP : Memcpy.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdst, hlen]; exact hdm
    · rw [hdst, hlen]; exact hdn
    · rw [hsrc, hlen]; exact hsm
    · rw [hsrc, hlen]; exact hsn
    · rw [hdst, hsrc, hlen]; unfold Apart; omega
    · rw [hzone]; exact hzm
    · rw [hzone]; unfold NoWrap; omega
    · rw [hdst, hlen, hzone]; unfold Apart; omega
    · rw [hsrc, hlen, hzone]; unfold Apart; omega
    · rw [hsp]; omega
    · exact hcf.df.trans hpre.df
  refine CallFrame.step hcf hpc hmc hP (X := fun a => InRange (Fb m + BitVec.ofNat 64 o) 512 a ∨
    InRange (Fb m - BitVec.ofNat 64 40) 40 a) (fun d' hq => ⟨hq.2.2.1.mono fun a h => by
      rwa [hdst, hlen, hzone] at h, hq.2.2.2⟩) (fun p hp jj hj => ?_) fun st' hpc' hsp' hq hcf' hcs => ?_
  · rintro (h | h)
    · exact words_off (by unfold NoWrap; omega) hwo (by omega) p hp jj hj h
    · have hq := List.all_eq_true.mp hwo p hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
      revert h
      unfold InRange
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega)]
        omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega), hz]
      omega
  · refine cont st' hpc' (by rw [hsp', hsp]) hcs hcf' (hq.2.2.1.mono fun a h => by rwa [hdst, hlen, hzone] at h) ?_
    have hb := hq.1
    rwa [hdst, hsrc, hlen] at hb

end

end

end X86.Pilot.NC5Model
