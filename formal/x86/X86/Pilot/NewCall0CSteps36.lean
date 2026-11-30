module

public import X86.Pilot.NewCall0CSteps35
public import X86.Pilot.NewCall0CRw
public import X86.Pilot.NewCall0CW1833
import all X86.Pilot.NewCall0CW1833
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: `replay_whir` (1854)

`s1854`: `replay_whir(&mut transcript, stack_log, rate)` with `stack_log` at frame 48 and the rate at frame 72.
-/

namespace X86.Pilot.NewCall0CSteps36

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1833 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17 X86.Pilot.NewCall0CSteps35

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem t328 {m : MachineData} [AllocModel] : T m + BitVec.ofNat 64 328 = R m + BitVec.ofNat 64 1560 := by
  unfold T
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [XHost] in
/-- The proof record's pointer at frame 1560 through `replay_whir`. -/
theorem kw1560 {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hmR : Mapped d (R m) 3392)
    (hf : SameOutside d d' fun q => InLim m [(0, 8, 16)] q ∨ RwY m d q) :
    word d' (R m + BitVec.ofNat 64 1560) = word d (R m + BitVec.ofNat 64 1560) := by
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have e := r_off hpre (o := 1560) (by decide)
  refine keepW hf (by rw [e]; omega) fun q hq => ?_
  rw [e]
  rcases hq with h | h
  · have := inLim1 h
    omega
  · rcases h with h | h | h | h
    · omega
    · omega
    · omega
    · have := nin_fr hpre hmR h
      omega

/-- **`replay_whir`** (1854 to 1858). -/
theorem s1854 {k : Nat} (hp : Placed code k)
    (hrw : Spec (Labels.label X86.Code.F.Whir_replay_whir.sym) NewCall0CQv.PreI RV2.Post) : S1854 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1858)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1854c st.data := mT13 hpre hX.cb hX.r13 _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨r, v, x, y, z, hTQ, hx, hy, h15, h12, hz, hT⟩ := hX.tq
  ok_split w1854c_ok with kp0 dx0 si0 di0 r130 sp0 ra0 rg0 ww0
  walk_open hp w1854c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have h72 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (annLo (cIn m i).z 7) :=
    (reg_of hm1 dx0).trans ((load_eq (r := 0) rfl hmR (by decide)).trans
      (hTQ.hs.w72.trans (RV2.word_ofNat_toNat _)))
  have h48 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (slOf m i) :=
    (reg_of hm1 si0).trans ((load_eq (r := 0) rfl hmR (by decide)).trans hTQ.hs.w48)
  have hsl : slOf m i ≤ 30 := by
    have := hTQ.hs.sl
    unfold slOf
    omega
  have e6 : tq6 m i v = opt (RV2.replayWhir (wpC (cIn m i) (slOf m i) (annLo (cIn m i).z 7)) z) := by
    unfold tq6
    rw [hz]
    rfl
  have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
  have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := reg_all hm1 kp0 (q := .r14) (by simp)
  have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 kp0 (q := .rbp) (by simp)
  exact rw_call hrw hpre hc h0 hX.cb (lim := [(0, 8, 16)]) (by decide) (frR hm1 hwf ww0 (r := 0) rfl (by decide))
    (hm1.kept hwf) hm1.df hT ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
    h48 (by omega) h72 (RVKc.c0 (cIn m i).z 7).isLt hpc1
    fun st2 hpc2 hB2 hcs hf2 hk2 hlv2 hok2 her2 => .done _ ⟨hpc2, hB2,
      (hcs .r13 rfl).trans ((reg_of hm1 r130).trans (eval_ptr rfl 1232)),
      ⟨r, v, x, y, hTQ.keepL hpre hX.cb hf2 (fun q hq => hq.elim
          (fun h => .inl (tqok_lim hpre (lim := [(0, 8, 16)]) (by decide) h)) fun h => by
            rcases h with h | h | h | h | h
            · exact .inl (by unfold TqOk; omega)
            · exact .inl (by unfold TqOk; omega)
            · exact .inl (by unfold TqOk; omega)
            · exact .inr (.inl h)
            · exact .inr (.inr h))
          hk2 hlv2 ((hcs .rbx rfl).trans hbx) ((hcs .r14 rfl).trans h14) ((hcs .rbp rfl).trans hbp), hx, hy,
        (hcs .r15 rfl).trans ((reg_all hm1 kp0 (q := .r15) (by simp)).trans h15),
        (hcs .r12 rfl).trans ((reg_all hm1 kp0 (q := .r12) (by simp)).trans h12),
        fun w hw => hok2 w (e6 ▸ hw), fun hn => her2 (e6 ▸ hn)⟩,
      (kw1560 hpre hmR hf2).trans (by rw [← t328]; exact hT.pr)⟩

end

end X86.Pilot.NewCall0CSteps36
