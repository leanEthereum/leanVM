module

public import X86.Pilot.WrittenTask
public import X86.Cfg.SpecWMemcpy
public import X86.Cfg.SpecWMemset

/-!
# The written-row task (`New_call_30`), every step's writes confined: `memset` and the copies

`Wt m`, what `Post` frames: the range's slots and the frame below the return address. Each walk writes the frame
(`covF`), the row walk one buffer word (region 3); the callees' windows: the buffer and the red zone (`msWin`,
`fWin`), an item's slot (`sWin`).
-/

namespace X86.Pilot.WrittenTask

open X86.Sym X86.Code.F.New_call_9b5348ec

@[expose] public section

theorem wA_w : allWithin (run code jumps [24] 0 SA) [(0, 0, 65672)] = true := by decide +kernel
theorem wO_w : allWithin (run code jumps [24] 24 SF) [(0, 0, 65672)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [44, 96] 29 SM) [(0, 0, 65672)] = true := by decide +kernel
theorem wD1_w : allWithin (run code jumps [48] 45 S1) [(0, 0, 65672)] = true := by decide +kernel
theorem wD2_w : allWithin (run code jumps [55] 49 S2) [(0, 0, 65672)] = true := by decide +kernel
theorem wT_w : allWithin (run code jumps [69, 55, 96] 55 ST) [(0, 0, 65672)] = true := by decide +kernel
theorem wR1_nil : allWithin (run code jumps [79, 69, 55, 96] 69 (init [])) [] = true := by decide +kernel
theorem wR2_w : allWithin (run code jumps [69, 55, 96] 79 SR) [(3, 0, 8)] = true := by decide +kernel
theorem wC_w : allWithin (run code jumps [] 96 SF) [(0, 0, 65672)] = true := by decide +kernel
theorem wC2_w : allWithin (run code jumps [] 107 SF) [(0, 0, 65672)] = true := by decide +kernel
theorem wC3_w : allWithin (run code jumps [24] 111 SF) [(0, 0, 65672)] = true := by decide +kernel
theorem wD1_l0 : writesWithin (leafState (run code jumps [48] 45 S1) 0 S1) [(0, 0, 65672)] = true := by
  decide +kernel
theorem wD1_s0 : writesWithin wD1.S0 [(0, 0, 65672)] = true := lD1 ▸ wD1_l0

section
variable [XHostV]

/-- What every step may write: the range's slots, the frame below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (outR m) (oLen m) p ∨ InRange (F m) 65672 p

omit [XHostV] in
theorem covF {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (F m).toNat + 0 ≤ q.toNat → q.toNat < (F m).toNat + 65672 → Wt m q := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) h2)

omit [XHostV] in
/-- `memset`'s window: the buffer at 88, the red zone at the frame's bottom. -/
theorem msWin {m : MachineData} (hpre : Pre m) {d : MachineData} (hdst : Memset.dst d = F m + BitVec.ofNat 64 88)
    (hlen : Memset.len d = 32768) (hzone : Memset.zone d = F m) : ∀ p, Memset.Wt d p → Wt m p := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  intro p hp
  rcases hp with h | h
  · rw [hdst, hlen, inRange_iff (by rw [f_off hpre (by omega)]; omega), f_off hpre (by omega)] at h
    exact covF hpre p (by omega) (by omega)
  · rw [hzone, inRange_iff (by omega)] at h
    exact covF hpre p (by omega) (by omega)

omit [XHostV] in
/-- `memcpy`'s window into frame bytes `[o, o + 32768)`, its red zone at the frame's bottom. -/
theorem fWin {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o + 32768 ≤ 65672) {d : MachineData}
    (hdst : Memcpy.dst d = F m + BitVec.ofNat 64 o) (hlen : Memcpy.len d = 32768)
    (hsp : rspOf d = F m + BitVec.ofNat 64 40) : ∀ p, Memcpy.Wt d p → Wt m p := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  intro p hp
  rcases hp with h | h
  · rw [hdst, hlen, inRange_iff (by rw [f_off hpre (by omega)]; omega), f_off hpre (by omega)] at h
    exact covF hpre p (by omega) (by omega)
  · have hz : Memcpy.zone d = F m := by unfold Memcpy.zone; rw [hsp, BitVec.add_sub_cancel]
    rw [hz, inRange_iff (by omega)] at h
    exact covF hpre p (by omega) (by omega)

omit [XHostV] in
/-- `memcpy`'s window into item `i`'s slot, its red zone at the frame's bottom. -/
theorem sWin {m : MachineData} (hpre : Pre m) {i : Nat} (hslot : 32768 * (i - sOf m) + 32768 ≤ oLen m)
    {d : MachineData} (hdst : Memcpy.dst d = outR m + BitVec.ofNat 64 (32768 * (i - sOf m)))
    (hlen : Memcpy.len d = 32768) (hsp : rspOf d = F m + BitVec.ofNat 64 40) : ∀ p, Memcpy.Wt d p → Wt m p := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  intro p hp
  rcases hp with h | h
  · rw [hdst, hlen] at h
    exact .inl (h.widen hslot hpre.oNw (by decide))
  · have hz : Memcpy.zone d = F m := by unfold Memcpy.zone; rw [hsp, BitVec.add_sub_cancel]
    rw [hz, inRange_iff (by omega)] at h
    exact covF hpre p (by omega) (by omega)

/-- **The buffer zeroed**: `memset`. -/
theorem toSetW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : IH k m i st) :
    Eventually (wstep (Wt m)) (AS k m i) st := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hfal := f_al hpre
  have hwf := wf_EF hpre hH.fix (Host.addrOf (k + 29)).toBitVec
  have hm := match_SF (m := m) hH.rsp (Host.addrOf (k + 29)).toBitVec
  have hok := wO_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, h15⟩, hww⟩, hr⟩ := hok
  refine walk_thenW hp wO hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 65672) wO wO_w rfl (by decide) (covF hpre)) hH.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := hframe hm1 hwf hpre hww (by decide)
  have hk1 := hm1.kept hwf
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 40 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 40)
  have hdst : Memset.dst st1.data = F m + BitVec.ofNat 64 88 := (hm1.regs .rdi _ hdi).trans hH.r15
  have hlen : Memset.len st1.data = 32768 := by
    unfold Memset.len
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]
    rfl
  have hzone : Memset.zone st1.data = F m := by
    unfold Memset.zone
    rw [hsp1, BitVec.add_sub_cancel]
  have hbyte : Memset.byte st1.data = 0 := by
    unfold Memset.byte
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi]
    simp only [Sym.eval]
    rfl
  have hkst : Kept m.dmem st1.data.dmem := hH.fix.kept.trans hk1
  have hpreS : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hdst, hlen, hzone]
    · exact (hpre.kMap.shift (o := 88) (n' := 32768) (by decide)).of_kept hkst
    · exact hpre.kNw.shift (by decide) (by decide)
    · exact (hpre.kMap.mono (n' := 48) (by decide)).of_kept hkst
    · exact hpre.kNw.mono (by decide)
    · unfold Apart; rw [f_off hpre (by decide)]; omega
    · rw [hsp1, f_off hpre (by decide)]; omega
    · exact hm1.df.trans (hH.fix.df.trans hpre.df)
  refine call_leafW hpc1 hms hpreS (msWin hpre hdst hlen hzone) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hz, -, hf2, hsv⟩ := hQ
  rw [hdst, hlen, hbyte] at hz
  rw [hdst, hlen, hzone] at hf2
  have hf2' : SameOutside st1.data.dmem st2.data.dmem (InRange (F m + BitVec.ofNat 64 0) 32856) :=
    hf2.mono fun p h => by
      rcases h with h | h <;> revert h <;> range_omega
  have hkl : KeepsLoc m st.data.dmem st2.data.dmem := fun o ho => by
    rw [hf2.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega, hf1.word fun j hj => by range_omega]
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  refine ⟨hpc2, hH.ge, hH.lt, hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl), ?_, loc_step hH.loc hkl,
    fix_step (fix_step hH.fix hf1 (frame_in hpre hf1 (by decide)) hk1 hm1.df) hf2' (frame_in hpre hf2' (by decide)) hk2
      hsv.2.2,
    done_step (done_step hH.done (slots_of hpre hf1 (by decide) (Nat.le_of_lt hH.lt)))
      (slots_of hpre hf2' (by decide) (Nat.le_of_lt hH.lt)), fun o ho => ?_⟩
  · rw [hf2.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega, hf1.word fun j hj => by range_omega]
    exact hH.w56
  · rw [← buf_addr]
    exact word_zero_of hz ((hpre.kMap.shift (o := 88) (n' := 32768) (by decide)).of_kept (hkst.trans hk2)) (by omega)

/-- **The item copied out**: the buffer to the return value, then to its slot; the head with `i + 1`, or the
return. -/
theorem copyW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : AD k m i st) :
    Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ IH k m (i + 1) st') st := by
  have k0 := hpre.kNw; have o0 := hpre.oNw; have ko := hpre.ko
  unfold NoWrap at k0 o0
  unfold Apart at ko
  have hge := hH.ge; have hlt := hH.lt
  have hfn := f_nat hpre
  have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hwf := wf_EF hpre hH.fix (Host.addrOf (k + 107)).toBitVec
  have hm := match_SF (m := m) hH.rsp (Host.addrOf (k + 107)).toBitVec
  have hok := wC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, h14⟩, hbx⟩, h12⟩, h15⟩, hww⟩, hr⟩ := hok
  refine walk_thenW hp wC hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 65672) wC wC_w rfl (by decide) (covF hpre)) hH.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := hframe hm1 hwf hpre hww (by decide)
  have hk1 := hm1.kept hwf
  have hkst1 : Kept m.dmem st1.data.dmem := hH.fix.kept.trans hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 40 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 40)
  have hL : ∀ o, o + 8 ≤ 65680 → (Sym.load 0 o 8).eval (EF m st.data (Host.addrOf (k + 107)).toBitVec) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hpre.kMap.of_kept hH.fix.kept) ho
  have hpre1 := cpyPre hpre hkst1 (hm1.df.trans hH.fix.df) hsp1 (dst := F m + BitVec.ofNat 64 32856)
    (src := F m + BitVec.ofNat 64 88) ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 32856))
    ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 88))
    (by unfold Memcpy.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl)
    (hpre.kMap.shift (by decide)) (hpre.kNw.shift (by decide) (by decide)) (hpre.kMap.shift (by decide))
    (hpre.kNw.shift (by decide) (by decide))
      (by unfold Apart; rw [f_off hpre (by decide), f_off hpre (by decide)]; omega)
    (by unfold Apart; rw [f_off hpre (by decide)]; omega) (by unfold Apart; rw [f_off hpre (by decide)]; omega)
  refine call_leafW hpc1 hmc hpre1
    (fWin hpre (by decide) ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 32856))
      (by unfold Memcpy.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl) hsp1) fun st2 hpc2 hsp2 hQ2
        => ?_
  obtain ⟨hb2, -, hf2, hsv2⟩ := hQ2
  have hzone1 : Memcpy.zone st1.data = F m := by unfold Memcpy.zone; rw [hsp1, BitVec.add_sub_cancel]
  have hdst1 : Memcpy.dst st1.data = F m + BitVec.ofNat 64 32856 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 32856)
  have hsrc1 : Memcpy.src st1.data = F m + BitVec.ofNat 64 88 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 88)
  have hlen1 : Memcpy.len st1.data = 32768 := by
    unfold Memcpy.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  rw [hdst1, hsrc1, hlen1] at hb2
  rw [hdst1, hlen1, hzone1] at hf2
  have hf2' : SameOutside st1.data.dmem st2.data.dmem (InRange (F m + BitVec.ofNat 64 0) 65624) :=
    hf2.mono fun p h => by rcases h with h | h <;> revert h <;> range_omega
  have hkst2 : Kept m.dmem st2.data.dmem := hkst1.trans hsv2.2.1
  have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 48 := hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl)
  -- The second copy, to the slot.
  have hfx2 : Fix m st2.data := fix_step (fix_step hH.fix hf1 (frame_in hpre hf1 (by decide)) hk1 hm1.df) hf2'
    (frame_in hpre hf2' (by decide)) hsv2.2.1 hsv2.2.2
  have hwf2 := wf_EF hpre hfx2 (Host.addrOf (k + 111)).toBitVec
  have hm2 := match_SF (m := m) hsp2' (Host.addrOf (k + 111)).toBitVec
  have hok := wC2_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨di2, si2⟩, dx2⟩, sp2⟩, bx2⟩, r12_2⟩, r14_2⟩, r15_2⟩, ww2⟩, rr2⟩ := hok
  refine walk_thenW hp wC2 hwf2 (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 65672) wC2 wC2_w rfl (by decide) (covF hpre)) hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hf3 := hframe hm3 hwf2 hpre ww2 (by decide)
  have hk3 := hm3.kept hwf2
  have hsp3 : rspOf st3.data = F m + BitVec.ofNat 64 40 := (hm3.regs .rsp _ sp2).trans (eval_ptr rfl 40)
  have h14s : st2.data.regs.get64 .r14 = outR m + BitVec.ofNat 64 (32768 * (i - sOf m)) := by
    rw [hsv2.1 .r14 rfl, hm1.regs .r14 _ h14]
    show BinOp.apply .add .W64 ((Sym.load 0 72 8).eval _) (BinOp.apply .shl .W64 ((Sym.load 0 56 8).eval _)
      (BitVec.ofNat 64 15)) = _
    rw [hL 72 (by decide), hL 56 (by decide), hH.w56, hH.loc.w72]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 15) = 15 from rfl]
    exact slotA_eq hge
  have hslot : 32768 * (i - sOf m) + 32768 ≤ oLen m := by
    unfold oLen
    have : i - sOf m + 1 ≤ eOf m - sOf m := by omega
    have := Nat.mul_le_mul_left 32768 this
    rw [Nat.mul_add] at this
    omega
  have hkst3 : Kept m.dmem st3.data.dmem := hkst2.trans hk3
  have hr12 : st2.data.regs.get64 .r12 = F m + BitVec.ofNat 64 32856 :=
    (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ h12).trans (eval_ptr rfl 32856))
  have hdst3 : Memcpy.dst st3.data = outR m + BitVec.ofNat 64 (32768 * (i - sOf m)) :=
    (hm3.regs .rdi _ di2).trans h14s
  have hsrc3 : Memcpy.src st3.data = F m + BitVec.ofNat 64 32856 := (hm3.regs .rsi _ si2).trans hr12
  have hlen3 : Memcpy.len st3.data = 32768 := by
    unfold Memcpy.len; rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ dx2]; rfl
  have hsF : Apart (outR m + BitVec.ofNat 64 (32768 * (i - sOf m))) 32768 (F m + BitVec.ofNat 64 32856) 32768 :=
    hpre.ko.symm.shift hpre.oNw hpre.kNw hslot (by decide) (by decide) (by decide)
  have hsZ : Apart (outR m + BitVec.ofNat 64 (32768 * (i - sOf m))) 32768 (F m) 48 := by
    have h := hpre.ko.symm.shift hpre.oNw hpre.kNw (o' := 0) (m' := 48) hslot (by decide) (by decide) (by decide)
    rwa [BitVec.add_zero] at h
  have hpre3 := cpyPre hpre hkst3 (hm3.df.trans hfx2.df) hsp3 hdst3 hsrc3 hlen3 (hpre.oMap.shift hslot)
    (hpre.oNw.shift hslot (by decide)) (hpre.kMap.shift (by decide)) (hpre.kNw.shift (by decide) (by decide)) hsF hsZ
    (by unfold Apart; rw [f_off hpre (by decide)]; omega)
  refine call_leafW hpc3 hmc hpre3 (sWin hpre hslot hdst3 hlen3 hsp3) fun st4 hpc4 hsp4 hQ4 => ?_
  obtain ⟨hb4, -, hf4, hsv4⟩ := hQ4
  have hzone3 : Memcpy.zone st3.data = F m := by unfold Memcpy.zone; rw [hsp3, BitVec.add_sub_cancel]
  rw [hdst3, hsrc3, hlen3] at hb4
  rw [hdst3, hlen3, hzone3] at hf4
  have hkst4 : Kept m.dmem st4.data.dmem := hkst3.trans hsv4.2.1
  have hfx4 : Fix m st4.data := fix_step (fix_step hfx2 hf3 (frame_in hpre hf3 (by decide)) hk3 hm3.df) hf4
    (fun p h => by
      rcases h with h | h
      · exact .inl (h.widen hslot hpre.oNw (by decide))
      · exact .inr (h.mono (by decide))) hsv4.2.1 hsv4.2.2
  have hsp4' : rspOf st4.data = F m + BitVec.ofNat 64 48 := hsp4.trans (by rw [hsp3, BitVec.add_assoc]; rfl)
  -- The frame words kept from `st` to `st4`.
  have hkl : KeepsLoc m st.data.dmem st4.data.dmem := fun o ho => by
    rw [hf4.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega,
      hf3.word fun j hj => by range_omega,
      hf2.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega,
      hf1.word fun j hj => by range_omega]
  have hloc4 : Locals m st4.data := loc_step hH.loc hkl
  have hrbx : st4.data.regs.get64 .rbx = BitVec.ofNat 64 (i + 1) := by
    rw [hsv4.1 .rbx rfl, hm3.regs .rbx _ bx2, show (Sym.reg .rbx).eval _ = st2.data.regs.get64 .rbx from rfl,
      hsv2.1 .rbx rfl, hm1.regs .rbx _ hbx]
    show BinOp.apply .add .W64 ((Sym.load 0 56 8).eval _) (BitVec.ofNat 64 1) = _
    rw [hL 56 (by decide), hH.w56]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  have hr15 : st4.data.regs.get64 .r15 = F m + BitVec.ofNat 64 88 := by
    rw [hsv4.1 .r15 rfl, hm3.regs .r15 _ r15_2, show (Sym.reg .r15).eval _ = st2.data.regs.get64 .r15 from rfl,
      hsv2.1 .r15 rfl, hm1.regs .r15 _ h15]
    exact eval_ptr rfl 88
  have hslotw : ∀ o < 4096, word st4.data.dmem (outB m + BitVec.ofNat 64 (32768 * i + 8 * o)) = expOf m i o := by
    intro o ho
    rw [slot_eq hge, show 32768 * (i - sOf m) + 8 * o = 32768 * (i - sOf m) + 8 * o from rfl, ← BitVec.ofNat_add_ofNat,
      ← BitVec.add_assoc,
      word_of_bytesOf hb4 ((hpre.kMap.shift (o := 32856) (n' := 32768) (by decide)).of_kept hkst3)
        ((hpre.oMap.shift hslot).of_kept hkst4) (by omega),
      hf3.word fun j hj => by range_omega,
      word_of_bytesOf hb2 ((hpre.kMap.shift (o := 88) (n' := 32768) (by decide)).of_kept hkst1)
        ((hpre.kMap.shift (o := 32856) (n' := 32768) (by decide)).of_kept hkst2) (by omega),
      hf1.word fun j hj => by range_omega, buf_addr]
    exact hH.buf o ho
  have hdone4 : Done m st4.data.dmem (i + 1) := by
    intro i' h1 h2 o ho
    rcases Nat.lt_or_ge i' i with hi' | hi'
    · have hlt' : 32768 * (i' - sOf m) + 32768 ≤ 32768 * (i - sOf m) := by
        have : i' - sOf m + 1 ≤ i - sOf m := by omega
        have := Nat.mul_le_mul_left 32768 this
        rw [Nat.mul_add] at this
        omega
      rw [slot_eq h1, hf4.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega,
        hf3.word fun j hj => by range_omega, hf2.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega,
        hf1.word fun j hj => by range_omega, ← slot_eq h1]
      exact hH.done i' h1 hi' o ho
    · obtain rfl : i' = i := by omega
      exact hslotw o ho
  have hwf4 := wf_EF hpre hfx4 0
  have hm4 := match_SF (m := m) hsp4' 0
  have hok := wC3_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨sp5, r15_5⟩, w56_5⟩, ww5⟩, rr5⟩, sp6⟩, pops6⟩, ww6⟩, rr6⟩ := hok
  have hL4 : ∀ o, o + 8 ≤ 65680 → (Sym.load 0 o 8).eval (EF m st4.data 0) = word st4.data.dmem (F m + BitVec.ofNat 64 o)
    :=
    fun o ho => load_eq (r := 0) rfl (hpre.kMap.of_kept hkst4) ho
  have he : word st4.data.dmem (F m + BitVec.ofNat 64 80) = BitVec.ofNat 64 (eOf m) := by
    rw [hloc4.w80]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt hl).symm)
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.load 0 80 8))).eval (EF m st4.data 0) = b →
      (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [show (Sym.reg .rbx).eval (EF m st4.data 0) = _ from hrbx, hL4 80 (by decide), he] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h'])
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl] at this
  refine walk_thenW hp wC3 hwf4 (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 65672) wC3 wC3_w rfl (by decide) (covF hpre)) hpc4 hm4
      ⟨fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (.inr ?_),
    fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (.inl ?_), trivial⟩
  · have hn := (hcond _ hc5.1).mp rfl
    have hf5 := hframe hm5 hwf4 hpre ww5 (by decide)
    refine ⟨hpc5, by omega, by omega, (hm5.regs .rsp _ sp5).trans (eval_ptr rfl 48), (hm5.regs .r15 _ r15_5).trans hr15,
      ?_, loc_step hloc4 (keeps_of hpre hf5 (by decide)),
      fix_step hfx4 hf5 (frame_in hpre hf5 (by decide)) (hm5.kept hwf4) hm5.df,
      done_step hdone4 (slots_of hpre hf5 (by decide) (by omega))⟩
    rw [hm5.word hwf4 (r := 0) (sz := 65680) (by rw [rr5]; rfl) rfl (by decide), w56_5]
    exact hrbx
  · have hn : i + 1 = eOf m := by
      have := hcond _ hc5.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hf6 := hframe hm5 hwf4 hpre ww6 (by decide)
    have hfx6 := fix_step hfx4 hf6 (frame_in hpre hf6 (by decide)) (hm5.kept hwf4) hm5.df
    have hret : word st4.data.dmem (F m + BitVec.ofNat 64 65672) = word m.dmem (rspOf m) := by
      rw [hfx4.frame.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega, f_add]
    have hpc' : st5.pc = Int64.ofBitVec ((Sym.load 0 65672 8).eval (EF m st4.data 0)) := hpc5
    refine ⟨by rw [hpc', hL4 65672 (by decide), hret]; rfl,
      (hm5.regs .rsp _ sp6).trans ((eval_ptr rfl 65680).trans (by rw [← f_add m, BitVec.add_assoc]; rfl)),
      fun i' h1 h2 o ho => ?_, hfx6.frame, fun r hr => ?_, hfx6.kept, hfx6.df⟩
    · rw [(slots_of hpre hf6 (by decide) (Nat.le_refl _)) i' h1 h2 o ho]
      exact hdone4 i' h1 (by omega) o ho
    · have hmem : ∃ p ∈ pushL, p.1 = r := by
        cases r <;> simp_all [calleeSaved, pushL]
      obtain ⟨p, hp', rfl⟩ := hmem
      rw [hm5.regs p.1 _ (beq_iff_eq.mp (List.all_eq_true.mp pops6 p hp')), hL4 p.2 (by have := push_off p hp'; omega)]
      exact hloc4.push p hp'

/-! ## The fill -/

end

end

end X86.Pilot.WrittenTask
