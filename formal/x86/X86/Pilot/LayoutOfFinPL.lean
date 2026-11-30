module

public import X86.Pilot.LayoutOfFinS426
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfFinWalks2

/-!
# `cpu::layout::layout_of`: the placements' loop

A column of the loop: `None` stores `Placement::VIRTUAL` (`stepPL`), `Some` goes to 443 where its kappa and the next
offset are stored (`stepP443`); both end at the next head or past the loop (`pl_fin`). The loop (`ploop`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

theorem cmt_mono (ks : List (Option (BitVec 64))) (i : Nat) : ∀ d, (cmt ks i).length ≤ (cmt ks (i + d)).length
  | 0 => Nat.le_refl _
  | d + 1 => by
    refine Nat.le_trans (cmt_mono ks i d) ?_
    rw [← Nat.add_assoc]
    rcases Nat.lt_or_ge (i + d) ks.length with h | h
    · rw [cmt_succ h, List.length_append]; omega
    · unfold cmt; rw [List.take_of_length_le h, List.take_of_length_le (by omega)]; exact Nat.le_refl _

theorem cmt_lt {m : MachineData} {j : Nat} {v : BitVec 64} (hj : j < nCols) (h : entIs (ksOf m) j v) :
    (cmt (ksOf m) j).length < 94 := by
  have hjl : j < (ksOf m).length := by rw [ks_len]; exact hj
  have h1 := cmt_some h hjl
  have h2 := cmt_mono (ksOf m) (j + 1) (nCols - (j + 1))
  rw [show j + 1 + (nCols - (j + 1)) = (ksOf m).length by rw [ks_len]; omega, cmt_all, cmt_len, h1,
    List.length_append] at h2
  simp only [List.length_cons, List.length_nil] at h2
  omega

/-- Two offsets from one base, compared. -/
theorem addNe {b : BitVec 64} {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) (h : a ≠ c) :
    CmpOp.apply .eq .W64 (b + BitVec.ofNat 64 a) (b + BitVec.ofNat 64 c) = false := by
  simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq]
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

/-- The loop's test. -/
theorem rcxC {x y : BitVec 64} {j : Nat} (hx : x = BitVec.ofNat 64 nCols) (hy : y = BitVec.ofNat 64 j)
    (hj : j < nCols) :
    CmpOp.apply .eq .W64 x (BinOp.apply .add .W64 y (BitVec.ofNat 64 1)) = decide (j + 1 = nCols) := by
  have hnc : nCols = 158 := rfl
  rw [hx, hy, addN, eqN, lt64 (by omega), lt64 (by omega)]
  exact decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩

/-- Placement `j` of `ps` written at `pb`. -/
def PE (d : DataMem) (pb : BitVec 64) (ps : List (BitVec 64 × BitVec 64)) (j : Nat) : Prop :=
  ∀ h : j < ps.length, word d (pb + BitVec.ofNat 64 (16 * j)) = ps[j].1 ∧
    word d (pb + BitVec.ofNat 64 (16 * j + 8)) = ps[j].2

variable [XHost] [AllocModel]

/-- **`KE` through writes to bytes fresh at `d0`.** -/
theorem KE.fresh {m : MachineData} (hpre : Pre m) {d0 : DataMem} {st st' : MachineState} (h : KE m d0 st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ a, X a → d0.get? a = none)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df)
    (hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q) : KE m d0 st' := by
  have hw : ∀ o, o + 8 ≤ 944 → ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho j hj hx => by
    have := frame_some hpre h.k0 (o := o) (j := j) (by omega)
    rw [hX _ hx] at this; exact absurd this (by decide)
  exact KE.step hpre h (h.cf.keep hf (fun p hp => hw p.1 (ws_off m p hp).2) hdf hk)
    (h.fw.keep hf fun p hp => hw p.1 (by have := fwsE_off m p hp; omega)) hf
    (fun a ha => .inl (.inr (.inr (.inr (hX a ha))))) (fun q _ => hlv q) (h.kd.trans hk)

/-- **A column's leaf** back at the head or past the loop, its placement's words given. -/
theorem pl_fin {k : Nat} {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q cb : BitVec 64} {cc : Nat}
    {ob pb : BitVec 64} {j : Nat} {st : MachineState} (hb : PLB m d0 q cb cc ob pb j st) (hj : j < nCols)
    {R : List (BitVec 64 × Nat)} (hR2 : R[2]? = some (pb + BitVec.ofNat 64 (16 * j), 16))
    (hR0 : R[0]? = some (Fb m, 960))
    (hwf : (Env.ofMachine st.data R (fun _ => 0) 0).WF) (S : SState) (st1 : MachineState)
    (hm1 : Match (Env.ofMachine st.data R (fun _ => 0) 0) S st1.data)
    (hww : writesWithin S [(2, 0, 16)] = true) (hkp : kps S [.rax, .rbx, .rdx, .rbp, .r10, .r12, .r13, .r15] = true)
    (hcx : S.reg .rcx = some (.bin .add .W64 (.reg .rcx) (.lit 1)))
    (hr14 : S.reg .r14 = some (.bin .add .W64 (.lit 16) (.reg .r14))) (hsp : S.reg .rsp = some (.ptr 0 16))
    (hrsi : reg st1.data .rsi = ob + BitVec.ofNat 64 (8 * (cmt (ksOf m) (j + 1)).length))
    (hwe : PE st1.data.dmem pb (placements (ksOf m)) j) :
    (j + 1 < nCols → st1.pc = Host.addrOf (k + 438) → PLk k m d0 q cb cc ob pb (j + 1) st1) ∧
      (j + 1 = nCols → st1.pc = Host.addrOf (k + 463) → D463 k m d0 q cb cc ob pb st1) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hnc : nCols = 158 := rfl
  have hk0 := hb.ke.k0
  have hpn := hb.pbk.nw
  unfold NoWrap at hpn
  have heq : (pb + BitVec.ofNat 64 (16 * j)).toNat = pb.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have hbG := hb.pbk.rg
  have hbw := AllocModel.base_nw
  unfold Apart at hbG
  unfold NoWrap at hbw
  have f2 := frR hm1 hwf hww (r := 2) hR2 (by decide)
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (pb + BitVec.ofNat 64 (16 * j)) 16) := f2.mono
    fun a ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      rw [inRange_iff (by omega)]; omega
  have hlv : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq hf fun i hi hx => by
    rw [inRange_iff (by omega), heq, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hX : ∀ a, InRange (pb + BitVec.ofNat 64 (16 * j)) 16 a → d0.get? a = none := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := in_off' ha
    rw [off2]; exact hb.pbk.f0 _ (by omega)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hke : KE m d0 st1 := KE.fresh hpre hb.ke hf hX hk1 hm1.df hlv
  have hzb : ∀ {b : BitVec 64} {n : Nat}, Apart pb 2528 b n → NoWrap b n →
      ∀ i < n, ¬InRange (pb + BitVec.ofNat 64 (16 * j)) 16 (b + BitVec.ofNat 64 i) := fun ha hn i hi hin => by
    unfold Apart at ha
    unfold NoWrap at hn
    rw [inRange_iff (by omega), heq, toNat_add_ofNat _ _ (by omega)] at hin
    omega
  have heb := hb.eb.keepG (Z := InRange (pb + BitVec.ofNat 64 (16 * j)) 16) hf
    (fun a ha => .inr (.inr (.inr ha))) (hzb hb.pbk.aq hb.eb.kb.nw)
    (fun hc => hzb (hb.pbk.ac hc) (hb.eb.cv.own hc).2.2.2.1) (hzb hb.pbk.ao hb.eb.obk.nw) fun x _ => hlv x
  have hpb : PB d0 q cb cc ob pb st1.data.dmem :=
    ⟨hb.pbk.ne, (hlv _).trans hb.pbk.lv, hb.pbk.map.of_kept hk1, hb.pbk.nw, hb.pbk.rg, hb.pbk.f0, hb.pbk.aq,
      hb.pbk.ao, hb.pbk.ac⟩
  have hwp : ∀ o, o + 8 ≤ 16 * j →
      word st1.data.dmem (pb + BitVec.ofNat 64 o) = word st.data.dmem (pb + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun x hx hin => by
      rw [inRange_iff (by omega), heq, off2, toNat_add_ofNat _ _ (by omega)] at hin
      omega
  have hpw : PW st1.data.dmem pb (placements (ksOf m)) (j + 1) := fun i hi hij => by
    rcases Nat.lt_or_ge i j with hlt | hge
    · obtain ⟨e0, e8⟩ := hb.pw i hi hlt
      exact ⟨(hwp _ (by omega)).trans e0, (hwp _ (by omega)).trans e8⟩
    · obtain rfl : i = j := by omega
      exact hwe hi
  have hfw : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => hf.word fun i hi hx => by
    have := frame_some hpre hk0 (o := o) (j := i) (by omega)
    rw [hX _ hx] at this; exact absurd this (by decide)
  have hrs : rspOf st1.data = F m := ((reg_of hm1 hsp).trans (eval_ptr hR0 16)).trans (fb16 m)
  have hkr : ∀ r ∈ [Reg64.rax, .rbx, .rdx, .rbp, .r10, .r12, .r13, .r15], reg st1.data r = reg st.data r :=
    fun r hr => reg_all hm1 hkp hr
  have hrc : reg st1.data .rcx = BitVec.ofNat 64 (j + 1) := by
    refine (reg_of hm1 hcx).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
    rw [show st.data.regs.get64 .rcx = BitVec.ofNat 64 j from hb.rcx, addN]
  have hr14' : reg st1.data .r14 = BitVec.ofNat 64 (8 + 16 * (j + 1)) := by
    refine (reg_of hm1 hr14).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r14) = _
    rw [show st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 + 16 * j) from hb.r14, addN]
    congr 1; omega
  have hw : ∀ (o : Nat) (v : BitVec 64), word st.data.dmem (F m + BitVec.ofNat 64 o) = v → o + 8 ≤ 944 →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = v := fun o v h ho => (hfw o ho).trans h
  have hcap : capAt st1.data.dmem (F m + 144#64) = cc := by
    rw [← hb.w144]; unfold capAt; rw [show F m + 144#64 = F m + BitVec.ofNat 64 144 from rfl, hfw 144 (by omega)]
  have hP : PLB m d0 q cb cc ob pb (j + 1) st1 :=
    ⟨hrs, hke, hb.q0, heb, hpb, hpw, hw 16 _ hb.w16 (by omega), hw 64 _ hb.w64 (by omega), hcap,
      hw 504 _ hb.w504 (by omega), hw 512 _ hb.w512 (by omega), (hkr .rax (by simp)).trans hb.rax,
      (hkr .rbx (by simp)).trans hb.rbx, hrc, (hkr .rdx (by simp)).trans hb.rdx, hrsi,
      (hkr .rbp (by simp)).trans hb.rbp, (hkr .r10 (by simp)).trans hb.r10, (hkr .r12 (by simp)).trans hb.r12,
      (hkr .r13 (by simp)).trans hb.r13, hr14', (hkr .r15 (by simp)).trans hb.r15⟩
  exact ⟨fun hlt hpc1 => ⟨hpc1, hlt, hP⟩, fun he hpc1 => ⟨hpc1, by rw [← he]; exact hP⟩⟩

end

end X86.Pilot.LayoutOf
