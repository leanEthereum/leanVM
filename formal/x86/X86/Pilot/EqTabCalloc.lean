module

public import X86.Pilot.EqTabEntry

/-!
# `multilinear::eq_table`: `calloc(16384, 1)` for `low`, and the entry's two cases

From the entry walk's `calloc` leaf to its return (`AtB`); `entry` joins it with the tail case.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (outOf rP nOf)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- `calloc`'s stack: the frame 112 below the return address, its window below. -/
theorem stk112 {D : Nat} {m : MachineData} (hpre : Pre D m) : Stk 112 m := by
  have hN := nums hpre
  have zR := hN.zR
  have kN := hN.kN
  have zS := hN.zS
  have hW : (W 112 m).toNat = (rspOf m).toNat - (stack + 112) := toNat_below (by omega)
  obtain ⟨wm, wn, wg, -, -⟩ := sub hpre (b := W 112 m) (n := stack + 112 + 8) (by rw [hW, kN]; omega)
    (by rw [hW, kN]; omega)
  exact ⟨by omega, wm, wn, wg, hpre.df⟩

/-- **`calloc`**: from the entry walk's call leaf, `low`'s zeroed block. -/
theorem toAtB {D k : Nat} {m : MachineData} (hpre : Pre D m)
    (hcal : Spec (Labels.label "calloc") CallocPre (NonNull CallocPost)) {st1 : MachineState}
    (hm1 : Match (EA k m) wE.S0 st1.data) (hpc1 : Stop.Ok (EA k m) k st1 (.call "calloc" 22)) :
    Eventually (stepX) (fun st => ∃ q, AtB D k m q st) st1 := by
  obtain ⟨hBN, hBm, hBn, hBG, hBo, hBr⟩ := frame hpre
  have hwf := (match_E (k := k) hpre).1
  have hN := nums hpre
  have zR := hN.zR
  have kN := hN.kN
  have zS := hN.zS
  have hs := stk112 hpre
  ok_split wE_ok with e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 112 m) 112) := by
    have h := hm1.sameOutside_range hwf e13 (r := 0) (sz := 120) (lo := 0) (hi := 112) rfl (hBn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 112 m := (hm1.regs .rsp _ e3).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 120 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wE.S0.mem 0 o 8).eval (EA k m) := fun o ho =>
    hm1.word hwf (r := 0) (sz := 120) (by rw [e14]; rfl) rfl ho
  have hcf1 : CallFrame m (B m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (hW1 80 (by decide)).trans (by rw [e8]; rfl)
    · exact (hW1 88 (by decide)).trans (by rw [e9]; rfl)
    · exact (hW1 96 (by decide)).trans (by rw [e10]; rfl)
    · exact (hW1 104 (by decide)).trans (by rw [e11]; rfl)
    · refine (hW1 112 (by decide)).trans ?_
      rw [e12]
      show (EA k m).load 0 112 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hBm (by decide), b_add]
  have hdi : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = 16384 := by
    rw [show reg st1.data .rdi = BitVec.ofNat 64 16384 from hm1.regs .rdi _ e1,
      show reg st1.data .rsi = BitVec.ofNat 64 1 from hm1.regs .rsi _ e2, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  refine call_leaf (env := EA k m) (k := k) (i := 22) hpc1 hcal (mallocPre hs hsp1 hk1 hm1.df)
    fun st2 hpc2 hsp2 hq => .done _ ⟨reg st2.data .rax, ?_⟩
  obtain ⟨hp0, -, hF, hz, -, hadd, hfr, hfr1, hsv⟩ := afterCalloc hs hsp1 hk1 hf1 hq
  rw [hdi] at hF hz hadd hfr hfr1
  have hW : (W 112 m).toNat = (rspOf m).toNat - (stack + 112) := toNat_below (by omega)
  have wn := hs.wNw
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hcf2 : CallFrame m (B m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 80 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hBm _ (by omega)) hx
    · exact not_inRange_of_apart hBG hBn base_nw (by omega) hx
    · rw [inRange_iff (wn.mono (by omega)), hW, toNat_add_ofNat _ _ (by omega), hBN] at hx
      omega
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  refine ⟨hpc2, rfl, ⟨hp0, hF, hadd.1, hadd.2, hfr.mono fun a ha => ?_, hcf2, fun r hr => ?_⟩, hz,
    hsp2.trans (by rw [hsp1]; rfl), (hreg .r15 rfl).trans (hm1.regs .r15 _ e4),
    (hreg .r14 rfl).trans (hm1.regs .r14 _ e5), (hreg .rbx rfl).trans (hm1.regs .rbx _ e6)⟩
  · rcases ha with ha | ha | ha
    · exact .inr (.inr (fresh_none hF ha))
    · exact .inr (.inl ha)
    · refine .inl ?_
      rw [inRange_iff (wn.mono (by omega)), hW] at ha
      exact (inRange_iff (by have := hpre.wNw; unfold NoWrap at this; omega)).mpr ⟨by rw [kN]; omega,
        by rw [kN]; omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hreg .rbp rfl).trans (hm1.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp e7 .rbp (by simp))))
    · exact (hreg .r13 rfl).trans (hm1.regs .r13 _ (beq_iff_eq.mp (List.all_eq_true.mp e7 .r13 (by simp))))

/-- **The entry**: the tail case's return, or `low` from `calloc`. -/
theorem entry {D k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m)
    (hser : Spec (Labels.label serialL) EqTableSerial.Pre EqTableSerial.Post)
    (hcal : Spec (Labels.label "calloc") CallocPre (NonNull CallocPost)) :
    Eventually (stepX) (fun st => Ret D m st ∨ (15 < nOf m ∧ ∃ q, AtB D k m q st)) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hwf, hm⟩ := match_E (k := k) hpre
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have h : c15.eval (EA k m) = true := hc1.1
    rw [c15_eval] at h
    exact Eventually.mono (toAtB hpre hcal hm1 hpc1) fun _ hq => .inr ⟨of_decide_eq_true h, hq⟩
  · have h : c15.eval (EA k m) = false := hc1.1
    rw [c15_eval] at h
    have h' : ¬15 < (reg m .rdx).toNat := of_decide_eq_false h
    have hn : nOf m < 16 := by unfold nOf; omega
    exact Eventually.mono (tail hpre hn hser hm1 hpc1) fun _ h => .inl h

end

end

end X86.Pilot.EqTab
