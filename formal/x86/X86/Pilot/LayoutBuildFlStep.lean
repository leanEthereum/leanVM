module

public import X86.Pilot.LayoutBuildFlCols
public import X86.Pilot.LayoutBuildKWalks

/-!
# `cpu::layout::build`: the fill's dispatch (`FillOk`)

`wK0` from `AtC tw` (the slice's end reached: the other leaves refuted) to `dispatch(nT, New_call_10, &closure)`, the
closure's thirteen words at frame 264 (`flD`: what the dispatch entry knows), `dispatch`'s contract over `flF`
(`adispatchRg_step`, the tasks' contract `FillTasks`), and on the join the table's columns written (`flCols`): `At529`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildKWalks X86.Cfg
open X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.DispatchAllocRg
open X86.Code.F.Layout_build (code jumps)
open X86.End (stackWin dispatchLabel)

@[expose] public section

section
variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem nT_lt (m : MachineData) (t : Nat) : nT m t < 2 ^ 64 := by
  have : ht m t < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
  unfold nT nChunks chunk
  omega

/-- The closure's words at the dispatch leaf. -/
theorem lf_words {D k : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} {B : Bufs} {t : Nat}
    {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {st : MachineState} (h : Pre D TP m)
    (hA : AtC D V k m B t Pd pcap T vp (tw t) st) {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 529)).toBitVec) wK0.S0
      st1.data)
    (hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 529)).toBitVec).WF) :
    WordsAt st1.data.dmem (F m) (LF m B t T) := by
  obtain ⟨b0m, -, -⟩ := reg0 h
  have hk0 := hA.ts.bd.cf.kept
  ok_split wK0_ok with a_cs a_k a_ax a_dx a_si a_di a_sp a_ra a_368 a_360 a_352 a_344 a_336 a_328 a_320 a_312
    a_304 a_296 a_288 a_280 a_272 a_ww a_rg b_k b_dx b_sp b_88 b_56 b_ww b_rg c_k c_sp c_56 c_88 c_ww c_rg
  have hrg : wK0.S0.regions[0]? = some 760 := by rw [a_rg]; rfl
  have wd : ∀ o, o + 16 ≤ 760 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym wK0.S0.mem 0 (o + 8) 8).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 529)).toBitVec) :=
    fun o ho => fword hm1 hwf rfl hrg ho
  have fl : ∀ o v, (o, v) ∈ fws m B ++ LT m t Pd pcap ++ (LCt m B t T ++
      [(72, B.Wp + BitVec.ofNat 64 (16 * (tbase t + twid t))), (16, BitVec.ofNat 64 (nT m t)),
        (536, BitVec.ofNat 64 (nT m t))]) → o + 16 ≤ 760 →
      (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 529)).toBitVec).load 0 (o + 8) 8 = v := by
    intro o v hov ho
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
    exact hA.ts.fw _ hov
  have pt : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval
      (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 529)).toBitVec) = F m + BitVec.ofNat 64 o :=
    fun o => (eval_ptr rfl (o + 8)).trans (f_b0 m o).symm
  intro p hp
  simp only [LF, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [wd 264 (by decide), a_272]; exact pt 432
  · rw [wd 272 (by decide), a_280]; exact pt 104
  · rw [wd 280 (by decide), a_288]; exact pt 656
  · rw [wd 288 (by decide), a_296]; exact pt 120
  · rw [wd 296 (by decide), a_304]; exact fl 40 B.O (by simp [fws]) (by decide)
  · rw [wd 304 (by decide), a_312]; exact hA.r15
  · rw [wd 312 (by decide), a_320]; exact pt 240
  · rw [wd 320 (by decide), a_328]; exact pt 248
  · rw [wd 328 (by decide), a_336]; exact pt 392
  · rw [wd 336 (by decide), a_344]; exact hA.r12
  · rw [wd 344 (by decide), a_352]; rfl
  · rw [wd 352 (by decide), a_360]; exact fl 536 _ (by simp) (by decide)
  · rw [wd 360 (by decide), a_368]; exact fl 536 _ (by simp) (by decide)

/-- **What the fill's dispatch entry knows**, from `AtC tw` through `wK0`'s dispatch leaf. -/
theorem flD {D k : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} {B : Bufs} {t : Nat}
    {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {st : MachineState} (h : Pre D TP m)
    (hA : AtC D V k m B t Pd pcap T vp (tw t) st)
    (hlab : (Labels.label X86.Code.F.New_call_10.sym).toBitVec.toNat < 2 ^ 32) {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 529)).toBitVec) wK0.S0
      st1.data)
    (hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 529)).toBitVec).WF) :
    FlD D V m B t Pd pcap T vp st1.data := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  ok_split wK0_ok with a_cs a_k a_ax a_dx a_si a_di a_sp a_ra a_368 a_360 a_352 a_344 a_336 a_328 a_320 a_312
    a_304 a_296 a_288 a_280 a_272 a_ww a_rg b_k b_dx b_sp b_88 b_56 b_ww b_rg c_k c_sp c_56 c_88 c_ww c_rg
  have hk01 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ (LCt m B t T ++
      [(72, B.Wp + BitVec.ofNat 64 (16 * (tbase t + twid t))), (16, BitVec.ofNat 64 (nT m t)),
        (536, BitVec.ofNat 64 (nT m t))]))) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) (hT.fw p), hT.bd.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, fws, LT, LCt]) (by decide)
  have ord1 : OrdAt t st1.data.dmem (F m) := ordWithin rfl b0n (by decide) (hm1.sameOutside_within hwf a_ww) hT.ordAt
  have lf := lf_words h hA hm1 hwf
  have fw' : WordsAt st1.data.dmem (F m) (fws m B ++ LT m t Pd pcap ++ LD m B t T) := by
    intro p hp
    simp only [LD, List.mem_append] at hp
    rcases hp with (hp | hp) | (hp | hp) | hp
    · exact cf1.words p (List.mem_append_right _ (by simp [hp]))
    · exact cf1.words p (List.mem_append_right _ (by simp [hp]))
    · exact cf1.words p (List.mem_append_right _ (by simp [hp]))
    · exact cf1.words p (List.mem_append_right _ (by simp [hp]))
    · exact lf p hp
  have hdx : dataOf st1.data = F m + BitVec.ofNat 64 264 :=
    (hm1.regs .rdx _ a_dx).trans ((eval_ptr rfl 272).trans (f_b0 m 264).symm)
  refine ⟨(hm1.regs .rsp _ a_sp).trans (ptr0 rfl), hdx, ?_, ?_,
    TS.frame h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1 fw' ord1,
    TS.tasksFrame h hT hf1 (Nat.le_refl _) hA.tasks⟩
  · unfold DispatchKit.nOf
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ a_di]
    have hl : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 529)).toBitVec).load 0 544 8 =
        BitVec.ofNat 64 (nT m t) := by
      rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by decide), show 544 = 536 + 8 from rfl, ← f_b0]
      exact hT.fw (536, _) (List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    show ((Sym.load 0 544 8).eval _).toNat = _
    rw [show (Sym.load 0 544 8).eval _ = _ from hl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (nT_lt m t)
  · unfold DispatchKit.callOf
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ a_si]
    have e : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_10.sym)).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 529)).toBitVec) =
          (Labels.label X86.Code.F.New_call_10.sym).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_10.sym).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e]
    rfl

end

end

end X86.Pilot.LayoutBuild
