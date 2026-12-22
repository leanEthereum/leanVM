module

public import NativeRustcVmX64.Ring.Psi.Exec
import NativeRustcVm.Arrays.ReadLemmas
public meta import NativeRustcVmX64.Ring.Psi.Exec
public meta import NativeRustcVmX64.Spec.Field
public meta import NativeRustcVmX64.Spec.Ring

namespace NativeRustcVmX64.Ring.Psi

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript LeafFrame
open NativeRustcVm.Transcript (off off_add off_zero toNat_off inRange_off_iff inRange_off_self)
open NativeRustcVm (EWAt ewOf ewsOf WordAt ewOf_of_ewAt ewAt_of_mapped)
open NativeVm.Model NativeRustcVm.Ring NativeRustcVmX64.Vm.RingPsi

set_option Elab.async false

abbrev x (m : MachineData) := reg m .rsi
abbrev g (m : MachineData) := reg m .rdx
abbrev out (m : MachineData) := reg m .rdi
abbrev base (m : MachineData) := stackBelow m 96
abbrev tmp (m : MachineData) := off (base m) 16
abbrev W (m : MachineData) := InRange (x m) 24
abbrev Ctx (m : MachineData) := Body m 96 ringPsiStack slots (W m)
abbrev G (m : MachineData) := ewsOf m.dmem (g m) ringWidth
abbrev v (m : MachineData) := ewOf m.dmem (x m)
def partialPsi (m : MachineData) (j : Nat) := ((G m).take j).foldl psiStep (0, v m)
abbrev gp (m : MachineData) (j : Nat) := off (g m) (24 * j)
def term (m : MachineData) (j : Nat) := ewOf m.dmem (gp m j) * (partialPsi m j).2
abbrev gReg (m : MachineData) (j : Nat) := if j = 7 then gp m 7 else g m

structure Live (m : MachineData) (j : Nat) (a : EW) (active : Bool) (d : MachineData) : Prop where
  xr : reg d .r14 = x m
  gr : reg d .r15 = gReg m j
  tr : reg d .r13 = tmp m
  o : WordAt d.dmem (off (base m) 40) (UInt64.ofBitVec (out m))
  a0 : active = true → reg d .rbp = a.c0.toBitVec
  a1 : active = true → reg d .rbx = a.c1.toBitVec
  a2 : active = true → reg d .r12 = a.c2.toBitVec

variable {m : MachineData} {k : Nat}

private theorem hF : 96 ≤ ringPsiStack := by native_decide
private theorem hM : 96 + ewMulStack ≤ ringPsiStack := by native_decide
private theorem hS : 96 + ewSquareStack ≤ ringPsiStack := by native_decide
private theorem slotBounds : ∀ p ∈ slots, 48 ≤ p.1 ∧ p.1 + 8 ≤ 96 := by native_decide

private theorem wf {d : MachineData} {ret : BitVec 64} {rest : List (BitVec 64 × Nat)}
    (h : RingPsiPre m) (hk : Kept m.dmem d.dmem)
    (hm : ∀ p ∈ rest, Readable m p.1 p.2)
    (ha : ((base m, 104) :: rest).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    (frameEnv m d 96 rest (fun _ ↦ 0) ret).WF :=
  frame_wf ⟨fun i hi ↦ hk _ (frame_mapped h.1 hF i hi), frame_noWrap h.1 hF⟩
    (fun p hp ↦ ⟨fun i hi ↦ hk _ ((hm p hp).1 i hi), (hm p hp).2⟩) ha

private theorem bareWF {d : MachineData} {ret : BitVec 64} (h : RingPsiPre m)
    (hk : Kept m.dmem d.dmem) : (frameEnv m d 96 [] (fun _ ↦ 0) ret).WF :=
  wf h hk nofun (List.pairwise_singleton _ _)

private theorem xArea {L : Nat} (h : RingPsiPre m) : CallArea m 96 ringPsiStack L (W m) (InRange (x m) 24) :=
  externalArea h.1 hF h.2.1.1.2 h.2.1.2 (fun _ ↦ id)

private theorem missesFrame {a : BitVec 64} {n i : Nat} (h : RingPsiPre m)
    (ha : OffStack m a n ringPsiStack) (hn : NoWrap a n) (hi : i < 104) :
    ¬ InRange a n (off (base m) i) := by
  have hw := frame_noWrap h.1 hF
  exact fun hp ↦ NativeRustcVm.Apart.not_inRange (apart_frame ha h.1.1 hF) hn hw hp
    (inRange_off_self hi (by unfold NativeRustcVm.NoWrap at hw; omega))

private theorem missesLocal {o n i : Nat} (h : RingPsiPre m) (ho : o + n ≤ 104) (hi : i < 104)
    (ha : i < o ∨ o + n ≤ i) : ¬ InRange (off (base m) o) n (off (base m) i) := by
  have hw := frame_noWrap h.1 hF
  change ¬ NativeRustcVm.InRange (off (base m) o) n (off (base m) i)
  rw [inRange_off_iff (by unfold NativeRustcVm.NoWrap at hw; omega) (by unfold NativeRustcVm.NoWrap at hw; omega)]
  omega

private theorem missesLow {n i : Nat} (h : RingPsiPre m) (hn : n ≤ 104) (hi : i < 104)
    (hni : n ≤ i) : ¬ InRange (base m) n (off (base m) i) := by
  have ho : 0 + n ≤ 104 := by omega
  simpa only [off_zero] using missesLocal h ho hi (.inr (by omega))

private theorem missesStack {a : BitVec 64} {n i : Nat} (h : RingPsiPre m)
    (ha : OffStack m a n ringPsiStack) (hn : NoWrap a n) (hi : i < n) :
    ¬ StackWrites m ringPsiStack (off a i) := by
  have hN := h.1.1
  have hr := h.1.2.1
  have hb := stackBelow_toNat (m := m) (n := ringPsiStack) hN
  exact fun hp ↦ NativeRustcVm.Apart.not_inRange ha hn (by unfold NativeRustcVm.NoWrap; rw [hb]; omega)
    (inRange_off_self hi (by change a.toNat + n ≤ 2 ^ 64 at hn; omega)) (inRange_mono hp (by omega))

private theorem missesApart {a b : BitVec 64} {n l i : Nat} (ha : Apart a n b l)
    (hn : NoWrap a n) (hl : NoWrap b l) (hi : i < n) : ¬ InRange b l (off a i) :=
  fun hb ↦ NativeRustcVm.Apart.not_inRange ha hn hl
    (inRange_off_self hi (by change a.toNat + n ≤ 2 ^ 64 at hn; omega)) hb

private theorem keepSpill {d d' : MachineData} {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ i, 40 ≤ i → i < 48 → ¬ R (off (base m) i))
    (hw : WordAt d.dmem (off (base m) 40) (UInt64.ofBitVec (out m))) :
    WordAt d'.dmem (off (base m) 40) (UInt64.ofBitVec (out m)) := by
  refine NativeRustcVm.BytesAt.of_sameOutside hw hs fun i hi ↦ ?_
  rw [off_add]
  exact hR _ (by omega) (by have : i < 8 := hi; omega)

private theorem gSame {d : MachineData} (h : RingPsiPre m) (hd : Ctx m 0 d) {j : Nat} (hj : j < 8) :
    ewOf d.dmem (gp m j) = ewOf m.dmem (gp m j) := by
  apply NativeRustcVm.ewOf_congr
  intro i hi
  rw [off_add]
  have hpos : 24 * j + i < 192 := by omega
  apply hd.same
  rintro (hx | hs)
  · exact missesApart (NativeRustcVmX64.Transcript.Apart.symm' h.2.2.2.2.1)
      h.2.2.1.1.2 h.2.1.1.2 hpos hx
  · exact missesStack h h.2.2.1.2 h.2.2.1.1.2 hpos hs

private theorem partialPsi_succ {j : Nat} (hj : j < 8) :
    partialPsi m (j + 1) = ((partialPsi m j).1 + term m j, (partialPsi m j).2.square) := by
  have hl : j < (G m).length := by simpa [ringWidth] using hj
  unfold partialPsi
  rw [psi_take_succ _ _ hl, NativeRustcVm.getElem_ewsOf]
  rfl

private theorem sqIter_last (w : EW) (n : Nat) : EW.sqIter (n + 1) w = (EW.sqIter n w).square := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => exact ih w.square

private theorem partialPsi_pow (j : Nat) (hj : j ≤ 8) : (partialPsi m j).2 = EW.sqIter j (v m) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [partialPsi_succ (by omega), sqIter_last]; exact congrArg EW.square (ih (by omega))

private theorem partialPsi_sum : (partialPsi m 8).1 = ringPsi (v m) (arr m (g m) ringWidth) := by
  have hlen : (G m).length = 8 := by simp [ringWidth]
  rw [arr, ringPsi_toArray, ← hlen]
  simp only [partialPsi, List.take_length]

variable [Host]

private theorem blockLow {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {o t n : Nat} (h : RingPsiPre m) (hc : Ctx m o d)
    (hwf : (frameEnv m d 96 rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m d 96 rest (fun _ ↦ 0) ret) S d')
    (hs : MidOk 96 t slots S = true) (hn : n ≤ 96)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ n) : Ctx m t d' :=
  hc.block hwf hm hs (fun p hp ↦ (slotBounds p hp).2) fun q hq ↦
    lowFrame hwf hm (by omega) hw q fun hq' ↦
      hq ((localArea (W := W m) h.1 hF (L := 96) (o := 0) (n := n) (by native_decide)
        (by omega)).own q (by simpa only [off_zero] using hq'))

private theorem runMulCall (h : RingPsiPre m)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {env : Env} {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (hp : PcOk env (.call NativeRustcVmX64.Vm.EWMul.entryLabel) next st) (hc : Ctx m 0 st.data)
    {j : Nat} (hj : j < 8) (hdi : reg st.data .rdi = tmp m) (hsi : reg st.data .rsi = gp m j)
    (hdx : reg st.data .rdx = x m) (hx : EWAt st.data.dmem (x m) (partialPsi m j).2)
    (cont : ∀ fin, fin.pc = next → Ctx m 8 fin.data →
      EWAt fin.data.dmem (tmp m) (term m j) →
      EWAt fin.data.dmem (x m) (partialPsi m j).2 →
      SameOutside st.data.dmem fin.data.dmem
        (fun q ↦ InRange (tmp m) 24 q ∨ StackWrites st.data ewMulStack q) →
      Saved st.data fin.data → Eventually (step1 Host.exe) R fin) :
    Eventually (step1 Host.exe) R st := by
  have sp := hc.frame.sp.trans (off_zero _)
  have hpre : EWMulPre st.data := by
    unfold EWMulPre
    rw [hdi, hsi, hdx]
    refine ⟨stackOk_callee h.1 hc.frame.kept sp hM, argEW (localArg h.1 hM hc.frame (by native_decide) (by native_decide)),
      argEW (exteriorArg h.1 hM hc.frame h.2.2.1.1.1 h.2.2.1.1.2 h.2.2.1.2 (by native_decide)
        (by unfold ringWidth; omega)), ?_⟩
    simpa only [off_zero] using argEW (exteriorArg (o := 0) h.1 hM hc.frame
      h.2.1.1.1 h.2.1.1.2 h.2.1.2 (k := 24) (by native_decide) (by native_decide))
  refine call_then hp hmul hpre fun fin hpc hsp ⟨hw, hso, hsv⟩ ↦ ?_
  rw [hdi, hsi, hdx, gSame h hc hj, ewOf_of_ewAt hx] at hw
  rw [hdi] at hso
  have hR : CallArea m 96 ringPsiStack 48 (W m) _ :=
    (localArea h.1 hF (by native_decide) (by decide : 16 + 24 ≤ 48)).union (calleeArea h.1 hM sp)
  refine cont fin hpc (hc.call hR (by native_decide) hsv hsp hso slotBounds) hw (ewKeep hx hso ?_) hso hsv
  intro i hi
  rintro (ht | hs)
  · have hn : (base m).toNat + 104 ≤ 2 ^ 64 := frame_noWrap h.1 hF
    have ha := apart_frame h.2.1.2 h.1.1 hF
    have hf : NativeRustcVm.InRange (base m) 104 (off (x m) i) := by
      have hto := toNat_off (b := base m) (j := 16) (by omega)
      change InRange (off (base m) 16) 24 (off (x m) i) at ht
      rw [Sym.inRange_iff (by omega)] at ht
      rw [NativeRustcVm.inRange_iff (show NativeRustcVm.NoWrap (base m) 104 from hn)]
      omega
    exact NativeRustcVm.Apart.not_inRange ha h.2.1.1.2 hn
      (inRange_off_self hi (by have hw := h.2.1.1.2; change (x m).toNat + 24 ≤ 2 ^ 64 at hw; omega)) hf
  · exact missesStack h h.2.1.2 h.2.1.1.2 hi (inRange_callee sp h.1.2.1 h.1.1 hM hs).1

private theorem evalSum {E : Env} {r : Reg64} {o : Nat} {first : Bool} {a b : UInt64}
    (ha0 : first = true → a = 0) (ha : first = false → E.regs r = a.toBitVec)
    (hb : E.load 0 o 8 = b.toBitVec) :
    (sumReg first r o).eval E = (a ^^^ b).toBitVec := by
  cases first
  · change (Sym.bin .xor .W64 (.reg r) (.load 0 o 8)).eval E = (a ^^^ b).toBitVec
    rw [Arrays.eval_xor, UInt64.toBitVec_xor]
    exact congrArg₂ (· ^^^ ·) (ha rfl) hb
  · change E.load 0 o 8 = (a ^^^ b).toBitVec
    rw [ha0 rfl, UInt64.zero_xor]
    exact hb

private theorem runSq (h : RingPsiPre m) (hp : Placed code k)
    (hsq : Spec (Labels.label NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    (j : Fin 8) {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Host.addrOf (k + sqOff j)) (hc : Ctx m 8 st.data)
    (hl : Live m j (partialPsi m j).1 (j.val != 0) st.data)
    (hx : EWAt st.data.dmem (x m) (partialPsi m j).2) (ht : EWAt st.data.dmem (tmp m) (term m j))
    (cont : ∀ fin, fin.pc = Host.addrOf (k + afterSq j) → Ctx m 8 fin.data →
      Live m j (partialPsi m (j.val + 1)).1 true fin.data →
      EWAt fin.data.dmem (x m) (partialPsi m (j.val + 1)).2 →
      Eventually (step1 Host.exe) R fin) : Eventually (step1 Host.exe) R st := by
  let c := squareBlocks j
  let ret := (Host.addrOf (k + sqOff j + (sqB j).length)).toBitVec
  have hwf : (frameEnv m st.data 96 [(x m, 24)] (fun _ ↦ 0) ret).WF :=
    wf h hc.frame.kept (fun p hp ↦ by rw [List.mem_singleton] at hp; subst p; exact h.2.1.1)
      (List.pairwise_pair.mpr (apart_frame h.2.1.2 h.1.1 hF).symm)
  have hin : Match (frameEnv m st.data 96 [(x m, 24)] (fun _ ↦ 0) ret) sqS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, known_ptr rfl hl.xr, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of c.place c.nonempty hp) c.run hwf (fun _ _ ↦ rfl) hpc hin fun cs hm hcp ↦ ?_
  have hb := blockLow h hc hwf hm c.frame (by native_decide) c.writes
  have hso := lowFrame hwf hm (by decide : 40 ≤ 104) c.writes
  have hspill := keepSpill hso (fun i hi hi' ↦ missesLow h (by decide : 40 ≤ 104) (by omega) hi) hl.o
  have eDi : reg cs.data .rdi = x m := (hm.regs _ _ c.di).trans (by
    change (x m) + 0#64 = x m
    exact BitVec.add_zero _)
  have eSi : reg cs.data .rsi = tmp m := (hm.regs _ _ c.si).trans (eval_ptr0 16)
  have htmp : EWAt cs.data.dmem (tmp m) (partialPsi m j).2 := by
    have he := Arrays.ewAt_of_writes (r := 0) (o := 16) (b := base m) hm rfl (by native_decide)
      c.copy0 c.copy1 c.copy2
    change EWAt cs.data.dmem (tmp m) (ewArg ((frameEnv m st.data 96 [(x m, 24)] _ ret).load 1 0 8)
      ((frameEnv m st.data 96 [(x m, 24)] _ ret).load 1 8 8)
      ((frameEnv m st.data 96 [(x m, 24)] _ ret).load 1 16 8)) at he
    let E := frameEnv m st.data 96 [(x m, 24)] (fun _ ↦ 0) ret
    have eq : ewArg (E.load 1 0 8) (E.load 1 8 8) (E.load 1 16 8) = (partialPsi m j).2 := by
      refine (Arrays.ewOf_loads E 1 0).symm.trans ?_
      change ewOf st.data.dmem (x m + 0#64) = _
      rw [BitVec.add_zero]
      exact ewOf_of_ewAt hx
    rw [← eq]
    exact he
  have sp := hb.frame.sp.trans (off_zero _)
  have ha := exteriorArg (o := 0) (k := 24) h.1 hS hb.frame h.2.1.1.1 h.2.1.1.2 h.2.1.2
    (by native_decide) (by native_decide)
  have hpre : EWSquarePre cs.data := by
    unfold EWSquarePre
    rw [eDi, eSi]
    exact ⟨stackOk_callee h.1 hb.frame.kept sp hS, by simpa only [off_zero] using argEW ha,
      argEW (localArg h.1 hS hb.frame (by native_decide) (by native_decide))⟩
  refine call_then hcp hsq hpre fun fin hpc' hsp ⟨hout, hchange, hsv⟩ ↦ ?_
  have hpow : (partialPsi m (j.val + 1)).2 = (partialPsi m j).2.square :=
    congrArg Prod.snd (partialPsi_succ (m := m) j.isLt)
  rw [eDi, eSi, ewOf_of_ewAt htmp, ← hpow] at hout
  rw [eDi] at hchange
  have hcallee : CallArea m 96 ringPsiStack 40 (W m) _ := calleeArea h.1 hS sp
  refine cont fin (hpc'.trans (by rw [Nat.add_assoc, c.next]))
    (hb.call ((xArea h).union hcallee) (by native_decide) hsv hsp hchange
      fun p hp ↦ by have := slotBounds p hp; omega) ?_ hout
  have hsum : (partialPsi m (j.val + 1)).1 = (partialPsi m j).1 + term m j :=
    congrArg Prod.fst (partialPsi_succ j.isLt)
  have ht1 := (NativeRustcVm.ewAt_iff.mp ht).2.1
  have ht2 := (NativeRustcVm.ewAt_iff.mp ht).2.2
  change WordAt st.data.dmem (tmp m + BitVec.ofNat 64 8) (term m j).c1 at ht1
  change WordAt st.data.dmem (tmp m + BitVec.ofNat 64 16) (term m j).c2 at ht2
  rw [off_add] at ht1 ht2
  refine ⟨(hsv.1 .r14 rfl).trans ((hm.regs _ _ c.r14).trans (BitVec.add_zero _)),
    (hsv.1 .r15 rfl).trans ((hm.regs _ _ c.r15).trans hl.gr),
    (hsv.1 .r13 rfl).trans ((hm.regs _ _ c.r13).trans hl.tr),
    keepSpill hchange (fun i hi hi' ↦ by
      rintro (hx | hs)
      · exact missesFrame h h.2.1.2 h.2.1.1.2 (by omega) hx
      · exact hcallee.spared i hi (by omega) hs) hspill, ?_, ?_, ?_⟩
  · intro _
    rw [hsum, EW.add_def]
    refine (hsv.1 .rbp rfl).trans ((hm.regs _ _ c.rbp).trans (evalSum ?_ ?_ ?_))
    · intro hj
      have hj' : j.val = 0 := beq_iff_eq.mp hj
      rw [hj']; rfl
    · intro hj
      exact hl.a0 (by simp only [bne, hj, Bool.not_false])
    · exact load_ofMachine (o := 16) rfl (NativeRustcVm.ewAt_iff.mp ht).1
  · intro _
    rw [hsum, EW.add_def]
    refine (hsv.1 .rbx rfl).trans ((hm.regs _ _ c.rbx).trans (evalSum ?_ ?_ ?_))
    · intro hj
      have hj' : j.val = 0 := beq_iff_eq.mp hj
      rw [hj']; rfl
    · intro hj
      exact hl.a1 (by simp only [bne, hj, Bool.not_false])
    · exact load_ofMachine (o := 24) rfl ht1
  · intro _
    rw [hsum, EW.add_def]
    refine (hsv.1 .r12 rfl).trans ((hm.regs _ _ c.r12).trans (evalSum ?_ ?_ ?_))
    · intro hj
      have hj' : j.val = 0 := beq_iff_eq.mp hj
      rw [hj']; rfl
    · intro hj
      exact hl.a2 (by simp only [bne, hj, Bool.not_false])
    · exact load_ofMachine (o := 32) rfl ht2

private theorem runMul (h : RingPsiPre m) (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (j : Fin 7) {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Host.addrOf (k + mulOff j)) (hc : Ctx m 8 st.data)
    (hl : Live m j (partialPsi m (j.val + 1)).1 true st.data)
    (hx : EWAt st.data.dmem (x m) (partialPsi m (j.val + 1)).2)
    (cont : ∀ fin, fin.pc = Host.addrOf (k + sqOff ⟨j.val + 1, by omega⟩) → Ctx m 8 fin.data →
      Live m (j.val + 1) (partialPsi m (j.val + 1)).1 true fin.data →
      EWAt fin.data.dmem (x m) (partialPsi m (j.val + 1)).2 →
      EWAt fin.data.dmem (tmp m) (term m (j.val + 1)) →
      Eventually (step1 Host.exe) R fin) : Eventually (step1 Host.exe) R st := by
  let c := multiplyBlocks j
  let ret := (Host.addrOf (k + mulOff j + (mulB j).length)).toBitVec
  have hwf := bareWF (ret := ret) h hc.frame.kept
  have hin : Match (frameEnv m st.data 96 [] (fun _ ↦ 0) ret) mulS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hc.frame.rsp_eval, hl.tr.trans (eval_ptr0 16).symm, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of c.place c.nonempty hp) c.run hwf (fun _ _ ↦ rfl) hpc hin fun cs hm hcp ↦ ?_
  have hb := blockLow h hc hwf hm c.frame (by native_decide) c.writes
  have hso := lowFrame hwf hm (by decide : 8 ≤ 104) c.writes
  have hspill := keepSpill hso (fun i hi hi' ↦
    missesLow h (by decide : 8 ≤ 104) (by omega) (by omega)) hl.o
  have hg : reg st.data .r15 = g m := by rw [hl.gr, gReg, ite_eq_right (by omega)]
  have eDi : reg cs.data .rdi = tmp m := (hm.regs _ _ c.di).trans (eval_ptr0 16)
  have eSi : reg cs.data .rsi = gp m (j.val + 1) := by
    rw [show reg cs.data .rsi = _ from hm.regs _ _ c.si]
    by_cases hj : j.val = 6
    · simp [hj, Arrays.eval_add, Sym.eval, Env.ofMachine_regs, hg, BitVec.add_comm]
    · simp [beq_eq_false_iff_ne.mpr hj, Arrays.eval_add, Sym.eval, Env.ofMachine_regs, hg]
  have eDx : reg cs.data .rdx = x m := (hm.regs _ _ c.dx).trans hl.xr
  have hxc := ewKeep hx hso (fun i hi hq ↦ by
    have hf := frame_noWrap h.1 hF
    exact NativeRustcVm.Apart.not_inRange (apart_frame h.2.1.2 h.1.1 hF) h.2.1.1.2 hf
      (inRange_off_self hi (by have hw := h.2.1.1.2; change (x m).toNat + 24 ≤ 2 ^ 64 at hw; omega))
      (inRange_mono hq (by native_decide)))
  refine runMulCall h hmul hcp hb (by omega) eDi eSi eDx hxc
    fun fin hpc' hc' hprod hx' hchg hsv ↦ ?_
  have hcallee : CallArea m 96 ringPsiStack 40 (W m) _ :=
    calleeArea h.1 hM (hb.frame.sp.trans (off_zero _))
  refine cont fin (hpc'.trans (by rw [Nat.add_assoc, c.next])) hc' ⟨?_, ?_, ?_,
    keepSpill hchg (fun i hi hi' ↦ by
      rintro (ht | hs)
      · exact missesLocal h (by decide : 16 + 24 ≤ 104) (by omega) (.inr (by omega)) ht
      · exact hcallee.spared i hi (by omega) hs) hspill, ?_, ?_, ?_⟩ hx' hprod
  · exact (hsv.1 .r14 rfl).trans ((hm.regs _ _ c.r14).trans hl.xr)
  · rw [show reg fin.data .r15 = _ from (hsv.1 .r15 rfl).trans (hm.regs _ _ c.r15)]
    by_cases hj : j.val = 6
    · simp [hj, gReg, Arrays.eval_add, Sym.eval, Env.ofMachine_regs, hg, BitVec.add_comm]
    · have h7 : j.val + 1 ≠ 7 := by omega
      simp [beq_eq_false_iff_ne.mpr hj, gReg, h7, Sym.eval, Env.ofMachine_regs, hg]
  · exact (hsv.1 .r13 rfl).trans ((hm.regs _ _ c.r13).trans (eval_ptr0 16))
  · exact fun _ ↦ (hsv.1 .rbp rfl).trans ((hm.regs _ _ c.rbp).trans (hl.a0 rfl))
  · exact fun _ ↦ (hsv.1 .rbx rfl).trans ((hm.regs _ _ c.rbx).trans (hl.a1 rfl))
  · exact fun _ ↦ (hsv.1 .r12 rfl).trans ((hm.regs _ _ c.r12).trans (hl.a2 rfl))

private theorem finish (h : RingPsiPre m) (hp : Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b16Offset)) (hc : Ctx m 8 st.data)
    (hl : Live m 7 (partialPsi m 8).1 true st.data) (hx : EWAt st.data.dmem (x m) (partialPsi m 8).2) :
    Eventually (step1 Host.exe) (fun fin ↦ fin.pc = retOf m ∧ rspOf fin.data = rspOf m + 8#64 ∧
      RingPsiPost m fin.data) st := by
  have hwf : (frameEnv m st.data 96 [(out m, 24)] (fun _ ↦ 0) 0).WF :=
    wf h hc.frame.kept (fun p hp ↦ by rw [List.mem_singleton] at hp; subst p; exact h.2.2.2.1.1)
      (List.pairwise_pair.mpr (apart_frame h.2.2.2.1.2 h.1.1 hF).symm)
  have hin : Match (frameEnv m st.data 96 [(out m, 24)] (fun _ ↦ 0) 0) retS st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, trivial⟩ trivial trivial ⟨?_, trivial⟩
    exact (load_ofMachine (o := 40) rfl hl.o).trans (BitVec.add_zero _).symm
  refine exec_at (infix_of b16_in_code (by simp [b16]) hp) run_b16 hwf nofun hpc hin fun fin hm hpc' ↦ ?_
  obtain ⟨hsv, hsp⟩ := hc.frame.epilogue hwf hm (by native_decide)
  have hso := sameOutside_low hwf hm (r := 1) rfl (by decide : 24 ≤ 24) (by native_decide)
  have hout := Arrays.ewAt_of_writes (r := 1) (o := 0) (b := out m) hm rfl (by native_decide)
    (u := .reg .rbp) (v := .reg .rbx) (w := .reg .r12)
    (by native_decide) (by native_decide) (by native_decide)
  have hout' : EWAt fin.data.dmem (out m) (partialPsi m 8).1 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Sym.eval, Env.ofMachine_regs,
      hl.a0 rfl, hl.a1 rfl, hl.a2 rfl, ewArg, UInt64.ofBitVec_toBitVec] using hout
  have hx' := ewKeep hx hso (fun i hi ↦ missesApart h.2.2.2.2.2 h.2.1.1.2 h.2.2.2.1.1.2 hi)
  have hret := hc.frame.load_ret (rest := [(out m, 24)]) (vars := fun _ ↦ 0) (ret := 0) h.1 hF
  refine .done _ ⟨hpc'.trans hret, hsp, ?_, ?_, ?_, hsv⟩
  · simpa only [partialPsi_sum] using hout'
  · simpa only [partialPsi_pow 8 (by native_decide), ringWidth] using hx'
  · intro p hq
    exact (hso p (fun h' ↦ hq (.inl h'))).trans (hc.same p (fun h' ↦ hq (.inr h')))

public theorem ringPsi_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsq : Spec (Labels.label NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost) :
    Spec (Labels.label NativeRustcVmX64.Vm.RingPsi.entryLabel) RingPsiPre RingPsiPost := by
  intro m h
  let ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hwf := bareWF (ret := ret) h (fun _ hp ↦ hp)
  have hin : Match (frameEnv m m 96 [] (fun _ ↦ 0) ret) entry m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨Frame.entry.rsp_eval, trivial⟩ trivial trivial trivial
  rw [hp.label NativeRustcVmX64.Vm.RingPsi.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf (fun _ _ ↦ rfl) hin fun cs hm hcp ↦ ?_
  have hso := lowFrame hwf hm (by decide : 96 ≤ 104) (by native_decide)
  have hc : Ctx m 0 cs.data :=
    ⟨Frame.entry.of_prologue hwf hm (by native_decide) (fun p hp ↦ (slotBounds p hp).2) (by native_decide),
      NativeRustcVm.SameOutside.mono hso fun q hq ↦ (localArea (W := W m) h.1 hF (L := 96) (o := 0) (n := 96)
        (by native_decide) (by native_decide)).own q (by simpa only [off_zero] using hq)⟩
  have hspill : WordAt cs.data.dmem (off (base m) 40) (UInt64.ofBitVec (out m)) :=
    wordAt_write (r := 0) (o := 40) (b := base m) hm rfl (by native_decide) (v := .reg .rdi) (by native_decide)
  have eDi : reg cs.data .rdi = tmp m := (hm.regs _ (.ptr 0 16) rfl).trans (eval_ptr0 16)
  have eSi : reg cs.data .rsi = gp m 0 := (hm.regs _ (.reg .rdx) rfl).trans (off_zero _).symm
  have eDx : reg cs.data .rdx = x m := hm.regs _ (.reg .rsi) rfl
  have hx₀ : EWAt m.dmem (x m) (v m) := ewAt_of_mapped h.2.1.1.1
  refine runMulCall h hmul hcp hc (j := 0) (by native_decide) eDi eSi eDx (ewKeep hx₀ hso ?_)
    fun st hpc ht hprod hx hchg hsv ↦ ?_
  · intro i hi hq
    have hf := frame_noWrap h.1 hF
    exact NativeRustcVm.Apart.not_inRange (apart_frame h.2.1.2 h.1.1 hF) h.2.1.1.2 hf
      (inRange_off_self hi (by have hw := h.2.1.1.2; change (x m).toNat + 24 ≤ 2 ^ 64 at hw; omega))
      (inRange_mono hq (by native_decide))
  have hcallee : CallArea m 96 ringPsiStack 40 (W m) _ :=
    calleeArea h.1 hM (hc.frame.sp.trans (off_zero _))
  have hl : Live m 0 (partialPsi m 0).1 false st.data :=
    ⟨(hsv.1 .r14 rfl).trans (hm.regs _ (.reg .rsi) rfl),
      (hsv.1 .r15 rfl).trans (hm.regs _ (.reg .rdx) rfl),
      (hsv.1 .r13 rfl).trans ((hm.regs _ (.ptr 0 16) rfl).trans (eval_ptr0 16)),
      keepSpill hchg (fun i hi hi' ↦ by
        rintro (ht | hs)
        · exact missesLocal h (by decide : 16 + 24 ≤ 104) (by omega) (.inr (by omega)) ht
        · exact hcallee.spared i hi (by omega) hs) hspill, nofun, nofun, nofun⟩
  refine runSq h hp hsq 0 (hpc.trans (by rw [Nat.add_assoc]; rfl)) ht hl hx hprod fun _ hpc hc hl hx ↦ ?_
  refine runMul h hp hmul 0 hpc hc hl hx fun _ hpc hc hl hx hw ↦ ?_
  refine runSq h hp hsq 1 hpc hc hl hx hw fun _ hpc hc hl hx ↦ ?_
  refine runMul h hp hmul 1 hpc hc hl hx fun _ hpc hc hl hx hw ↦ ?_
  refine runSq h hp hsq 2 hpc hc hl hx hw fun _ hpc hc hl hx ↦ ?_
  refine runMul h hp hmul 2 hpc hc hl hx fun _ hpc hc hl hx hw ↦ ?_
  refine runSq h hp hsq 3 hpc hc hl hx hw fun _ hpc hc hl hx ↦ ?_
  refine runMul h hp hmul 3 hpc hc hl hx fun _ hpc hc hl hx hw ↦ ?_
  refine runSq h hp hsq 4 hpc hc hl hx hw fun _ hpc hc hl hx ↦ ?_
  refine runMul h hp hmul 4 hpc hc hl hx fun _ hpc hc hl hx hw ↦ ?_
  refine runSq h hp hsq 5 hpc hc hl hx hw fun _ hpc hc hl hx ↦ ?_
  refine runMul h hp hmul 5 hpc hc hl hx fun _ hpc hc hl hx hw ↦ ?_
  refine runSq h hp hsq 6 hpc hc hl hx hw fun _ hpc hc hl hx ↦ ?_
  refine runMul h hp hmul 6 hpc hc hl hx fun _ hpc hc hl hx hw ↦ ?_
  exact runSq h hp hsq 7 hpc hc hl hx hw fun _ hf hc hl hx ↦ finish h hp hf hc hl hx
end NativeRustcVmX64.Ring.Psi
