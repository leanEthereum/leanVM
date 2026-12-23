module

public import NativeRustcVmX64.Ring.Weight.Exec
public import NativeRustcVmX64.Ring.Weight.Model
public import Bridge.Elf.X64.Spec.Mem
public import NativeRustcVmX64.Got
public meta import NativeRustcVmX64.Ring.Weight.Exec
public meta import NativeRustcVmX64.Spec.Field

namespace NativeRustcVmX64.Ring.Weight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Arrays
open NativeRustcVmX64.Ring.LeafFrame NativeRustcVmX64.Vm.RingWeight NativeVm.Model
open NativeRustcVm (EWAt ewOf WordAt wordOf)
open NativeRustcVm.Ring (coeffCount)
open NativeRustcVm.Transcript (off off_add off_zero toNat_off inRange_off_iff inRange_off_self)

public section

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

abbrev F := 1104
abbrev N := ringWeightStack
abbrev fb (m : MachineData) := stackBelow m F
abbrev out (m : MachineData) := reg m .rdi
abbrev rPtr (m : MachineData) := reg m .rsi
abbrev qPtr (m : MachineData) := reg m .rcx
abbrev cPtr (m : MachineData) := reg m .r9
abbrev nR (m : MachineData) := (reg m .rdx).toNat
abbrev nQ (m : MachineData) := (reg m .r8).toNat
abbrev mn (m : MachineData) := min (nR m) (nQ m)
abbrev rL (m : MachineData) := slice m (rPtr m) (reg m .rdx)
abbrev qL (m : MachineData) := slice m (qPtr m) (reg m .r8)
abbrev cL (m : MachineData) := arr m (cPtr m) coeffCount
abbrev A (m : MachineData) (k : Nat) := accW (rL m) (qL m) (cL m) k
abbrev total (d : MachineData) := ewArg (reg d .rsi) (reg d .rdx) (reg d .rcx)
abbrev power (m : MachineData) (i : Nat) := off (fb m) (powerOff i)
abbrev localEW (m d : MachineData) (i : Nat) (x : EW) := EWAt d.dmem (off (fb m) i) x
abbrev localWord (m d : MachineData) (i : Nat) (x : BitVec 64) :=
  WordAt d.dmem (off (fb m) i) (UInt64.ofBitVec x)
abbrev Ctx (m : MachineData) := Body m F N slots (fun _ ↦ False)
abbrev E (m d : MachineData) (rs : List (BitVec 64 × Nat)) (ret : BitVec 64) :=
  frameEnv m d F rs (fun _ ↦ 0) ret

/-- Values live across the copies that initialize the powers array. -/
structure CopyLive (m d : MachineData) : Prop where
  r13 : reg d .r13 = reg m .rdx
  r15 : reg d .r15 = rPtr m
  r12 : reg d .r12 = cPtr m
  rbx : reg d .rbx = reg m .r8
  rax : reg d .rax = BitVec.ofNat 64 (8 * nR m)
  out : localWord m d 128 (out m)
  qPtr : localWord m d 144 (qPtr m)

structure PowAt (m d : MachineData) (f : Nat → EW) : Prop where
  atCell : ∀ i < nR m, EWAt d.dmem (power m i) (f i)

abbrev R (m : MachineData) (i : Nat) := ewOf m.dmem (off (rPtr m) (24 * i))
abbrev Q (m : MachineData) (i : Nat) := ewOf m.dmem (off (qPtr m) (24 * i))
abbrev C (m : MachineData) (i : Nat) := ewOf m.dmem (off (cPtr m) (24 * i))
abbrev P (m : MachineData) (k i : Nat) := (A m k).2[i]?.getD 0
abbrev T (m : MachineData) (k : Nat) := (A m k).1
abbrev part (m : MachineData) (k i : Nat) := prodPart (A m k).2 (qL m) (C m k) i
abbrev term (m : MachineData) (k : Nat) := prodOf (A m k).2 (qL m) (C m k)

abbrev frameLe : F ≤ N := by native_decide
abbrev mulLe : F + ewMulStack ≤ N := by native_decide
abbrev sqLe : F + ewSquareStack ≤ N := by native_decide
abbrev slotsBounds : ∀ p ∈ slots, 1056 ≤ p.1 ∧ p.1 + 8 ≤ F := by native_decide
abbrev slotsCs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide

theorem rSize (m : MachineData) : (rL m).size = nR m := by simp [slice]
theorem qSize (m : MachineData) : (qL m).size = nQ m := by simp [slice]
theorem cSize (m : MachineData) : (cL m).size = 64 := by simp [arr, coeffCount]
theorem pSize (m : MachineData) (k : Nat) : (A m k).2.size = nR m := size_accW.trans (rSize m)

theorem cEq (m : MachineData) {i : Nat} (hi : i < 64) : (cL m)[i]'(by rwa [cSize]) = C m i := by
  simp [arr, NativeRustcVm.getElem_ewsOf]

theorem rEq (m : MachineData) {i : Nat} (hi : i < nR m) : (rL m)[i]'(by rwa [rSize]) = R m i := by
  simp [slice, NativeRustcVm.getElem_ewsOf]

theorem qEq (m : MachineData) {i : Nat} (hi : i < nQ m) : (qL m)[i]'(by rwa [qSize]) = Q m i := by
  simp [slice, NativeRustcVm.getElem_ewsOf]

theorem pEq (m : MachineData) (k : Nat) {i : Nat} (hi : i < nR m) :
    P m k i = (A m k).2[i]'(by rwa [pSize]) := by
  unfold P
  rw [Array.getElem?_eq_getElem (by rwa [pSize])]; rfl

theorem pZero (m : MachineData) {i : Nat} (hi : i < nR m) : P m 0 i = R m i := by
  rw [pEq m 0 hi]; exact rEq m hi

theorem tZero (m : MachineData) : T m 0 = 0 := rfl

theorem tNext (m : MachineData) {k : Nat} (hk : k < 64) : T m (k + 1) = T m k + term m k := by
  have h := accW_succ (r := rL m) (r' := qL m) (c := cL m) (by rwa [cSize])
  exact (congrArg Prod.fst h).trans (by rw [cEq m hk]; rfl)

theorem pNext (m : MachineData) {k i : Nat} (hk : k < 64) (hi : i < nR m) :
    P m (k + 1) i = (P m k i).square := by
  rw [pEq m (k + 1) hi, pEq m k hi]
  have h : A m (k + 1) = wStep (qL m) (A m k) ((cL m)[k]'(by rwa [cSize])) :=
    accW_succ (by rwa [cSize])
  simp only [h, wStep, Array.getElem_map]

theorem partNext (m : MachineData) (k : Nat) {i : Nat} (hi : i < mn m) :
    part m k (i + 1) = part m k i * (1 + P m k i + Q m i) := by
  have hr := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hq := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  unfold part
  rw [prodPart_succ (by rwa [pSize]) (by rwa [qSize]), pEq m k hr, qEq m hq]

theorem termPart (m : MachineData) (k : Nat) : term m k = part m k (mn m) := by
  rw [term, prodOf_eq, pSize, qSize]
theorem termEmpty (m : MachineData) (k : Nat) (h : nQ m = 0) : term m k = C m k := by
  rw [termPart, show mn m = 0 by simp [h]]; rfl

variable [Labels] {m d d' : MachineData}

theorem frameNW (h : RingWeightPre m) : NativeRustcVm.NoWrap (fb m) 1112 := frame_noWrap h.1 frameLe

theorem notLocal (h : RingWeightPre m) {o n j : Nat} (hn : o + n ≤ 1112) (hj : j < 1112)
    (ha : j < o ∨ o + n ≤ j) : ¬ InRange (off (fb m) o) n (off (fb m) j) := by
  have hw : (fb m).toNat + 1112 ≤ 2 ^ 64 := frameNW h
  change ¬ NativeRustcVm.InRange (off (fb m) o) n (off (fb m) j)
  rw [inRange_off_iff (by omega) (by omega)]; omega

theorem wf {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {t : Nat}
    (h : RingWeightPre m) (hc : Ctx m t d)
    (hr : ∀ e ∈ rs, Readable m e.1 e.2)
    (ha : ((fb m, 1112) :: rs).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) : (E m d rs ret).WF :=
  frame_wf ⟨fun i hi ↦ hc.frame.kept _ (frame_mapped h.1 frameLe i hi), frameNW h⟩
    (fun p hp ↦ ⟨fun i hi ↦ hc.frame.kept _ ((hr p hp).1 i hi), (hr p hp).2⟩) ha

theorem wfBare {ret : BitVec 64} {t : Nat} (h : RingWeightPre m) (hc : Ctx m t d) : (E m d [] ret).WF :=
  wf h hc nofun (List.pairwise_singleton _ _)

theorem subReadable {a : BitVec 64} {n o k : Nat} (hr : Readable m a n) (hk : o + k ≤ n) :
    Readable m (off a o) k :=
  ⟨fun i hi ↦ by rw [off_add]; exact hr.1 _ (by omega), NativeRustcVm.NoWrap.sub hr.2 hk⟩

theorem subOff {a : BitVec 64} {n o k : Nat} (hr : Readable m a n) (ha : OffStack m a n N)
    (hk : o + k ≤ n) (hk0 : 0 < k) : OffStack m (off a o) k N := by
  have hn : a.toNat + n ≤ 2 ^ 64 := hr.2
  unfold OffStack Apart at *
  rw [toNat_off (by omega)]
  omega

theorem wfWin {a : BitVec 64} {n o k : Nat} {ret : BitVec 64} {t : Nat}
    (h : RingWeightPre m) (hc : Ctx m t d) (hr : Readable m a n) (ha : OffStack m a n N)
    (hk : o + k ≤ n) (hk0 : 0 < k) : (E m d [(off a o, k)] ret).WF :=
  wf h hc (fun e he ↦ by rw [List.mem_singleton] at he; subst e; exact subReadable hr hk)
    (List.pairwise_pair.mpr (apart_frame (subOff hr ha hk hk0) h.1.1 frameLe).symm)

theorem stkMatch {ret : BitVec 64} (h : Ctx m 8 d) : Match (E m d [] ret) stk d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨h.frame.rsp_eval, trivial⟩ trivial trivial trivial

theorem blockLow {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {i j : Nat}
    (h : RingWeightPre m) (hc : Ctx m i d) (hwf : (E m d rs ret).WF) (hm : Match (E m d rs ret) S d')
    (hs : MidOk F j slots S = true) (hw : Writes S (fun o n ↦ o + n ≤ 1056)) : Ctx m j d' :=
  hc.block hwf hm hs (fun p hp ↦ (slotsBounds p hp).2) fun q hq ↦
    lowFrame hwf hm (by native_decide) hw q fun hq' ↦ hq
      ((localArea (W := fun _ ↦ False) h.1 frameLe (L := 1056) (o := 0) (n := 1056) (by native_decide)
        (by native_decide)).own q (by simpa only [off_zero] using hq'))

theorem blockKeep {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {i : Nat}
    (h : RingWeightPre m) (hwf : (E m d rs ret).WF) (hm : Match (E m d rs ret) S d')
    (hi : i < 1112) (hmw : ∀ w ∈ S.mem, w.r = 0 ∧ (i < w.off ∨ w.off + w.n ≤ i)) :
    d'.dmem.get? (off (fb m) i) = d.dmem.get? (off (fb m) i) := by
  apply hm.get?_mem0 hwf
  rintro ⟨w, hw, b, sz, hb, h1, h2⟩
  obtain ⟨h0, hoff⟩ := hmw w hw
  rw [h0] at hb
  change some (fb m, 1112) = some (b, sz) at hb
  cases hb
  have hn : (fb m).toNat + 1112 ≤ 2 ^ 64 := frameNW h
  rw [toNat_off (by omega)] at h1 h2
  omega

theorem keepWord {o : Nat} {x : BitVec 64} (h : localWord m d o x)
    (hs : ∀ i, o ≤ i → i < o + 8 → d'.dmem.get? (off (fb m) i) = d.dmem.get? (off (fb m) i)) :
    localWord m d' o x := by
  refine wordAt_congr h (fun j hj ↦ ?_)
  rw [off_add]; exact hs _ (by omega) (by omega)

theorem keepEW {o : Nat} {x : EW} (h : localEW m d o x)
    (hs : ∀ i, o ≤ i → i < o + 24 → d'.dmem.get? (off (fb m) i) = d.dmem.get? (off (fb m) i)) :
    localEW m d' o x := by
  intro j hj
  rw [NativeRustcVm.length_ewBytes] at hj
  rw [off_add, hs _ (by omega) (by omega), ← off_add]
  exact h j (by rwa [NativeRustcVm.length_ewBytes])

theorem inputEW (h : RingWeightPre m) {t : Nat} (hc : Ctx m t d) {a : BitVec 64} {n i : Nat}
    (hr : Readable m a (24 * n)) (ha : OffStack m a (24 * n) N) (hi : i < n) :
    EWAt d.dmem (off a (24 * i)) (ewOf m.dmem (off a (24 * i))) := by
  have hr' := subReadable hr (o := 24 * i) (k := 24) (by omega)
  have hv := NativeRustcVm.ewAt_of_mapped hr'.1
  refine ewKeep hv hc.same fun j hj hp ↦ ?_
  obtain hp | hp := hp
  · exact hp
  · have hSP : N ≤ (rspOf m).toNat := h.1.1
    have hTop := h.1.2.1
    have haddr := stackBelow_toNat (m := m) (n := N) h.1.1
    have hsnw : NativeRustcVm.NoWrap (stackBelow m N) (N + 8) := by
      unfold NativeRustcVm.NoWrap; rw [haddr]; omega
    have hf : NativeRustcVm.InRange a (24 * n) (off (off a (24 * i)) j) := by
      change NativeRustcVm.InRange a (24 * n) (off a (24 * i) + BitVec.ofNat 64 j)
      rw [off_add]
      exact inRange_off_self (by omega) (by have := hr.2; change a.toNat + 24 * n ≤ _ at this; omega)
    exact NativeRustcVm.Apart.not_inRange ha hr.2 hsnw hf
      (inRange_mono hp (by omega))

abbrev Keeps (m d d' : MachineData) (p : Nat → Prop) : Prop :=
  ∀ i, p i → d'.dmem.get? (off (fb m) i) = d.dmem.get? (off (fb m) i)

theorem Keeps.trans {d'' : MachineData} {p : Nat → Prop}
    (h : Keeps m d d' p) (h' : Keeps m d' d'' p) : Keeps m d d'' p :=
  fun i hi ↦ (h' i hi).trans (h i hi)

theorem keepsBlock {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {p : Nat → Prop}
    (h : RingWeightPre m) (hwf : (E m d rs ret).WF) (hm : Match (E m d rs ret) S d')
    (hbound : ∀ i, p i → i < 1112)
    (hskip : ∀ w ∈ S.mem, w.r = 0 ∧ ∀ i, p i → i < w.off ∨ w.off + w.n ≤ i) :
    Keeps m d d' p :=
  fun j hj ↦ blockKeep h hwf hm (hbound j hj) fun w hw ↦ ⟨(hskip w hw).1, (hskip w hw).2 j hj⟩

theorem keepsCall {o n C : Nat} {p : Nat → Prop}
    (h : RingWeightPre m) (hC : F + C ≤ N) (hRsp : rspOf d = fb m) (ho : o + n ≤ F)
    (hso : SameOutside d.dmem d'.dmem (fun q ↦ InRange (off (fb m) o) n q ∨ StackWrites d C q))
    (hb : ∀ j, p j → j < 1112) (hs : ∀ j, p j → j < o ∨ o + n ≤ j) :
    Keeps m d d' p := by
  change o + n ≤ 1104 at ho
  intro j hj
  apply hso
  rintro (ht | ht)
  · exact notLocal h (by omega) (hb j hj) (hs j hj) ht
  · have hw : (fb m).toNat + 1112 ≤ 2 ^ 64 := frameNW h
    exact (inRange_callee hRsp h.1.2.1 h.1.1 hC ht).2
      (inRange_off_self (N := 1112) (hb j hj) (by omega))

theorem wordLoad {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {o : Nat} {x : BitVec 64}
    (h : localWord m d o x) : (E m d rs ret).load 0 o 8 = x := by
  rw [load_word (env := E m d rs ret) (r := 0) (o := o) h, UInt64.toBitVec_ofBitVec]

theorem ewLoad {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {r o : Nat} {x : EW}
    (h : EWAt d.dmem (off ((E m d rs ret).base r) o) x) :
    (E m d rs ret).load r o 8 = x.c0.toBitVec ∧
      (E m d rs ret).load r (o + 8) 8 = x.c1.toBitVec ∧
      (E m d rs ret).load r (o + 16) 8 = x.c2.toBitVec := by
  obtain ⟨ha, hb, hc⟩ := NativeRustcVm.ewAt_iff.mp h
  refine ⟨load_word ha, load_word ?_, load_word ?_⟩
  · change WordAt d.dmem (off ((E m d rs ret).base r) (o + 8)) x.c1
    rwa [← off_add]
  · change WordAt d.dmem (off ((E m d rs ret).base r) (o + 16)) x.c2
    rwa [← off_add]

theorem stored {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {o : Nat} {a b c : Sym}
    (hm : Match (E m d rs ret) S d') (ho : o + 24 ≤ 1112) (hs : Stores S 0 o a b c) :
    localEW m d' o (ewArg (a.eval (E m d rs ret)) (b.eval (E m d rs ret)) (c.eval (E m d rs ret))) :=
  ewAt_of_writes hm (r := 0) (sz := 1112) rfl ho hs.1 hs.2.1 hs.2.2

theorem storedWord {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {o : Nat} {a : Sym}
    (hm : Match (E m d rs ret) S d') (ho : o + 8 ≤ 1112)
    (hs : ∀ i < 8, findWrite 0 (o + i) S.mem = some (a, i)) :
    localWord m d' o (a.eval (E m d rs ret)) :=
  wordAt_of_write hm (r := 0) (sz := 1112) rfl ho hs

variable [Host]

abbrev Goal (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ RingWeightPost m s.data

theorem placed {k : Nat} (hp : Placed code k) {b : List Directive} {j : Nat} (hb : b.IsInfixAt code j)
    (hne : b ≠ [] := by native_decide) : b.IsInfixAt Host.prog (k + j) := hb.trans hp.1 hne

end
end NativeRustcVmX64.Ring.Weight
