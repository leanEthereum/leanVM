module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Share
public import Bridge.NativeRustcVmX64.Code.Vm.PushClaim.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names

/-! The common proof for each exact cubic `push_claim` call. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt ewOf)

set_option linter.concreteInstances false

public section

abbrev PushClaimSpec [Host] := ∀ xs, Spec (Labels.label NativeRustcVmX64.Vm.PushClaim.entryLabel)
  (PushClaimPre xs) (PushClaimPost xs)

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

/-- The placed helper appends one claim, reading its cubic value from the slot passed in R8. -/
theorem claimCall (h : VerifyBusBalancePre a s0 L m0) (hclaim : PushClaimSpec)
    {s : TState} {t : MachineState} {next : Int64} {xs : Array ColumnClaimW} {pt : Array EW}
    {j id o : Nat} {v : EW} (hfr : St m0 80 t.data)
    (hc : t.pc = Labels.label NativeRustcVmX64.Vm.PushClaim.entryLabel ∧ retOf t.data = next)
    (hts : TStateAt t.data.dmem (reg m0 .rdi) a s) (hxs : ClaimsWAt t.data.dmem (reg m0 .rcx) xs)
    (hcap : xs.size < claimCap) (hpt : EWsAt t.data.dmem (loc m0 2168) pt.toList) (hp : pt.size ≤ 63)
    (hj : j ≤ 30) (ho₁ : 88 ≤ o) (ho₂ : o + 24 ≤ 7088) (hv : EWAt t.data.dmem (loc m0 o) v)
    (edi : reg t.data .rdi = reg m0 .rcx) (esi : (reg t.data .rsi).toNat = id)
    (edx : reg t.data .rdx = loc m0 2168) (ecx : reg t.data .rcx = (min j pt.size).toUInt64.toBitVec)
    (e8 : reg t.data .r8 = loc m0 o) {R : MachineState → Prop}
    (cont : ∀ u, St m0 88 u → boolRet u = 1 →
      ClaimsWAt u.dmem (reg m0 .rcx) (xs.push ⟨id, pt.extract 0 j, v⟩) →
      TStateAt u.dmem (reg m0 .rdi) a s →
      (∀ r, calleeSaved r = true → reg u r = reg t.data r) →
      KeepIv claimIv m0 t.data.dmem u.dmem → Eventually (step1 Host.exe) R ⟨u, next⟩) :
    Eventually (step1 Host.exe) R t := by
  have hS := pre_stack h
  have hle : 7088 - 80 + pushClaimStack ≤ NN := le_pc
  have en : (reg t.data .rcx).toNat = min j pt.size := by rw [ecx, toNat_u64 (by omega)]
  have he : SliceOk t.data (reg t.data .rdx) (reg t.data .rcx) pushClaimStack := by
    unfold SliceOk
    rw [edx, en]
    exact cal_localIn h hfr (by native_decide) hle (by native_decide) (by omega)
  have hew : EWArgOk t.data (loc m0 o) pushClaimStack := by
    have hl := cal_localIn h hfr (by native_decide) hle ho₁ ho₂
    exact ⟨hl.1.1, hl.1.2, hl.2⟩
  have hc' := cal_out h hfr (by native_decide) hle (pre_cl h)
  refine callF h (c := 80) (Nc := pushClaimStack) (lo := 0) (len := 0) (by native_decide) hle (by native_decide)
    (X := InRange (reg m0 .rcx) claimsBytes) (fun _ hx ↦ .inl (.inr (.inr hx)))
    (hclaim xs) hfr hc ?_ ?_ fun u hu hq hsame hsv ↦ ?_
  · unfold PushClaimPre
    rw [edi, e8]
    refine ⟨cal_stack h hfr (by native_decide) hle, hxs, ⟨hc'.1, hc'.2.1⟩, hc'.2.2.2.2.1, he, ?_, hew, ?_⟩
    · rw [edx, en]
      exact apart_loc hS (pre_cl h).2.2.2.2.1 (by omega)
    · exact apart_loc hS (pre_cl h).2.2.2.2.1 ho₂
  · intro u hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hx ↦ ?_, hq.2.2⟩
    rw [edi] at hx
    exact hx.elim .inr .inl
  · obtain ⟨hres, -, hs⟩ := hq
    rw [en, ite_eq_left ⟨hcap, by unfold pointCap; omega⟩] at hres
    obtain ⟨hal, hnew⟩ := hres
    rw [edi, esi, edx, ecx, e8, localSlice hpt hp, NativeRustcVm.ewOf_of_ewAt hv] at hnew
    have hsp : rspOf t.data = loc m0 80 := hfr.frame.sp
    have hk : KeepIv claimIv m0 t.data.dmem u.dmem := by
      refine keepIv_call hS hsp (by native_decide) hle hsame (by native_decide) (by native_decide) fun j' hj' hx ↦ ?_
      exact clOutFrame h (inIv_lt (by native_decide) hj') (.inr (.inr hx))
    have ht' := ts_keep h hs.2 hsame (fun _ hx ↦ hx.elim
      (fun hstk ↦ .inl (callee_stack hS hsp (by native_decide) hle hstk)) (fun hcl ↦ .inr (.inr hcl))) hts
    exact cont u hu hal hnew ht' hsv hk

/-- An ordinary push block does not modify any of the live locals. -/
theorem pushBlock (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0) (hclaim : PushClaimSpec)
    {b : List Directive} {i i' id o j : Nat} {S : SState} {len : Sym}
    (hi : b.IsInfixAt code i) (hne : b ≠ []) (hn : i + b.length = i')
    (hr : exec b (fS 88) = some (S, .call NativeRustcVmX64.Vm.PushClaim.entryLabel))
    (hm : Mid 80 S) (hw : W0 80 88 S) (hkeep : Keeps cs S)
    (hdi : S.reg .rdi = some (.load 0 96 8)) (hsi : S.reg .rsi = some (.lit id))
    (hdx : S.reg .rdx = some (.reg .r13)) (hcx : S.reg .rcx = some len)
    (h8 : S.reg .r8 = some (.ptr 0 o)) (hid : id < 2 ^ 64) (hj : j ≤ 30)
    (ho₁ : 88 ≤ o) (ho₂ : o + 24 ≤ 7088) {w sp pt tv mem : Array EW} {beta mf bf v : EW}
    {s : TState} {xs : Array ColumnClaimW} {d : MachineData} (A : ClSt a L m0 w sp pt tv mem beta mf bf s xs d)
    (hs : xs.size < claimCap) (hv : EWAt d.dmem (loc m0 o) v)
    (hlen : len.eval (frameEnv m0 d 7088 [] (fun _ ↦ 0) (Host.addrOf (k + i + b.length)).toBitVec) =
      (min j pt.size).toUInt64.toBitVec)
    (next : ∀ d', ClSt a L m0 w sp pt tv mem beta mf bf s (xs.push ⟨id, pt.extract 0 j, v⟩) d' →
      boolRet d' = 1 → Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d', Host.addrOf (k + i')⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + i)⟩ := by
  refine claimBlock h (infix_of hi hne hp) hr hm hw (by native_decide) A.fr fun t hf ht he hpc ↦ ?_
  have hwf := wf0 h A.fr.frame.kept (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + i + b.length)).toBitVec)
  have hmem := A.sm.keep (keepIv_block hwf ht (writesIn_of_mid hm) (W0.reg0 hw) (by native_decide) (by native_decide))
  have ⟨hts, hcl⟩ := tc_keep h (ht.kept hwf) he (fun _ hf ↦ .inl (frame_stack (pre_stack h) hf)) A.ts A.cl
  have hval : EWAt t.data.dmem (loc m0 o) v := NativeRustcVm.Layout.EWAt.of_same hv
    (keepB hwf ht (writesIn_of_mid hm) (by omega) (miss0 hw (.inr ho₁))) le_rfl
  have hpt := hmem.ptAt
  have e1 : reg t.data .rdi = reg m0 .rcx := by
    refine (ht.regs _ _ hdi).trans ?_
    rw [NativeRustcVmX64.Arrays.eval_load, load_loc A.sm.wordCl, UInt64.toBitVec_ofBitVec]
  have e2 : (reg t.data .rsi).toNat = id := by
    rw [show reg t.data .rsi = _ from ht.regs _ _ hsi]
    exact Nat.mod_eq_of_lt hid
  refine claimCall h hclaim hf hpc hts hcl hs hpt hmem.psz hj ho₁ ho₂ hval e1 e2
    ((ht.regs _ _ hdx).trans A.regs.r13) ((ht.regs _ _ hcx).trans hlen)
    ((ht.regs _ _ h8).trans (eval_ptr0 o)) fun u hu hal hcl' hts' hsv hloc ↦ ?_
  rw [Nat.add_assoc, hn]
  refine next u ⟨hu, hmem.keep hloc, A.regs.keep ?_, hts', hcl'⟩ hal
  intro r hr
  exact (hsv r (claimRegs_saved r hr).1).trans (hkeep.reg ht (claimRegs_saved r hr).2.1)

/-- The successful flag between pushes keeps the live claim state. -/
theorem pushTest (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    {b : List Directive} {i i' : Nat} {S : SState} (hi : b.IsInfixAt code i) (hne : b ≠ [])
    (hn : i + b.length = i') (hr : exec b (fS 88) = some (S, .cond alZ lF)) (hok : TestOk S)
    {w sp pt tv mem : Array EW} {beta mf bf : EW} {s : TState} {xs : Array ColumnClaimW} {d : MachineData}
    (A : ClSt a L m0 w sp pt tv mem beta mf bf s xs d) (hal : boolRet d = 1)
    (next : ∀ u, ClSt a L m0 w sp pt tv mem beta mf bf s xs u →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨u, Host.addrOf (k + i')⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + i)⟩ :=
  testAlPhase hp h hi hne hn hr hok A.fr hal fun u hf hd hk ↦
    next u ⟨hf, hd ▸ A.sm, A.regs.keep (fun r hr ↦ hk r (claimRegs_saved r hr).2.2), hd ▸ A.ts, hd ▸ A.cl⟩

end

public section

abbrev ReadOneSpec [Host] (a : NativeRustcVm.Region) :=
  ∀ s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s)

section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

theorem scalarGot (h : VerifyBusBalancePre a s0 L m0) {N o n : Nat} {t : MachineData}
    (hf : St m0 80 t) (hn : 7088 - 80 + N ≤ NN) (ho : o + n ≤ 7088) :
    GotAt t N [(reg m0 .rdi, tstateBytes), (a.addr, a.size), (loc m0 o, n), (rcAddr, 192)] ["memcpy"] := by
  refine cal_got h hf (by native_decide) hn (by native_decide) fun l hl b hb ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
  · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
  · exact got_apart_frame (pre_got h) (pre_stack h) hl N_ge (ob := o) (len := n) ho
  · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)

theorem keepOne (h : VerifyBusBalancePre a s0 L m0) {ivs : List (Nat × Nat)} {x u : MachineData}
    (hf : St m0 80 x)
    (hs : NativeRustcVm.SameOutside x.dmem u.dmem
      (fun q ↦ InRange (stackBelow x readScalarStack) readScalarStack q ∨ LocalT m0 408 32 q))
    (hle : ivs.all (fun p ↦ decide (p.2 ≤ 7088)) = true)
    (hge : ivs.all (fun p ↦ decide (80 ≤ p.1)) = true)
    (hdis : ivs.all (fun p ↦ decide (p.2 ≤ 408) || decide (408 + 32 ≤ p.1)) = true) :
    KeepIv ivs m0 x.dmem u.dmem :=
  keepLocalT h hf.frame.sp (by native_decide) le_rs hs (by native_decide) hle hge hdis

/-- The claims kept by a call writing its stack, a local and the transcript. -/
theorem clKeepRead (h : VerifyBusBalancePre a s0 L m0) {d d' : Mem 64} {st : MachineData}
    (hsp : rspOf st = loc m0 80) {N : Nat} (hle : 7088 - 80 + N ≤ NN) {o n : Nat}
    (hon : o + n ≤ 7088)
    (hsame : NativeRustcVm.SameOutside d d' (fun q ↦ InRange (stackBelow st N) N q ∨ LocalT m0 o n q))
    {xs : Array ColumnClaimW} (hcl : ClaimsWAt d (reg m0 .rcx) xs) : ClaimsWAt d' (reg m0 .rcx) xs := by
  refine NativeRustcVm.Tables.ClaimsWAt.of_same hcl (Same.of_sameOutside hsame fun j hj hj' ↦ ?_)
  have hc := pre_cl h
  have hS := pre_stack h
  have hno : ¬InRange (stackBelow m0 NN) NN (reg m0 .rcx + BitVec.ofNat 64 j) := fun hs ↦
    NativeRustcVm.Apart.not_inRange_add hc.2.2.2.2.1 hc.2.1 (noWrap_stackBelow hS) hj
      (inRange_mono hs (by omega))
  rcases hj' with hj' | hj' | hj'
  · exact hno (callee_stack hS hsp (by native_decide) hle hj')
  · exact hno (loc_stack hS hon hj')
  · exact NativeRustcVm.Apart.not_inRange_add hc.2.2.1 hc.2.1 (pre_ts h).footprint.1.2 hj hj'

/-- `read_scalar(408, t)` from the frame. -/
theorem readOne (h : VerifyBusBalancePre a s0 L m0) (hspec : ReadOneSpec a)
    {s : TState} {t : MachineState} {next : Int64} (hf : St m0 80 t.data)
    (hpc : t.pc = Labels.label NativeRustcVmX64.Vm.TStateReadScalar.entryLabel ∧ retOf t.data = next)
    (ht : TStateAt t.data.dmem (reg m0 .rdi) a s) (edi : reg t.data .rdi = loc m0 408)
    (esi : reg t.data .rsi = reg m0 .rdi) {R : MachineState → Prop}
    (cont : ∀ u, St m0 88 u → OptEWAt u.dmem (loc m0 408) ((readScalar.run s).map (·.1)) →
      NextAt u.dmem (reg m0 .rdi) a (readScalar.run s) →
      NativeRustcVm.SameOutside t.data.dmem u.dmem
        (fun q ↦ InRange (stackBelow t.data readScalarStack) readScalarStack q ∨ LocalT m0 408 32 q) →
      (∀ r, calleeSaved r = true → reg u r = reg t.data r) →
      Eventually (step1 Host.exe) R ⟨u, next⟩) : Eventually (step1 Host.exe) R t := by
  have hle : 7088 - 80 + readScalarStack ≤ NN := le_rs
  refine callF h (c := 80) (Nc := readScalarStack) (lo := 408) (len := 32) (by native_decide) hle (by native_decide)
    (X := LocalT m0 408 32) (fun _ hx ↦ hx.elim .inr (fun ht ↦ .inl (.inl ht)))
    (hspec s) hf hpc ?_ ?_ fun u hu hq he hk ↦ ?_
  · unfold ReadScalarPre
    rw [edi, esi]
    exact ⟨cal_stack h hf (by native_decide) hle, cal_rc h hf (by native_decide) hle, ht,
      cal_tok h hf (by native_decide) hle, cal_local h hf (by native_decide) hle (by native_decide) (by native_decide),
      scalarGot h hf hle (by native_decide)⟩
  · intro u hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hx ↦ ?_, hq.2.2.2⟩
    rw [edi, esi] at hx
    exact hx.elim (fun h ↦ .inr (.inl h)) (fun h ↦ h.elim (fun h ↦ .inr (.inr h)) .inl)
  · exact cont u hu (by simpa only [ReadScalarPost, edi] using hq.1)
      (by simpa only [ReadScalarPost, esi] using hq.2.1) he hk

end

/-- The scalar array at its packed cubic stride, in the `getD` form used by the claim model. -/
theorem claimMemValue {m0 : MachineData} {d : Mem 64} {mem : Array EW}
    (h : EWsAt d (loc m0 336) mem.toList) (hs : mem.size = 3) {i : Nat} (hi : i < 3) :
    EWAt d (loc m0 (336 + 24 * i)) (mem.getD i 0) := by
  have hm := NativeRustcVm.ewsAt_getElem h (i := i) (by rw [Array.length_toList, hs]; exact hi)
  have he : mem.toList[i]'(by rw [Array.length_toList, hs]; exact hi) = mem.getD i 0 := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : i < mem.size)]
  rw [he] at hm
  have ho : off (loc m0 336) (24 * i) = loc m0 (336 + 24 * i) := off_off _ _ _
  rw [← ho]
  exact hm

end
end NativeRustcVmX64.Bus.VerifyBusBalance
