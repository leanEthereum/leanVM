module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Share
public import Bridge.NativeRustcVmX64.Code.Vm.PushClaim.Names

/-! The common proof for each exact cubic `push_claim` call. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt ewOf)

set_option linter.concreteInstances false

public section

abbrev PushClaimSpec [Host] := ∀ xs, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.PushClaim.entryLabel)
  (PushClaimPre xs) (PushClaimPost xs)

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

/-- The placed helper appends one claim, reading its cubic value from the slot passed in R8. -/
theorem claimCall (h : VerifyBusBalancePre a s0 L m0) (hclaim : PushClaimSpec)
    {s : TState} {t : MachineState} {next : Int64} {xs : Array ColumnClaimW} {pt : Array EW}
    {j id o : Nat} {v : EW} (hfr : St m0 80 t.data)
    (hc : t.pc = Kraken.Labels.label! NativeRustcVmX64.Vm.PushClaim.entryLabel ∧ retOf t.data = next)
    (hts : TStateAt t.data.dmem (reg m0 .rdi) a s) (hxs : ClaimsWAt t.data.dmem (reg m0 .rcx) xs)
    (hcap : xs.size < claimCap) (hpt : EWsAt t.data.dmem (loc m0 2320) pt.toList) (hp : pt.size ≤ 63)
    (hj : j ≤ 30) (ho₁ : 88 ≤ o) (ho₂ : o + 24 ≤ 7168) (hv : EWAt t.data.dmem (loc m0 o) v)
    (edi : reg t.data .rdi = reg m0 .rcx) (esi : (reg t.data .rsi).toNat = id)
    (edx : reg t.data .rdx = loc m0 2320) (ecx : reg t.data .rcx = (min j pt.size).toUInt64.toBitVec)
    (e8 : reg t.data .r8 = loc m0 o) {R : MachineState → Prop}
    (cont : ∀ u, St m0 88 u → boolRet u = 1 →
      ClaimsWAt u.dmem (reg m0 .rcx) (xs.push ⟨id, pt.extract 0 j, v⟩) →
      TStateAt u.dmem (reg m0 .rdi) a s →
      (∀ r, calleeSaved r = true → reg u r = reg t.data r) →
      KeepIv claimIv m0 t.data.dmem u.dmem → Eventually (step1 Host.exe) R ⟨u, next⟩) :
    Eventually (step1 Host.exe) R t := by
  have hS := pre_stack h
  have hle : 7168 - 80 + pushClaimStack ≤ NN := le_pc
  have en : (reg t.data .rcx).toNat = min j pt.size := by rw [ecx, toNat_u64 (by omega)]
  have he : SliceOk t.data (reg t.data .rdx) (reg t.data .rcx) pushClaimStack := by
    unfold SliceOk
    rw [edx, en]
    exact cal_localIn h hfr (by decide) hle (by decide) (by omega)
  have hew : EWArgOk t.data (loc m0 o) pushClaimStack := by
    have hl := cal_localIn h hfr (by decide) hle ho₁ ho₂
    exact ⟨hl.1.1, hl.1.2, hl.2⟩
  have hc' := cal_out h hfr (by decide) hle (pre_cl h)
  refine callF h (c := 80) (Nc := pushClaimStack) (lo := 0) (len := 0) (by decide) hle (by decide)
    (X := InRange (reg m0 .rcx) claimsBytes) (fun _ hx ↦ .inl (.inr (.inr hx)))
    (hclaim xs) hfr hc ?_ ?_ fun u hu hq hsame hsv ↦ ?_
  · unfold PushClaimPre
    rw [edi, e8]
    refine ⟨cal_stack h hfr (by decide) hle, hxs, ⟨hc'.1, hc'.2.1⟩, hc'.2.2.2.2.1, he, ?_, hew, ?_⟩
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
      refine keepIv_call hS hsp (by decide) hle hsame (by decide) (by decide) fun j' hj' hx ↦ ?_
      exact clOutFrame h (inIv_lt (by decide) hj') (.inr (.inr hx))
    have ht' := ts_keep h hs.2 hsame (fun _ hx ↦ hx.elim
      (fun hstk ↦ .inl (callee_stack hS hsp (by decide) hle hstk)) (fun hcl ↦ .inr (.inr hcl))) hts
    exact cont u hu hal hnew ht' hsv hk

/-- An ordinary push block does not modify any of the live locals. -/
theorem pushBlock (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0) (hclaim : PushClaimSpec)
    {b : List Directive} {i i' id o j : Nat} {S : SState} {len : Sym}
    (hi : b.IsInfixAt code i) (hne : b ≠ []) (hn : i + b.length = i')
    (hr : exec b (fS 88) = some (S, .call NativeRustcVmX64.Vm.PushClaim.entryLabel))
    (hm : Mid 80 S) (hw : W0 80 88 S) (hkeep : Keeps cs S)
    (hdi : S.reg .rdi = some (.load 0 88 8)) (hsi : S.reg .rsi = some (.lit id))
    (hdx : S.reg .rdx = some (.reg .rbx)) (hcx : S.reg .rcx = some len)
    (h8 : S.reg .r8 = some (.ptr 0 o)) (hid : id < 2 ^ 64) (hj : j ≤ 30)
    (ho₁ : 88 ≤ o) (ho₂ : o + 24 ≤ 7168) {w pt tv mem : Array EW} {beta mf bf v : EW}
    {s : TState} {xs : Array ColumnClaimW} {d : MachineData} (A : ClSt a L m0 w pt tv mem beta mf bf s xs d)
    (hs : xs.size < claimCap) (hv : EWAt d.dmem (loc m0 o) v)
    (hlen : len.eval (frameEnv m0 d 7168 [] (fun _ ↦ 0) (Host.addrOf (k + i + b.length)).toBitVec) =
      (min j pt.size).toUInt64.toBitVec)
    (next : ∀ d', ClSt a L m0 w pt tv mem beta mf bf s (xs.push ⟨id, pt.extract 0 j, v⟩) d' →
      boolRet d' = 1 → Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d', Host.addrOf (k + i')⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + i)⟩ := by
  refine claimBlock h (infix_of hi hne hp) hr hm hw (by decide) A.fr fun t hf ht he hpc ↦ ?_
  have hwf := wf0 h A.fr.frame.kept (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + i + b.length)).toBitVec)
  have hmem := A.sm.keep (keepIv_block hwf ht (writesIn_of_mid hm) (W0.reg0 hw) (by decide) (by decide))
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
    ((ht.regs _ _ hdx).trans A.regs.rbx) ((ht.regs _ _ hcx).trans hlen)
    ((ht.regs _ _ h8).trans (eval_ptr0 o)) fun u hu hal hcl' hts' hsv hloc ↦ ?_
  rw [Nat.add_assoc, hn]
  refine next u ⟨hu, hmem.keep hloc, A.regs.keep ?_, hts', hcl'⟩ hal
  intro r hr
  exact (hsv r (claimRegs_saved r hr).1).trans (hkeep.reg ht (claimRegs_saved r hr).2.1)

/-- The successful flag between pushes keeps the live claim state. -/
theorem pushTest (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    {b : List Directive} {i i' : Nat} {S : SState} (hi : b.IsInfixAt code i) (hne : b ≠ [])
    (hn : i + b.length = i') (hr : exec b (fS 88) = some (S, .cond alZ lF)) (hok : TestOk S)
    {w pt tv mem : Array EW} {beta mf bf : EW} {s : TState} {xs : Array ColumnClaimW} {d : MachineData}
    (A : ClSt a L m0 w pt tv mem beta mf bf s xs d) (hal : boolRet d = 1)
    (next : ∀ u, ClSt a L m0 w pt tv mem beta mf bf s xs u →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨u, Host.addrOf (k + i')⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + i)⟩ :=
  testAlPhase hp h hi hne hn hr hok A.fr hal fun u hf hd hk ↦
    next u ⟨hf, hd ▸ A.sm, A.regs.keep (fun r hr ↦ hk r (claimRegs_saved r hr).2.2), hd ▸ A.ts, hd ▸ A.cl⟩

omit [Host] in
/-- The scalar array at its packed cubic stride, in the `getD` form used by the claim model. -/
theorem claimMemValue {m0 : MachineData} {d : Mem 64} {mem : Array EW}
    (h : EWsAt d (loc m0 2000) mem.toList) (hs : mem.size = 3) {i : Nat} (hi : i < 3) :
    EWAt d (loc m0 (2000 + 24 * i)) (mem.getD i 0) := by
  have hm := NativeRustcVm.ewsAt_getElem h (i := i) (by rw [Array.length_toList, hs]; exact hi)
  have he : mem.toList[i]'(by rw [Array.length_toList, hs]; exact hi) = mem.getD i 0 := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : i < mem.size)]
  rw [he] at hm
  have ho : off (loc m0 2000) (24 * i) = loc m0 (2000 + 24 * i) := off_off _ _ _
  rw [← ho]
  exact hm

end
end NativeRustcVmX64.Bus.VerifyBusBalance
