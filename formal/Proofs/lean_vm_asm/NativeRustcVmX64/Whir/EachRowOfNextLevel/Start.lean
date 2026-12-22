module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.Basic

/-! Bring callee writes back into the worker's frame, and recover the protected inputs. -/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm.Whir (lanesBytes laneCap roundCap)
open NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVm (EWAt EWsAt WordAt)

set_option linter.concreteInstances false

public section

variable [Labels] {a : NativeRustcVm.Region} {q : BitVec 64} {rows : RowsW} {m0 m d : MachineData}

theorem inputSame (c : Ctx a q rows m0) {o : Nat} (fr : FR m0 o d)
    {x : BitVec 64} {n : Nat} (hin : WhirIn m0 x n N)
    (hr : (x, n) ∈ eachRowInputs a q m0 ++ [(lam m0, 24)]) :
    ∀ i < n, d.dmem.get? (off x i) = m0.dmem.get? (off x i) := by
  obtain ⟨hb, hv⟩ := c.apartIns _ hr
  exact fr.input_same c.geo hin fun _ hi he ↦ he.elim
    (NativeRustcVmX64.Arrays.not_inRange_of_apart (Apart.symm' hb) hin.1.2 c.bin.1.2 hi)
    (NativeRustcVmX64.Arrays.not_inRange_of_apart (Apart.symm' hv) hin.1.2 c.vin.1.2 hi)

 theorem rowsAt (c : Ctx a q rows m0) {o : Nat} (fr : FR m0 o d) :
    RowsAt d.dmem (reg m0 .rcx) a q rows := by
  have hr := inputSame c fr c.rin (by simp [eachRowInputs])
  have ha := inputSame c fr c.ain (by simp [eachRowInputs])
  have hq := inputSame c fr c.pin (by simp [eachRowInputs])
  refine NativeRustcVmX64.Whir.Levels.rowsAt_move c.pre.1.2.2.1 (fun i hi u hu ↦ ?_) ha hq
  refine NativeRustcVm.Transcript.bytesAt_congr hu fun j hj ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hj
  rw [off_add]
  exact hr _ (by change _ < 48; omega)

 theorem frameApart (c : Ctx a q rows m0) {x : BitVec 64} {n o l : Nat}
    (hin : WhirIn m0 x n N) (hl : 0 < l) (ho : o + l ≤ F + 8) : Apart (loc m0 o) l x n := by
  have hin' := hin.2
  unfold OffStack Apart at hin'
  unfold Apart
  rw [c.geo.baseN] at hin'
  rw [c.geo.addr (o := o) (by omega)]
  have := c.geo.sp
  have := c.geo.le
  omega

 theorem frameApartLocal (c : Ctx a q rows m0) {o n o' n' : Nat}
    (hn : 0 < n) (hn' : 0 < n') (h1 : o + n ≤ F) (h2 : o' + n' ≤ F)
    (h : o + n ≤ o' ∨ o' + n' ≤ o) : Apart (loc m0 o) n (loc m0 o') n' := by
  unfold Apart
  rw [c.geo.addr (o := o) (by omega), c.geo.addr (o := o') (by omega)]
  omega

 theorem oneWF (c : Ctx a q rows m0) {o : Nat} (fr : FR m0 o d) {x : BitVec 64} {n : Nat}
    (hn : NativeRustcVm.NoWrap x n) (hm : NativeRustcVm.Mapped d.dmem x n)
    (ha : Apart (fb m0) frameBytes x n) (ret : BitVec 64) : (envAt m0 d [(x, n)] ret).WF :=
  EachRow.envE_wf c.geo le_rfl fr.kept
    (fun p hp ↦ by simp only [List.mem_singleton] at hp; subst p; exact ⟨hm, hn⟩)
    (List.pairwise_pair.mpr ha)

 theorem argBase (c : Ctx a q rows m0) {i : Nat} (hi : i < 8) :
    loc m0 (F + 8 + i) = off (rspOf m0 + 8#64) i := by
  apply BitVec.eq_of_toNat_eq
  rw [c.geo.addr (by omega), toNat_off (by
    rw [toNat_add_ofNat _ _ (by have := c.geo.top; omega)]
    have := c.geo.top
    omega), toNat_add_ofNat _ _ (by have := c.geo.top; omega)]
  have := c.geo.sp
  have := c.geo.le
  omega

 theorem frameNotOut (c : Ctx a q rows m0) {i : Nat} (hi : i < frameBytes) :
    ¬outs m0 (loc m0 i) := by
  intro h
  by_cases hf : i < F + 8
  · have e := c.geo.addr (o := i) (by omega)
    have hsp := c.geo.sp
    have hF := c.geo.le
    rcases h with hb | hv
    · have ha := c.bin.2
      unfold OffStack Apart at ha
      rw [c.geo.baseN] at ha
      rw [Sym.inRange_iff c.bin.1.2, e] at hb
      omega
    · have ha := c.vin.2
      unfold OffStack Apart at ha
      rw [c.geo.baseN] at ha
      rw [Sym.inRange_iff c.vin.1.2, e] at hv
      omega
  · have hj : i - (F + 8) < 8 := by change i < 2240 at hi; change i - 2232 < 8; omega
    have hp : loc m0 i = off (rspOf m0 + 8#64) (i - (F + 8)) := by
      rw [← argBase c hj, show F + 8 + (i - (F + 8)) = i by omega]
    rw [hp] at h
    have ha := c.apartIns (rspOf m0 + 8#64, 8) (by simp [eachRowInputs])
    have nw : NativeRustcVm.NoWrap (rspOf m0 + 8#64) 8 := by
      unfold NativeRustcVm.NoWrap
      rw [toNat_add_ofNat _ _ (by have := c.geo.top; omega)]
      exact c.geo.top
    exact h.elim
      (NativeRustcVmX64.Arrays.not_inRange_of_apart (Apart.symm' ha.1) nw c.bin.1.2 hj)
      (NativeRustcVmX64.Arrays.not_inRange_of_apart (Apart.symm' ha.2) nw c.vin.1.2 hj)

 theorem inputApartFrame (c : Ctx a q rows m0) {x : BitVec 64} {n : Nat}
    (hin : WhirIn m0 x n N) (hn : 0 < n) (ha : Apart (rspOf m0 + 8#64) 8 x n) :
    Apart (fb m0) frameBytes x n := by
  have hh := hin.2
  unfold OffStack Apart at hh
  unfold Apart at ha ⊢
  rw [c.geo.baseN] at hh
  rw [toNat_add_ofNat _ _ (by have := c.geo.top; omega)] at ha
  rw [c.geo.base]
  have := c.geo.sp; have := c.geo.le
  change _ + (F + 16) ≤ _ ∨ _ ≤ _
  omega

 theorem outputWF (c : Ctx a q rows m0) {o : Nat} (fr : FR m0 o d) (ret : BitVec 64)
    (x : BitVec 64) (hx : x = bat m0 ∨ x = pow m0) : (envAt m0 d [(x, 24)] ret).WF := by
  have hargs : (rspOf m0 + 8#64, 8) ∈ eachRowInputs a q m0 ++ [(lam m0, 24)] := by simp [eachRowInputs]
  have hp := c.apartIns _ hargs
  have hX : WhirIn m0 x 24 N := hx.elim (fun h ↦ h.symm ▸ c.bin) (fun h ↦ h.symm ▸ c.vin)
  have hA : Apart (rspOf m0 + 8#64) 8 x 24 :=
    hx.elim (fun h ↦ h.symm ▸ Apart.symm' hp.1) (fun h ↦ h.symm ▸ Apart.symm' hp.2)
  exact oneWF c fr hX.1.2 (fun i hi ↦ fr.kept _ (hX.1.1 i hi)) (inputApartFrame c hX (by native_decide) hA) ret

 theorem argLoad (c : Ctx a q rows m0) {o : Nat} (fr : FR m0 o d)
    {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} :
    (envAt m0 d rest ret).load 0 2232 8 = stackArg m0 0 := by
  apply EachRow.load_arg 0
  have hs := fr.args_same c.geo (fun i hi h ↦ frameNotOut c (i := F + 8 + i)
    (by change 2232 + i < 2240; omega) (by rwa [argBase c hi]))
  simpa only [Nat.mul_zero, Nat.zero_add] using hs


 theorem ctxEnvWord (c : Ctx a q rows m0) {o : Nat} (fr : FR m0 o d) {i : Nat} (hi : i < 3) :
    WordAt d.dmem (off (stackArg m0 0) (8 * i)) (UInt64.ofBitVec (rowEnv m0 i)) := by
  have hs := inputSame c fr c.clos (by simp [eachRowInputs])
  have h0 := NativeRustcVm.wordAt_of_mapped (mapped_off c.clos.1.1 (show 8 * i + 8 ≤ 24 by omega))
  refine NativeRustcVm.Transcript.bytesAt_congr h0 fun j hj ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hj
  rw [off_add]
  exact hs _ (by omega)

theorem localChanges (c : Ctx a q rows m0) {A : Nat} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} (wf : (EachRow.envE m0 m F A rest (fun _ ↦ 0) ret).WF)
    (hm : Match (EachRow.envE m0 m F A rest (fun _ ↦ 0) ret) S d)
    {lo hi : Nat} (hl : lo ≤ hi) (hh : hi ≤ F)
    (hw : writes S [(0, 0, 8), (0, lo, hi)]) : SameOutside m.dmem d.dmem (EachRow.Hit m0 F N lo hi) := by
  apply EachRow.hit_of_block c.geo hl hh hm wf
  apply List.all_eq_true.mpr
  intro w hmem
  obtain ⟨i, hi, hreg, hlo, hhi⟩ := hw w hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> simp [hreg, hlo, hhi]

 theorem callChanges (c : Ctx a q rows m0) {lo hi s : Nat} (hl : lo ≤ hi) (hh : hi ≤ F)
    (fr : FR m0 0 m) (hs : F + s ≤ N)
    (hw : SameOutside m.dmem d.dmem (fun p ↦ InRange (loc m0 lo) (hi - lo) p ∨ InRange (stackBelow m s) s p)) :
    SameOutside m.dmem d.dmem (EachRow.Hit m0 F N lo hi) :=
  EachRow.hit_of_call c.geo hl hh fr.rsp0 hs (o := lo) (n := hi - lo) le_rfl (by omega)
    (fun p hp ↦ hw p fun h ↦ h.elim (fun h ↦ hp (.inl ⟨⟨loc m0 lo, hi - lo⟩, by simp, h⟩)) (fun h ↦ hp (.inr h)))

 theorem keep_before (c : Ctx a q rows m0) {lo hi s : Nat} (hl : lo ≤ hi) (hh : hi ≤ F)
    (h8 : 8 ≤ s) (hw : SameOutside m.dmem d.dmem (EachRow.Hit m0 F N lo hi)) : FrameKeep m0 m d s lo :=
  fun ho hn hb ↦ EachRow.keep_frame c.geo hl hh hw (by omega) (.inl hn) hb

 theorem keep_acc (c : Ctx a q rows m0) {lo hi : Nat} (hl : lo ≤ hi) (hh : hi ≤ F)
    (h : SameOutside m.dmem d.dmem (EachRow.Hit m0 F N lo hi)) {x : EW × EW} (v : Acc m0 m x) :
    Acc m0 d x := by
  have hx {p : BitVec 64} (hp : WhirIn m0 p 24 N) {w : EW} (hw : EWAt m.dmem p w) : EWAt d.dmem p w := by
    refine NativeRustcVm.BytesAt.of_sameOutside hw h fun i hi hs ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hi
    have ha := hp.2
    unfold OffStack Apart at ha
    rw [c.geo.baseN] at ha
    have hn : p.toNat + 24 ≤ 2 ^ 64 := hp.1.2
    have ho := toNat_add_ofNat p i (by omega)
    rw [c.geo.hit_iff hl hh, ho] at hs
    have := c.geo.sp
    have := c.geo.le
    omega
  exact ⟨hx c.bin v.batch, hx c.vin v.power⟩

theorem mid_rsp {A o : Nat} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} (hm : Match (EachRow.envE m0 m F A rest (fun _ ↦ 0) ret) S d)
    (mid : MidOk F o slots S = true) : rspOf d = loc m0 o := by
  have hr : S.reg .rsp = some (.ptr 0 (o : Int)) := by
    simp only [MidOk, Bool.and_eq_true, beq_iff_eq] at mid
    exact mid.2
  exact (rv hm hr).trans (EachRow.eval_ptr0 o)

theorem stepLocal (c : Ctx a q rows m0) {A o o' : Nat} {rest : List (BitVec 64 × Nat)}
    {ret : BitVec 64} {S : SState} (fr : FR m0 o m)
    (wf : (EachRow.envE m0 m F A rest (fun _ ↦ 0) ret).WF)
    (hm : Match (EachRow.envE m0 m F A rest (fun _ ↦ 0) ret) S d)
    (mid : MidOk F o' slots S = true) {lo hi : Nat} (hl : lo ≤ hi) (hh : hi ≤ 2176)
    (hw : writes S [(0, 0, 8), (0, lo, hi)]) :
    FR m0 o' d ∧ SameOutside m.dmem d.dmem (EachRow.Hit m0 F N lo hi) := by
  have hhi : hi ≤ F := by change hi ≤ 2224; omega
  have hs := localChanges c wf hm hl hhi hw
  exact ⟨fr.step c.geo hl hhi (mid_rsp hm mid) (hm.kept wf) hs (fun p hp ↦ by
    obtain ⟨h0, h1⟩ := slot_bounds p hp
    exact ⟨by omega, .inr ⟨by omega, h1⟩⟩), hs⟩

theorem stepCall (c : Ctx a q rows m0) {lo hi s : Nat} (hl : lo ≤ hi) (hh : hi ≤ 2176)
    (fr : FR m0 0 m) (hs : F + s ≤ N) (hr : rspOf d = rspOf m + 8#64) (hsv : Saved m d)
    (hw : SameOutside m.dmem d.dmem (fun p ↦ InRange (loc m0 lo) (hi - lo) p ∨ InRange (stackBelow m s) s p)) :
    FR m0 8 d ∧ SameOutside m.dmem d.dmem (EachRow.Hit m0 F N lo hi) := by
  have hhi : hi ≤ F := by change hi ≤ 2224; omega
  have he := callChanges c hl hhi fr hs hw
  exact ⟨fr.call c.geo hl hhi hr hsv he (fun p hp ↦ by
    obtain ⟨h0, h1⟩ := slot_bounds p hp
    exact ⟨by omega, .inr ⟨by omega, h1⟩⟩), he⟩

theorem countBytes (c : Ctx a q rows m0) : 8 * count m0 < 2 ^ 64 := by
  have hw : (reg m0 .rsi).toNat + 8 * count m0 ≤ 2 ^ 64 := c.qin.1.2
  have ha := c.qin.2
  unfold OffStack Apart at ha
  rw [c.geo.baseN] at ha
  have hsp := c.geo.sp
  have ha8 := c.geo.top
  omega

omit [Labels] in
theorem count_shift (x : BitVec 64) (hx : x = reg m0 .rdx) :
    BinOp.apply .shl .W64 x 3#64 = BitVec.ofNat 64 (8 * count m0) := by
  have h3 : shiftCount .W64 3#64 = 3 := by native_decide
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low_W64, ext_W64, BitVec.toNat_shiftLeft, h3, Nat.shiftLeft_eq,
    Nat.mul_comm, count]

end
end NativeRustcVmX64.Whir.EachRowOfNextLevel
