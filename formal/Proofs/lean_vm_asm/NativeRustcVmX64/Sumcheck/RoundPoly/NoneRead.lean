module

public import NativeRustcVmX64.Sumcheck.RoundPoly.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names

/-! # The round polynomial's transcript reads and checked return -/

namespace NativeRustcVmX64.Sumcheck.RoundPoly

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVmX64.Vm.TStateSumcheckRoundPoly
open NativeRustcVmX64.Bus.Gkr (Fr testAl_okAl)
open NativeRustcVmX64.Tables.ColumnClaims
open NativeRustcVm (EWsAt EWAt)

public section

abbrev ReadTailSpec [Host] := ∀ a s,
  Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s) (ReadScalarsPost a s)
abbrev ReadFirstSpec [Host] := ∀ a s,
  Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s)
theorem sub_apart {p b : BitVec 64} {n o k m : Nat} (hn : NativeRustcVm.NoWrap p n)
    (ha : Apart p n b m) (hk : o + k ≤ n) (ho : o < n) :
    Apart (off p o) k b m := by
  have hno : p.toNat + n ≤ 2 ^ 64 := hn
  have he : (off p o).toNat = p.toNat + o := toNat_off (by omega)
  exact Apart.symm' (Apart.sub (Apart.symm' ha) (by rw [he]; omega) (by rw [he]; omega))

theorem sub_out [Kraken.Labels] {m : MachineData} {t : BitVec 64} {a : NativeRustcVm.Region} {p : BitVec 64}
    {n N o k : Nat} (h : OutOk m t a p n N) (hk : o + k ≤ n) (ho : o < n) :
    OutOk m t a (off p o) k N :=
  ⟨NativeRustcVm.Mapped.sub h.1 hk, NativeRustcVm.NoWrap.sub h.2.1 hk, sub_apart h.2.1 h.2.2.1 hk ho,
    sub_apart h.2.1 h.2.2.2.1 hk ho, sub_apart h.2.1 h.2.2.2.2.1 hk ho, sub_apart h.2.1 h.2.2.2.2.2 hk ho⟩

variable [Host] {a : NativeRustcVm.Region} {s : TState} {x : EW} {e : Option EW} {m0 : MachineData} {k : Nat}

theorem finish (hp : Placed code k) (h : RoundPolyPre a s x e m0) {st : MachineState}
    (hf : RF m0 8 st.data) (hpc : st.pc = Kraken.Labels.label! label_6) (hal : OkAl st.data (result m0 s x e).isSome)
    (hmsg : ∀ xs s', result m0 s x e = some (xs, s') → EWsAt st.data.dmem (msgAt m0) xs.toList)
    (ht : NextAt st.data.dmem (tAt m0) a (result m0 s x e)) : Eventually (step1 Host.exe) (Goal m0 a s x e) st := by
  have hwf := wf_frame h hf (ret := 0)
  obtain ⟨hepi, hmem, hr⟩ := after_eq run_b13 ▸ ok_b13
  refine Fr.exit hf h.1 F_le (b13_in_code.trans hp.1 (by simp [b13])) run_b13 hwf
    (hpc.trans (hp.label label_6_at)) (match_frame hf) hepi
    (fun q hw ↦ by obtain ⟨w, hw, -⟩ := hw; rw [hmem] at hw; cases hw)
    fun st' hm hc hs hso _ hsv ↦ .done _ ⟨hc, hs, ?_, ?_, ?_, ?_, hsv⟩
  · unfold OkAl boolRet at *
    rw [show reg st'.data .rax = reg st.data .rax from hm.regs _ _ (hr (.rax, .reg .rax) (by simp))]
    exact hal
  · rw [hm.dmem_eq hwf hmem]; exact hmsg
  · rw [hm.dmem_eq hwf hmem]; exact ht
  · exact NativeRustcVm.SameOutside.mono hso fun _ hq ↦ hq.elim (fun hs ↦ .inr (.inr hs))
      fun ho ↦ ho.elim .inl (fun ht ↦ .inr (.inl ht))

theorem fail (hp : Placed code k) (h : RoundPolyPre a s x e m0) {st : MachineState}
    (hf : RF m0 8 st.data) (hpc : st.pc = Kraken.Labels.label! label_5) (hr : result m0 s x e = none) :
    Eventually (step1 Host.exe) (Goal m0 a s x e) st := by
  obtain ⟨hmid, hmem, hregs⟩ := after_eq run_b12 ▸ ok_b12
  refine local_block h hf (b12_in_code.trans hp.1 (by simp [b12])) run_b12 hmid
    (by intro w hw; rw [hmem] at hw; cases hw) (hpc.trans (hp.label label_5_at)) fun d hd hm _ hc ↦ ?_
  refine finish hp h hd (hc.trans (hp.label label_6_at).symm) ?_ (fun _ _ hq ↦ by rw [hr] at hq; cases hq)
    (fun _ _ hq ↦ by rw [hr] at hq; cases hq)
  unfold OkAl boolRet
  rw [hr, show reg d.data .rax = 0#64 from hm.regs _ _ (hregs (.rax, .lit 0) (by simp))]
  rfl

/-- Read the tail into the message. The continuation receives the callee's exact write range,
so the ordinary branch can keep its constant coefficient. -/
theorem readTail (h : RoundPolyPre a s x e m0) (hrs : ReadTailSpec) {si : TState}
    {st : MachineState} (hf : RF m0 0 st.data) {next : Int64}
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadScalars.entryLabel ∧ retOf st.data = next)
    {o n : Nat} (hon : o + 24 * n ≤ M) (ho : o < M)
    (ht : reg st.data .rdi = tAt m0) (hp : reg st.data .rsi = off (msgAt m0) o)
    (hn : (reg st.data .rdx).toNat = n) (hs : TStateAt st.data.dmem (tAt m0) a si)
    {Q : MachineState → Prop}
    (cont : ∀ d, RF m0 8 d → OkAl d ((readScalars n).run si).isSome →
      (∀ xs sf, (readScalars n).run si = some (xs, sf) → EWsAt d.dmem (off (msgAt m0) o) xs.toList) →
      NextAt d.dmem (tAt m0) a ((readScalars n).run si) →
      NativeRustcVm.SameOutside st.data.dmem d.dmem (fun q ↦
        NativeRustcVm.InRange (stackBelow st.data readScalarsStack) readScalarsStack q ∨
        NativeRustcVm.InRange (off (msgAt m0) o) (24 * n) q ∨ NativeRustcVm.InRange (tAt m0) tstateBytes q) →
      (∀ r, calleeSaved r = true → reg d r = reg st.data r) →
      Eventually (step1 Host.exe) Q ⟨d, next⟩) : Eventually (step1 Host.exe) Q st := by
  have hle : F + readScalarsStack ≤ N := by decide
  have c := ctx_of h
  have hat := at_call h hf
  have pre : ReadScalarsPre a si st.data := by
    unfold ReadScalarsPre
    rw [ht, hp, hn]
    have ha := ((got h).1 "memcpy" (by simp)).2.2.2 (msgAt m0, M) (by simp)
    refine ⟨c.stackOk hat hle, c.rcAt hat hle, hs, c.tstateOk hat hle,
      sub_out (c.outOk hat hle (msgOk h)) hon ho, got_call h hf hle ?_⟩
    exact Apart.symm' (sub_apart (msgOk h).2.1 (Apart.symm' ha) hon ho)
  refine Fr.call h.1 F_le (c := 0) (lo := 0) (len := 0) (by decide) hle
    (fun p hp ↦ let hb := call_slots p hp; ⟨hb.1, Nat.zero_le _, hb.2.2⟩) (by decide)
    (fun _ ↦ outs_not_frame h) (X := fun q ↦ NativeRustcVm.InRange (off (msgAt m0) o) (24 * n) q ∨
      NativeRustcVm.InRange (tAt m0) tstateBytes q)
    (fun _ hq ↦ .inl (hq.elim (fun hq ↦ .inl (inRange_of_off (msgOk h).2.1 hon hq)) .inr))
    (hrs a si) hf hpc pre (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.2.1 fun _ hq' ↦ by
      rw [hp, hn, ht] at hq'; exact hq'.elim (fun hm ↦ .inr (.inl hm))
        fun hq' ↦ hq'.elim (fun ht ↦ .inr (.inr ht)) .inl, hq.2.2.2.2⟩)
    fun d hd hq hso hcs ↦ ?_
  obtain ⟨ha, hm, hs, -, -⟩ := hq
  rw [hn] at ha
  rw [hp, hn] at hm
  rw [ht, hn] at hs
  exact cont d hd ha hm hs hso hcs

/-- `test al, al` preserves the framed data and branches on the read's success flag. -/
theorem checkTail (hp : Placed code k) (h : RoundPolyPre a s x e m0) {st : MachineState}
    (hf : RF m0 8 st.data) {b : Bool} (hal : OkAl st.data b)
    {ds : List Directive} {o : Nat} (hin : ds.IsInfixAt code o) (hne : ds ≠ []) (hh : ds = b2 ∨ ds = b9)
    (hpc : st.pc = Host.addrOf (k + o)) {Q : MachineState → Prop}
    (cont : ∀ st', RF m0 8 st'.data → st'.data.dmem = st.data.dmem →
      (∀ r, r ≠ .rsp → reg st'.data r = reg st.data r) →
      st'.pc = (if !b then Kraken.Labels.label! label_5 else Host.addrOf (k + o + ds.length)) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨S, hr, hmid, hw, hk⟩ := (ok_check ds hh).run
  refine local_block h hf (hin.trans hp.1 hne) hr hmid
    (by intro w hw'; rw [hw] at hw'; cases hw') hpc fun d hd hm _ hc ↦ ?_
  have he : failed.eval (env m0 st.data [] (Host.addrOf (k + o + ds.length)).toBitVec) = !b :=
    testAl_okAl hal
  exact cont d hd (hm.dmem_eq (wf_frame h hf) hw) (fun r hr ↦ hk.reg_eq hm (by simpa using hr))
    (by simpa only [PcOk, he] using hc)

end
end NativeRustcVmX64.Sumcheck.RoundPoly
