module

public import NativeRustcVmX64.Bus.GkrStep.Head
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names

/-! # The three child reads on x86-64 -/

namespace NativeRustcVmX64.Bus.GkrStep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GkrStep
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Sumcheck (readScalars_size)

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}

theorem two_pow_le (h : GkrStepPre a s0 g0 m0) : 2 ^ (reg m0 .rsi).toNat ≤ 4 := by
  rcases pre_step h with e | e <;> rw [e] <;> native_decide

/-- **A round of the children**: `read_scalars(t, frame + o, 2^step)` from the call, then the test
of its result (`b6`, at `j`). -/
theorem rs_round (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hrs : ∀ s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s) (ReadScalarsPost a s))
    {st : MachineState} {j : Nat} (hb : b6.IsInfixAt Host.prog (k + j))
    (fr : FR m0 16 st.data)
    (hpc : st.pc = Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel ∧ retOf st.data = Host.addrOf (k + j))
    {o : Nat} (ho : 24 ≤ o) (ho' : o + 96 ≤ 2048)
    (hsi : reg st.data .rsi = off (fb m0) o) (hdi : reg st.data .rdi = reg m0 .rdi)
    (hdx : (reg st.data .rdx).toNat = 2 ^ (reg m0 .rsi).toNat) {s : TState}
    (hts : TStateAt st.data.dmem (reg m0 .rdi) a s)
    (hgs : GkrStateWAt st.data.dmem (reg m0 .rdx) g0)
    (hfail : (readScalars (2 ^ (reg m0 .rsi).toNat)).run s = none → run0 s0 g0 m0 = none)
    (cont : ∀ (d' : MachineData) (ys : Array EW) (s' : TState),
      (readScalars (2 ^ (reg m0 .rsi).toNat)).run s = some (ys, s') → FR m0 24 d' →
      (∀ r, calleeSaved r = true → reg d' r = reg st.data r) →
      NativeRustcVm.EWsAt d'.dmem (off (fb m0) o) ys.toList →
      TStateAt d'.dmem (reg m0 .rdi) a s' → GkrStateWAt d'.dmem (reg m0 .rdx) g0 →
      (∀ {o' : Nat} {bs : List UInt8}, 16 ≤ o' → o' + bs.length ≤ 2096 →
        (o' + bs.length ≤ o ∨ o + 96 ≤ o') →
        NativeRustcVm.BytesAt st.data.dmem (off (fb m0) o') bs →
        NativeRustcVm.BytesAt d'.dmem (off (fb m0) o') bs) →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d', Host.addrOf (k + j + 2)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) st := by
  have hS := pre_stack h
  have hN := N_ge
  have c16 := ctxF h (2096 - 16) (by omega)
  have hat := atC h (by omega) fr
  have hle := le16 (X := readScalarsStack) (by simp)
  have hn := two_pow_le h
  set n := 2 ^ (reg m0 .rsi).toNat with hndef
  have hX : ∀ q, (NativeRustcVm.InRange (off (fb m0) o) (24 * n) q ∨
      NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q) →
      outs m0 q ∨ NativeRustcVm.InRange (off (fb m0) o) (24 * n) q :=
    fun q hq ↦ hq.elim .inr fun hq ↦ .inl (.inl hq)
  refine Fr.call (c := 16) (Nc := readScalarsStack) (lo := o) (len := 24 * n)
    (X := fun q ↦ NativeRustcVm.InRange (off (fb m0) o) (24 * n) q ∨
      NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q)
    hS hN (by omega) hle (slots_call (by omega) (by omega)) (by omega) (outs_not_frame h) hX
    (hrs s) fr hpc ?_ (fun m' hq ↦ ⟨?_, hq.2.2.2.2⟩) fun m2 fr2 hq2 hs2 hcs2 ↦ ?_
  · unfold ReadScalarsPre
    rw [hdi, hsi, hdx]
    refine ⟨c16.stackOk hat hle, c16.rcAt hat hle, hts, c16.tstateOk hat hle,
      outFb h fr hle (by omega) (by omega), got_atC h (by omega) fr hle ?_⟩
    intro l hl b hb
    have hl := (show (["memcpy"] : List Label).Sublist ["memcpy", "memset"] by native_decide).subset hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
    · exact got_apart_frame (pre_got h) h.1 hl N_ge (by omega)
    · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
  · have := hq.2.2.2.1
    rw [hdi, hsi, hdx] at this
    exact NativeRustcVm.SameOutside.mono this fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr hq)
      · exact .inl hq
  obtain ⟨hal, hok, hnext, -, hsv⟩ := hq2
  rw [hdx] at hal hok hnext
  rw [hsi] at hok
  rw [hdi] at hnext
  have hcal : ∀ q, NativeRustcVm.InRange (stackBelow st.data readScalarsStack) readScalarsStack q →
      NativeRustcVm.InRange (stackBelow m0 gkrStepStack) gkrStepStack q :=
    fun q hq ↦ calleeStack h (by omega) fr hle hq
  have hgs2 : GkrStateWAt m2.dmem (reg m0 .rdx) g0 := by
    refine gsKeep h hs2 (fun q hq ↦ ?_) hgs
    rcases hq with hq | hq | hq
    · exact .inl (hcal q hq)
    · exact .inl (fbo_stack h (by omega) hq)
    · exact .inr hq
  -- the test (`b6`)
  have hwf := wf0 h fr2.frame.kept 0
  obtain ⟨hmid, hmem, hk⟩ := ok_b6
  refine exec_then hb exit_b6 (wf0 h fr2.frame.kept 0) nofun (match_head fr2 0)
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨fr3, hd3⟩ := FR.block_nil h fr2 hwf hm3 hmid hmem
  have hc : SBool.eval (frameEnv m0 m2 2096 [] (fun _ ↦ 0) 0) cAl =
      !((readScalars n).run s).isSome := testAl_okAl hal
  simp only [PcOk, hc] at hpc3
  cases hr : (readScalars n).run s with
  | none =>
    simp only [hr, Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc3
    exact at_pc (hpc3.trans (hp.label NativeRustcVmX64.Vm.GkrStep.label_14_at)) (fail_spec hp h fr3 (hfail hr))
  | some r =>
    obtain ⟨ys, s'⟩ := r
    simp only [hr, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
    -- This shared test executes at arbitrary j, not only at b6Offset.
    refine at_pc (hpc3.trans (by rw [NativeRustcVmX64.Vm.GkrStep.b6_length, NativeRustcVmX64.Vm.GkrStep.b6Length])) (cont st3.data ys s' hr fr3
      (fun r hr' ↦ (kr hm3 hk (cs_mem hr')).trans (hcs2 r hr'))
      (by rw [hd3]; exact hok ys s' hr) (by rw [hd3]; exact hnext ys s' hr)
      (by rw [hd3]; exact hgs2) fun {o'} {bs} ho1 ho2 hd hb ↦ ?_)
    rw [hd3]
    refine keepCall h fr hle hs2 ho1 ho2 (fun i hi hq ↦ ?_) hb
    rcases hq with hq | hq
    · exact fbo_apart h (o := o) (n := 24 * n) (o' := o' + i) (n' := 1) (by omega) (by omega)
        (by omega) hq (NativeRustcVm.inRange_self (by omega))
    · exact fb_not_outs h (by omega) (.inl hq)

/-- A read call block only pushes the local return address before its scalar read. -/
private theorem read_child (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hrs : ∀ s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s) (ReadScalarsPost a s))
    {d : MachineData} {xs : Array EW} {s : TState} {b : _root_.Program} {j j' j'' o : Nat}
    (hb : b.IsInfixAt Host.prog (k + j)) (htest : b6.IsInfixAt Host.prog (k + j'))
    (hnext : j + b.length = j') (hnext' : j' + 2 = j'')
    (hex : exec b headS = some (after b headS, .call NativeRustcVmX64.Vm.TStateReadScalars.entryLabel))
    (hm : MidOk 2096 16 slots (after b headS) = true) (hw : W0 (after b headS) [(16, 24)] = true)
    {ptr : Sym} (hsi : (after b headS).reg .rsi = some ptr)
    (hptr : ptr.eval (frameEnv m0 d 2096 [] (fun _ ↦ 0) (Host.addrOf (k + j + b.length)).toBitVec) = off (fb m0) o)
    (hdi : (after b headS).reg .rdi = some (.reg .r15))
    (hdx : (after b headS).reg .rdx = some (.reg .rbp)) (hk : Keeps (after b headS) cs6 = true)
    (ho : 24 ≤ o) (ho' : o + 96 ≤ 2048) (fr : FR m0 24 d) (hr : Regs m0 xs d)
    (hts : TStateAt d.dmem (reg m0 .rdi) a s) (hgs : GkrStateWAt d.dmem (reg m0 .rdx) g0)
    (hfail : (readScalars (2 ^ (reg m0 .rsi).toNat)).run s = none → run0 s0 g0 m0 = none)
    (cont : ∀ (d' : MachineData) (ys : Array EW) (s' : TState),
      (readScalars (2 ^ (reg m0 .rsi).toNat)).run s = some (ys, s') → FR m0 24 d' → Regs m0 xs d' →
      NativeRustcVm.EWsAt d'.dmem (off (fb m0) o) ys.toList →
      TStateAt d'.dmem (reg m0 .rdi) a s' → GkrStateWAt d'.dmem (reg m0 .rdx) g0 →
      (∀ {o' : Nat} {bs : List UInt8}, 24 ≤ o' → o' + bs.length ≤ 2096 →
        (o' + bs.length ≤ o ∨ o + 96 ≤ o') →
        NativeRustcVm.BytesAt d.dmem (off (fb m0) o') bs →
        NativeRustcVm.BytesAt d'.dmem (off (fb m0) o') bs) →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d', Host.addrOf (k + j'')⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + j)⟩ := by
  have hwf := wf0 h fr.frame.kept (Host.addrOf (k + j + b.length)).toBitVec
  refine exec_then hb hex hwf (fun _ _ ↦ rfl) (match_head fr _) fun st hmatch hpc ↦ ?_
  obtain ⟨fr', hs'⟩ := fr.block0 (pre_stack h) N_ge hwf hmatch hm slots_le
    (fun w hmem ↦ (W0_spec hw w hmem).1)
  have hts' := tsKeep h (hmatch.kept hwf) hs' (fun _ hq ↦ .inl (fb_stack h hq)) hts
  have hgs' := gsKeep h hs' (fun _ hq ↦ .inl (fb_stack h hq)) hgs
  have hregs := hr.call (fun r hc ↦ kr hmatch hk (cs_mem hc))
  simp only [PcOk, next_pc hnext] at hpc
  refine rs_round hp h hrs htest fr' hpc ho ho' ((rv hmatch hsi).trans hptr)
    ((rv hmatch hdi).trans hr.r15) ((congrArg BitVec.toNat (rv hmatch hdx)).trans hr.rbp)
    hts' hgs' hfail fun d' ys s' hy fr'' hcs he hts'' hgs'' hkeep ↦ ?_
  rw [next_pc hnext']
  refine cont d' ys s' hy fr'' (hregs.call hcs) he hts'' hgs'' fun {o'} {bs} hlo hhi hd hbytes ↦ ?_
  refine hkeep (by omega) hhi hd (keepB hwf hmatch hm hhi (fun w hmem _ ↦ ?_) hbytes)
  obtain ⟨-, r, hr, _, hlim⟩ := W0_spec hw w hmem
  simp only [List.mem_singleton] at hr; subst r
  exact .inl (by omega)

/-- Read the three children; each malformed read goes straight to the failed epilogue. -/
theorem ch_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hrs : ∀ s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s) (ReadScalarsPost a s))
    (cont : ∀ d c cl xs h0 h1 h2 s3, AtPr a s0 g0 m0 c cl xs h0 h1 h2 s3 d →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b11Offset)⟩)
    {d : MachineData} {c cl : EW} {xs : Array EW} {s2 : TState} (st : AtCh a s0 g0 m0 c cl xs s2 d) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b5Offset)⟩ := by
  have hxs := st.size
  have hcap : busPointCap = 63 := rfl
  have hx : xs.size ≤ 63 := by omega
  obtain ⟨hm5, hw5, hd5, hs5, hx5, hk5⟩ := ok_b5
  have hrun := st.run
  unfold gkrChildren at hrun
  refine read_child hp h hrs (infix_of b5_in_code (by simp [b5]) hp)
    (infix_of b6_in_code (by simp [b6]) hp) b5_next (show b6Offset + 2 = b7Offset from rfl)
    exit_b5 hm5 hw5 hs5 st.r13 hd5 hx5 hk5 (by native_decide) (by native_decide) st.fr st.regs st.ts st.gs
    (fun hf ↦ by rw [hrun, hf]; rfl) fun d1 y0 s3 hy0 f1 r1 e0 t1 g1 k1 ↦ ?_
  rw [hy0, Option.bind_some] at hrun
  obtain ⟨hm7, hw7, hd7, hs7, hx7, hk7⟩ := ok_b7
  have h8 : b6.IsInfixAt Host.prog (k + b8Offset) := by
    simpa only [b8_eq] using infix_of b8_in_code (by simp [b8]) hp
  refine read_child hp h hrs (infix_of b7_in_code (by simp [b7]) hp)
    h8 b7_next (show b8Offset + 2 = b9Offset from rfl)
    exit_b7 hm7 hw7 hs7 (eval_ptr0 1832) hd7 hx7 hk7 (by native_decide) (by native_decide) f1 r1 t1 g1
    (fun hf ↦ by rw [hrun, hf]; rfl) fun d2 y1 s4 hy1 f2 r2 e1 t2 g2 k2 ↦ ?_
  rw [hy1, Option.bind_some] at hrun
  obtain ⟨hm9, hw9, hd9, hs9, hx9, hk9⟩ := ok_b9
  have h10 : b6.IsInfixAt Host.prog (k + b10Offset) := by
    simpa only [b10_eq] using infix_of b10_in_code (by simp [b10]) hp
  refine read_child hp h hrs (infix_of b9_in_code (by simp [b9]) hp)
    h10 b9_next (show b10Offset + 2 = b11Offset from rfl)
    exit_b9 hm9 hw9 hs9 (eval_ptr0 1928) hd9 hx9 hk9 (by native_decide) (by native_decide) f2 r2 t2 g2
    (fun hf ↦ by rw [hrun, hf]; rfl) fun d3 y2 s5 hy2 f3 r3 e2 t3 g3 k3 ↦ ?_
  rw [hy2, Option.bind_some] at hrun
  have hz0 := readScalars_size hy0
  have hz1 := readScalars_size hy1
  have hz2 := readScalars_size hy2
  have hn := two_pow_le h
  have keep : ∀ {o : Nat} {bs : List UInt8}, 24 ≤ o → o + bs.length ≤ 1736 →
      NativeRustcVm.BytesAt d.dmem (off (fb m0) o) bs →
      NativeRustcVm.BytesAt d3.dmem (off (fb m0) o) bs := fun ho hb he ↦
    k3 ho (by omega) (.inl (by omega)) (k2 ho (by omega) (.inl (by omega)) (k1 ho (by omega) (.inl hb) he))
  refine cont d3 c cl xs y0 y1 y2 s5 ⟨f3, r3, keep (by native_decide) (by simp [NativeRustcVm.length_ewBytes]) st.combiner,
    keep (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) st.cl120,
    keep (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) st.cl112,
    keep (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) st.cl104,
    keep (by native_decide) (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; omega) st.hxs,
    st.size, ?_, ?_, e2, hz0, hz1, hz2, t3, g3, hrun⟩
  · have hb : (y0.toList.flatMap NativeRustcVm.ewBytes).length ≤ 96 := by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hz0]; omega
    exact k3 (by native_decide) (by omega) (.inl (by omega)) (k2 (by native_decide) (by omega) (.inl (by omega)) e0)
  · have hb : (y1.toList.flatMap NativeRustcVm.ewBytes).length ≤ 96 := by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hz1]; omega
    exact k3 (by native_decide) (by omega) (.inl (by omega)) e1

end
end NativeRustcVmX64.Bus.GkrStep
