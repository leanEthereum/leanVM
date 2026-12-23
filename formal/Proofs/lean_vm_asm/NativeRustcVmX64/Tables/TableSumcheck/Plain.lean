module

public import NativeRustcVmX64.Tables.TableSumcheck.Start
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names

/-!
# `table_sumcheck`: the plain sumcheck (x86-64)

The challenge array and the claim are separate writable parts of the frame. The initial
claim is borrowed through RDX, and the number of rounds is passed in R9. A returned None
exits immediately; otherwise the next block can reverse the challenges.
-/

namespace NativeRustcVmX64.Tables.TableSumcheck

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableSumcheck
open NativeRustcVm (wordOf ewsOf)

@[expose] public section

/-- The successful plain sumcheck leaves a claim and challenges in their frame slots. -/
structure Sc [Labels] (a : NativeRustcVm.Region) (s : TState) (heights : Array Nat) (m0 : MachineData)
    (xs : Array EW) (c : EW) (s1 : TState) (d : MachineData) : Prop where
  bd : Bd m0 1008 N slots (outs m0) 40 d
  run : (sumcheckPlain (tgt m0) 4 (nR heights)).run s = some ((xs, c), s1)
  w48 : NativeRustcVm.WordAt d.dmem (off (fb m0) 48) (.ofBitVec (fpA m0))
  w56 : NativeRustcVm.WordAt d.dmem (off (fb m0) 56) (.ofBitVec (ev m0))
  ch : NativeRustcVm.EWsAt d.dmem (off (fb m0) 240) xs.toList
  cl : NativeRustcVm.EWAt d.dmem (off (fb m0) 104) c
  ts : TStateAt d.dmem (tA m0) a s1
  r13 : reg d .r13 = BitVec.ofNat 64 (nR heights)
  rbp : reg d .rbp = tA m0
  rbx : reg d .rbx = bA m0
  r15 : reg d .r15 = hA m0
  r12 : reg d .r12 = off (fb m0) 96

end

public section

theorem off_fb (m0 : MachineData) {j : Nat} (hj : j ≤ 1008) (o : Nat) :
    off (fb m0) (j + o) = off (stackBelow m0 (1008 - j)) o := by
  rw [← off_off, off_frame_eq hj]

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat} {bus : BusResultW}
  {m0 : MachineData}

omit [Host] in
/-- The model's run fails where the sumcheck does. -/
theorem res_none_sc (h : (sumcheckPlain (tgt m0) 4 (nR heights)).run s = none) :
    res s heights bus m0 = none := by
  unfold nR at h
  unfold res
  rw [tableSumcheck_run, h]
  rfl

/-- Call the plain sumcheck and dispatch on the returned claim's tag. -/
theorem plain (hp : Placed code k) (h : TableSumcheckPre a s heights bus m0)
    (hsc : ∀ a s x, Spec (Labels.label NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s x) (SumcheckPlainPost a s x))
    {d : MachineData} (hb : Bd m0 1008 N slots (outs m0) 40 d) (H : St0 a s heights m0 d)
    (cont : ∀ xs c s1 d', Sc a s heights m0 xs c s1 d' →
      Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨d', Host.addrOf (k + b4Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨d, Host.addrOf (k + b2Offset)⟩ := by
  have hS := Pre.stack h
  have hH := Pre.hts h
  have hn30 : nR heights ≤ 30 := foldl_max_le heights (hH.1.trans NativeVm.Math.Tables.tablesW_size) hH.2.1
  have hle : 976 + sumcheckPlainStack ≤ N := N_ge.2.1
  have hFN : 1008 ≤ N := by have := N_ge; omega
  have hnw : (fb m0).toNat + 1016 ≤ 2 ^ 64 := frame_noWrap hS hFN
  let ra := (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  let env := E m0 d [] ra
  have hwf : env.WF := wf_nil h hb.fr.kept
  have hm : Match env sF d := match_body hb ⟨rfl, trivial⟩ trivial
  refine exec_then (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf (fun _ _ ↦ rfl) hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨mid1, W1, ws1, di, si, dx, cx, r8, r9, r12, keeps⟩ := ok_b2
  obtain ⟨hb1, hso1⟩ := blockB h hb hwf hm1 mid1 W1
  have wkeep : ∀ {o : Nat} {w : UInt64}, 40 ≤ o → o + 8 ≤ 1016 →
      NativeRustcVm.WordAt d.dmem (off (fb m0) o) w →
      NativeRustcVm.WordAt st1.data.dmem (off (fb m0) o) w := fun ho he hw ↦
    keepW hwf hm1 (writesIn_of_mid mid1) he (fun w hw _ ↦ by have := ws1 w hw; omega) hw
  have ht := H.ts.frame (hm1.kept hwf) (fun q hq ↦ (ctx h).stack_not_t (fr_stack h hq)) hso1
  have hdi : reg st1.data .rdi = off (fb m0) 96 := (hm1.regs _ _ di).trans (eval_ptr0 96)
  have hsi : reg st1.data .rsi = tA m0 := (hm1.regs _ _ si).trans H.rbp
  have hdx : reg st1.data .rdx = cA m0 := (hm1.regs _ _ dx).trans H.r14
  have hcx : (reg st1.data .rcx).toNat = 4 := congrArg BitVec.toNat (show reg st1.data .rcx = 4#64 from hm1.regs _ _ cx)
  have h8 : reg st1.data .r8 = off (fb m0) 240 := (hm1.regs _ _ r8).trans (eval_ptr0 240)
  have h9 : (reg st1.data .r9).toNat = nR heights := by
    rw [show reg st1.data .r9 = reg d .r13 from hm1.regs _ _ r9, H.r13,
      toNat_ofNat_lt (by omega)]
  have hat : At m0 976 st1.data := Bd.atO h (by omega) hb1
  have C := ctxF h (F := 976) (by omega)
  have ho : OutOk st1.data (tA m0) a (off (fb m0) 96) 32 sumcheckPlainStack := by
    rw [show (96 : Nat) = 32 + 64 from rfl, off_fb m0 (by omega)]
    exact C.outOk_frame hat hle (by omega) (by omega)
  have hslots : OutOk st1.data (tA m0) a (off (fb m0) 240) (24 * nR heights) sumcheckPlainStack := by
    rw [show (240 : Nat) = 32 + 208 from rfl, off_fb m0 (by omega)]
    exact C.outOk_frame hat hle (by omega) (by omega)
  have hi := Pre.target h
  have hpre : SumcheckPlainPre a s (tgt m0) st1.data := by
    unfold SumcheckPlainPre SumcheckOk SumcheckClaimOk
    rw [hdi, hsi, hdx, hcx, h8, h9]
    refine ⟨⟨C.stackOk hat hle, C.rcAt hat hle, ht, C.tstateOk hat hle, by native_decide, by native_decide,
      ho, hslots, ?_, ?_⟩, keep_target h hso1 (fun _ hx ↦ fr_stack h hx) H.claim,
      C.outOk hat hle hi, (ctx h).apart_of_stack (o := 96) hi.2.2.2.2.1 (by omega),
      (ctx h).apart_of_stack (o := 240) hi.2.2.2.2.1 (by omega)⟩
    · change NativeRustcVm.Apart _ _ _ _
      unfold NativeRustcVm.Apart
      rw [toNat_off (by omega), toNat_off (by omega)]
      omega
    · refine got_call h hb1 (by omega) hle ?_
      intro l hl b hb
      have hl' : l ∈ ["memcpy", "memset"] := by simpa using List.mem_append_left ["memset"] hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ((Pre.got h).1 l hl').2.2.2 (tA m0, tstateBytes) (by simp)
      · exact ((Pre.got h).1 l hl').2.2.2 (a.addr, a.size) (by simp)
      · exact got_apart_frame (Pre.got h) hS hl' (ob := 96) (len := 32) (by omega) (by native_decide)
      · exact got_apart_frame (Pre.got h) hS hl' (ob := 240) (len := 24 * nR heights)
          (by omega) (by omega)
      · exact ((Pre.got h).1 l hl').2.2.2 (cA m0, 24) (by simp)
      · exact ((Pre.got h).1 l hl').2.2.2 (rcAddr, 192) (by simp)
  refine call_then (env := env) hpc1 (hsc a s (tgt m0)) hpre fun st2 hpc2 hrsp2 hq ↦ ?_
  unfold SumcheckPlainPost SumcheckOut at hq
  simp only [hdi, hsi, hdx, hcx, h8, h9] at hq
  generalize hR : (sumcheckPlain (tgt m0) 4 (nR heights)).run s = R at hq
  obtain ⟨⟨q0, q1, q2⟩, q3, q4⟩ := hq
  let wr := fun q ↦ NativeRustcVm.InRange (off (fb m0) 96) 32 q ∨
    NativeRustcVm.InRange (off (fb m0) 240) (24 * nR heights) q ∨
    NativeRustcVm.InRange (tA m0) tstateBytes q ∨ NativeRustcVm.InRange (cA m0) 24 q
  have hso : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem
      (fun q ↦ wr q ∨ NativeRustcVm.InRange (stackBelow st1.data sumcheckPlainStack) sumcheckPlainStack q) :=
    NativeRustcVm.SameOutside.mono q3 fun _ hx ↦ by
      rcases hx with hx | hx | hx | hx | hx
      · exact .inl (.inl hx)
      · exact .inl (.inr (.inl hx))
      · exact .inl (.inr (.inr (.inl hx)))
      · exact .inl (.inr (.inr (.inr hx)))
      · exact .inr hx
  have hb2 := call_frame h hb1 (by omega) hle q4 hrsp2 hso fun _ hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact .inr ⟨96, 32, by omega, hx⟩
    · exact .inr ⟨240, 24 * nR heights, by omega, hx⟩
    · exact .inl (.inl hx)
    · exact .inl (.inr (.inr hx))
  have kw : ∀ {o : Nat} {w : UInt64}, 40 ≤ o → o + 8 ≤ 96 →
      NativeRustcVm.WordAt d.dmem (off (fb m0) o) w →
      NativeRustcVm.WordAt st2.data.dmem (off (fb m0) o) w := by
    intro o w ho he hw
    refine keepW_call hb1 hS hFN (by omega) hle hso ho (by omega) ?_ (wkeep ho (by omega) hw)
    intro i hi hx
    rcases hx with hx | hx | hx | hx
    · rw [inRange_off_iff (by omega) (by omega)] at hx; omega
    · rcases Nat.eq_zero_or_pos (nR heights) with hz | hp
      · simp [hz, NativeRustcVm.InRange] at hx
      · rw [inRange_off_iff (by omega) (by omega)] at hx; omega
    · exact outs_not_frame h (.inl hx) (inRange_off_self (by omega) (by omega))
    · exact outs_not_frame h (.inr (.inr hx)) (inRange_off_self (by omega) (by omega))
  have hwf2 : (E m0 st2.data [] 0).WF := wf_nil h hb2.fr.kept
  refine at_pc (hpc2.trans (addr_eq (by rw [Nat.add_assoc, b2_next])))
    (exec_then (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hwf2 nofun
      (match_body hb2 ⟨rfl, trivial⟩ trivial) fun st3 hm3 hpc3 ↦ ?_)
  obtain ⟨mid3, mem3, k3⟩ := ok_b3
  have hd3 := hm3.dmem_eq hwf2 mem3
  have hb3 := (blockB h hb2 hwf2 hm3 mid3 (by rw [WrOk, mem3]; rfl)).1
  have kr : ∀ r ∈ csR, reg st3.data r = reg st1.data r := fun r hr ↦ by
    rw [keeps_reg hm3 k3 hr]
    exact q4.1 r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have kd : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r15], reg st1.data r = reg d r :=
    fun r hr ↦ keeps_reg hm1 keeps hr
  cases R with
  | none =>
    have hl := load4_of_tag (env := E m0 st2.data [] 0) (r := 0) (o := 96) (w := 0) (Or.inl rfl) q0
    have hc : c3.eval (E m0 st2.data [] 0) = true := by
      simp only [c3, SBool.eval, Sym.eval, hl, CmpOp.apply]; native_decide
    simp only [PcOk, hc, ↓reduceIte] at hpc3
    exact at_pc (hpc3.trans (lbl_7 hp)) (exit_fail hp h hb3 (res_none_sc hR))
  | some p =>
    obtain ⟨⟨xs, c⟩, s1⟩ := p
    obtain ⟨tag, hc0⟩ := q0
    have hl := load4_of_tag (env := E m0 st2.data [] 0) (r := 0) (o := 96) (w := 1) (Or.inr rfl) tag
    have hc : c3.eval (E m0 st2.data [] 0) = false := by
      simp only [c3, SBool.eval, Sym.eval, hl, CmpOp.apply]; native_decide
    simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc3
    refine at_pc (hpc3.trans (addr_eq (by rw [Nat.add_assoc, b3_next])))
      (cont xs c s1 st3.data ⟨hb3, hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hd3]; exact kw (by omega) (by omega) H.w48
    · rw [hd3]; exact kw (by omega) (by omega) H.w56
    · rw [hd3]; exact q1 xs c s1 rfl
    · rw [hd3]; exact (show NativeRustcVm.EWAt st2.data.dmem (off (fb m0) 104) c from by
        rw [show (104 : Nat) = 96 + 8 from rfl, ← off_off]; exact hc0)
    · rw [hd3]; exact q2 _ _ rfl
    · rw [kr .r13 (by simp), kd .r13 (by simp)]; exact H.r13
    · rw [kr .rbp (by simp), kd .rbp (by simp)]; exact H.rbp
    · rw [kr .rbx (by simp), kd .rbx (by simp)]; exact H.rbx
    · rw [kr .r15 (by simp), kd .r15 (by simp)]; exact H.r15
    · rw [kr .r12 (by simp)]; exact (hm1.regs _ _ r12).trans (eval_ptr0 96)

end

end NativeRustcVmX64.Tables.TableSumcheck
