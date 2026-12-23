module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateQueryOpenings.Names
public import NativeRustcVmArm.Whir.FinalLevel.Check

/-! Authenticate the sampled rows before handing them to the local row check. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.FinalLevel
open NativeRustcVmArm.Transcript (load_ofMachine eval_ptr load_of_wordAt)

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {level : Whir.Level} {ba : BasisAddrs} {b : BasisW}
  {w : WhirStateW} {m0 : MachineData} {k : Nat}

/-- `query_openings` and the row check, with the original folded polynomial kept live. -/
theorem rows (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hqo : ∀ a s Q, Spec (Labels.label NativeRustcVmArm.Vm.TStateQueryOpenings.entryLabel)
      (QueryOpeningsPre a s Q) (QueryOpeningsPost a s Q))
    (hcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hsub : SubSpec) (hrow : EachSpec)
    {st : MachineState} {folded : Array EW} {qs : Array UInt64} {s3 : TState}
    (hpc : st.pc = Host.addrOf (k + b9Offset)) (hl : Live m0 st.data folded)
    (hx25 : st.data.regs.X25 = m0.regs.X4) (hx29 : (st.data.regs.getXReg .X29).toBitVec = pA m0)
    (hq : NativeRustcVm.BufWordsAt st.data.dmem (qA m0) queryCap qs.toList)
    (ha : Ctx.AlphaAt m0 st.data.dmem w) (hts : TStateAt st.data.dmem (tA m0) a s3)
    (hroots : s3.roots = s0.roots)
    (hrun : runF s0 level b w m0 =
      (C3 m0.regs.X1.toNat (mu m0) m0.regs.X6.toNat b w (rounds m0 w) folded qs).run s3)
    (cont : ∀ s4, RowCont a s0 level b w m0 k folded s4) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  have hf := hl.fr
  have hqn : qs.size ≤ queryCap := by have := hq.1; rwa [Array.length_toList] at this
  have hcap : qs.size ≤ 226 := hqn
  have hqb := query_bounds hqn
  have hpos := WhirLevels.whirIn_sub c.pIn hqb
  have hmw := WhirLevels.whirIn_sub c.pIn (by decide : merkleOff + merkleBytes ≤ whirBytes)
  have hpm : Apart (qWords m0) (8 * qs.size) (merkle m0) merkleBytes := by
    have hn := c.pnw
    unfold NoWrap whirBytes at hn
    unfold Apart
    change (off (pA m0) 13648).toNat + 8 * qs.size ≤ (off (pA m0) merkleOff).toNat ∨ _
    rw [toNat_off (by omega), toNat_off (by unfold merkleOff; omega)]
    left
    unfold merkleOff
    omega
  have hwf := c.wf1 hf (whirIn_pre c.pIn (by decide : 13648 ≤ whirBytes))
  have hm := c.match1 (n := 13648) hf hx29
  refine exec_at (inf hp b9_in_code (by native_decide)) run_b9 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hf1 : FFr m0 st1.data := Fr.ofBlock hf hm hm1 hwf rfl rfl rfl (fun _ h ↦ by cases h)
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have hl1 : Live m0 st1.data folded := hl.saved hf1
    (fun r hr ↦ reg_of hm1 (kept_of (by native_decide) r hr) rfl) (fun _ _ ↦ by rw [hd]) c.foldedCap
  let env := fenv m0 st.data [(pA m0, 13648)]
  let len : Sym := .load 1 13640 8
  let valid : SBool := .cmp .ult .W64 len (.lit 227)
  let ptr : Sym := .ite valid (.ptr 1 13648) (.lit 8)
  let cnt : Sym := .ite valid len (.lit 0)
  have hlen : len.eval env = qs.size.toUInt64.toBitVec :=
    load_ofMachine rfl (by rw [← Array.length_toList]; exact hq.2.1)
  have hn : (len.eval env).toNat = qs.size := by
    rw [hlen, UInt64.toNat_toBitVec]
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    omega
  have hlt : (len.eval env).toNat < 227 := hn ▸ Nat.lt_succ_of_le hcap
  have vptr : ptr.eval env = qWords m0 := by rw [ite_ult hlt (by native_decide)]; rfl
  have vcnt : (cnt.eval env).toNat = qs.size := by rw [ite_ult hlt (by native_decide)]; exact hn
  have x0 : st1.data.regs.X0.toBitVec = loc m0 1352 := reg_val hm1 (r := .X0) (v := .ptr 0 1352) rfl
  have x1 : st1.data.regs.X1.toBitVec = tA m0 := by
    rw [show st1.data.regs.X1 = m0.regs.X0 from (reg_of hm1 (r := .X1) (v := .reg .X24) rfl rfl).trans hl.x24]
  have x2 : st1.data.regs.X2 = m0.regs.X1 := (reg_of hm1 (r := .X2) (v := .reg .X23) rfl rfl).trans hl.x23
  have x3 : st1.data.regs.X3.toBitVec = qWords m0 := (reg_val hm1 (r := .X3) (v := ptr) rfl).trans vptr
  have x4 : st1.data.regs.X4.toNat = qs.size := by
    show (st1.data.regs.getXReg .X4).toBitVec.toNat = qs.size
    rw [reg_val hm1 (r := .X4) (v := cnt) rfl]
    exact vcnt
  have x5 : st1.data.regs.X5.toBitVec = merkle m0 := reg_val hm1 (r := .X5) (v := .ptr 1 15456) rfl
  have x25 : st1.data.regs.X25 = m0.regs.X4 := (reg_of hm1 (r := .X25) rfl rfl).trans hx25
  have x26 : st1.data.regs.X26.toNat = qs.size := by
    show (st1.data.regs.getXReg .X26).toBitVec.toNat = qs.size
    rw [reg_val hm1 (r := .X26) (v := cnt) rfl]
    exact vcnt
  have x27 : st1.data.regs.X27.toBitVec = qWords m0 := (reg_val hm1 (r := .X27) (v := ptr) rfl).trans vptr
  have x29 : (st1.data.regs.getXReg .X29).toBitVec = pA m0 :=
    (reg_val hm1 (r := .X29) (v := .ptr 1 0) rfl).trans (eval_ptr rfl)
  have hqs : NativeRustcVm.WordsAt st1.data.dmem (qWords m0) qs.toList := by
    rw [hd]
    change NativeRustcVm.WordsAt st.data.dmem (off (pA m0) 13648) qs.toList
    rw [show (13648 : Nat) = queriesOff + 8 from rfl, ← off_off]
    exact hq.2.2
  have hle : frameBytes + queryOpeningsStack ≤ finalLevelStack := by native_decide
  have scope : ∀ m', QueryOpeningsPost a s3 qs st1.data m' → SameOutside st1.data.dmem m'.dmem fun q ↦
      InRange (stackBelow st1.data queryOpeningsStack) queryOpeningsStack q ∨ InRange (loc m0 1352) rowsBytes q ∨
      InRange (tA m0) tstateBytes q ∨ InRange (merkle m0) merkleBytes q := by
    intro m' hpost
    refine NativeRustcVm.SameOutside.mono hpost.2.2.1 fun _ ht ↦ ?_
    rw [x0, x1, x5] at ht
    rcases ht with ht | ht | ht | ht
    · exact .inr (.inl ht)
    · exact .inr (.inr (.inl ht))
    · exact .inr (.inr (.inr ht))
    · exact .inl ht
  have conf {d' : Mem 64} (h : SameOutside st1.data.dmem d' fun q ↦
      InRange (stackBelow st1.data queryOpeningsStack) queryOpeningsStack q ∨ InRange (loc m0 1352) rowsBytes q ∨
      InRange (tA m0) tstateBytes q ∨ InRange (merkle m0) merkleBytes q) :=
    NativeRustcVm.SameOutside.mono h fun q hq ↦ show
      InRange (stackBelow st1.data queryOpeningsStack) queryOpeningsStack q ∨ InRange (loc m0 1352) rowsBytes q ∨ outs m0 q from
        hq.elim .inl (fun h' ↦ h'.elim (.inr ∘ .inl)
          (fun h' ↦ h'.elim (.inr ∘ .inr ∘ .inr) (fun hm ↦ .inr (.inr (.inl (.inl (c.merkle_out hm)))))))
  have pre : QueryOpeningsPre a s3 qs st1.data := by
    have hpin := c.whirIn' hf1 hle hpos
    unfold QueryOpeningsPre
    refine ⟨c.stackOk' hf1 hle, c.rcAt' hf1 hle, ?_, ?_, ?_, x4.symm, hqn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [x1, hd]; exact hts
    · rw [x1]; exact c.tstateOk' hf1 hle
    · rw [x2, hroots]
      intro root hsome
      exact c.open0.1 root (Array.mem_of_getElem? hsome)
    · rw [x3]; exact hqs
    · rw [x3, x4]; exact hpos.1.2
    · rw [x3, x4]; exact hpin.2
    · rw [x3, x4, x5]; exact hpm
    · rw [x0, x1]; exact c.localOk' hf1 hle (by native_decide)
    · rw [x1, x5]; exact c.tctx.outOk hf1 hle (WhirLevels.whirOut_sub c.pout (by decide : merkleOff + merkleBytes ≤ whirBytes)).1
    · rw [x0, x5]; exact NativeRustcVm.Apart.symm (c.apart_loc hmw (by native_decide))
  rw [Nat.add_assoc, b9_next] at hpc1
  refine c.call hf1 (lo := 1352) (n := rowsBytes) hle (by native_decide) (hqo a s3 qs) hpc1 pre
    (fun m' hpost ↦ ⟨conf (scope m' hpost), hpost.2.2.2⟩) fun m2 hf2 hpost hcs ↦ ?_
  have hs := scope m2 hpost
  have hl2 := hl1.saved hf2 (base_cs hcs)
    (c.same_call hf1 hle (conf hs) (by native_decide) (.inl (by native_decide)) (by native_decide)) c.foldedCap
  have ha2 := c.alpha_keep (NativeRustcVm.SameOutside.mono hs fun _ hh ↦ by
    rcases hh with hh | hh | hh | hh
    · exact .inl (c.in_stack hf1 hle (lo := 1352) (n := rowsBytes) (by native_decide) (.inl hh))
    · exact .inl (c.in_stack hf1 hle (by native_decide) (.inr hh))
    · exact .inr (.inr hh)
    · exact .inr (.inl (c.merkle_out hh))) (hd.symm ▸ ha)
  have hqs2 : NativeRustcVm.WordsAt m2.dmem (qWords m0) qs.toList := by
    refine NativeRustcVm.Layout.BytesAt.of_same hqs (NativeRustcVm.Layout.Same.of_sameOutside hs ?_)
      (by rw [NativeRustcVm.length_wordsBytes, Array.length_toList])
    intro i hi hh
    rcases hh with hh | hh | hh | hh
    · exact NativeRustcVm.Apart.not_inRange_add hpos.2 hpos.1.2 (base_noWrap c.hN) hi
        (c.in_stack hf1 hle (lo := 1352) (n := rowsBytes) (by native_decide) (.inl hh))
    · exact NativeRustcVm.Apart.not_inRange_add hpos.2 hpos.1.2 (base_noWrap c.hN) hi
        (c.in_stack hf1 hle (lo := 1352) (n := rowsBytes) (by native_decide) (.inr hh))
    · exact NativeRustcVm.Apart.not_inRange_add (WhirLevels.apart_sub c.pout.1.2.2.1 c.pnw hqb) hpos.1.2 c.tnw hi hh
    · exact NativeRustcVm.Apart.not_inRange_add hpm hpos.1.2 hmw.1.2 hi hh
  obtain ⟨hrows, hnext, -, -⟩ := hpost
  rw [x0, x2, x5] at hrows
  rw [x1, x2] at hnext
  refine c.fblock hp b10_in_code (by native_decide) run_b10 rfl rfl rfl hf2 fun st3 _ hpc3 hf3 hd3 keep3 ↦ ?_
  simp only [PcOk] at hpc3
  cases hrunq : (queryOpenings m0.regs.X1.toNat qs).run s3 with
  | none =>
    rw [hrunq] at hrows
    have h0 : (fenv m0 m2 []).load 0 1352 8 = (0 : UInt64).toBitVec := load_of_wordAt hrows
    rw [cbz_load h0] at hpc3
    simp only [beq_self_eq_true, ↓reduceIte] at hpc3
    exact exit2 hp c (hpc3.trans (hp.label (j := b42Offset) label_25_at)) hf3
      (by rw [hrun, C3]; exact run_bind_none hrunq)
  | some p =>
    obtain ⟨rws, s4⟩ := p
    rw [hrunq] at hrows
    have hrw : RowsAt m2.dmem (loc m0 1352) a (merkle m0) rws := hrows
    obtain ⟨p, hp0, hw, -⟩ := hrw.bytes
    have hne : (UInt64.ofBitVec p == 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      exact hp0 (congrArg UInt64.toBitVec he)
    rw [cbz_load (load_of_wordAt hw), hne] at hpc3
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b10_next] at hpc3
    have hl3 := hl2.saved hf3 (fun r hr ↦ keep3 r (kept_of (by native_decide) r hr)) (fun _ _ ↦ by rw [hd3]) c.foldedCap
    have hx26' := (congrArg UInt64.toNat ((keep3 .X26 rfl).trans (hcs .X26 rfl))).trans x26
    have hx27' := (congrArg UInt64.toBitVec ((keep3 .X27 rfl).trans (hcs .X27 rfl))).trans x27
    have hx29' := (congrArg UInt64.toBitVec ((keep3 .X29 rfl).trans (hcs .X29 rfl))).trans x29
    have hr3 : RowState a m0 w folded qs rws s4 1352 st3.data :=
      ⟨hl3, hx26', hx27', hx29', hqn, hd3.symm ▸ hqs2, hd3.symm ▸ hrw, hd3.symm ▸ ha2,
        hd3.symm ▸ hnext rws s4 hrunq⟩
    exact check hp c hcpy hsub hrow hpc3 hr3 ((keep3 .X25 rfl).trans ((hcs .X25 rfl).trans x25))
      (by rw [hrun, C3]; exact run_bind_some hrunq) (cont s4)

end
end NativeRustcVmArm.Whir.FinalLevel
