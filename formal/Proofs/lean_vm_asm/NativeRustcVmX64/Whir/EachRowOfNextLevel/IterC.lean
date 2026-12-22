module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.Clear

/-! Call `lanes_of` and `fold_row`; the 1536-byte lane area is mutable in both calls. -/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVm.Whir (lanesBytes laneCap roundCap)
open NativeRustcVmX64.Bus.Gkr (at_pc)

set_option linter.concreteInstances false

@[expose] public section

structure Stable (m0 : MachineData) (j : Nat) (d : MachineData) : Prop where
  rbp : reg d .rbp = bat m0
  r14 : reg d .r14 = pow m0
  r13 : reg d .r13 = BitVec.ofNat 64 (8 * j)

structure AtFold (rows : RowsW) (m0 : MachineData) (j : Nat) (d : MachineData)
    (acc : EW × EW) (ws : Array UInt64) : Prop where
  fr : FR m0 8 d
  fixed : Fixed m0 d
  regs : Stable m0 j d
  vals : Acc m0 d acc
  value : NativeRustcVm.EWAt d.dmem (loc m0 1640) (folded m0 ws)
  pos : j < (qsOf m0).size
  run : remaining rows m0 0 (0, 1) = remaining rows m0 (j + 1) (rowStep m0 acc ws)

end

public section

variable [Host] {a : NativeRustcVm.Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {k : Nat}

theorem Stable.block {d d' : MachineData} {j : Nat} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} (st : Stable m0 j d) (hm : Match (envAt m0 d rest ret) S d')
    (hk : ∀ r ∈ stable, S.reg r = some (.reg r)) : Stable m0 j d' :=
  ⟨(rv hm (hk .rbp (by simp [stable]))).trans st.rbp, (rv hm (hk .r14 (by simp [stable]))).trans st.r14,
    (rv hm (hk .r13 (by simp [stable]))).trans st.r13⟩

omit [Host] in
theorem Stable.call {d d' : MachineData} {j : Nat} (st : Stable m0 j d) (hs : Saved d d') : Stable m0 j d' :=
  ⟨(hs.1 .rbp rfl).trans st.rbp, (hs.1 .r14 rfl).trans st.r14, (hs.1 .r13 rfl).trans st.r13⟩

theorem fold_leaf (hp : Placed code k) (c : Ctx a q rows m0)
    (hlanes : Spec (Labels.label NativeRustcVmX64.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost)
    (hfold : Spec (Labels.label NativeRustcVmX64.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost)
    {j : Nat} {d : MachineData} {acc : EW × EW} {ws : Array UInt64}
    (fr : FR m0 8 d) (fx : Fixed m0 d) (regs : Stable m0 j d) (vals : Acc m0 d acc)
    (r12 : reg d .r12 = loc m0 1664) (hlen : (reg d .rdx).toNat = ws.size)
    (hws : NativeRustcVm.WordsAt d.dmem (loc m0 1664) ws.toList) (sz : ws.size ≤ maxLeafWords)
    (pos : j < (qsOf m0).size)
    (run : remaining rows m0 0 (0, 1) = remaining rows m0 (j + 1) (rowStep m0 acc ws))
    (cont : ∀ d', AtFold rows m0 j d' acc ws →
      Eventually (step1 Host.exe) (Done rows m0) ⟨d', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨d, Host.addrOf (k + b5Offset)⟩ := by
  have wf := read_frame c fr (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  refine exec_then (infix_of b5_in_code (by simp [b5]) hp) exit_b5 wf (fun _ _ ↦ rfl)
    (match_body fr _) fun st hm pc ↦ ?_
  obtain ⟨mid, w, keep, di, si, r12', cx⟩ := ok_b5
  obtain ⟨fr', hs⟩ := stepLocal c fr wf hm mid (lo := 8) (hi := 8) (by native_decide) (by native_decide)
    (fun w' hmem ↦ by obtain ⟨i, hi, hh⟩ := w w' hmem; exact ⟨i, by simp_all, hh⟩)
  have keepF {o : Nat} {bs : List UInt8} (ho : 8 ≤ o) (hh : o + bs.length ≤ 2240)
      (hb : NativeRustcVm.BytesAt d.dmem (loc m0 o) bs) :=
    EachRow.keep_frame c.geo (lo := 8) (hi := 8) (by native_decide) (by native_decide) hs ho (.inr ⟨ho, hh⟩) hb
  have step5di : reg st.data .rdi = reg m0 .rdi := (rv hm di).trans (by simpa using fixedWord fx.locals.index)
  have step5si : reg st.data .rsi = loc m0 1664 := (rv hm si).trans r12
  have step5cx : reg st.data .rcx = loc m0 96 := (rv hm cx).trans (EachRow.eval_ptr0 96)
  have step5dx : (reg st.data .rdx).toNat = ws.size :=
    (congrArg BitVec.toNat (keep_reg hm keep (by simp))).trans hlen
  have hw5 : NativeRustcVm.WordsAt st.data.dmem (loc m0 1664) ws.toList :=
    keepF (bs := ws.toList.flatMap NativeRustcVm.wordBytes) (by native_decide)
      (by rw [NativeRustcVm.length_wordsBytes, Array.length_toList]; change ws.size ≤ 64 at sz; omega) hws
  have p5 : LanesOfPre st.data := by
    unfold LanesOfPre
    rw [step5si, step5cx, step5dx]
    have hz : ws.size ≤ laneCap := sz
    refine ⟨fr'.stackOk c.geo (by native_decide), hz, fr'.whirIn_frame c.geo (by native_decide) (by change ws.size ≤ 64 at sz; change _ ≤ 2224; omega) (by native_decide),
      fr'.whirIn_frame c.geo (by native_decide) (by native_decide) (by native_decide), ?_⟩
    unfold Apart
    rw [c.geo.addr (o := 96) (by native_decide), c.geo.addr (o := 1664) (by native_decide)]
    exact .inl (by change _ + 96 + 1536 ≤ _ + 1664; omega)
  refine call_then pc hlanes p5 fun st1 pc1 sp1 post ↦ ?_
  have ws' : wordSlice st.data (reg st.data .rsi) (reg st.data .rdx).toNat = ws := by
    unfold wordSlice
    rw [step5si, step5dx, ← Array.length_toList, NativeRustcVm.wordsOf_of_wordsAt hw5, Array.toArray_toList]
  have post' := post
  unfold LanesOfPost at post'
  rw [step5di, ws', step5cx] at post'
  obtain ⟨hlen1, lanes, hchange, saved1⟩ := post'
  obtain ⟨fr1, hs1⟩ := stepCall c (lo := 96) (hi := 1632) (s := lanesOfStack) (by native_decide) (by native_decide)
    fr' (by native_decide) sp1 saved1 (fun _ hq ↦ hchange _ fun he ↦ hq (by
      rcases he with ⟨r, hr, hp⟩ | he
      · simp only [List.mem_singleton] at hr; subst r; exact .inl hp
      · exact .inr he))
  have fx5 := keepFixed (fun ho hn hb ↦ keepF (by omega) (by omega) hb) fx
  have fx1 := keepFixed (keep_before c (s := 40) (by native_decide) (by native_decide) (by native_decide) hs1) fx5
  have vals1 := keep_acc c (by native_decide) (by native_decide) hs1 (keep_acc c (by native_decide) (by native_decide) hs vals)
  have regs1 := (regs.block hm (fun r hr ↦ keeps_reg keep (by simp [hr]))).call saved1
  have laneReg := (saved1.1 .r12 rfl).trans ((rv hm r12').trans (EachRow.eval_ptr0 96))
  have wf1 := read_frame c fr1 (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit_b6 wf1 (fun _ _ ↦ rfl)
    (pc1.trans (by rw [Nat.add_assoc, b5_next])) (match_body fr1 _) fun st2 hm2 pc2 ↦ ?_
  obtain ⟨mid2, w2, keep2, di2, si2, dx2, cx2, r82⟩ := ok_b6
  obtain ⟨fr2, hs2⟩ := stepLocal c fr1 wf1 hm2 mid2 (lo := 8) (hi := 8) (by native_decide) (by native_decide)
    (fun w' hmem ↦ by obtain ⟨i, hi, hh⟩ := w2 w' hmem; exact ⟨i, by simp_all, hh⟩)
  have step6di := (rv hm2 di2).trans (EachRow.eval_ptr0 1640)
  have step6si := (rv hm2 si2).trans laneReg
  have step6dx := (congrArg BitVec.toNat (rv hm2 dx2)).trans hlen1
  have step6cx : reg st2.data .rcx = reg m0 .r8 := (rv hm2 cx2).trans (by simpa using fixedWord fx1.locals.alpha)
  have step6r8 : reg st2.data .r8 = reg m0 .r9 := (rv hm2 r82).trans (by simpa using fixedWord fx1.locals.alphaLen)
  have hln := lanes_bound sz (reg m0 .rdi).toNat
  have inp : WhirIn m0 (reg m0 .r8) (24 * (reg m0 .r9).toNat) N := c.alpha
  have p6 : FoldRowPre st2.data := by
    unfold FoldRowPre
    rw [step6di, step6si, step6dx, step6cx, step6r8]
    exact ⟨fr2.stackOk c.geo (by native_decide), fr2.whirIn_frame c.geo (by native_decide) (by native_decide) (by native_decide),
      fr2.whirIn_frame c.geo (by native_decide) (by native_decide) (by native_decide), fr2.whirIn_input c.geo inp (by native_decide),
      frameApart c inp (by native_decide) (by native_decide), frameApartLocal c (by native_decide) (by native_decide) (by native_decide) (by native_decide) (.inr (by native_decide)),
      frameApart c inp (by native_decide) (by native_decide), c.alphaLen, hln⟩
  have lanes2 : NativeRustcVm.EWsAt st2.data.dmem (loc m0 96) (lanesOf (reg m0 .rdi).toNat ws).toList :=
    EachRow.keep_frame c.geo (lo := 8) (hi := 8) (by native_decide) (by native_decide) hs2 (by native_decide)
      (.inr ⟨by native_decide, by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; change _ ≤ 2240; change _ ≤ 64 at hln; omega⟩) lanes
  have hlSlice : ewSlice st2.data (reg st2.data .rsi) (reg st2.data .rdx).toNat = lanesOf (reg m0 .rdi).toNat ws := by
    unfold ewSlice
    rw [step6si, step6dx, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt lanes2, Array.toArray_toList]
  have hpSlice : slice st2.data (reg st2.data .rcx) (reg st2.data .r8) = alphasOf m0 := by
    rw [step6cx, step6r8]
    have hbytes := inputSame c fr2 inp (by simp [eachRowInputs])
    unfold slice
    change (NativeRustcVm.ewsOf st2.data.dmem _ _).toArray = (NativeRustcVm.ewsOf m0.dmem _ _).toArray
    rw [NativeRustcVm.ewsOf_congr hbytes]
  refine call_then pc2 hfold p6 fun st3 pc3 sp3 post3 ↦ ?_
  obtain ⟨hv, hchange3, sv3⟩ := post3
  rw [step6di, hlSlice, hpSlice] at hv
  rw [step6di, step6si] at hchange3
  obtain ⟨fr3, hs3⟩ := stepCall c (lo := 96) (hi := 1664) (s := foldRowStack) (by native_decide) (by native_decide)
    fr2 (by native_decide) sp3 sv3 (fun p hp ↦ hchange3 p fun hw ↦ hp (by
      rcases hw with ⟨r, hr, hq⟩ | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · have hn : NativeRustcVm.NoWrap (loc m0 96) 1568 :=
            (fr2.whirIn_frame c.geo (o := 96) (c := 1568) (N' := foldRowStack)
              (by native_decide) (by native_decide) (by native_decide)).1.2
          have hq' : NativeRustcVm.InRange (off (loc m0 96) 1544) 24 p := by
            rw [off_off]
            exact hq
          exact .inl (inRange_of_off hn (by decide : 1544 + 24 ≤ 1568) hq')
        · exact .inl (inRange_mono hq (by decide : lanesBytes ≤ 1568))
      · exact .inr hq))
  have fx2 := keepFixed (fun ho hn hb ↦ EachRow.keep_frame c.geo (lo := 8) (hi := 8) (by native_decide) (by native_decide)
    hs2 (by omega) (.inr ⟨by omega, by change _ ≤ 2240; omega⟩) hb) fx1
  exact at_pc (pc3.trans (by rw [Nat.add_assoc, b6_next])) <| cont _
    ⟨fr3, keepFixed (keep_before c (s := 40) (by native_decide) (by native_decide) (by native_decide) hs3) fx2,
      (regs1.block hm2 (fun r hr ↦ keeps_reg keep2 (by simp [loopRegs, hr]))).call sv3,
      keep_acc c (by native_decide) (by native_decide) hs3 (keep_acc c (by native_decide) (by native_decide) hs2 vals1), hv, pos, run⟩

end
end NativeRustcVmX64.Whir.EachRowOfNextLevel
