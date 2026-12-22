module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.IterC
public import NativeRustcVm.Transcript.RowsLeaf

/-! Read the selected query word and bind the authenticated leaf result. -/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVmX64.Bus.Gkr (at_pc)

set_option linter.concreteInstances false

public section

variable [Host] {a : NativeRustcVm.Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {k : Nat}

private theorem query_word (c : Ctx a q rows m0) {o : Nat} {d : MachineData} (fr : FR m0 o d)
    {j : Nat} (hj : j < (qsOf m0).size) :
    NativeRustcVm.wordOf d.dmem (off (reg m0 .rsi) (8 * j)) = (qsOf m0)[j] := by
  have hsz := qs_size (m0 := m0)
  have hs := inputSame c fr c.qin (by simp [eachRowInputs])
  rw [NativeRustcVm.wordOf_congr (d := m0.dmem) fun i hi ↦ by
    rw [off_add]; exact hs _ (by omega)]
  simp [qsOf, eachRowArgs, wordSlice]

private theorem leafLimit (c : Ctx a q rows m0) {ws : Array UInt64} {x : UInt64} (h : rows.leaf x = some ws) :
    ws.size ≤ maxLeafWords := by
  unfold RowsW.leaf at h
  cases hf : rows.positions.findIdx? (· == x) <;> rw [hf] at h
  · cases h
  · cases h
    rw [NativeRustcVm.Transcript.RowsLeaf.leafAt_size]
    exact c.pre.1.2.2.1.width_le

theorem read_leaf (hp : Placed code k) (c : Ctx a q rows m0)
    (hleaf : Spec (Labels.label NativeRustcVmX64.Vm.RowsLeaf.entryLabel) (RowsLeafPre a q rows) (RowsLeafPost rows))
    {d : MachineData} {j : Nat} {acc : EW × EW} (inv : Inv rows m0 j d acc)
    (cont : ∀ d' ws, FR m0 8 d' → Fixed m0 d' → Stable m0 j d' → Acc m0 d' acc →
      reg d' .r12 = loc m0 1664 → (reg d' .rdx).toNat = ws.size →
      NativeRustcVm.WordsAt d'.dmem (loc m0 1664) ws.toList → ws.size ≤ maxLeafWords →
      remaining rows m0 0 (0, 1) = remaining rows m0 (j + 1) (rowStep m0 acc ws) →
      Eventually (step1 Host.exe) (Done rows m0) ⟨d', Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨d, Host.addrOf (k + b3Offset)⟩ := by
  let adr := off (reg m0 .rsi) (8 * j)
  let ret := (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  let env := envNoArgs m0 d [(adr, 8)] ret
  have hpos := inv.pos
  have hj : j < count m0 := qs_size (m0 := m0) ▸ inv.pos
  have hnw : (reg m0 .rsi).toNat + 8 * count m0 ≤ 2 ^ 64 := c.qin.1.2
  have haddr : adr.toNat = (reg m0 .rsi).toNat + 8 * j := toNat_off (by omega)
  have apart := c.geo.apart0 c.qin.2
  have apart' : Apart (fb m0) (F + 8) adr 8 := by
    change Apart (fb m0) (F + 8) (reg m0 .rsi) (8 * count m0) at apart
    unfold Apart at apart ⊢
    rw [haddr]
    omega
  have hmap : NativeRustcVm.Mapped d.dmem adr 8 :=
    mapped_off (fun i hi ↦ inv.fr.kept _ (c.qin.1.1 i hi)) (show 8 * j + 8 ≤ 8 * count m0 by omega)
  have wf : env.WF := EachRow.envE_wf c.geo (Nat.zero_le _) inv.fr.kept
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst p
      exact ⟨hmap, by change adr.toNat + 8 ≤ 2^64; rw [haddr]; omega⟩)
    (List.pairwise_pair.mpr apart')
  have ld {o : Nat} {w : UInt64} (hw : NativeRustcVm.WordAt d.dmem (loc m0 o) w) :
      (Sym.load 0 o 8).eval env = w.toBitVec :=
    load_ofMachine (m := d) (ret := ret) (vs := fun _ ↦ 0) (r := 0) (b := fb m0) (o := o)
      (rs := [(fb m0, F + 8), (adr, 8)]) rfl hw
  have queryAlias : queryAddr.eval env = adr := by
    change BinOp.apply .add .W64 ((Sym.load 0 80 8).eval env) (reg d .r13) = _
    rw [ld inv.fixed.locals.queries, UInt64.toBitVec_ofBitVec, inv.regs.r13]
    rfl
  have hm : Match env queryS d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨inv.fr.match_rsp, trivial⟩ trivial trivial
      ⟨by change queryAddr.eval env = adr + BitVec.ofInt 64 0;
          rw [ofInt_zero64, BitVec.add_zero]; exact queryAlias, trivial⟩
  refine exec_then (infix_of b3_in_code (by simp [b3]) hp) exit_b3 wf (fun _ _ ↦ rfl) hm
    fun st hm3 pc ↦ ?_
  obtain ⟨mid, ws3, keep, _, si, di, dx⟩ := ok_b3
  obtain ⟨fr3, hs3⟩ := stepLocal c inv.fr wf hm3 mid (lo := 8) (hi := 8) (by native_decide) (by native_decide)
    (fun w hmem ↦ by obtain ⟨i, hi, hh⟩ := ws3 w hmem; exact ⟨i, by simp_all, hh⟩)
  have keep3 : FrameKeep m0 d st.data 40 96 := fun ho hh hb ↦
    EachRow.keep_frame c.geo (lo := 8) (hi := 8) (by native_decide) (by native_decide) hs3 (by omega)
      (.inr ⟨by omega, by change _ ≤ 2240; omega⟩) hb
  have er : reg st.data .rdi = reg m0 .rcx := (rv hm3 di).trans (ld inv.fixed.locals.rows)
  have eo : reg st.data .rdx = loc m0 1664 := (rv hm3 dx).trans inv.regs.r12
  have ep : reg st.data .rsi = ((qsOf m0)[j]'inv.pos).toBitVec := by
    refine (rv hm3 si).trans ?_
    change env.load 1 0 8 = _
    rw [NativeRustcVmX64.Arrays.load8_eq]
    change (NativeRustcVm.wordOf d.dmem (adr + BitVec.ofNat 64 0)).toBitVec = _
    rw [BitVec.add_zero, query_word c inv.fr inv.pos]
  have pre : RowsLeafPre a q rows st.data := by
    unfold RowsLeafPre
    rw [er, eo]
    have io := fr3.whirIn_frame c.geo (o := 1664) (c := 8 * maxLeafWords) (N' := rowsLeafStack)
      (by native_decide) (by native_decide) (by native_decide)
    exact ⟨fr3.stackOk c.geo (by native_decide), rowsAt c fr3, c.rin.1.2, c.pin.1.2,
      (fr3.whirIn_input c.geo c.rin (by native_decide)).2, (fr3.whirIn_input c.geo c.ain (by native_decide)).2,
      c.ain.1.2, (fr3.whirIn_input c.geo c.pin (by native_decide)).2, io.1.1, io.1.2, io.2,
      frameApart c c.rin (by native_decide) (by native_decide), frameApart c c.ain (by native_decide) (by native_decide),
      frameApart c c.pin (by native_decide) (by native_decide)⟩
  refine call_then pc hleaf pre fun st1 pc1 sp1 post ↦ ?_
  obtain ⟨tag, result, hchange, saved⟩ := post
  change reg st1.data .rax = (okWord (rows.leaf (UInt64.ofBitVec (reg st.data .rsi))).isSome).toBitVec at tag
  rw [ep, UInt64.ofBitVec_toBitVec] at tag
  have result' : ∀ ws, rows.leaf ((qsOf m0)[j]'hpos) = some ws →
      (reg st1.data .rdx).toNat = ws.size ∧ NativeRustcVm.WordsAt st1.data.dmem (loc m0 1664) ws.toList := by
    intro ws hw
    have he : rows.leaf (UInt64.ofBitVec (reg st.data .rsi)) = some ws := by
      rw [ep, UInt64.ofBitVec_toBitVec]
      exact hw
    have hret := result ws he
    rw [eo] at hret
    exact hret
  rw [eo] at hchange
  obtain ⟨fr1, hs1⟩ := stepCall c (lo := 1664) (hi := 2176) (s := rowsLeafStack) (by native_decide) (by native_decide)
    fr3 (by native_decide) sp1 saved hchange
  have f1 := keepFixed (fun ho hn hb ↦
    keep_before c (s := 40) (by native_decide) (by native_decide) (by native_decide) hs1 ho (by omega) hb)
    (keepFixed keep3 inv.fixed)
  have k3 (r : Reg64) (hr : r ∈ loopRegs) : reg st.data r = reg d r :=
    rv hm3 (keeps_reg keep hr)
  have r1 : Stable m0 j st1.data :=
    ⟨(saved.1 _ rfl).trans ((k3 _ (by simp [loopRegs, stable])).trans inv.regs.rbp),
      (saved.1 _ rfl).trans ((k3 _ (by simp [loopRegs, stable])).trans inv.regs.r14),
      (saved.1 _ rfl).trans ((k3 _ (by simp [loopRegs, stable])).trans inv.regs.r13)⟩
  have v1 := keep_acc c (by native_decide) (by native_decide) hs1 (keep_acc c (by native_decide) (by native_decide) hs3 inv.vals)
  have r12 := (saved.1 .r12 rfl).trans ((k3 _ (by simp [loopRegs])).trans inv.regs.r12)
  have wf1 := read_frame c fr1 0
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_b4 wf1 nofun
    (pc1.trans (by rw [Nat.add_assoc, b3_next])) (match_body fr1 0) fun st2 hm2 pc2 ↦ ?_
  obtain ⟨_, mem2, keep2⟩ := ok_b4
  have hd : st2.data.dmem = st1.data.dmem := hm2.dmem_eq wf1 mem2
  have fr2 := fr1.ofBlock wf1 hm2 mem2 (by decide : (after b4 bodyS).reg .rsp = some (.ptr 0 8))
  have eq : leafBad.eval (envAt m0 st1.data []) = !(rows.leaf (qsOf m0)[j]).isSome := by
    change Bool.not (CmpOp.apply .eq .W64 (reg st1.data .rax) 1#64) = _
    rw [tag]
    cases (rows.leaf (qsOf m0)[j]).isSome <;> rfl
  simp only [PcOk, eq] at pc2
  have hr := inv.run.trans (remaining_succ inv.pos acc)
  cases h : rows.leaf (qsOf m0)[j] with
  | none =>
    simp only [h, Option.isSome_none, Bool.not_false, ↓reduceIte] at pc2
    exact at_pc (pc2.trans (hp.label label_3_at)) (fail_worker hp c fr2 (by rw [hr, h]; rfl))
  | some ws =>
    simp only [h, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at pc2
    have fx : Fixed m0 st2.data := keepFixed (fun _ _ hb ↦ by rw [hd]; exact hb) f1
    have vs : Acc m0 st2.data acc := ⟨by rw [hd]; exact v1.batch, by rw [hd]; exact v1.power⟩
    obtain ⟨hlen, hw⟩ := result' ws h
    exact at_pc (pc2.trans (by rw [Nat.add_assoc, b4_next])) (cont _ ws fr2 fx
      (r1.block hm2 (fun r hr ↦ keeps_reg keep2 (by simp [loopRegs, hr]))) vs
      ((keep_reg hm2 keep2 (by simp [loopRegs])).trans r12)
      ((congrArg BitVec.toNat (keep_reg hm2 keep2 (by simp))).trans hlen)
      (by rw [hd]; exact hw) (leafLimit c h) (by rw [hr, h]; rfl))

end
end NativeRustcVmX64.Whir.EachRowOfNextLevel
