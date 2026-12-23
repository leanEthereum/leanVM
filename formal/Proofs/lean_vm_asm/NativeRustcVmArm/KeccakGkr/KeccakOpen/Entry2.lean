module

public import Bridge.NativeRustcVmArm.Code.Vm.SumcheckOfSumcheckPlain.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars.Names
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Entry1
public import NativeRustcVm.Top.Phases
public import NativeRustcVm.Sumcheck.RoundPoly

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region InAny WordAt EWAt)
open NativeRustcVm.Transcript (OptEWAt TStateAt tstateBytes)
open NativeRustcVm.KeccakGkr (off outBytes outPointCap slicesOff)
open LeanVM.Protocol.Verifier

@[expose] public section

abbrev pointA (m : MachineData) := off (oA m) 8
abbrev sliceA (m : MachineData) := off (oA m) slicesOff
abbrev coords (m : MachineData) := m.regs.X2.toNat + qkeccakSlotBits
abbrev sumRun (inst : Array EW) (m : MachineData) (claim : KeccakClaimW) (t : TState) (gamma : EW) :=
  (sumcheckPlain (startClaim gamma claim m) 3 (inst.size + qkeccakSlotBits)).run t

abbrev SumSpec [Host] := ∀ a s c, Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
  (SumcheckPlainPre a s c) (SumcheckPlainPost a s c)

abbrev ReadSpec [Host] := ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
  (ReadScalarsPre a s) (ReadScalarsPost a s)

/-- The state after `sumcheck_plain`, at `b4`. -/
structure SumAt (a : Region) (m0 : MachineData) (gamma : EW)
    (r : Option ((Array EW × EW) × TState)) (st : MachineData) : Prop where
  body : Body m0 st
  words : BatchWords m0 gamma st
  len : WordAt st.dmem (oA m0) (coords m0).toUInt64
  result : SumcheckOut st.dmem (tA m0) a (loc m0 176) (pointA m0) r
  x22 : st.regs.X22 = m0.regs.X2
  x23 : st.regs.X23.toBitVec = oA m0
  x24 : st.regs.X24 = m0.regs.X0
  x25 : st.regs.X25.toBitVec = pointA m0
  x29 : st.regs.X29 = m0.regs.X7

end

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData}

private theorem coordsBound (h : KeccakOpenPre a s inst first claim iw m0) :
    inst.size = m0.regs.X2.toNat ∧ 0 < coords m0 ∧ coords m0 ≤ outPointCap := by
  obtain ⟨_, _, _, _, hn, _, hlen, _⟩ := h
  have hbits : qkeccakSlotBits = 6 := rfl
  unfold outPointCap coords
  omega

private theorem subOut (h : KeccakOpenPre a s inst first claim iw m0) {o n : Nat}
    (hon : o + n ≤ outBytes) (hn : 0 < n) :
    OutOk m0 (tA m0) a (off (oA m0) o) n keccakOpenStack := by
  have ha := pre_areas h
  have ho : Region.Ok m0.dmem ⟨oA m0, outBytes⟩ := Areas.ok ha (.inl mem_out)
  have hap : Apart (oA m0) outBytes (tA m0) tstateBytes :=
    Areas.apart_ws ha (i := 1) (j := 0) (by simp [wsOf, openScratchWrites])
      (by simp [wsOf, openScratchWrites]) (by native_decide)
  have hsub := sub_ok ho hon
  have hmono {p : BitVec 64} {N : Nat} (hA : Apart (oA m0) outBytes p N) :
      Apart (off (oA m0) o) n p N := by
    have hwn : (oA m0).toNat + outBytes ≤ 2 ^ 64 := ho.2
    have hoff : (off (oA m0) o).toNat = (oA m0).toNat + o := NativeRustcVm.toNat_add_ofNat (by omega)
    unfold Apart at hA ⊢
    rw [hoff]
    omega
  refine ⟨hsub.1, hsub.2, hmono hap, ?_, ?_, ?_⟩
  · have hm : a ∈ rsOf a inst.size m0 := List.mem_cons_self
    exact hmono (Areas.apart_rs ha (w := ⟨oA m0, outBytes⟩) (r := a) mem_out hm)
  · exact hmono (Areas.apart_stack ha (w := ⟨oA m0, outBytes⟩) mem_out)
  · have hr : rcRegion ∈ rsOf a inst.size m0 := mem_rc
    exact hmono (Areas.apart_rs ha (w := ⟨oA m0, outBytes⟩) (r := rcRegion) mem_out hr)

private theorem keepOutput {d d' : DataMem} {o n : Nat} {bs : List UInt8}
    (h : KeccakOpenPre a s inst first claim iw m0) (hw : NativeRustcVm.BytesAt d (off (oA m0) o) bs)
    (hn : o + bs.length ≤ n) (hn' : n ≤ outBytes) {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hR : ∀ q, R q → ¬ InRange (oA m0) n q) :
    NativeRustcVm.BytesAt d' (off (oA m0) o) bs := by
  have hwn : (oA m0).toNat + outBytes ≤ 2 ^ 64 := (Areas.ok (pre_areas h) (.inl mem_out)).2
  refine NativeRustcVm.BytesAt.of_sameOutside hw hs fun i hi hq ↦ hR _ hq ?_
  change InRange (oA m0) n (oA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [NativeRustcVm.addr_add_add]
  exact NativeRustcVm.inRange_add (by omega) (by omega)

private theorem out_not_stack (h : KeccakOpenPre a s inst first claim iw m0)
    {q : BitVec 64} (ho : InRange (oA m0) outBytes q) :
    ¬ InRange (stackBelow m0 keccakOpenStack) keccakOpenStack q :=
  NativeRustcVm.Apart.not_inRange (Areas.apart_stack (pre_areas h) mem_out)
    (Areas.ok (pre_areas h) (.inl mem_out)).2 (noWrap_stackBelow h.1) ho

omit [Host] in
private theorem keepBatch {d d' : DataMem} {st z : MachineData} {R : BitVec 64 → Prop} {g : EW}
    (hw : BatchWords m0 g st) (hd : st.dmem = d) (hd' : z.dmem = d') (hs : SameOutside d d' R)
    (keep : ∀ o i, (o = 128 ∧ i < 8 ∨ o = 136 ∧ i < 8 ∨ o = 144 ∧ i < 8 ∨ o = 328 ∧ i < 24) →
      ¬ R (loc m0 o + BitVec.ofNat 64 i)) : BatchWords m0 g z := by
  have k {o : Nat} {bs : List UInt8} (hw : NativeRustcVm.BytesAt st.dmem (loc m0 o) bs)
      (hi : ∀ i < bs.length, ¬ R (loc m0 o + BitVec.ofNat 64 i)) :
      NativeRustcVm.BytesAt z.dmem (loc m0 o) bs := by
    rw [hd']
    exact NativeRustcVm.BytesAt.of_sameOutside (hd ▸ hw) hs hi
  exact ⟨k hw.instPtr (by intro i hi; exact keep 128 i (.inl ⟨rfl, by simpa only [NativeRustcVm.length_wordBytes] using hi⟩)),
    k hw.claimPtr (by intro i hi; exact keep 136 i (.inr (.inl ⟨rfl, by simpa only [NativeRustcVm.length_wordBytes] using hi⟩))),
    k hw.firstPtr (by intro i hi; exact keep 144 i (.inr (.inr (.inl ⟨rfl, by simpa only [NativeRustcVm.length_wordBytes] using hi⟩)))),
    k hw.gammaAt (by intro i hi; exact keep 328 i (.inr (.inr (.inr ⟨rfl, by simpa only [NativeRustcVm.length_ewBytes] using hi⟩))))⟩

private structure SumArgs (a : Region) (m0 : MachineData) (s : TState) (c : KeccakClaimW)
    (z : MachineData) : Prop where
  body : Body m0 z
  words : BatchWords m0 (challenge s) z
  pre : SumcheckPlainPre a (squeezed s) (startClaim (challenge s) c m0) z
  ts : TStateAt z.dmem (tA m0) a (squeezed s)
  len : WordAt z.dmem (oA m0) (coords m0).toUInt64
  x0 : z.regs.X0.toBitVec = loc m0 176
  x1 : z.regs.X1.toBitVec = tA m0
  x2 : z.regs.X2.toBitVec = loc m0 152
  x3 : z.regs.X3.toNat = 3
  x4 : z.regs.X4.toBitVec = pointA m0
  x5 : z.regs.X5.toNat = coords m0
  x22 : z.regs.X22 = m0.regs.X2
  x23 : z.regs.X23.toBitVec = oA m0
  x24 : z.regs.X24 = m0.regs.X0
  x25 : z.regs.X25.toBitVec = pointA m0
  x29 : z.regs.X29 = m0.regs.X7

private theorem sum_payload (h : KeccakOpenPre a s inst first claim iw m0)
    {st z : MachineState}
    (B : ProductAt a m0 s claim (challenge s * (committed m0 + challenge s * openInputValue m0)) st.data)
    (hz : Match (Env.ofMachine st.data [(fbA m0, 448), (oA m0, 8)]) (after b3 outS) z.data) :
    z.data.regs.X5.toNat = coords m0 ∧ WordAt z.data.dmem (oA m0) (coords m0).toUInt64 ∧
      EWAt z.data.dmem (loc m0 152) (startClaim (challenge s) claim m0) := by
  have hn := coordsBound h
  let env := Env.ofMachine st.data [(fbA m0, 448), (oA m0, 8)]
  have x5 : z.data.regs.X5.toNat = coords m0 := by
    change (z.data.regs.getXReg .X5).toBitVec.toNat = _
    rw [hz.regs .X5 (.bin .add .W64 (.reg .X22) (.lit 6)) rfl]
    sym_simp
    change (st.data.regs.X22.toBitVec + 6#64).toNat = _
    rw [B.regs.x22, BitVec.toNat_add, UInt64.toNat_toBitVec]
    have hco : coords m0 = m0.regs.X2.toNat + 6 := rfl
    change (m0.regs.X2.toNat + 6) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by unfold outPointCap at hn; omega : m0.regs.X2.toNat + 6 < 2 ^ 64)]
    exact hco.symm
  have wlen : WordAt z.data.dmem (oA m0) (coords m0).toUInt64 := by
    have hw := Sumcheck.Match.wordAt_write hz (r := 1) (o := 0)
      (v := .bin .add .W64 (.reg .X22) (.lit 6)) rfl (by native_decide) (by native_decide)
    rw [NativeRustcVm.addr_add_zero, ← hz.regs .X5 (.bin .add .W64 (.reg .X22) (.lit 6)) rfl,
      UInt64.ofBitVec_toBitVec] at hw
    have eq : z.data.regs.X5 = (coords m0).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [x5, Nat.toUInt64, UInt64.toNat_ofNat_of_lt']
      unfold UInt64.size outPointCap at *
      omega
    exact eq ▸ hw
  have ev := load_ew (env := env) (r := 0) (o := 176) B.prodAt
  have val : EWAt z.data.dmem (loc m0 152) (startClaim (challenge s) claim m0) := by
    have hw := KeccakGkr.Match.ewAt_write hz (r := 0) (o := 152) rfl (by native_decide)
      (v0 := .bin .eor .W64 (.load 0 176 8) (.reg .X19))
      (v1 := .bin .eor .W64 (.load 0 184 8) (.reg .X20))
      (v2 := .bin .eor .W64 (.load 0 192 8) (.reg .X21))
      (by native_decide) (by native_decide) (by native_decide)
    simp only [Sym.eval, BinOp.apply, low_W64, ext] at hw
    change EWAt _ _ ⟨UInt64.ofBitVec (env.load 0 176 8 ^^^ st.data.regs.X19.toBitVec),
      UInt64.ofBitVec (env.load 0 184 8 ^^^ st.data.regs.X20.toBitVec),
      UInt64.ofBitVec (env.load 0 192 8 ^^^ st.data.regs.X21.toBitVec)⟩ at hw
    rw [ev.1, ev.2.1, ev.2.2, B.regs.x19, B.regs.x20, B.regs.x21,
      ← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor,
      UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec,
      UInt64.xor_comm _ claim.value.c0, UInt64.xor_comm _ claim.value.c1,
      UInt64.xor_comm _ claim.value.c2] at hw
    exact hw
  exact ⟨x5, wlen, val⟩

private theorem sum_setup (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (B : ProductAt a m0 s claim (challenge s * (committed m0 + challenge s * openInputValue m0)) st.data) :
    Eventually (step1 Host.exe) (fun z ↦
      PcOk (Env.ofMachine st.data [(fbA m0, 448), (oA m0, 8)])
        (.call NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel) (Host.addrOf (k + b4Offset)) z ∧
      SumArgs a m0 s claim z.data) st := by
  have hc := ctx h
  have ha := pre_areas h
  have hws := wsOff_of_areas ha h.1
  have hn := coordsBound h
  have hptlen : 8 + 24 * coords m0 ≤ slicesOff := by unfold slicesOff outPointCap at *; omega
  have hpt : OutOk m0 (tA m0) a (pointA m0) (24 * coords m0) keccakOpenStack :=
    subOut h (by unfold slicesOff outBytes at *; omega) (by omega)
  have ht := subOut h (o := 0) (n := 8) (by native_decide) (by native_decide)
  rw [show off (oA m0) 0 = oA m0 from NativeRustcVm.addr_add_zero _] at ht
  have hwf := wf_frame_extra h B.body ⟨ht.1, ht.2.1⟩ ht.2.2.2.2.1
  let env := Env.ofMachine st.data [(fbA m0, 448), (oA m0, 8)]
  have hm : Match env outS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
      (by rw [B.body.sp]; simp [Sym.eval])
      ⟨by change st.data.regs.X23.toBitVec = oA m0 + 0#64; rw [BitVec.add_zero, B.regs.x23], trivial⟩
      trivial trivial trivial
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) e3 hwf hpc hm fun z hz pc ↦ ?_
  have hwrites : ∀ q, Written env (after b3 outS) q →
      InRange (loc m0 152) 24 q ∨ InRange (oA m0) 8 q := by
    rintro q ⟨w, hw, b, n, hb, hl, hh⟩
    have he : (w.r = 0 ∧ 152 ≤ w.off ∧ w.off + w.n ≤ 176) ∨ (w.r = 1 ∧ w.off + w.n ≤ 8) :=
      (by native_decide : ∀ w ∈ (after b3 outS).mem,
        (w.r = 0 ∧ 152 ≤ w.off ∧ w.off + w.n ≤ 176) ∨ (w.r = 1 ∧ w.off + w.n ≤ 8)) w hw
    rcases he with ⟨hr, hlo, hhi⟩ | ⟨hr, hhi⟩
    · rw [hr] at hb
      change some (fbA m0, 448) = some (b, n) at hb
      have he := Prod.mk.inj (Option.some.inj hb)
      rw [← he.1] at hl hh
      have eo : (loc m0 152).toNat = _ := hc.frame_toNat (by decide : 152 ≤ 448)
      left
      rw [Sym.inRange_iff (show NoWrap (loc m0 152) 24 from hc.noWrap_frame (by native_decide)), eo]
      have hfr := hc.fr
      change (fbA m0).toNat = _ at hfr
      omega
    · rw [hr] at hb
      change some (oA m0, 8) = some (b, n) at hb
      have he := Prod.mk.inj (Option.some.inj hb)
      rw [← he.1] at hl hh
      exact .inr ((Sym.inRange_iff ht.2.1).mpr (by omega))
  have hso : SameOutside st.data.dmem z.data.dmem
      (fun q ↦ InRange (loc m0 152) 24 q ∨ InRange (oA m0) 8 q) :=
    NativeRustcVm.SameOutside.mono (hz.sameOutside hwf) hwrites
  have hb := B.body.write_local (lo := 352) h.1 frame_le slots_le (by native_decide) hws hm hz hwf rfl
    all_slots (by native_decide) fun q hq ↦ (hwrites q hq).elim
      (fun hp ↦ .inr (inRange_mono hp (by native_decide)))
      (fun hp ↦ .inl ⟨_, mem_out, Nat.lt_of_lt_of_le hp (by decide : 8 ≤ outBytes)⟩)
  have ts : TStateAt z.data.dmem (tA m0) a (squeezed s) := by
    refine B.ts.frame (hz.kept hwf) ?_ hso
    rintro q (hq | hq)
    · have hq' := hc.inRange_frame (inRange_mono hq (by decide : 152 + 24 ≤ 448))
      exact ⟨NativeRustcVm.Apart.not_inRange hc.tok.1.symm (noWrap_stackBelow h.1) B.ts.footprint.1.2 hq',
        NativeRustcVm.Apart.not_inRange hc.tok.2.1.symm (noWrap_stackBelow h.1) B.ts.footprint.2.1.2 hq'⟩
    · exact ⟨NativeRustcVm.Apart.not_inRange ht.2.2.1 ht.2.1 B.ts.footprint.1.2 hq,
        NativeRustcVm.Apart.not_inRange ht.2.2.2.1 ht.2.1 B.ts.footprint.2.1.2 hq⟩
  have x0 : z.data.regs.X0.toBitVec = loc m0 176 := hz.regs .X0 (.ptr 0 176) rfl
  have x1 : z.data.regs.X1.toBitVec = tA m0 :=
    congrArg UInt64.toBitVec ((copyReg hz .X1 .X24 rfl).trans B.regs.x24)
  have x2 : z.data.regs.X2.toBitVec = loc m0 152 := hz.regs .X2 (.ptr 0 152) rfl
  have x3 : z.data.regs.X3.toNat = 3 := congrArg BitVec.toNat (hz.regs .X3 (.lit 3) rfl)
  have x4 : z.data.regs.X4.toBitVec = pointA m0 := hz.regs .X4 (.ptr 1 8) rfl
  obtain ⟨x5, wlen, val⟩ := sum_payload h B hz
  have hat := atBody h hb
  have hle : 448 + sumcheckPlainStack ≤ keccakOpenStack := by native_decide
  have hpt' := hc.outOk_sub hat hle hpt
  have hpre : SumcheckPlainPre a (squeezed s) (startClaim (challenge s) claim m0) z.data := by
    unfold SumcheckPlainPre SumcheckOk
    rw [x0, x1, x2, x3, x4, x5]
    refine ⟨hc.stackOk hat hle, hc.rcAt hat hle, ts, hc.tstateOk hat hle, by native_decide, by native_decide,
      hc.outOk hat hle (by native_decide), hpt', hc.apart_of_stack (by decide : 176 + 32 ≤ 448) hpt.2.2.2.2.1,
      val, hc.outOk hat hle (by native_decide), ?_, hc.apart_of_stack (by decide : 152 + 24 ≤ 448) hpt.2.2.2.2.1⟩
    unfold Apart
    have a₀ : (loc m0 152).toNat = _ := hc.frame_toNat (by decide : 152 ≤ 448)
    have a₁ : (loc m0 176).toNat = _ := hc.frame_toNat (by decide : 176 ≤ 448)
    rw [a₀, a₁]
    exact .inl (by omega)
  have words : BatchWords m0 (challenge s) z.data := by
    refine keepBatch B.words rfl rfl hso fun o i ho hq ↦ ?_
    change InRange _ _ (fbA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨ _ at hq
    rw [NativeRustcVm.addr_add_add] at hq
    rcases hq with hq | hq
    · exact not_inRange_off (by omega) (by native_decide) (by omega) hq
    · exact slot_not h.1 frame_le hws (by omega : o + i < 448)
        ⟨_, mem_out, Nat.lt_of_lt_of_le hq (by decide : 8 ≤ outBytes)⟩
  have hx23 : z.data.regs.X23.toBitVec = oA m0 := by
    have hx := hz.regs .X23 (.ptr 1 0) rfl
    change z.data.regs.X23.toBitVec = oA m0 + 0#64 at hx
    exact hx.trans (BitVec.add_zero _)
  have pc' : PcOk env (.call NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (Host.addrOf (k + b4Offset)) z := by
    rw [← b3_next, ← Nat.add_assoc]
    exact pc
  have args : SumArgs a m0 s claim z.data := ⟨hb, words, hpre, ts, wlen, x0, x1, x2, x3, x4, x5,
    (copyReg hz .X22 .X22 rfl).trans B.regs.x22, hx23, (copyReg hz .X24 .X24 rfl).trans B.regs.x24,
    hz.regs .X25 (.ptr 1 8) rfl, (copyReg hz .X29 .X29 rfl).trans B.regs.x29⟩
  exact .done _ ⟨pc', args⟩

/-- Store the batched claim and point length and run the plain sumcheck. -/
theorem sum_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0) (hsc : SumSpec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (B : ProductAt a m0 s claim (challenge s * (committed m0 + challenge s * openInputValue m0)) st.data) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = Host.addrOf (k + b4Offset) ∧
      SumAt a m0 (challenge s) (sumRun inst m0 claim (squeezed s) (challenge s)) z.data) st := by
  refine (sum_setup hp h hpc B).bind fun z ⟨pc, args⟩ ↦ ?_
  obtain ⟨hb, words0, hpre, ts, wlen, x0, x1, x2, x3, x4, x5, x22, x23, x24, x25, x29⟩ := args
  have hc := ctx h
  have ha := pre_areas h
  have hws := wsOff_of_areas ha h.1
  have hn := coordsBound h
  have hle : 448 + sumcheckPlainStack ≤ keccakOpenStack := by native_decide
  have hptlen : 8 + 24 * coords m0 ≤ slicesOff := by unfold slicesOff outPointCap at *; omega
  have hpt : OutOk m0 (tA m0) a (pointA m0) (24 * coords m0) keccakOpenStack :=
    subOut h (by unfold slicesOff outBytes at *; omega) (by omega)
  have ht := subOut h (o := 0) (n := 8) (by native_decide) (by native_decide)
  rw [show off (oA m0) 0 = oA m0 from NativeRustcVm.addr_add_zero _] at ht
  refine call_then pc (hsc a (squeezed s) (startClaim (challenge s) claim m0)) hpre fun y pcy hy ↦ ?_
  obtain ⟨ho, hsy, hsv⟩ := hy
  rw [x0, x2, x4, x5, x1] at hsy
  have rr : SumcheckOut y.data.dmem (tA m0) a (loc m0 176) (pointA m0)
      (sumRun inst m0 claim (squeezed s) (challenge s)) := by
    rw [x0, x1, x3, x4, x5] at ho
    simpa only [sumRun, hn.1] using ho
  have hno : NoWrap (oA m0) outBytes := (Areas.ok ha (.inl mem_out)).2
  have hR : ∀ q, InRange (loc m0 176) 32 q ∨ InRange (pointA m0) (24 * coords m0) q ∨
      InRange (loc m0 152) 24 q ∨ InRange (tA m0) tstateBytes q ∨
      InRange (stackBelow z.data sumcheckPlainStack) sumcheckPlainStack q →
      InRange (stackBelow z.data sumcheckPlainStack) sumcheckPlainStack q ∨ InAny (wsOf m0) q ∨
      InRange (loc m0 152) 56 q := by
    rintro q (hq | hq | hq | hq | hq)
    · have hq' : InRange (loc m0 152 + BitVec.ofNat 64 24) 32 q := by
        rwa [NativeRustcVm.addr_add_add]
      exact .inr (.inr (inRange_mono hq' (by native_decide)))
    · exact .inr (.inl ⟨_, mem_out, NativeRustcVm.InRange.of_sub (n := outBytes) hq hno
        (by unfold outBytes slicesOff at *; omega)⟩)
    · exact .inr (.inr (Nat.lt_of_lt_of_le hq (by native_decide)))
    · exact .inr (.inl (writes_ts hq))
    · exact .inl hq
  have hby := hb.call_local h.1 hle slots_le (by native_decide) hws hsy
    (fun q hq ↦ (hR q hq).imp id (Or.imp id (fun hl ↦ inRange_mono hl (by decide : 152 + 56 ≤ 352)))) hsv
  have wl : WordAt y.data.dmem (oA m0) (coords m0).toUInt64 := by
    have hw : WordAt z.data.dmem (off (oA m0) 0) (coords m0).toUInt64 := by
      simpa only [NativeRustcVm.addr_add_zero] using wlen
    have he := keepOutput h hw (n := 8) (by rw [NativeRustcVm.length_wordBytes]) (by native_decide) hsy
      fun q hq hi ↦ by
        have hi' : InRange (oA m0) outBytes q := Nat.lt_of_lt_of_le hi (by native_decide)
        rcases hq with hq | hq | hq | hq | hq
        · exact out_not_stack h hi' (hc.inRange_frame (inRange_mono hq (by decide : 176 + 32 ≤ 448)))
        · have e : (pointA m0).toNat = (oA m0).toNat + 8 := NativeRustcVm.toNat_add_ofNat
            (by unfold outBytes NoWrap at hno; omega)
          rw [Sym.inRange_iff hpt.2.1, e] at hq
          rw [Sym.inRange_iff ht.2.1] at hi
          omega
        · exact out_not_stack h hi' (hc.inRange_frame (inRange_mono hq (by decide : 152 + 24 ≤ 448)))
        · exact NativeRustcVm.Apart.not_inRange ht.2.2.1 ht.2.1 ts.footprint.1.2 hi hq
        · exact out_not_stack h hi' (hb.stack_in h.1 hle hq)
    change WordAt y.data.dmem (oA m0 + BitVec.ofNat 64 0) (coords m0).toUInt64 at he
    rwa [NativeRustcVm.addr_add_zero] at he
  have words : BatchWords m0 (challenge s) y.data := by
    refine keepBatch words0 rfl rfl hsy fun o i ho hq ↦ ?_
    have hr := hR _ hq
    change InRange _ _ (fbA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨ _ at hr
    rw [NativeRustcVm.addr_add_add] at hr
    rcases hr with hr | hr | hr
    · unfold stackBelow at hr
      rw [hb.sp] at hr
      have hsmall : sumcheckPlainStack < 2 ^ 63 := by native_decide
      exact not_inRange_below (by omega) hr
    · exact slot_not h.1 frame_le hws (by omega : o + i < 448) hr
    · exact not_inRange_off (by omega) (by native_decide) (by omega) hr
  exact .done _ ⟨pcy, hby, words, wl, rr,
    (hsv.1 .X22 rfl).trans x22, (congrArg UInt64.toBitVec (hsv.1 .X23 rfl)).trans x23,
    (hsv.1 .X24 rfl).trans x24, (congrArg UInt64.toBitVec (hsv.1 .X25 rfl)).trans x25,
    (hsv.1 .X29 rfl).trans x29⟩

/-- Reject `None` from either transcript call, or continue with all three sumcheck limbs. -/
theorem slices_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0) (hrs : ReadSpec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset))
    (B : SumAt a m0 (challenge s) (sumRun inst m0 claim (squeezed s) (challenge s)) st.data)
    (cont : ∀ z t' p sl value, z.pc = Host.addrOf (k + b7Offset) →
      ReadAt a m0 t' p sl (challenge s) value z.data →
      runOpen s inst first claim iw m0 =
        (if checkValue inst first claim iw (challenge s) p sl == value then some ((p, sl), t') else none) →
      Eventually (step1 Host.exe) (OpenGoal a s inst first claim iw m0) z) :
    Eventually (step1 Host.exe) (OpenGoal a s inst first claim iw m0) st := by
  have hc := ctx h
  have ha := pre_areas h
  have hws := wsOff_of_areas ha h.1
  obtain ⟨hwf, hm⟩ := match_body h B.body
  let env := Env.ofMachine st.data [(fbA m0, 448)]
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) e4 hwf hpc hm fun z hz pc ↦ ?_
  have hb := B.body.of_block hm hz hwf rfl all_slots (by native_decide)
  have hd := hz.dmem_eq hwf rfl
  cases hsum : sumRun inst m0 claim (squeezed s) (challenge s) with
  | none =>
    have hw : WordAt st.data.dmem (loc m0 176) 0 := by
      have hh := B.result.1
      rw [hsum] at hh
      exact hh
    have he := Sumcheck.load_word (env := env) (r := 0) (off := 176) hw
    simp only [PcOk] at pc
    sym_simp at pc
    rw [he] at pc
    exact reject hp h (pc.trans (label_at hp b35_in_code rfl)) hb
      (by rw [runOpen_eq]; change (sumRun inst m0 claim (squeezed s) (challenge s)).bind _ = none; rw [hsum]; rfl)
  | some r =>
    obtain ⟨⟨p, value⟩, t'⟩ := r
    have hpt : p.size = coords m0 := by
      have hlen := (NativeRustcVm.Top.sumcheck_size (startClaim (challenge s) claim m0) 3
        (Array.replicate (inst.size + qkeccakSlotBits) none)).gives _ _ _ hsum
      simpa only [Array.size_replicate, (coordsBound h).1] using hlen
    have opt : OptEWAt st.data.dmem (loc m0 176) (some value) := by
      have hh := B.result.1
      rw [hsum] at hh
      exact hh
    have he := Sumcheck.load_word (env := env) (r := 0) (off := 176) opt.1
    simp only [PcOk] at pc
    sym_simp at pc
    rw [he] at pc
    have pc5 : z.pc = Host.addrOf (k + b5Offset) := pc.trans (by rw [Nat.add_assoc, b4_next]; rfl)
    have tv : TStateAt z.data.dmem (tA m0) a t' := by rw [hd]; exact B.result.2.2 _ _ hsum
    have hv : EWAt z.data.dmem (loc m0 184) value := by
      have hw := opt.2
      change EWAt _ (loc m0 176 + BitVec.ofNat 64 8) _ at hw
      rw [NativeRustcVm.addr_add_add] at hw
      exact hd.symm ▸ hw
    obtain ⟨wf5, hm5⟩ := match_body h hb
    refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) e5 wf5 pc5 hm5 fun z5 hz5 pc5' ↦ ?_
    have hb5 := hb.of_block hm5 hz5 wf5 rfl all_slots (by native_decide)
    have d5 := hz5.dmem_eq wf5 rfl
    have ts5 : TStateAt z5.data.dmem (tA m0) a t' := d5.symm ▸ tv
    have ev := load_ew (env := Env.ofMachine z.data [(fbA m0, 448)]) (r := 0) (o := 184) hv
    have x0 : z5.data.regs.X0.toBitVec = tA m0 := congrArg UInt64.toBitVec
      ((copyReg hz5 .X0 .X24 rfl).trans ((copyReg hz .X24 .X24 rfl).trans B.x24))
    have x1 : z5.data.regs.X1.toBitVec = sliceA m0 := by
      change (z5.data.regs.getXReg .X1).toBitVec = _
      rw [hz5.regs .X1 _ rfl]
      sym_simp
      change z.data.regs.X23.toBitVec + 872#64 = _
      rw [show z.data.regs.X23.toBitVec = oA m0 from (congrArg UInt64.toBitVec (copyReg hz .X23 .X23 rfl)).trans B.x23]
      rfl
    have x2 : z5.data.regs.X2.toNat = 64 := congrArg BitVec.toNat (hz5.regs .X2 _ rfl)
    have hmapped := subOut h (o := slicesOff) (n := 24 * 64) (by native_decide) (by native_decide)
    have hle : 448 + readScalarsStack ≤ keccakOpenStack := by native_decide
    have hat := atBody h hb5
    refine call_then pc5' (hrs a t') ?_ fun z6 pc6 hpost ↦ ?_
    · unfold ReadScalarsPre
      rw [x0, x1, x2]
      exact ⟨hc.stackOk hat hle, hc.rcAt hat hle, ts5, hc.tstateOk hat hle, hc.outOk_sub hat hle hmapped⟩
    obtain ⟨hx, hslout, htout, hs, hsv⟩ := hpost
    rw [x2] at hx
    rw [x1, x2] at hslout
    rw [x0, x2] at htout
    rw [x1, x2, x0] at hs
    have hno : NoWrap (oA m0) outBytes := (Areas.ok ha (.inl mem_out)).2
    have hr : ∀ q, InRange (sliceA m0) (24 * 64) q ∨ InRange (tA m0) tstateBytes q ∨
        InRange (stackBelow z5.data readScalarsStack) readScalarsStack q →
        InRange (stackBelow z5.data readScalarsStack) readScalarsStack q ∨ InAny (wsOf m0) q := by
      rintro q (hq | hq | hq)
      · exact .inr ⟨_, mem_out, NativeRustcVm.InRange.of_sub (n := outBytes) hq hno (by native_decide)⟩
      · exact .inr (writes_ts hq)
      · exact .inl hq
    have hb6 := hb5.call h.1 hle (fun p hp ↦ (slots_le p hp).2) hws hs hr hsv
    have pc6' : z6.pc = Host.addrOf (k + b6Offset) := pc6.trans (by rw [Nat.add_assoc, b5_next])
    refine exec_at (b6_in_code.trans hp.1 (by simp [b6])) e6 (Env.wf_nil _) pc6' (match_nil _)
      fun z7 hz7 pc7 ↦ ?_
    have hb7 := hb6.of_block (match_nil _) hz7 (Env.wf_nil _) rfl all_slots (by native_decide)
    have hd7 := hz7.dmem_eq (Env.wf_nil _) rfl
    cases hsl : (readScalars 64).run t' with
    | none =>
      simp only [PcOk] at pc7
      sym_simp at pc7
      have e : z6.data.regs.X0 = 0 := by rw [hx, hsl]; rfl
      rw [show (Env.ofMachine z6.data []).regs .X0 = 0#64 from congrArg UInt64.toBitVec e] at pc7
      exact reject hp h (pc7.trans (label_at hp b35_in_code rfl)) hb7 (by
        rw [runOpen_eq]; change (sumRun inst m0 claim (squeezed s) (challenge s)).bind _ = none
        rw [hsum, Option.bind_some, hsl]; rfl)
    | some r =>
      obtain ⟨sl, t''⟩ := r
      simp only [PcOk] at pc7
      sym_simp at pc7
      have e : z6.data.regs.X0 = 1 := by rw [hx, hsl]; rfl
      rw [show (Env.ofMachine z6.data []).regs .X0 = 1#64 from congrArg UInt64.toBitVec e] at pc7
      have pc : z7.pc = Host.addrOf (k + b7Offset) := pc7.trans (by rw [Nat.add_assoc, b6_next]; rfl)
      have keepPt {o : Nat} {bs : List UInt8} (hw : NativeRustcVm.BytesAt st.data.dmem (off (oA m0) o) bs)
          (hl : o + bs.length ≤ slicesOff) : NativeRustcVm.BytesAt z7.data.dmem (off (oA m0) o) bs := by
        rw [hd7]
        have hw' : NativeRustcVm.BytesAt z5.data.dmem (off (oA m0) o) bs :=
          (d5.trans hd).symm ▸ hw
        refine keepOutput h hw' hl (by native_decide) hs fun q hq hq' ↦ ?_
        rcases hq with hq | hq | hq
        · have hsn : (sliceA m0).toNat = (oA m0).toNat + slicesOff := NativeRustcVm.toNat_add_ofNat
            (by unfold outBytes slicesOff NoWrap at *; omega)
          rw [Sym.inRange_iff hmapped.2.1, hsn] at hq
          rw [Sym.inRange_iff (NativeRustcVm.NoWrap.mono hno (by decide : slicesOff ≤ outBytes))] at hq'
          omega
        · have hs' := subOut h (o := 0) (n := slicesOff) (by native_decide) (by native_decide)
          rw [show off (oA m0) 0 = oA m0 from NativeRustcVm.addr_add_zero _] at hs'
          exact NativeRustcVm.Apart.not_inRange hs'.2.2.1 hs'.2.1 ts5.footprint.1.2 hq' hq
        · exact out_not_stack h (Nat.lt_of_lt_of_le hq' (by native_decide)) (hb5.stack_in h.1 hle hq)
      have words : BatchWords m0 (challenge s) z7.data := by
        refine keepBatch B.words (d5.trans hd).symm hd7 hs fun o i ho hq ↦ ?_
        have hr' := hr _ hq
        change InRange _ _ (fbA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨ _ at hr'
        rw [NativeRustcVm.addr_add_add] at hr'
        rcases hr' with hr' | hr'
        · unfold stackBelow at hr'
          rw [hb5.sp] at hr'
          have hsmall : readScalarsStack < 2 ^ 63 := by native_decide
          exact not_inRange_below (by omega) hr'
        · exact slot_not h.1 frame_le hws (by omega : o + i < 448) hr'
      have hbuf : NativeRustcVm.BufEWAt z7.data.dmem (oA m0) outPointCap p.toList := by
        have hw : WordAt st.data.dmem (off (oA m0) 0) (coords m0).toUInt64 := by
          simpa only [NativeRustcVm.addr_add_zero] using B.len
        have hw' : WordAt z7.data.dmem (off (oA m0) 0) (coords m0).toUInt64 :=
          keepPt (o := 0) hw (by rw [NativeRustcVm.length_wordBytes]; native_decide)
        refine ⟨by rw [Array.length_toList, hpt]; exact (coordsBound h).2.2, ?_,
          keepPt (o := 8) (B.result.2.1 _ _ _ hsum) ?_⟩
        · simpa only [NativeRustcVm.addr_add_zero, Array.length_toList, hpt] using hw'
        · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hpt]
          have := (coordsBound h).2.2
          unfold outPointCap slicesOff at *
          omega
      have cs (r : XReg) (hr : calleeSaved r = true) {v : UInt64} (hv : z5.data.regs.getXReg r = v)
          (hk : _ = some (Sym.reg r)) : z7.data.regs.getXReg r = v :=
        (copyReg hz7 r r hk).trans ((hsv.1 r hr).trans hv)
      refine cont z7 t'' p sl value pc ⟨hb7, ⟨hbuf, NativeRustcVm.Sumcheck.readScalars_size hsl,
        hd7.symm ▸ hslout _ _ hsl⟩, hd7.symm ▸ htout _ _ hsl, hpt, words,
        cs .X19 rfl (valueReg hz5 .X19 rfl ev.2.1) rfl, cs .X20 rfl (valueReg hz5 .X20 rfl ev.2.2) rfl,
        cs .X21 rfl (valueReg hz5 .X21 rfl ev.1) rfl, ?_, ?_, ?_, ?_⟩ ?_
      · exact cs .X22 rfl ((copyReg hz5 .X22 .X22 rfl).trans ((copyReg hz .X22 .X22 rfl).trans B.x22)) rfl
      · exact congrArg UInt64.toBitVec (cs .X23 rfl
          ((copyReg hz5 .X23 .X23 rfl).trans (copyReg hz .X23 .X23 rfl)) rfl) |>.trans B.x23
      · exact congrArg UInt64.toBitVec (cs .X25 rfl
          ((copyReg hz5 .X25 .X25 rfl).trans (copyReg hz .X25 .X25 rfl)) rfl) |>.trans B.x25
      · exact cs .X29 rfl ((copyReg hz5 .X29 .X29 rfl).trans ((copyReg hz .X29 .X29 rfl).trans B.x29)) rfl
      · rw [runOpen_eq]
        change (sumRun inst m0 claim (squeezed s) (challenge s)).bind _ = _
        rw [hsum, Option.bind_some, hsl]
        rfl

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
