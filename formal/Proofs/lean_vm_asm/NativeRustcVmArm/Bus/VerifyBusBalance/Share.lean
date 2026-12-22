module

public import NativeRustcVmArm.Bus.VerifyBusBalance.ClaimsA
public import NativeRustcVmArm.Bus.VerifyBusBalance.ClaimsB
public import Bridge.NativeRustcVmArm.Code.Vm.BytecodeShare.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BufEW67Extend.Names
public import Bridge.NativeRustcVmArm.Code.Vm.IndexMleFrom.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Kpow.Names

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr ClaimsExec

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}
variable {w pt tv mem : Array EW} {beta mf bf : EW}

private abbrev SubshareIv : List (Nat × Nat) := inputIv ++ scalarIv ++ [(6656, 6680)]

private theorem keep_claims (h : VerifyBusBalancePre a s0 L m0) {d d' : Mem 64}
    {cs : Array ColumnClaimW} (hc : ClaimsWAt d m0.regs.X3.toBitVec cs)
    {X : BitVec 64 → Prop} (hs : SameOutside d d' X)
    (hn : ∀ q, X q → ¬InRange m0.regs.X3.toBitVec claimsBytes q) :
    ClaimsWAt d' m0.regs.X3.toBitVec cs :=
  NativeRustcVm.Tables.ClaimsWAt.of_same hc (Same.of_sameOutside hs fun j hj hx ↦
    hn _ hx (NativeRustcVm.inRange_add hj (by have := (pre_cl h).2.1; unfold NoWrap at this; omega)))

private theorem keep_through (h : VerifyBusBalancePre a s0 L m0) {m d : MachineData}
    (hfr : Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) m)
    {N : Nat} (hle : 7168 + N ≤ verifyBusBalanceStack)
    {X : BitVec 64 → Prop}
    (hf : ∀ q, X q → InRange (base m0 7168) 7168 q ∨ InRange m0.regs.X2.toBitVec busBytes q)
    (hk : Kept m.dmem d.dmem)
    (hs : SameOutside m.dmem d.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ X q))
    {s : TState} {cs : Array ColumnClaimW} (hts : TStateAt m.dmem m0.regs.X0.toBitVec a s)
    (hcl : ClaimsWAt m.dmem m0.regs.X3.toBitVec cs) :
    TStateAt d.dmem m0.regs.X0.toBitVec a s ∧ ClaimsWAt d.dmem m0.regs.X3.toBitVec cs := by
  refine ⟨hts.frame hk (fun q hq ↦ ?_) hs, keep_claims h hcl hs (fun q hq hcl ↦ ?_)⟩
  · rcases hq with hq | hq
    · have hA := callee_apart h hfr hle hq
      exact ⟨fun ht ↦ hA.2.1 (.inl ht), hA.1⟩
    · exact (hf q hq).elim (frame_not_tstate (ctx h)) (bus_not_tsw h)
  · rcases hq with hq | hq
    · exact (callee_apart h hfr hle hq).2.1 (.inr (.inr hcl))
    · exact (hf q hq).elim (outs_not_frame h q (.inr (.inr hcl))) (fun hb ↦ bus_not_cl h hb hcl)

/-- Read the share without widening the actual output ranges in the continuation. -/
private theorem share_call (h : VerifyBusBalancePre a s0 L m0)
    (hbs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.BytecodeShare.entryLabel)
      (BytecodeSharePre a s) (BytecodeSharePost a s))
    {s : TState} {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (fr : Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) st.data)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.BytecodeShare.entryLabel ∧ retOf st.data = next)
    (I : ClaimInputs m0 L w pt tv beta st.data.dmem)
    (ts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s)
    (x0 : st.data.regs.X0.toBitVec = loc m0 6856) (x1 : st.data.regs.X1 = m0.regs.X0)
    (x2 : st.data.regs.X2.toBitVec = loc m0 3000)
    (x3 : st.data.regs.X3 = UInt64.ofBitVec (loc m0 3464))
    (x4 : st.data.regs.X4 = (min L.logBytecode pt.size).toUInt64)
    (x5 : st.data.regs.X5.toBitVec = loc m0 5048)
    (cont : ∀ d, Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) d →
      OptShareAt d.dmem (loc m0 6856) (((bytecodeShare w (bytecodeLow L pt)).run s).map (·.1)) →
      (∀ x s', (bytecodeShare w (bytecodeLow L pt)).run s = some (x, s') →
        NativeRustcVm.EWsAt d.dmem (loc m0 5048) x.2.1.toList ∧ TStateAt d.dmem m0.regs.X0.toBitVec a s') →
      SameOutside st.data.dmem d.dmem (fun q ↦ InRange (stackBelow st.data bytecodeShareStack)
        bytecodeShareStack q ∨ InRange (loc m0 6856) 64 q ∨ InRange (loc m0 5048) 1608 q ∨
        InRange m0.regs.X0.toBitVec tstateBytes q) →
      (∀ r, calleeSaved r = true → d.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨d, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have c := ctx h
  have hat := Fr.at_ c fr (outs_not_rc h)
  have hp := I.pt_size
  have hsz : (min L.logBytecode pt.size).toUInt64.toNat = min L.logBytecode pt.size :=
    UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
  have hslots : 24 * sharePointSlots = 1608 := rfl
  have hw : (NativeRustcVm.ewsOf st.data.dmem st.data.regs.X2.toBitVec 16).toArray = w := by
    rw [x2]
    have he := NativeRustcVm.ewsOf_of_ewsAt I.weights
    rw [Array.length_toList, I.w_size] at he
    rw [he]
  have hsl : slice st.data st.data.regs.X3 st.data.regs.X4 = bytecodeLow L pt := by
    rw [x3, x4]; exact claim_slice_prefix I.pointAt hp _
  refine Fr.callLocal (o := 5048) (n := 1872)
    (X := fun q ↦ InRange (loc m0 6856) 64 q ∨ InRange (loc m0 5048) 1608 q ∨
      InRange m0.regs.X0.toBitVec tstateBytes q)
    fr hS.2.1 le_share keep_callee (slots_lo (by decide)) (by decide) (outs_not_frame h)
    (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (loc_mono hS (by decide) (by decide) (by decide) hq)
      · exact .inr (loc_mono hS (by decide) (by decide) (by decide) hq)
      · exact .inl (.inl hq))
    (hbs a s) hpc ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ by
      rw [x0, x5, x1, hslots] at hq'
      rcases hq' with hq' | hq' | hq' | hq'
      · exact .inr (.inl hq')
      · exact .inr (.inr (.inl hq'))
      · exact .inr (.inr (.inr hq'))
      · exact .inl hq', hq.2.2.2⟩)
    fun d hf hq hcs hs ↦ ?_
  · unfold BytecodeSharePre
    rw [x0, x1, x2, x3, x4, x5, hsz, UInt64.toBitVec_ofBitVec, hslots]
    exact ⟨fr.stackOk hS rfl le_share, c.rcAt hat le_share, ts, c.tstateOk hat le_share,
      loc_inOk h fr le_share (by decide), by unfold busPointCap; omega,
      loc_inOk h fr le_share (by omega), c.outOk hat le_share (by decide),
      c.outOk hat le_share (by decide), loc_apart' hS (by decide) (by decide) (.inr (by decide)),
      loc_apart' hS (by decide) (by omega) (.inr (by omega)),
      c.apart_of_stack (by decide) c.tok.1, c.apart_of_stack (by omega) c.tok.1⟩
  · dsimp only [BytecodeSharePost] at hq
    rw [hw, hsl, x0, x1, x5] at hq
    exact cont d hf hq.1 hq.2.1 hs hcs

private theorem extend_call (h : VerifyBusBalancePre a s0 L m0)
    (hext : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.BufEW67Extend.entryLabel) (BufEWExtendPre 67) (BufEWExtendPost 67))
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (fr : Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) st.data)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.BufEW67Extend.entryLabel ∧ retOf st.data = next)
    (x0 : st.data.regs.X0.toBitVec = busPointBuf m0) (x1 : st.data.regs.X1.toBitVec = loc m0 5048)
    {bp : Array EW} (x2 : st.data.regs.X2.toNat = bp.size) (hb : bp.size ≤ 67)
    (hbp : NativeRustcVm.EWsAt st.data.dmem (loc m0 5048) bp.toList)
    (hzero : NativeRustcVm.WordAt st.data.dmem (busPointBuf m0) 0)
    (cont : ∀ d, Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) d → d.regs.X0 = 1 →
      NativeRustcVm.BufEWAt d.dmem (busPointBuf m0) 67 bp.toList →
      SameOutside st.data.dmem d.dmem (fun q ↦ InRange (stackBelow st.data bufExtendStack) bufExtendStack q ∨
        InRange (busPointBuf m0) 1616 q) →
      Kept st.data.dmem d.dmem →
      (∀ r, calleeSaved r = true → d.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨d, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have hb' := pre_bus h
  have hbn := hb'.2.1
  rw [busBytes_eq] at hbn
  change m0.regs.X2.toBitVec.toNat + 153560 ≤ 2 ^ 64 at hbn
  have hmap := hb'.1
  rw [busBytes_eq] at hmap
  have hbo : (busPointBuf m0).toNat = m0.regs.X2.toBitVec.toNat + 144008 :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  have hloc := loc_toNat (m0 := m0) hS (o := 5048) (by decide)
  have ho : NativeRustcVm.wordOf st.data.dmem st.data.regs.X0.toBitVec = 0 := by
    rw [x0]; exact NativeRustcVm.wordOf_of_wordAt hzero
  have hap := hb'.2.2.2.2.1
  rw [busBytes_eq] at hap
  have hsp := hS.2.1
  have hsb := base_toNat (m0 := m0) (F := verifyBusBalanceStack) hsp
  have hsbe : (stackBelow m0 verifyBusBalanceStack).toNat = m0.regs.SP.toNat - verifyBusBalanceStack := hsb
  have hlt := m0.regs.SP.toNat_lt
  refine Fr.callSpec fr hsp le_ext keep_callee slots_le (outs_not_frame h) hext hpc ?_
    (fun d q ↦ ⟨NativeRustcVm.SameOutside.mono q.2.1 fun _ hq ↦ ?_, q.2.2⟩)
    fun d hf q hr ↦ ?_
  · unfold BufEWExtendPre
    refine ⟨by rw [ho]; decide, ⟨fun i hi ↦ fr.kept _ ?_, ?_⟩,
      ⟨fun i hi ↦ fr.kept _ ?_, ?_⟩, ?_⟩
    · rw [x0]; unfold busPointBuf off; rw [NativeRustcVm.addr_add_add]
      exact hmap _ (by omega)
    · unfold NoWrap; rw [x0, hbo]; omega
    · rw [x2] at hi
      rw [x1, NativeRustcVm.addr_add_add]
      exact (frame_mapped hS N_ge).1 _ (by omega)
    · unfold NoWrap; rw [x1, x2, hloc]; omega
    · unfold Apart at hap ⊢
      rw [x0, x1, x2, hbo, hloc]
      rw [hsbe] at hap
      omega
  · rcases hq with hq | hq
    · rw [x0] at hq
      exact .inr (.inr (.inl (bus_sub hb'.2.1 (o := 144008) (n := 1616) (by rw [busBytes_eq]; decide) hq)))
    · exact .inl hq
  · obtain ⟨hq, hs, hd⟩ := q
    have hbnd : (NativeRustcVm.wordOf st.data.dmem st.data.regs.X0.toBitVec).toNat + st.data.regs.X2.toNat ≤ 67 := by
      rw [ho, x2]; simpa using hb
    simp only [hbnd, ↓reduceIte] at hq
    have hbe : NativeRustcVm.bufEWOf st.data.dmem st.data.regs.X0.toBitVec = [] := by
      unfold NativeRustcVm.bufEWOf; rw [ho]; rfl
    have hsl : (slice st.data st.data.regs.X1 st.data.regs.X2).toList = bp.toList := by
      have he := NativeRustcVm.ewsOf_of_ewsAt hbp
      rw [Array.length_toList] at he
      unfold slice
      rw [x1, x2, he]
    rw [hbe, hsl, List.nil_append, x0] at hq
    exact cont d hf hq.1 hq.2
      (NativeRustcVm.SameOutside.mono hs (by intro q hq; rw [x0] at hq; exact hq.symm)) hd.2.2 hr

private theorem index_call (h : VerifyBusBalancePre a s0 L m0)
    (hidx : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (fr : Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) st.data)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.IndexMleFrom.entryLabel ∧ retOf st.data = next)
    {o j : Nat} (ho : 6680 ≤ o) (ho' : o + 24 ≤ 6856)
    {pt : Array EW} (hp : pt.size ≤ 63) (P : NativeRustcVm.EWsAt st.data.dmem (loc m0 3464) pt.toList)
    (g : NativeRustcVm.EWAt st.data.dmem (loc m0 6856) gen)
    (x0 : st.data.regs.X0.toBitVec = loc m0 o) (x1 : st.data.regs.X1.toBitVec = loc m0 6856)
    (x2 : st.data.regs.X2 = UInt64.ofBitVec (loc m0 3464))
    (x3 : st.data.regs.X3 = (min j pt.size).toUInt64)
    (cont : ∀ d, Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) d →
      NativeRustcVm.EWAt d.dmem (loc m0 o) (indexMle (pt.extract 0 j)) →
      SameOutside st.data.dmem d.dmem (fun q ↦ InRange (stackBelow st.data indexMleFromStack)
        indexMleFromStack q ∨ InRange (loc m0 o) 24 q ∨ InRange (loc m0 6856) 24 q) →
      Kept st.data.dmem d.dmem →
      (∀ r, calleeSaved r = true → d.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨d, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have hn : (min j pt.size).toUInt64.toNat = min j pt.size :=
    UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
  have e := loc_inOk h fr le_idx (o := o) (n := 24) (by omega)
  have e' := loc_inOk h fr le_idx (o := 6856) (n := 24) (by decide)
  refine Fr.callLocal (o := 6680) (n := 200)
    (X := fun q ↦ InRange (loc m0 o) 24 q ∨ InRange (loc m0 6856) 24 q)
    fr hS.2.1 le_idx keep_callee (slots_lo (by decide)) (by decide) (outs_not_frame h)
    (fun q hq ↦ .inr (hq.elim (loc_mono hS ho (by omega) (by decide))
      (loc_mono hS (by decide) (by decide) (by decide)))) hidx hpc ?_
    (fun d q ↦ ⟨NativeRustcVm.SameOutside.mono q.2.2.1 fun _ hq ↦ by
      rw [x0, x1] at hq
      exact hq.elim (fun h ↦ .inr (.inl h)) (fun h ↦ h.elim (fun h ↦ .inr (.inr h)) Or.inl),
      q.2.2.2⟩)
    fun d hf q hr hs ↦ ?_
  · unfold IndexMleFromPre SliceOk
    rw [x0, x1, x2, x3, UInt64.toBitVec_ofBitVec, hn]
    exact ⟨fr.stackOk hS rfl le_idx, loc_inOk h fr le_idx (by omega), e.1, e.2, e'.1, e'.2,
      loc_apart' hS (by omega) (by decide) (.inl ho'),
      loc_apart' hS (by omega) (by omega) (.inr (by omega)),
      loc_apart' hS (by decide) (by omega) (.inr (by omega))⟩
  · have hsl : slice st.data st.data.regs.X2 st.data.regs.X3 = pt.extract 0 j := by
      rw [x2, x3]; exact claim_slice_prefix P hp j
    have hg : NativeRustcVm.ewOf st.data.dmem st.data.regs.X1.toBitVec = gen := by
      rw [x1]; exact NativeRustcVm.ewOf_of_ewAt g
    have hidx' := q.1
    rw [x0, hsl, hg] at hidx'
    exact cont d hf hidx' hs q.2.2.2.2.2 hr

private theorem block_bus_written {m : MachineData} {S : SState} {q : BitVec 64}
    (h : VerifyBusBalancePre a s0 L m0)
    (hb : (S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 7168)) ||
      (w.r == 1 && decide (w.off + w.n ≤ 153560))) = true)
    (hw : Written (Env.ofMachine m [(base m0 7168, 7168), (m0.regs.X2.toBitVec, 153560)]) S q) :
    InRange (base m0 7168) 7168 q ∨ InRange m0.regs.X2.toBitVec busBytes q := by
  obtain ⟨w, hw, b, sz, he, hl, hh⟩ := hw
  have hw' := List.all_eq_true.mp hb w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  rcases hw' with ⟨hr, hle⟩ | ⟨hr, hle⟩
  · rw [hr] at he
    change some (base m0 7168, 7168) = some (b, sz) at he
    cases he
    exact .inl ((Sym.inRange_iff (base_noWrap (by have := (pre_stack h).2.1; have := N_ge; omega))).2
      (by omega))
  · rw [hr] at he
    change some (m0.regs.X2.toBitVec, 153560) = some (b, sz) at he
    cases he
    have hn := (pre_bus h).2.1
    exact .inr ((Sym.inRange_iff hn).2 (by rw [busBytes_eq]; omega))

omit [Host] in
private theorem bus_writeOk [Kraken.Labels] {m : MachineData} {S : SState}
    (h : VerifyBusBalancePre a s0 L m0)
    (hb : (S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 7072)) ||
      (w.r == 1 && decide (w.off + w.n ≤ 153560))) = true) :
    ∀ w ∈ S.mem, WriteOk (Env.ofMachine m [(base m0 7168, 7168), (m0.regs.X2.toBitVec, 153560)])
      7168 slots (outs m0) w := by
  intro w hw
  have he := List.all_eq_true.mp hb w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  have hn := (pre_bus h).2.1
  rw [busBytes_eq] at hn
  refine Bus.writeOk_two' (fun i hi ↦ .inr (.inl (by
    rw [busBytes_eq]; exact NativeRustcVm.inRange_add hi (by omega)))) ?_
  rcases he with ⟨hr, hle⟩ | he
  · exact .inl ⟨hr, by omega, fun p hp ↦ .inl (by have := (slots_ge p hp).1; omega)⟩
  · exact .inr he

omit [Host] in
/-- A three-limb load from a known extension word. -/
private theorem share_load_ew {e : Env} {r o : Nat} {x : EW}
    (hx : NativeRustcVm.EWAt e.mem0 (e.base r + BitVec.ofNat 64 o) x) :
    e.load r o 8 = x.c0.toBitVec ∧ e.load r (o+8) 8 = x.c1.toBitVec ∧ e.load r (o+16) 8 = x.c2.toBitVec := by
  obtain ⟨h0,h1,h2⟩ := NativeRustcVm.ewAt_iff.mp hx
  exact ⟨NativeRustcVmArm.Ring.load_word h0, NativeRustcVmArm.Ring.load_word (by rw [← NativeRustcVm.addr_add_add]; exact h1),
    NativeRustcVmArm.Ring.load_word (by rw [← NativeRustcVm.addr_add_add]; exact h2)⟩

/-- The three stores of an extension word, with their concrete symbolic values. -/
private theorem share_write_ew {e : Env} {S : SState} {m : MachineData} {r o n : Nat} {b : BitVec 64}
    {v0 v1 v2 : Sym} (hm : Match e S m) (hr : e.regions[r]? = some (b, n)) (ho : o + 24 ≤ n)
    (h0 : ∀ i < 8, findWrite r (o+i) S.mem = some (v0, i))
    (h1 : ∀ i < 8, findWrite r (o+8+i) S.mem = some (v1, i))
    (h2 : ∀ i < 8, findWrite r (o+16+i) S.mem = some (v2, i)) :
    NativeRustcVm.EWAt m.dmem (b + BitVec.ofNat 64 o)
      ⟨UInt64.ofBitVec (v0.eval e), UInt64.ofBitVec (v1.eval e), UInt64.ofBitVec (v2.eval e)⟩ := by
  rw [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
  exact ⟨Bus.wordAt_write hm hr (by omega) h0,
    Bus.wordAt_write hm hr (by omega) h1, Bus.wordAt_write hm hr (by omega) h2⟩

private theorem frame_value {m d : MachineData} {S : SState} {rs : List (BitVec 64 × Nat)}
    (hm : Match (Env.ofMachine m ((base m0 7168, 7168) :: rs)) S d)
    {o s : Nat} (ho : o + 24 ≤ 7168) {x : EW}
    (hx : NativeRustcVm.EWAt m.dmem (loc m0 s) x)
    (h0 : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.load 0 s 8, i))
    (h1 : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (.load 0 (s + 8) 8, i))
    (h2 : ∀ i < 8, findWrite 0 (o + 16 + i) S.mem = some (.load 0 (s + 16) 8, i)) :
    NativeRustcVm.EWAt d.dmem (loc m0 o) x := by
  have he := share_load_ew (e := Env.ofMachine m ((base m0 7168, 7168) :: rs)) (r := 0) hx
  have hw := share_write_ew hm (r := 0) (n := 7168) rfl ho h0 h1 h2
  simp only [Sym.eval, he.1, he.2.1, he.2.2, UInt64.ofBitVec_toBitVec] at hw
  cases x
  exact hw

omit [Host] in
private theorem mask_arg (d : Nat) (hd : d ≤ 30) :
    (BinOp.apply .orn .W64 0#64 (BinOp.apply .lslv .W64 (BitVec.ofNat 64 (2 ^ 64 - 1))
      (BitVec.ofNat 64 d))).toNat = 2 ^ d - 1 := by
  have hall : ∀ j : Fin 31,
      (BinOp.apply .orn .W64 0#64 (BinOp.apply .lslv .W64 (BitVec.ofNat 64 (2 ^ 64 - 1))
        (BitVec.ofNat 64 j.val))).toNat = 2 ^ j.val - 1 := by decide +kernel
  exact hall ⟨d, by omega⟩

private theorem kpow_call (h : VerifyBusBalancePre a s0 L m0)
    (hkp : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Kpow.entryLabel) KpowPre KpowPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (fr : Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) st.data)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.Kpow.entryLabel ∧ retOf st.data = next)
    (x0 : st.data.regs.X0.toNat = 2 ^ L.logBytecode - 1)
    (cont : ∀ d, Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) d →
      d.regs.X0 = gpowK (2 ^ L.logBytecode - 1) →
      SameOutside st.data.dmem d.dmem (InRange (stackBelow st.data kpowStack) kpowStack) →
      Kept st.data.dmem d.dmem →
      (∀ r, calleeSaved r = true → d.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨d, next⟩) :
    Eventually (step1 Host.exe) R st := by
  refine Fr.callSpec fr (pre_stack h).2.1 le_kpow keep_callee slots_le (outs_not_frame h) hkp hpc
    (fr.stackOk (pre_stack h) rfl le_kpow) (fun d q ↦ ⟨fun x hx ↦ q.2.1 x (by
      intro hq; exact hx (.inl hq)), q.2.2⟩)
    fun d hf q hr ↦ ?_
  exact cont d hf (x0 ▸ q.1) q.2.1 q.2.2.2.2 hr

private theorem same_bus (h : VerifyBusBalancePre a s0 L m0) {d d' : Mem 64}
    {o n : Nat} (hon : o + n ≤ busBytes) {X : BitVec 64 → Prop}
    (hs : SameOutside d d' X) (hX : ∀ q, X q → ¬InRange m0.regs.X2.toBitVec busBytes q) :
    Same d d' (off m0.regs.X2.toBitVec o) n :=
  Same.of_sameOutside hs fun i hi hx ↦ hX _ hx
    (bus_sub (pre_bus h).2.1 hon (NativeRustcVm.inRange_add hi (by
      have hn := (pre_bus h).2.1
      rw [busBytes_eq] at hon
      omega)))

omit [Host] in
private theorem keep_bus_loc [Kraken.Labels] {m : MachineData} {S : SState} {d : MachineData}
    (hm : Match (Env.ofMachine m [(base m0 7168, 7168), (m0.regs.X2.toBitVec, 153560)]) S d)
    (hwf : (Env.ofMachine m [(base m0 7168, 7168), (m0.regs.X2.toBitVec, 153560)]).WF)
    {o n : Nat} (hon : o + n ≤ 153560)
    (hw : (S.mem.all fun w ↦ (w.r == 1 && (decide (w.off + w.n ≤ o) || decide (o + n ≤ w.off))) ||
      (w.r == 0 && decide (w.off + w.n ≤ 7168))) = true) :
    Same m.dmem d.dmem (off m0.regs.X2.toBitVec o) n := by
  intro i hi
  rw [off, NativeRustcVm.addr_add_add]
  refine hm.get?_mem0 hwf (not_written hwf (sizes := [7168, 153560]) rfl
    (r := 1) (b := m0.regs.X2.toBitVec) rfl (by omega) fun w hw' ↦ ?_)
  have he := List.all_eq_true.mp hw w hw'
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  rcases he with ⟨hr, h⟩ | ⟨hr, h⟩
  · exact .inl ⟨hr, by omega⟩
  · exact .inr ⟨by omega, by rw [hr]; exact h⟩

private structure ShareReady (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData)
    (w pt tv mem : Array EW) (beta mf bf share : EW) (bp : Array EW) (bv : EW) (s : TState)
    (m : MachineData) : Prop where
  fr : Fr m0 7168 verifyBusBalanceStack slots keep (outs m0) m
  hr : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf share bp bv, s)
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  cl : ClaimsWAt m.dmem m0.regs.X3.toBitVec (claimsOf L pt mem mf bf)
  hbp : NativeRustcVm.BufEWAt m.dmem (busPointBuf m0) 67 bp.toList
  bvAt : NativeRustcVm.EWAt m.dmem (loc m0 6976) bv
  inputs : ClaimInputs m0 L w pt tv beta m.dmem
  scalars : ClaimScalars m0 mem mf bf m.dmem
  shareAt : NativeRustcVm.EWAt m.dmem (loc m0 6656) share
  x19 : m.regs.getXReg .X19 = m0.regs.X2
  x20 : m.regs.getXReg .X20 = m0.regs.X1
  x21 : (m.regs.getXReg .X21).toNat = pt.size
  x22 : (m.regs.getXReg .X22).toBitVec = loc m0 3464
  x23 : (m.regs.getXReg .X23).toBitVec = off m0.regs.X2.toBitVec 142416
  x25 : (m.regs.getXReg .X25).toNat = min L.logBytecode pt.size
  x26 : (m.regs.getXReg .X26).toNat = min L.logMemory pt.size
  x27 : (m.regs.getXReg .X27).toNat = L.logBytecode

private theorem gen_stored {m d : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState} {v : Sym}
    (hm : Match (Env.ofMachine m ((base m0 7168, 7168) :: rs)) S d)
    (h0 : ∀ i < 8, findWrite 0 (6856+i) S.mem = some (v, i))
    (h1 : ∀ i < 8, findWrite 0 (6864+i) S.mem = some (.lit 0, i))
    (h2 : ∀ i < 8, findWrite 0 (6872+i) S.mem = some (.lit 0, i))
    (hv : v.eval (Env.ofMachine m ((base m0 7168, 7168) :: rs)) = 2#64) :
    NativeRustcVm.EWAt d.dmem (loc m0 6856) gen := by
  have hw := share_write_ew hm (r := 0) (o := 6856) (n := 7168) rfl (by decide) h0 h1 h2
  rw [hv] at hw
  exact hw

private theorem index_phase (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hidx : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    (hkp : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Kpow.entryLabel) KpowPre KpowPost)
    {share : EW} {bp : Array EW} {bv : EW} {s : TState} {m : MachineData}
    (A : ShareReady a s0 L m0 w pt tv mem beta mf bf share bp bv s m)
    {R : MachineState → Prop}
    (cont : ∀ d, AtFinal a s0 L m0 w pt tv mem beta mf bf share bp bv s d →
      Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b44Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b41Offset)⟩ := by
  have hS := pre_stack h
  have hn := (pre_bus h).2.1
  have hlb := (pre_lay h).log_bytecode_le
  have hcl := (pre_cl h).2.1
  have hframe : (Env.ofMachine m [(base m0 7168, 7168), (m0.regs.X2.toBitVec, 153560)]).WF := by
    rw [← busBytes_eq]
    exact Bus.wf_frame2 hS N_ge A.fr.kept ⟨(pre_bus h).1, hn⟩ (pre_bus h).2.2.2.2.1
  have hm := match_frameW (n := 153560) hS N_ge rfl A.fr.sp (r := .X19) (congrArg UInt64.toBitVec A.x19)
  refine exec_then (b41_in_code.trans hp.1 (by simp [b41])) run_b41 hframe hm fun u hu pc ↦ ?_
  have uf := Fr.ofBlockW A.fr hm hu hframe rfl rfl nofun rfl N_ge hS.2.1 slots_le (bus_writeOk h (by decide))
  have ui : KeepIv SubshareIv m0 m.dmem u.data.dmem :=
    keepIv_block hu hframe (sizes := [7168, 153560]) rfl (by decide) (by decide)
  have bvU : NativeRustcVm.EWAt u.data.dmem (busPointValue m0) bv := by
    have he := share_load_ew (e := Env.ofMachine m [(base m0 7168, 7168), (m0.regs.X2.toBitVec, 153560)])
      (r := 0) A.bvAt
    have hw := share_write_ew hu (r := 1) (o := 145624) (n := 153560) rfl (by decide)
      (v0 := .load 0 6976 8) (v1 := .load 0 6984 8) (v2 := .load 0 6992 8)
      (by decide) (by decide) (by decide)
    simp only [Sym.eval, he.1, he.2.1, he.2.2, UInt64.ofBitVec_toBitVec] at hw
    cases bv; exact hw
  have bpU := NativeRustcVm.Layout.BufEWAt.of_same A.hbp (keep_bus_loc hu hframe
    (o := 144008) (n := 1616) (by decide) (by decide)) le_rfl
  have uiP := A.inputs.of_keep (ui.mono (ivSub (by decide)))
  have gU := gen_stored hu (v := .lit 2) (by decide) (by decide) (by decide) rfl
  have Ru : RegsEq [.X20, .X21, .X22, .X23, .X25, .X26, .X27] m u.data := regsEq_block hu (by decide)
  have u19 : u.data.regs.getXReg .X19 = m0.regs.X2 := UInt64.toBitVec_inj.mp (by
    rw [hu.regs .X19 _ rfl, eval_ptr_off rfl]; simp)
  have u24 : u.data.regs.getXReg .X24 = 47472 := UInt64.toBitVec_inj.mp (hu.regs .X24 _ rfl)
  have u28 : u.data.regs.getXReg .X28 = 39560 := UInt64.toBitVec_inj.mp (hu.regs .X28 _ rfl)
  have u29 : u.data.regs.getXReg .X29 = 2 := UInt64.toBitVec_inj.mp (hu.regs .X29 _ rfl)
  have hwu : ∀ q, Written (Env.ofMachine m [(base m0 7168, 7168), (m0.regs.X2.toBitVec, 153560)])
      (after b41 busS) q → InRange (base m0 7168) 7168 q ∨ InRange m0.regs.X2.toBitVec busBytes q :=
    fun _ hq ↦ block_bus_written h (by decide) hq
  have tsU := A.ts.frame (hu.kept hframe) (fun q hq ↦ (hwu q hq).elim
    (frame_not_tstate (ctx h)) (bus_not_tsw h)) (hu.sameOutside hframe)
  have clU := keep_claims h A.cl (hu.sameOutside hframe) fun q hq hc ↦ (hwu q hq).elim
    (outs_not_frame h q (.inr (.inr hc))) (fun hb ↦ bus_not_cl h hb hc)
  refine index_call h hidx uf pc (o := 6680) (j := L.logMemory) (by decide) (by decide)
    uiP.pt_size uiP.pointAt gU (reg_ptr (x := .X0) 6680 hu rfl) (reg_ptr (x := .X1) 6856 hu rfl)
    (UInt64.toBitVec_inj.mp ((hu.regs .X2 _ rfl).trans A.x22)) ?_
    fun d df mi hs hk hcs ↦ ?_
  · rw [show u.data.regs.X3 = u.data.regs.getXReg .X3 from rfl, reg_of hu rfl]
    apply UInt64.toNat_inj.mp
    rw [A.x26, UInt64.toNat_ofNat_of_lt']
    have := A.inputs.pt_size
    have : UInt64.size = 2 ^ 64 := rfl
    omega
  -- b42 resets the generator to two, changing no live payload.
  have Kd := regsEq_call hcs (L := csL) (by decide)
  have kd : KeepIv SubshareIv m0 u.data.dmem d.dmem :=
    keepIv_call hS uf.sp le_idx hs (by decide) fun j hj hq ↦
      hq.elim (not_iv hS (o := 6680) (n := 24) (by decide) (by decide) (by decide) j hj)
        (not_iv hS (o := 6856) (n := 24) (by decide) (by decide) (by decide) j hj)
  have tcD := keep_through h uf le_idx (fun _ hq ↦ .inl (hq.elim
    (loc_frame hS (by decide)) (loc_frame hS (by decide)))) hk hs tsU clU
  have sbD {o n : Nat} (ho : o + n ≤ busBytes) :=
    same_bus h ho hs fun q hq hb ↦ hq.elim (fun hq ↦ (callee_apart h uf le_idx hq).2.1 (.inr (.inl hb)))
      (fun hq ↦ hq.elim (bus_not_loc h hb (by decide)) (bus_not_loc h hb (by decide)))
  have bpD := NativeRustcVm.Layout.BufEWAt.of_same bpU (sbD (o := 144008) (n := 1616) (by rw [busBytes_eq]; decide)) le_rfl
  have bvD := NativeRustcVm.Layout.EWAt.of_same bvU (sbD (o := 145624) (n := 24) (by rw [busBytes_eq]; decide)) le_rfl
  rw [b41_length, b41Length]
  have wfD := Bus.wf_frame hS N_ge df.kept
  have hmD := Bus.match_frame hS N_ge rfl df.sp
  refine exec_then (b42_in_code.trans hp.1 (by simp [b42])) run_b42 wfD hmD fun v hv pcV ↦ ?_
  have vf := Bus.Fr.block df hS.2.1 N_ge hv wfD rfl (by decide) nofun slots_le
  have kv : KeepIv (SubshareIv ++ [(6680, 6704)]) m0 d.dmem v.data.dmem :=
    keepIv_block hv wfD (sizes := [7168]) rfl (by decide) (by decide)
  have wsV := Bus.same_of_writes_in hv wfD (r := 0) rfl (base_noWrap (N_ge.trans hS.2.1))
    (lo := 6856) (hi := 6880) (by decide) (by decide) (by decide)
  have tvV := tcD.1.frame (hv.kept wfD) (fun _ hq ↦ loc_not_tsw h (o := 6856) (n := 24) (by decide) hq) wsV
  have clV := keep_claims h tcD.2 wsV fun q hq hc ↦ cl_not_loc h hc (o := 6856) (n := 24) (by decide) hq
  have bpV := NativeRustcVm.Layout.BufEWAt.of_same bpD
    (same_bus h (o := 144008) (n := 1616) (by rw [busBytes_eq]; decide) wsV
      (fun _ hq hb ↦ bus_not_loc h hb (o := 6856) (n := 24) (by decide) hq)) le_rfl
  have bvV := NativeRustcVm.Layout.EWAt.of_same bvD
    (same_bus h (o := 145624) (n := 24) (by rw [busBytes_eq]; decide) wsV
      (fun _ hq hb ↦ bus_not_loc h hb (o := 6856) (n := 24) (by decide) hq)) le_rfl
  have gV := gen_stored hv (v := .reg .X29) (by decide) (by decide) (by decide) (by
    simp only [Sym.eval, Env.ofMachine_regs, Kd .X29 (by simp), u29]; rfl)
  have inputV := uiP.of_keep ((kd.trans (kv.mono (ivSub (by decide)))).mono (ivSub (by decide)))
  have Rv : RegsEq [.X19, .X20, .X21, .X22, .X23, .X24, .X27, .X28, .X29] d v.data :=
    regsEq_block hv (by decide)
  refine index_call h hidx vf pcV (o := 6704) (j := L.logBytecode) (by decide) (by decide)
    inputV.pt_size inputV.pointAt gV (reg_ptr (x := .X0) 6704 hv rfl) (reg_ptr (x := .X1) 6856 hv rfl)
    (UInt64.toBitVec_inj.mp (by
      change (v.data.regs.getXReg .X2).toBitVec = _
      rw [hv.regs .X2 _ rfl]
      simp only [Sym.eval, Env.ofMachine_regs, Kd .X22 (by simp), Ru .X22 (by simp), A.x22])) ?_
    fun e ef bi hsE hkE hcsE ↦ ?_
  · rw [show v.data.regs.X3 = v.data.regs.getXReg .X3 from rfl, reg_of hv rfl, Kd .X25 (by simp), Ru .X25 (by simp)]
    apply UInt64.toNat_inj.mp
    rw [A.x25, UInt64.toNat_ofNat_of_lt']
    have := A.inputs.pt_size
    have : UInt64.size = 2 ^ 64 := rfl
    omega
  have re := regsEq_call hcsE (L := csL) (by decide)
  have tcE := keep_through h vf le_idx (fun _ hq ↦ .inl (hq.elim
    (loc_frame hS (by decide)) (loc_frame hS (by decide)))) hkE hsE tvV clV
  have ke : KeepIv (SubshareIv ++ [(6680, 6704)]) m0 v.data.dmem e.dmem :=
    keepIv_call hS vf.sp le_idx hsE (by decide) fun j hj hq ↦
      hq.elim (not_iv hS (o := 6704) (n := 24) (by decide) (by decide) (by decide) j hj)
        (not_iv hS (o := 6856) (n := 24) (by decide) (by decide) (by decide) j hj)
  have sbE {o n : Nat} (ho : o + n ≤ busBytes) :=
    same_bus h ho hsE fun q hq hb ↦ hq.elim (fun hq ↦ (callee_apart h vf le_idx hq).2.1 (.inr (.inl hb)))
      (fun hq ↦ hq.elim (bus_not_loc h hb (by decide)) (bus_not_loc h hb (by decide)))
  have bpE := NativeRustcVm.Layout.BufEWAt.of_same bpV (sbE (o := 144008) (n := 1616) (by rw [busBytes_eq]; decide)) le_rfl
  have bvE := NativeRustcVm.Layout.EWAt.of_same bvV (sbE (o := 145624) (n := 24) (by rw [busBytes_eq]; decide)) le_rfl
  have ek := ((ui.trans kd).trans (kv.mono (ivSub (by decide)))).trans (ke.mono (ivSub (by decide)))
  have miE := NativeRustcVm.Layout.EWAt.of_same mi ((kv.trans ke).sameIn
    (lo := 6680) (hi := 6704) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have e25 : (e.regs.getXReg .X25).toBitVec = loc m0 6856 := by
    rw [re .X25 (by simp)]; exact reg_ptr (x := .X25) 6856 hv rfl
  have e27 : (e.regs.getXReg .X27).toNat = L.logBytecode := by
    rw [re .X27 (by simp), Rv .X27 (by simp), Kd .X27 (by simp), Ru .X27 (by simp)]; exact A.x27
  rw [b42_length, b42Length]
  refine Fr.runBlock hS N_ge rfl ef (b43_in_code.trans hp.1 (by simp [b43])) run_b43 rfl rfl rfl rfl
    fun p pf hd hp' pcP ↦ ?_
  have p0 : p.data.regs.X0.toNat = 2 ^ L.logBytecode - 1 := by
    rw [show p.data.regs.X0 = p.data.regs.getXReg .X0 from rfl, ← UInt64.toNat_toBitVec, hp'.regs .X0 _ rfl]
    have hx : (e.regs.getXReg .X27).toBitVec = BitVec.ofNat 64 L.logBytecode := by
      apply BitVec.eq_of_toNat_eq
      rw [UInt64.toNat_toBitVec, e27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Sym.eval, Env.ofMachine_regs, hx]
    exact mask_arg _ (by omega)
  have rp : RegsEq csL e p.data := regsEq_block hp' (by decide)
  refine kpow_call h hkp pf pcP p0 fun y yf y0 hsY hkY hcsY ↦ ?_
  have hsY' : SameOutside e.dmem y.dmem (InRange (stackBelow p.data kpowStack) kpowStack) := hd ▸ hsY
  have tcY := keep_through h pf le_kpow (X := fun _ ↦ False) (fun _ hq ↦ hq.elim)
    hkY (NativeRustcVm.SameOutside.mono hsY fun _ hq ↦ .inl hq) (hd ▸ tcE.1) (hd ▸ tcE.2)
  have hsbe : stackBelow p.data kpowStack = stackBelow e kpowStack := by
    rw [stackBelow_eq pf.sp (le_kpow.trans hS.2.1), stackBelow_eq ef.sp (le_kpow.trans hS.2.1)]
  have ky : KeepIv (SubshareIv ++ [(6680, 6728)]) m0 e.dmem y.dmem :=
    keepIv_call hS ef.sp le_kpow (X := fun _ ↦ False)
      (NativeRustcVm.SameOutside.mono hsY' fun _ hq ↦ .inl (hsbe ▸ hq))
      (by decide) (fun _ _ hn ↦ hn.elim)
  have sbY {o n : Nat} (ho : o + n ≤ busBytes) := same_bus h ho hsY' fun q hq hb ↦
    (callee_apart h pf le_kpow hq).2.1 (.inr (.inl hb))
  have sy := ek.trans (ky.mono (ivSub (by decide)))
  have ry := rp.trans (regsEq_call hcsY (L := csL) (by decide))
  rw [b43_length, b43Length]
  refine cont y ⟨yf, A.hr, tcY.1, tcY.2,
    NativeRustcVm.Layout.BufEWAt.of_same bpE (sbY (o := 144008) (n := 1616) (by rw [busBytes_eq]; decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same bvE (sbY (o := 145624) (n := 24) (by rw [busBytes_eq]; decide)) le_rfl,
    A.inputs.of_keep (sy.mono (ivSub (by decide))), A.scalars.of_keep (sy.mono (ivSub (by decide))),
    NativeRustcVm.Layout.EWAt.of_same miE (ky.sameIn (lo := 6680) (hi := 6728) (by decide) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same bi (ky.sameIn (lo := 6680) (hi := 6728) (by decide) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same A.shareAt (sy.sameIn (lo := 6656) (hi := 6680) (by decide) (by decide) (by decide)) le_rfl,
    y0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ry .X19 (by simp), re .X19 (by simp), Rv .X19 (by simp), Kd .X19 (by simp)]; exact u19
  · rw [ry .X20 (by simp), re .X20 (by simp), Rv .X20 (by simp), Kd .X20 (by simp), Ru .X20 (by simp)]; exact A.x20
  · rw [ry .X21 (by simp), re .X21 (by simp), Rv .X21 (by simp), Kd .X21 (by simp), Ru .X21 (by simp)]; exact A.x21
  · rw [ry .X22 (by simp), re .X22 (by simp), Rv .X22 (by simp), Kd .X22 (by simp), Ru .X22 (by simp)]; exact A.x22
  · rw [ry .X23 (by simp), re .X23 (by simp), Rv .X23 (by simp), Kd .X23 (by simp), Ru .X23 (by simp)]; exact A.x23
  · rw [ry .X24 (by simp), re .X24 (by simp), Rv .X24 (by simp), Kd .X24 (by simp)]; exact u24
  · rw [ry .X25 (by simp)]; exact e25
  · rw [ry .X28 (by simp), re .X28 (by simp), Rv .X28 (by simp), Kd .X28 (by simp)]; exact u28

private theorem share_tag {m : MachineData} {n : UInt64}
    (hw : NativeRustcVm.WordAt m.dmem (loc m0 6856) n) :
    (SBool.cmp .eq .W64 (.load 0 6856 8) (.lit 0)).eval (Env.ofMachine m [(base m0 7168, 7168)]) =
      decide (n = 0) := by
  have hh := Transcript.load_ofMachine (rs := [(base m0 7168, 7168)]) (vs := fun _ ↦ 0) (r := 0) rfl hw
  simp only [SBool.eval, Sym.eval, hh, CmpOp.apply, Sym.low_W64]
  by_cases hn : n = 0
  · subst n; rfl
  · rw [decide_eq_false hn]; exact beq_eq_false_iff_ne.mpr (fun e ↦ hn (UInt64.toBitVec_inj.mp e))

private abbrev ShareRegs := [XReg.X19, .X20, .X21, .X22, .X23, .X25, .X26, .X27]

/-- Read the share and its bytecode value, filling the exact 67-element bus buffer before the indices. -/
theorem share_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hbs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.BytecodeShare.entryLabel)
      (BytecodeSharePre a s) (BytecodeSharePost a s))
    (hext67 : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.BufEW67Extend.entryLabel) (BufEWExtendPre 67) (BufEWExtendPost 67))
    (hidx : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    (hkp : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Kpow.entryLabel) KpowPre KpowPost)
    {s : TState} {m : MachineData} (A : AtShare a s0 L m0 w pt tv mem beta mf bf s m)
    (cont : ∀ share bp bv s' d, AtFinal a s0 L m0 w pt tv mem beta mf bf share bp bv s' d →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b44Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m, Host.addrOf (k + b36Offset)⟩ := by
  have hS := pre_stack h
  have hpb := A.inputs.pt_size
  have hb := pre_bus h
  have hwf := Bus.wf_frame hS N_ge A.fr.kept
  have hm := Bus.match_frame hS N_ge rfl A.fr.sp
  refine exec_then (b36_in_code.trans hp.1 (by simp [b36])) run_b36 hwf hm fun u hu pcU ↦ ?_
  have uf := Bus.Fr.block A.fr hS.2.1 N_ge hu hwf rfl (by decide +kernel) nofun slots_le
  have ku : KeepIv (inputIv ++ scalarIv) m0 m.dmem u.data.dmem :=
    keepIv_block hu hwf (sizes := [7168]) rfl (by decide) (by decide +kernel)
  have I := A.inputs.of_keep (ku.mono (ivSub (by decide)))
  have hwu : ∀ q, Written (Env.ofMachine m [(base m0 7168, 7168)]) (after b36 localS) q →
      InRange (loc m0 0) 7168 q := fun _ hq ↦ written_loc (by decide +kernel) hq
        (by have := hS.2.1; have := N_ge; omega)
  have hu' : Match (Env.ofMachine m [(base m0 7168, 7168)]) (after b36 localS) u.data :=
    after_eq run_b36 ▸ hu
  have tsU := A.ts.frame (hu'.kept hwf) (fun q hq ↦ loc_not_tsw h (o := 0) (n := 7168) (by decide) (hwu q hq))
    (hu'.sameOutside hwf)
  have clU := keep_claims h A.cl (hu'.sameOutside hwf) fun q hq hc ↦ cl_not_loc h hc (o := 0) (n := 7168) (by decide) (hwu q hq)
  have Ru : RegsEq ShareRegs m u.data := regsEq_block hu (by decide)
  have u4 : u.data.regs.X4 = (min L.logBytecode pt.size).toUInt64 := by
    change u.data.regs.getXReg .X4 = _
    rw [reg_of hu rfl]
    apply UInt64.toNat_inj.mp
    rw [A.x25, UInt64.toNat_ofNat_of_lt']
    have : UInt64.size = 2 ^ 64 := rfl
    omega
  refine share_call h hbs uf pcU I tsU (reg_ptr (x := .X0) 6856 hu rfl)
    ((reg_of hu (r := .X1) (r' := .X23) rfl).trans A.x23) (reg_ptr (x := .X2) 3000 hu rfl)
    (UInt64.toBitVec_inj.mp ((hu.regs .X3 _ rfl).trans A.x22)) u4 (reg_ptr (x := .X5) 5048 hu rfl)
    fun d df hopt hx hs hcs ↦ ?_
  have Rd : RegsEq ShareRegs m d := Ru.trans (regsEq_call hcs (by decide))
  have hn : InRange (loc m0 6856) 64 ≤ InRange (loc m0 5048) 1872 := fun _ hq ↦
    loc_mono hS (by decide) (by decide) (by decide) hq
  have hn' : InRange (loc m0 5048) 1608 ≤ InRange (loc m0 5048) 1872 := fun _ hq ↦
    loc_mono hS (by decide) (by decide) (by decide) hq
  have kd : KeepIv (inputIv ++ scalarIv) m0 u.data.dmem d.dmem :=
    keepIv_callT h uf.sp le_share (o := 5048) (n := 1872) (by decide)
      (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim Or.inl (fun hq ↦
        hq.elim (fun hq ↦ .inr (.inl (hn _ hq))) (fun hq ↦ hq.elim
          (fun hq ↦ .inr (.inl (hn' _ hq))) (fun hq ↦ .inr (.inr hq))))) (by decide) (by decide)
  have clD := keep_claims h clU hs fun q hq hc ↦ by
    rcases hq with hq | hq | hq | hq
    · exact (callee_apart h uf le_share hq).2.1 (.inr (.inr hc))
    · exact cl_not_loc h hc (by decide) hq
    · exact cl_not_loc h hc (by decide) hq
    · exact NativeRustcVm.Apart.not_inRange (pre_cl h).2.2.1 (pre_cl h).2.1 (pre_ts h).footprint.1.2 hc hq
  rw [Nat.add_assoc, b36_next]
  cases hr : (bytecodeShare w (bytecodeLow L pt)).run s with
  | none =>
    rw [hr] at hopt
    refine Fr.runBlock hS N_ge rfl df (b37_in_code.trans hp.1 (by simp [b37])) run_b37 rfl rfl rfl rfl
      fun st sf _ _ sp ↦ ?_
    exact fail_cond hp h sp ((share_tag (n := 0) hopt).trans rfl) sf (by rw [A.run, hr]; rfl)
  | some p =>
    obtain ⟨⟨share, bp, bv⟩, s'⟩ := p
    rw [hr] at hopt hx
    change OptShareAt d.dmem (loc m0 6856) (some (share, bp, bv)) at hopt
    obtain ⟨tag, shareAt, len, bvAt⟩ := hopt
    change NativeRustcVm.WordAt d.dmem (off (off (base m0 7168) 6856) 32) bp.size.toUInt64 at len
    change NativeRustcVm.EWAt d.dmem (off (off (base m0 7168) 6856) 8) share at shareAt
    change NativeRustcVm.EWAt d.dmem (off (off (base m0 7168) 6856) 40) bv at bvAt
    rw [off_off] at len shareAt bvAt
    obtain ⟨ptAt, tsD⟩ := hx _ _ rfl
    have hbpsz : bp.size ≤ 67 := by
      have he : bp.size = (bytecodeLow L pt).size + 4 := bytecodeShare_size hr
      simp only [bytecodeLow, Array.size_extract, Nat.sub_zero] at he
      omega
    have hbpl : bp.size.toUInt64.toNat = bp.size :=
      UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
    have hrun : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf share bp bv, s') := by
      rw [A.run, hr]; rfl
    refine Fr.runBlock hS N_ge rfl df (b37_in_code.trans hp.1 (by simp [b37])) run_b37 rfl rfl rfl rfl
      fun st sf sd sh sp ↦ ?_
    have hs7 := pass_cond sp ((share_tag (n := 1) tag).trans rfl)
    rw [Nat.add_assoc, b37_next] at hs7
    have wf8 := Bus.wf_frame hS N_ge sf.kept
    have hm8 := Bus.match_frame hS N_ge rfl sf.sp
    refine exec_at (b38_in_code.trans hp.1 (by simp [b38])) run_b38 wf8 hs7 hm8 fun u8 m8 pc8 ↦ ?_
    have f8 := Bus.Fr.block sf hS.2.1 N_ge m8 wf8 rfl (by decide) nofun slots_le
    have len' : NativeRustcVm.WordAt st.data.dmem (loc m0 6888) bp.size.toUInt64 := by
      rw [sd]
      exact len
    have sh8 : NativeRustcVm.EWAt u8.data.dmem (loc m0 6656) share :=
      frame_value m8 (by decide) (s := 6864) (by
        rw [sd]; exact shareAt) (by decide) (by decide) (by decide)
    have bv8 : NativeRustcVm.EWAt u8.data.dmem (loc m0 6976) bv :=
      frame_value m8 (by decide) (s := 6896) (by
        rw [sd]; exact bvAt) (by decide) (by decide) (by decide)
    have pc8' := pass_cond pc8 (by
      have he := Transcript.load_ofMachine (rs := [(base m0 7168, 7168)])
        (vs := fun _ ↦ 0) (r := 0) rfl len'
      simp only [SBool.eval, Sym.eval, he, CmpOp.apply, Sym.low_W64, ult_toNat,
        UInt64.toNat_toBitVec, hbpl]
      change (!decide (bp.size < 68)) = false
      rw [decide_eq_true (by omega)]; rfl)
    rw [Nat.add_assoc, b38_next] at pc8'
    have k8 : KeepIv (inputIv ++ scalarIv ++ [(5048, 6656)]) m0 st.data.dmem u8.data.dmem :=
      keepIv_block m8 wf8 (sizes := [7168]) rfl (by decide) (by decide)
    have r8 : RegsEq ShareRegs m u8.data := (Rd.trans (regsEq_block sh (by decide))).trans
      (regsEq_block m8 (by decide))
    have w8 : ∀ q, Written (Env.ofMachine st.data [(base m0 7168, 7168)]) (after b38 localS) q → InRange (loc m0 0) 7168 q :=
      fun _ hq ↦ written_loc (by decide) hq (by have := hS.2.1; have := N_ge; omega)
    have ts8 := (sd ▸ tsD).frame (m8.kept wf8) (fun q hq ↦ loc_not_tsw h (by decide) (w8 q hq)) (m8.sameOutside wf8)
    have cl8 := keep_claims h (sd ▸ clD) (m8.sameOutside wf8) fun q hq hc ↦ cl_not_loc h hc (by decide) (w8 q hq)
    have u8x2 : (u8.data.regs.getXReg .X2).toNat = bp.size := by
      rw [reg_ld' m8 rfl len', hbpl]
    have wf9 : (Env.ofMachine u8.data [(base m0 7168, 7168), (m0.regs.X2.toBitVec, 153560)]).WF := by
      rw [← busBytes_eq]
      exact Bus.wf_frame2 hS N_ge f8.kept ⟨hb.1, hb.2.1⟩ hb.2.2.2.2.1
    have hm9 := match_frameW (n := 153560) hS N_ge rfl f8.sp (r := .X19)
      (congrArg UInt64.toBitVec ((r8 .X19 (by simp)).trans A.x19))
    refine exec_at (b39_in_code.trans hp.1 (by simp [b39])) run_b39 wf9 pc8' hm9 fun u9 m9 pc9 ↦ ?_
    have f9 := Fr.ofBlockW f8 hm9 m9 wf9 rfl rfl nofun rfl N_ge hS.2.1 slots_le (bus_writeOk h (by decide))
    have k9 : KeepIv (SubshareIv ++ [(5048, 6656), (6976, 7000)]) m0 u8.data.dmem u9.data.dmem :=
      keepIv_block m9 wf9 (sizes := [7168, 153560]) rfl (by decide) (by decide)
    have w9 : ∀ q, Written (Env.ofMachine u8.data [(base m0 7168, 7168), (m0.regs.X2.toBitVec, 153560)])
        (after b39 busS) q → InRange (base m0 7168) 7168 q ∨ InRange m0.regs.X2.toBitVec busBytes q :=
      fun _ hq ↦ block_bus_written h (by decide) hq
    have ts9 := ts8.frame (m9.kept wf9) (fun q hq ↦ (w9 q hq).elim
      (frame_not_tstate (ctx h)) (bus_not_tsw h)) (m9.sameOutside wf9)
    have cl9 := keep_claims h cl8 (m9.sameOutside wf9) fun q hq hc ↦ (w9 q hq).elim
      (outs_not_frame h q (.inr (.inr hc))) (fun hb ↦ bus_not_cl h hb hc)
    have bp9 := NativeRustcVm.Tables.EWsAt.of_same (sd ▸ ptAt) ((k8.trans (k9.mono (ivSub (by decide)))).sameIn
      (lo := 5048) (hi := 6656) (n := 1608) (by decide) (by decide) (by decide))
      (by rw [Array.length_toList]; exact Nat.mul_le_mul_left 24 hbpsz)
    have z9 : NativeRustcVm.WordAt u9.data.dmem (busPointBuf m0) 0 :=
      Transcript.wordAt_write m9 (r := 1) (o := 144008) (sz := 153560) rfl (by decide) (v := .lit 0) (by decide)
    have e9x0 : u9.data.regs.X0.toBitVec = busPointBuf m0 :=
      (m9.regs .X0 _ rfl).trans (eval_ptr_off rfl 144008)
    have e9x2 : u9.data.regs.X2.toNat = bp.size := by
      change (u9.data.regs.getXReg .X2).toNat = _
      rw [reg_of m9 rfl]; exact u8x2
    have e9x23 : (u9.data.regs.getXReg .X23).toBitVec = off m0.regs.X2.toBitVec 142416 :=
      (m9.regs .X23 _ rfl).trans (eval_ptr_off rfl 142416)
    have e9x19 : u9.data.regs.getXReg .X19 = m0.regs.X2 := UInt64.toBitVec_inj.mp (by
      rw [m9.regs .X19 _ rfl, eval_ptr_off rfl]; simp)
    have r9 : RegsEq [.X20, .X21, .X22, .X25, .X26, .X27] u8.data u9.data := regsEq_block m9 (by decide)
    refine extend_call h hext67 f9 pc9 e9x0 (reg_ptr (x := .X1) 5048 m9 rfl) e9x2 hbpsz bp9 z9
      fun e ef e0 bpE hsE hkE hcsE ↦ ?_
    have tcE := keep_through h f9 le_ext (fun _ hq ↦ .inr
      (bus_sub hb.2.1 (o := 144008) (n := 1616) (by rw [busBytes_eq]; decide) hq)) hkE hsE ts9 cl9
    have kE : KeepIv (SubshareIv ++ [(6976, 7000)]) m0 u9.data.dmem e.dmem :=
      keepIv_call hS f9.sp le_ext hsE (by decide) fun j hj hq ↦
        outs_not_frame h _ (.inr (.inl (bus_sub hb.2.1 (o := 144008) (n := 1616) (by rw [busBytes_eq]; decide) hq)))
          (loc_in j (inIv_lt (by decide) hj))
    have Ke := regsEq_call hcsE (L := csL) (by decide)
    rw [Nat.add_assoc, b39_next]
    refine Fr.runBlock hS N_ge rfl ef (b40_in_code.trans hp.1 (by simp [b40])) run_b40 rfl rfl rfl rfl
      fun z zf zd zm zp ↦ ?_
    have zpc := pass_cond zp (claims_ok_test _ _ e0).1
    rw [Nat.add_assoc, b40_next] at zpc
    have Z := Ke.trans (regsEq_block zm (L := csL) (by decide))
    have K99 := (k9.mono (ivSub (by decide))).trans kE
    have K : KeepIv (inputIv ++ scalarIv) m0 m.dmem z.data.dmem :=
      (ku.trans (kd.trans ((KeepIv.rfl' sd).trans ((k8.mono (ivSub (by decide))).trans
        (K99.mono (ivSub (by decide))))))).trans (KeepIv.rfl' zd)
    refine at_pc zpc (index_phase hp h hidx hkp ⟨zf, hrun, zd ▸ tcE.1, zd ▸ tcE.2, zd ▸ bpE,
      zd ▸ NativeRustcVm.Layout.EWAt.of_same bv8 (K99.sameIn (lo := 6976) (hi := 7000)
        (n := 24) (by decide) (by decide) (by decide)) le_rfl,
      A.inputs.of_keep (K.mono (ivSub (by decide))), A.scalars.of_keep (K.mono (ivSub (by decide))),
      zd ▸ NativeRustcVm.Layout.EWAt.of_same sh8 (K99.sameIn (lo := 6656) (hi := 6680)
        (n := 24) (by decide) (by decide) (by decide)) le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        (cont share bp bv s'))
    · rw [Z .X19 (by simp)]; exact e9x19
    · rw [Z .X20 (by simp), r9 .X20 (by simp), r8 .X20 (by simp)]; exact A.x20
    · rw [Z .X21 (by simp), r9 .X21 (by simp), r8 .X21 (by simp)]; exact A.x21
    · rw [Z .X22 (by simp), r9 .X22 (by simp), r8 .X22 (by simp)]; exact A.x22
    · rw [Z .X23 (by simp)]; exact e9x23
    · rw [Z .X25 (by simp), r9 .X25 (by simp), r8 .X25 (by simp)]; exact A.x25
    · rw [Z .X26 (by simp), r9 .X26 (by simp), r8 .X26 (by simp)]; exact A.x26
    · rw [Z .X27 (by simp), r9 .X27 (by simp), r8 .X27 (by simp)]; exact A.x27

/-- The post-GKR claims and share phase, up to the first side's fingerprint call. -/
theorem claims_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hms : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hrss : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hrs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hpcl : ∀ cs, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.PushClaim.entryLabel)
      (PushClaimPre cs) (PushClaimPost cs))
    (hbs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.BytecodeShare.entryLabel)
      (BytecodeSharePre a s) (BytecodeSharePost a s))
    (hext67 : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.BufEW67Extend.entryLabel)
      (BufEWExtendPre 67) (BufEWExtendPost 67))
    (hidx : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.IndexMleFrom.entryLabel)
      IndexMleFromPre IndexMleFromPost)
    (hkp : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Kpow.entryLabel) KpowPre KpowPost)
    {s : TState} {m : MachineData}
    (cont : ∀ mem mf bf share bp bv s' d, AtFinal a s0 L m0 w pt tv mem beta mf bf share bp bv s' d →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b44Offset)⟩)
    (A : AtClaims a s0 L m0 w pt tv beta s m) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m, Host.addrOf (k + b19Offset)⟩ :=
  scalar_claim_spec hp h hms hrss hrs hpcl (fun mem mf bf _ _ hr P ↦
    claims_rest hp h hpcl P hr fun _ B ↦
      share_spec hp h hbs hext67 hidx hkp B (cont mem mf bf)) A

end

end NativeRustcVmArm.Bus.VerifyBusBalance
