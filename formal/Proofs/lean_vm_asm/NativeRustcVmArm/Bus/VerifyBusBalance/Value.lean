module

public import NativeRustcVmArm.Bus.VerifyBusBalance.ClaimsA
public import NativeRustcVmArm.Bus.VerifyBusBalance.ClaimsB
public import Bridge.NativeRustcVmArm.Code.Vm.BufEW67Extend.Names
public import Bridge.NativeRustcVmArm.Code.Vm.IndexMleFrom.Names
public import Bridge.NativeRustcVmArm.Code.Vm.InputLimbs.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Kpow.Names

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr ClaimsExec

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData} {k : Nat}
variable {sp w pt tv mem : Array EW} {beta mf bf : EW}

private abbrev ValueIv : List (Nat × Nat) := inputIv ++ scalarIv ++ [(6648, 6672)]
/-- `ValueIv` and the forms' addresses, which `b45` spills. -/
private abbrev LateIv : List (Nat × Nat) := ValueIv ++ [(80, 200)]

private theorem keep_claims (h : VerifyBusBalancePre a s0 L pub m0) {d d' : Mem 64}
    {cs : Array ColumnClaimW} (hc : ClaimsWAt d m0.regs.X4.toBitVec cs)
    {X : BitVec 64 → Prop} (hs : SameOutside d d' X)
    (hn : ∀ q, X q → ¬InRange m0.regs.X4.toBitVec claimsBytes q) :
    ClaimsWAt d' m0.regs.X4.toBitVec cs :=
  NativeRustcVm.Tables.ClaimsWAt.of_same hc (Same.of_sameOutside hs fun j hj hx ↦
    hn _ hx (NativeRustcVm.inRange_add hj (by have := (pre_cl h).2.1; unfold NoWrap at this; omega)))

private theorem keep_through (h : VerifyBusBalancePre a s0 L pub m0) {m d : MachineData}
    (hfr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) m)
    {N : Nat} (hle : 7184 + N ≤ verifyBusBalanceStack)
    {X : BitVec 64 → Prop}
    (hf : ∀ q, X q → InRange (base m0 7184) 7184 q ∨ InRange m0.regs.X3.toBitVec busBytes q)
    (hk : Kept m.dmem d.dmem)
    (hs : SameOutside m.dmem d.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ X q))
    {s : TState} {cs : Array ColumnClaimW} (hts : TStateAt m.dmem m0.regs.X0.toBitVec a s)
    (hcl : ClaimsWAt m.dmem m0.regs.X4.toBitVec cs) :
    TStateAt d.dmem m0.regs.X0.toBitVec a s ∧ ClaimsWAt d.dmem m0.regs.X4.toBitVec cs := by
  refine ⟨hts.frame hk (fun q hq ↦ ?_) hs, keep_claims h hcl hs (fun q hq hcl ↦ ?_)⟩
  · rcases hq with hq | hq
    · have hA := callee_apart h hfr hle hq
      exact ⟨fun ht ↦ hA.2.1 (.inl ht), hA.1⟩
    · exact (hf q hq).elim (frame_not_tstate (ctx h)) (bus_not_tsw h)
  · rcases hq with hq | hq
    · exact (callee_apart h hfr hle hq).2.1 (.inr (.inr hcl))
    · exact (hf q hq).elim (outs_not_frame h q (.inr (.inr hcl))) (fun hb ↦ bus_not_cl h hb hcl)

/-- `Buf<EW, 67>::extend` of the bus's bytecode point by `bp`, read from the frame at `src`. -/
private theorem extend_call (h : VerifyBusBalancePre a s0 L pub m0)
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW67Extend.entryLabel) (BufEWExtendPre 67) (BufEWExtendPost 67))
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (fr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.BufEW67Extend.entryLabel ∧ retOf st.data = next)
    {src : Nat} {cur : List EW} {bp : Array EW}
    (hsrc : src + 24 * bp.size ≤ 7184) (hb : cur.length + bp.size ≤ 67)
    (x0 : st.data.regs.X0.toBitVec = busPointBuf m0) (x1 : st.data.regs.X1.toBitVec = loc m0 src)
    (x2 : st.data.regs.X2.toNat = bp.size)
    (hsl : slice st.data st.data.regs.X1 st.data.regs.X2 = bp)
    (hcur : NativeRustcVm.BufEWAt st.data.dmem (busPointBuf m0) 67 cur)
    (cont : ∀ d, Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) d → d.regs.X0 = 1 →
      NativeRustcVm.BufEWAt d.dmem (busPointBuf m0) 67 (cur ++ bp.toList) →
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
  change m0.regs.X3.toBitVec.toNat + lit% busBytes ≤ 2 ^ 64 at hbn
  have hmap := hb'.1
  rw [busBytes_eq] at hmap
  have hbo : (busPointBuf m0).toNat = m0.regs.X3.toBitVec.toNat + lit% busBytecodePointOff :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  have hloc := loc_toNat (m0 := m0) hS (o := src) (by omega)
  have hlen : (NativeRustcVm.wordOf st.data.dmem st.data.regs.X0.toBitVec).toNat = cur.length := by
    rw [x0, NativeRustcVm.wordOf_of_wordAt hcur.2.1]
    exact UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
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
    refine ⟨by rw [hlen]; omega, ⟨fun i hi ↦ fr.kept _ ?_, ?_⟩,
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
      exact .inr (.inr (.inl (bus_sub hb'.2.1 (o := lit% busBytecodePointOff) (n := 1616)
        (by rw [busBytes_eq]; decide) hq)))
    · exact .inl hq
  · obtain ⟨hq, hs, hd⟩ := q
    have hbnd : (NativeRustcVm.wordOf st.data.dmem st.data.regs.X0.toBitVec).toNat + st.data.regs.X2.toNat ≤ 67 := by
      rw [hlen, x2]; exact hb
    simp only [hbnd, ↓reduceIte] at hq
    have hbe : NativeRustcVm.bufEWOf st.data.dmem st.data.regs.X0.toBitVec = cur := by
      rw [x0]; exact NativeRustcVm.bufEWOf_of_bufEWAt hcur (by omega)
    rw [hbe, hsl, x0] at hq
    exact cont d hf hq.1 hq.2
      (NativeRustcVm.SameOutside.mono hs (by intro q hq; rw [x0] at hq; exact hq.symm)) hd.2.2 hr

private theorem index_call (h : VerifyBusBalancePre a s0 L pub m0)
    (hidx : Spec (Labels.label NativeRustcVmArm.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (fr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.IndexMleFrom.entryLabel ∧ retOf st.data = next)
    {o j : Nat} (ho : 6672 ≤ o) (ho' : o + 24 ≤ 6816)
    {pt : Array EW} (hp : pt.size ≤ 63) (P : NativeRustcVm.EWsAt st.data.dmem (loc m0 3552) pt.toList)
    (g : NativeRustcVm.EWAt st.data.dmem (loc m0 5064) gen)
    (x0 : st.data.regs.X0.toBitVec = loc m0 o) (x1 : st.data.regs.X1.toBitVec = loc m0 5064)
    (x2 : st.data.regs.X2 = UInt64.ofBitVec (loc m0 3552))
    (x3 : st.data.regs.X3 = (min j pt.size).toUInt64)
    (cont : ∀ d, Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) d →
      NativeRustcVm.EWAt d.dmem (loc m0 o) (indexMle (pt.extract 0 j)) →
      SameOutside st.data.dmem d.dmem (fun q ↦ InRange (stackBelow st.data indexMleFromStack)
        indexMleFromStack q ∨ InRange (loc m0 o) 24 q ∨ InRange (loc m0 5064) 24 q) →
      Kept st.data.dmem d.dmem →
      (∀ r, calleeSaved r = true → d.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨d, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have hn : (min j pt.size).toUInt64.toNat = min j pt.size :=
    UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
  have e := loc_inOk h fr le_idx (o := o) (n := 24) (by omega)
  have e' := loc_inOk h fr le_idx (o := 5064) (n := 24) (by decide)
  refine Fr.callLocal (o := 5064) (n := 1752)
    (X := fun q ↦ InRange (loc m0 o) 24 q ∨ InRange (loc m0 5064) 24 q)
    fr hS.2.1 le_idx keep_callee (slots_lo (by decide)) (by decide) (outs_not_frame h)
    (fun q hq ↦ .inr (hq.elim (loc_mono hS (by omega) (by omega) (by decide))
      (loc_mono hS (by decide) (by decide) (by decide)))) hidx hpc ?_
    (fun d q ↦ ⟨NativeRustcVm.SameOutside.mono q.2.2.1 fun _ hq ↦ by
      rw [x0, x1] at hq
      exact hq.elim (fun h ↦ .inr (.inl h)) (fun h ↦ h.elim (fun h ↦ .inr (.inr h)) Or.inl),
      q.2.2.2⟩)
    fun d hf q hr hs ↦ ?_
  · unfold IndexMleFromPre SliceOk
    rw [x0, x1, x2, x3, UInt64.toBitVec_ofBitVec, hn]
    exact ⟨fr.stackOk hS rfl le_idx, loc_inOk h fr le_idx (by omega), e.1, e.2, e'.1, e'.2,
      loc_apart' hS (by omega) (by decide) (by omega),
      loc_apart' hS (by omega) (by omega) (by omega),
      loc_apart' hS (by decide) (by omega) (by omega)⟩
  · have hsl : slice st.data st.data.regs.X2 st.data.regs.X3 = pt.extract 0 j := by
      rw [x2, x3]; exact claim_slice_prefix P hp j
    have hg : NativeRustcVm.ewOf st.data.dmem st.data.regs.X1.toBitVec = gen := by
      rw [x1]; exact NativeRustcVm.ewOf_of_ewAt g
    have hidx' := q.1
    rw [x0, hsl, hg] at hidx'
    exact cont d hf hidx' hs q.2.2.2.2.2 hr

private theorem block_bus_written {m : MachineData} {S : SState} {q : BitVec 64}
    (h : VerifyBusBalancePre a s0 L pub m0)
    (hb : (S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 7184)) ||
      (w.r == 1 && decide (w.off + w.n ≤ lit% busBytes))) = true)
    (hw : Written (Env.ofMachine m [(base m0 7184, 7184), (m0.regs.X3.toBitVec, lit% busBytes)]) S q) :
    InRange (base m0 7184) 7184 q ∨ InRange m0.regs.X3.toBitVec busBytes q := by
  obtain ⟨w, hw, b, sz, he, hl, hh⟩ := hw
  have hw' := List.all_eq_true.mp hb w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  rcases hw' with ⟨hr, hle⟩ | ⟨hr, hle⟩
  · rw [hr] at he
    change some (base m0 7184, 7184) = some (b, sz) at he
    cases he
    exact .inl ((Sym.inRange_iff (base_noWrap (by have := (pre_stack h).2.1; have := N_ge; omega))).2
      (by omega))
  · rw [hr] at he
    change some (m0.regs.X3.toBitVec, lit% busBytes) = some (b, sz) at he
    cases he
    have hn := (pre_bus h).2.1
    exact .inr ((Sym.inRange_iff hn).2 (by rw [busBytes_eq]; omega))

omit [Host] in
private theorem bus_writeOk [Labels] {m : MachineData} {S : SState}
    (h : VerifyBusBalancePre a s0 L pub m0)
    (hb : (S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 7088)) ||
      (w.r == 1 && decide (w.off + w.n ≤ lit% busBytes))) = true) :
    ∀ w ∈ S.mem, WriteOk (Env.ofMachine m [(base m0 7184, 7184), (m0.regs.X3.toBitVec, lit% busBytes)])
      7184 slots (outs m0) w := by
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
private theorem load_ew {e : Env} {r o : Nat} {x : EW}
    (hx : NativeRustcVm.EWAt e.mem0 (e.base r + BitVec.ofNat 64 o) x) :
    e.load r o 8 = x.c0.toBitVec ∧ e.load r (o+8) 8 = x.c1.toBitVec ∧ e.load r (o+16) 8 = x.c2.toBitVec := by
  obtain ⟨h0,h1,h2⟩ := NativeRustcVm.ewAt_iff.mp hx
  exact ⟨NativeRustcVmArm.Ring.load_word h0, NativeRustcVmArm.Ring.load_word (by rw [← NativeRustcVm.addr_add_add]; exact h1),
    NativeRustcVmArm.Ring.load_word (by rw [← NativeRustcVm.addr_add_add]; exact h2)⟩

/-- The three stores of an extension word, with their concrete symbolic values. -/
private theorem write_ew {e : Env} {S : SState} {m : MachineData} {r o n : Nat} {b : BitVec 64}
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
    (hm : Match (Env.ofMachine m ((base m0 7184, 7184) :: rs)) S d)
    {o s : Nat} (ho : o + 24 ≤ 7184) {x : EW}
    (hx : NativeRustcVm.EWAt m.dmem (loc m0 s) x)
    (h0 : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.load 0 s 8, i))
    (h1 : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (.load 0 (s + 8) 8, i))
    (h2 : ∀ i < 8, findWrite 0 (o + 16 + i) S.mem = some (.load 0 (s + 16) 8, i)) :
    NativeRustcVm.EWAt d.dmem (loc m0 o) x := by
  have he := load_ew (e := Env.ofMachine m ((base m0 7184, 7184) :: rs)) (r := 0) hx
  have hw := write_ew hm (r := 0) (n := 7184) rfl ho h0 h1 h2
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

private theorem same_bus (h : VerifyBusBalancePre a s0 L pub m0) {d d' : Mem 64}
    {o n : Nat} (hon : o + n ≤ busBytes) {X : BitVec 64 → Prop}
    (hs : SameOutside d d' X) (hX : ∀ q, X q → ¬InRange m0.regs.X3.toBitVec busBytes q) :
    Same d d' (off m0.regs.X3.toBitVec o) n :=
  Same.of_sameOutside hs fun i hi hx ↦ hX _ hx
    (bus_sub (pre_bus h).2.1 hon (NativeRustcVm.inRange_add hi (by
      have hn := (pre_bus h).2.1
      rw [busBytes_eq] at hon
      omega)))

omit [Host] in
private theorem keep_bus_loc [Labels] {m : MachineData} {S : SState} {d : MachineData}
    (hm : Match (Env.ofMachine m [(base m0 7184, 7184), (m0.regs.X3.toBitVec, lit% busBytes)]) S d)
    (hwf : (Env.ofMachine m [(base m0 7184, 7184), (m0.regs.X3.toBitVec, lit% busBytes)]).WF)
    {o n : Nat} (hon : o + n ≤ lit% busBytes)
    (hw : (S.mem.all fun w ↦ (w.r == 1 && (decide (w.off + w.n ≤ o) || decide (o + n ≤ w.off))) ||
      (w.r == 0 && decide (w.off + w.n ≤ 7184))) = true) :
    Same m.dmem d.dmem (off m0.regs.X3.toBitVec o) n := by
  intro i hi
  rw [off, NativeRustcVm.addr_add_add]
  refine hm.get?_mem0 hwf (not_written hwf (sizes := [7184, lit% busBytes]) rfl
    (r := 1) (b := m0.regs.X3.toBitVec) rfl (by omega) fun w hw' ↦ ?_)
  have he := List.all_eq_true.mp hw w hw'
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  rcases he with ⟨hr, h⟩ | ⟨hr, h⟩
  · exact .inl ⟨hr, by omega⟩
  · exact .inr ⟨by omega, by rw [hr]; exact h⟩

private structure ValueReady (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (pub : Vector UInt64 4)
    (m0 : MachineData) (sp w pt tv mem : Array EW) (beta mf bf value : EW) (s : TState)
    (m : MachineData) : Prop where
  fr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) m
  hr : (verifyBusBalance L pub).run s0 = some (resultOf L pub sp w beta pt tv mem mf bf value, s)
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  cl : ClaimsWAt m.dmem m0.regs.X4.toBitVec (claimsOf L pt mem mf bf)
  hbp : NativeRustcVm.BufEWAt m.dmem (busPointBuf m0) 67 (bytecodeLow L pt ++ sp).toList
  inputs : ClaimInputs m0 L sp w pt tv beta m.dmem
  scalars : ClaimScalars m0 mem mf bf m.dmem
  valueAt : NativeRustcVm.EWAt m.dmem (loc m0 6648) value
  x19 : m.regs.getXReg .X19 = m0.regs.X3
  x20 : m.regs.getXReg .X20 = m0.regs.X1
  x21 : m.regs.getXReg .X21 = m0.regs.X2
  x22 : (m.regs.getXReg .X22).toNat = pt.size
  x23 : (m.regs.getXReg .X23).toBitVec = loc m0 3552
  x24 : (m.regs.getXReg .X24).toBitVec = off m0.regs.X3.toBitVec lit% busPointOff
  x26 : (m.regs.getXReg .X26).toNat = min L.logBytecode pt.size
  x27 : (m.regs.getXReg .X27).toNat = min L.logMemory pt.size
  x28 : (m.regs.getXReg .X28).toNat = L.logBytecode

private theorem gen_stored {m d : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState} {v : Sym}
    (hm : Match (Env.ofMachine m ((base m0 7184, 7184) :: rs)) S d)
    (h0 : ∀ i < 8, findWrite 0 (5064+i) S.mem = some (v, i))
    (h1 : ∀ i < 8, findWrite 0 (5072+i) S.mem = some (.lit 0, i))
    (h2 : ∀ i < 8, findWrite 0 (5080+i) S.mem = some (.lit 0, i))
    (hv : v.eval (Env.ofMachine m ((base m0 7184, 7184) :: rs)) = 2#64) :
    NativeRustcVm.EWAt d.dmem (loc m0 5064) gen := by
  have hw := write_ew hm (r := 0) (o := 5064) (n := 7184) rfl (by decide) h0 h1 h2
  rw [hv] at hw
  exact hw

/-- `input_limbs(out, public_input, z)` from the frame, the output at `6672`, `z` at `5064`. -/
private theorem il_call (h : VerifyBusBalancePre a s0 L pub m0)
    (hil : ∀ pub, Spec (Labels.label NativeRustcVmArm.Vm.InputLimbs.entryLabel) (InputLimbsPre pub)
      (InputLimbsPost pub))
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (fr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.InputLimbs.entryLabel ∧ retOf st.data = next)
    (x0 : st.data.regs.X0.toBitVec = loc m0 6672) (x1 : st.data.regs.X1 = m0.regs.X2)
    (x2 : st.data.regs.X2.toBitVec = loc m0 5064)
    {z : EW} (hz : NativeRustcVm.EWAt st.data.dmem (loc m0 5064) z)
    (cont : ∀ d, Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) d →
      NativeRustcVm.EWsAt d.dmem (loc m0 6672) (inputLimbs pub z).toList →
      SameOutside st.data.dmem d.dmem (fun q ↦ InRange (stackBelow st.data inputLimbsStack)
        inputLimbsStack q ∨ InRange (loc m0 6672) 72 q) →
      Kept st.data.dmem d.dmem →
      (∀ r, calleeSaved r = true → d.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨d, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have c := ctx h
  have hat := Fr.at_ c fr (outs_not_rc h)
  have hp := pre_pubOk h
  have e := loc_inOk h fr le_il (o := 6672) (n := 72) (by decide)
  have ez := loc_inOk h fr le_il (o := 5064) (n := 24) (by decide)
  refine Fr.callLocal (o := 6672) (n := 72) (X := InRange (loc m0 6672) 72)
    fr hS.2.1 le_il keep_callee (slots_lo (by decide)) (by decide) (outs_not_frame h)
    (fun _ hq ↦ .inr hq) (hil pub) hpc ?_
    (fun d q ↦ by
      unfold InputLimbsPost Changes at q
      rw [x0] at q
      exact ⟨NativeRustcVm.SameOutside.mono q.2.1 fun _ hq ↦ hq.elim .inr .inl, q.2.2⟩)
    fun d hf q hr hs ↦ ?_
  · unfold InputLimbsPre
    rw [x0, x1, x2]
    exact ⟨fr.stackOk hS rfl le_il, e, ⟨fun i hi ↦ fr.kept _ (hp.1.1 i hi), hp.1.2⟩,
      c.apart hat le_il hp.2, pub_at h fr, ez, c.apart_of_stack (by decide) hp.2,
      loc_apart' hS (by decide) (by decide) (by decide)⟩
  · have hq := q.1
    rw [x0, x2, NativeRustcVm.ewOf_of_ewAt hz] at hq
    exact cont d hf hq hs q.2.2.2.2 hr

/-- The values a call of the index phase keeps: the transcript, the claims and the bus's point. -/
private theorem keep_call (h : VerifyBusBalancePre a s0 L pub m0) {m d : MachineData}
    (hfr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) m)
    {N : Nat} (hle : 7184 + N ≤ verifyBusBalanceStack) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → InRange (base m0 7184) 7184 q) (hk : Kept m.dmem d.dmem)
    (hs : SameOutside m.dmem d.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ X q))
    {s : TState} {cs : Array ColumnClaimW} {bp : List EW} {v : EW}
    (hts : TStateAt m.dmem m0.regs.X0.toBitVec a s)
    (hcl : ClaimsWAt m.dmem m0.regs.X4.toBitVec cs)
    (hbp : NativeRustcVm.BufEWAt m.dmem (busPointBuf m0) 67 bp)
    (hbv : NativeRustcVm.EWAt m.dmem (busPointValue m0) v) :
    TStateAt d.dmem m0.regs.X0.toBitVec a s ∧ ClaimsWAt d.dmem m0.regs.X4.toBitVec cs ∧
      NativeRustcVm.BufEWAt d.dmem (busPointBuf m0) 67 bp ∧
      NativeRustcVm.EWAt d.dmem (busPointValue m0) v := by
  have tc := keep_through h hfr hle (fun q hq ↦ .inl (hX q hq)) hk hs hts hcl
  have sb {o n : Nat} (ho : o + n ≤ busBytes) :=
    same_bus h ho hs fun q hq hb ↦ hq.elim
      (fun hq ↦ (callee_apart h hfr hle hq).2.1 (.inr (.inl hb)))
      (fun hq ↦ outs_not_frame h q (.inr (.inl hb)) (hX q hq))
  exact ⟨tc.1, tc.2,
    NativeRustcVm.Layout.BufEWAt.of_same hbp
      (sb (o := lit% busBytecodePointOff) (n := 1616) (by rw [busBytes_eq]; decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same hbv
      (sb (o := lit% busBytecodeValueOff) (n := 24) (by rw [busBytes_eq]; decide)) le_rfl⟩

/-- The values a block writing the frame keeps. -/
private theorem keep_blk (h : VerifyBusBalancePre a s0 L pub m0) {m d : MachineData}
    {S : SState} {rs : List (BitVec 64 × Nat)}
    (hm : Match (Env.ofMachine m ((base m0 7184, 7184) :: rs)) S d)
    (hwf : (Env.ofMachine m ((base m0 7184, 7184) :: rs)).WF) {o n : Nat} (hon : o + n ≤ 7184)
    (hs : SameOutside m.dmem d.dmem (InRange (loc m0 o) n))
    {s : TState} {cs : Array ColumnClaimW} {bp : List EW} {v : EW}
    (hts : TStateAt m.dmem m0.regs.X0.toBitVec a s)
    (hcl : ClaimsWAt m.dmem m0.regs.X4.toBitVec cs)
    (hbp : NativeRustcVm.BufEWAt m.dmem (busPointBuf m0) 67 bp)
    (hbv : NativeRustcVm.EWAt m.dmem (busPointValue m0) v) :
    TStateAt d.dmem m0.regs.X0.toBitVec a s ∧ ClaimsWAt d.dmem m0.regs.X4.toBitVec cs ∧
      NativeRustcVm.BufEWAt d.dmem (busPointBuf m0) 67 bp ∧
      NativeRustcVm.EWAt d.dmem (busPointValue m0) v := by
  have sb {o' n' : Nat} (ho : o' + n' ≤ busBytes) :=
    same_bus h ho hs fun _ hq hb ↦ bus_not_loc h hb hon hq
  exact ⟨hts.frame (hm.kept hwf) (fun _ hq ↦ loc_not_tsw h hon hq) hs,
    keep_claims h hcl hs fun q hq hc ↦ cl_not_loc h hc hon hq,
    NativeRustcVm.Layout.BufEWAt.of_same hbp
      (sb (o' := lit% busBytecodePointOff) (n' := 1616) (by rw [busBytes_eq]; decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same hbv
      (sb (o' := lit% busBytecodeValueOff) (n' := 24) (by rw [busBytes_eq]; decide)) le_rfl⟩

/-- The registers the index phase keeps from `b48` on. -/
private abbrev IndexRegs := [XReg.X19, .X20, .X21, .X22, .X24, .X26, .X27, .X28, .X29]

omit [Host] in
/-- `b45` spills the addresses of the forms from the fourth on. -/
private theorem spill_writes : ∀ j < 15, ∀ i < 8, findWrite 0 (80 + 8 * j + i) (after b45 busS).mem =
    some (.ptr 1 (lit% formBufBytes * (j + 3) : Nat), i) := by
  decide +kernel

/-- **The indices** (`b48` to `b52`): the public input's limbs at the point's first coordinate, the
three index multilinears, and the final bytecode index. -/
private theorem index_phase (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hil : ∀ pub, Spec (Labels.label NativeRustcVmArm.Vm.InputLimbs.entryLabel) (InputLimbsPre pub)
      (InputLimbsPost pub))
    (hidx : Spec (Labels.label NativeRustcVmArm.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    (hkp : Spec (Labels.label NativeRustcVmArm.Vm.Kpow.entryLabel) KpowPre KpowPost)
    {value : EW} {s : TState} {m : MachineData}
    (A : ValueReady a s0 L pub m0 sp w pt tv mem beta mf bf value s m)
    {R : MachineState → Prop}
    (cont : ∀ d, AtFinal a s0 L pub m0 sp w pt tv mem beta mf bf value s d →
      Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b53Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b45Offset)⟩ := by
  have hS := pre_stack h
  have hn := (pre_bus h).2.1
  have hlb := (pre_lay h).log_bytecode_le
  have hpsz := A.inputs.pt_size
  have hframe : (Env.ofMachine m [(base m0 7184, 7184), (m0.regs.X3.toBitVec, lit% busBytes)]).WF := by
    rw [← busBytes_eq]
    exact Bus.wf_frame2 hS N_ge A.fr.kept ⟨(pre_bus h).1, hn⟩ (pre_bus h).2.2.2.2.1
  have hm := match_frameW (n := lit% busBytes) hS N_ge rfl A.fr.sp (r := .X19) (congrArg UInt64.toBitVec A.x19)
  refine exec_then (b45_in_code.trans hp.1 (by simp [b45])) run_b45 hframe hm fun u hu pc ↦ ?_
  have uf := Fr.ofBlockW A.fr hm hu hframe rfl rfl nofun rfl N_ge hS.2.1 slots_le (bus_writeOk h (by decide))
  have ui : KeepIv ValueIv m0 m.dmem u.data.dmem :=
    keepIv_block hu hframe (sizes := [7184, lit% busBytes]) rfl (by decide) (by decide)
  have bvU : NativeRustcVm.EWAt u.data.dmem (busPointValue m0) value := by
    have he := load_ew (e := Env.ofMachine m [(base m0 7184, 7184), (m0.regs.X3.toBitVec, lit% busBytes)])
      (r := 0) A.valueAt
    have hw := write_ew hu (r := 1) (o := lit% busBytecodeValueOff) (n := lit% busBytes) rfl (by decide)
      (v0 := .load 0 6648 8) (v1 := .load 0 6656 8) (v2 := .load 0 6664 8)
      (by decide) (by decide) (by decide)
    simp only [Sym.eval, he.1, he.2.1, he.2.2, UInt64.ofBitVec_toBitVec] at hw
    cases value; exact hw
  have bpU := NativeRustcVm.Layout.BufEWAt.of_same A.hbp (keep_bus_loc hu hframe
    (o := lit% busBytecodePointOff) (n := 1616) (by decide) (by decide)) le_rfl
  have Ru : RegsEq [.X20, .X21, .X22, .X23, .X24, .X26, .X27, .X28] m u.data := regsEq_block hu (by decide)
  have u19 : u.data.regs.getXReg .X19 = m0.regs.X3 := UInt64.toBitVec_inj.mp (by
    rw [hu.regs .X19 _ rfl, eval_ptr_off rfl]; simp)
  have u29 : (u.data.regs.getXReg .X29).toBitVec = off m0.regs.X3.toBitVec lit% (2 * formBufBytes) :=
    (hu.regs .X29 _ rfl).trans (eval_ptr_off rfl _)
  have spU : Spilled m0 u.data.dmem := fun j hj ↦ by
    have hw := Bus.wordAt_write hu (r := 0) (o := 80 + 8 * j) (v := .ptr 1 (lit% formBufBytes * (j + 3) : Nat)) rfl
      (by omega) (spill_writes j hj)
    rwa [eval_ptr_off rfl, BitVec.ofInt_natCast] at hw
  have hwu : ∀ q, Written (Env.ofMachine m [(base m0 7184, 7184), (m0.regs.X3.toBitVec, lit% busBytes)])
      (after b45 busS) q → InRange (base m0 7184) 7184 q ∨ InRange m0.regs.X3.toBitVec busBytes q :=
    fun _ hq ↦ block_bus_written h (by decide) hq
  have tsU := A.ts.frame (hu.kept hframe) (fun q hq ↦ (hwu q hq).elim
    (frame_not_tstate (ctx h)) (bus_not_tsw h)) (hu.sameOutside hframe)
  have clU := keep_claims h A.cl (hu.sameOutside hframe) fun q hq hc ↦ (hwu q hq).elim
    (outs_not_frame h q (.inr (.inr hc))) (fun hb ↦ bus_not_cl h hb hc)
  have x22u : (u.data.regs.getXReg .X22).toNat = pt.size := by
    rw [Ru .X22 (by simp)]; exact A.x22
  -- From `b48` on, with the point's first coordinate (`0` for an empty point) at `5064`.
  have rest : ∀ v : MachineData, Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) v →
      NativeRustcVm.EWAt v.dmem (loc m0 5064) (pt.getD 0 0) →
      KeepIv LateIv m0 u.data.dmem v.dmem → RegsEq IndexRegs u.data v →
      (v.regs.getXReg .X23).toBitVec = loc m0 3552 →
      TStateAt v.dmem m0.regs.X0.toBitVec a s →
      ClaimsWAt v.dmem m0.regs.X4.toBitVec (claimsOf L pt mem mf bf) →
      NativeRustcVm.BufEWAt v.dmem (busPointBuf m0) 67 (bytecodeLow L pt ++ sp).toList →
      NativeRustcVm.EWAt v.dmem (busPointValue m0) value →
      Eventually (step1 Host.exe) R ⟨v, Host.addrOf (k + b48Offset)⟩ := by
    intro v vf zv kv Rv v23 tsV clV bpV bvV
    have v19 : v.regs.getXReg .X19 = m0.regs.X3 := (Rv .X19 (by simp)).trans u19
    have v20 : v.regs.getXReg .X20 = m0.regs.X1 := by
      rw [Rv .X20 (by simp), Ru .X20 (by simp)]; exact A.x20
    have v21 : v.regs.getXReg .X21 = m0.regs.X2 := by
      rw [Rv .X21 (by simp), Ru .X21 (by simp)]; exact A.x21
    have v22 : (v.regs.getXReg .X22).toNat = pt.size := by rw [Rv .X22 (by simp)]; exact x22u
    have v24 : (v.regs.getXReg .X24).toBitVec = off m0.regs.X3.toBitVec lit% busPointOff := by
      rw [Rv .X24 (by simp), Ru .X24 (by simp)]; exact A.x24
    have v26 : (v.regs.getXReg .X26).toNat = min L.logBytecode pt.size := by
      rw [Rv .X26 (by simp), Ru .X26 (by simp)]; exact A.x26
    have v27 : (v.regs.getXReg .X27).toNat = min L.logMemory pt.size := by
      rw [Rv .X27 (by simp), Ru .X27 (by simp)]; exact A.x27
    have v28 : (v.regs.getXReg .X28).toNat = L.logBytecode := by
      rw [Rv .X28 (by simp), Ru .X28 (by simp)]; exact A.x28
    have v29 : (v.regs.getXReg .X29).toBitVec = off m0.regs.X3.toBitVec lit% (2 * formBufBytes) := by
      rw [Rv .X29 (by simp)]; exact u29
    have wf8 := Bus.wf_frame hS N_ge vf.kept
    refine exec_then (b48_in_code.trans hp.1 (by simp [b48])) run_b48 wf8
      (Bus.match_frame hS N_ge rfl vf.sp) fun c hc pcC ↦ ?_
    have cf := Bus.Fr.block vf hS.2.1 N_ge hc wf8 rfl (by decide) nofun slots_le
    have cd : c.data.dmem = v.dmem := hc.dmem_eq wf8 rfl
    have Rc : RegsEq (.X23 :: IndexRegs) v c.data := regsEq_block hc (by decide)
    have c25 : (c.data.regs.getXReg .X25).toNat = min 1 pt.size := by
      have hx : (v.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 pt.size := bv_of_toNat v22
      have e := hc.regs .X25 _ rfl
      simp only [Sym.eval, SBool.eval, CmpOp.apply, Sym.low_W64, Env.ofMachine_regs, hx] at e
      rw [← UInt64.toNat_toBitVec, e]
      rcases Nat.eq_zero_or_pos pt.size with h0 | h0
      · rw [h0]; rfl
      · rw [beq_eq_false_iff_ne.mpr (show BitVec.ofNat 64 pt.size ≠ BitVec.ofNat 64 0 from fun hh ↦ by
          have := congrArg BitVec.toNat hh
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          omega)]
        rw [Nat.min_eq_left h0]; rfl
    refine il_call h hil cf pcC (reg_ptr (x := .X0) 6672 hc rfl)
      ((reg_of hc (r := .X1) (r' := .X21) rfl).trans v21) (reg_ptr (x := .X2) 5064 hc rfl)
      (cd ▸ zv) fun d df inp hsD hkD hcsD ↦ ?_
    have Rd : RegsEq (.X23 :: IndexRegs) c.data d := regsEq_call hcsD (by decide)
    have d25 : (d.regs.getXReg .X25).toNat = min 1 pt.size := by rw [hcsD .X25 rfl]; exact c25
    have KD := keep_call h cf le_il (fun _ hq ↦ loc_frame hS (by decide) hq) hkD hsD
      (cd ▸ tsV) (cd ▸ clV) (cd ▸ bpV) (cd ▸ bvV)
    have kl : KeepIv LateIv m0 u.data.dmem d.dmem := (kv.trans (KeepIv.rfl' cd)).trans
      (keepIv_callL hS cf.sp le_il (o := 6672) (n := 72) (by decide) hsD (by decide) (by decide))
    have kd : KeepIv ValueIv m0 m.dmem d.dmem := ui.trans (kl.mono (ivSub (by decide)))
    -- `b49`: the input index.
    have wfD := Bus.wf_frame hS N_ge df.kept
    refine exec_then (b49_in_code.trans hp.1 (by simp [b49])) run_b49 wfD
      (Bus.match_frame hS N_ge rfl df.sp) fun e he pcE ↦ ?_
    have ef := Bus.Fr.block df hS.2.1 N_ge he wfD rfl (by decide) nofun slots_le
    have Re : RegsEq [.X19, .X20, .X22, .X23, .X24, .X26, .X27, .X28, .X29] d e.data :=
      regsEq_block he (by decide)
    have wsE := Bus.same_of_writes_in he wfD (r := 0) rfl (base_noWrap (N_ge.trans hS.2.1))
      (lo := 5064) (hi := 5088) (by decide) (by decide) (by decide)
    have KE := keep_blk h he wfD (o := 5064) (n := 24) (by decide) wsE KD.1 KD.2.1 KD.2.2.1 KD.2.2.2
    have ke : KeepIv (LateIv ++ [(6672, 6744)]) m0 d.dmem e.data.dmem :=
      keepIv_block he wfD (sizes := [7184]) rfl (by decide) (by decide)
    have gE := gen_stored he (v := .lit 2) (by decide) (by decide) (by decide) rfl
    have e21 : e.data.regs.getXReg .X21 = 2 := UInt64.toBitVec_inj.mp (he.regs .X21 _ rfl)
    have inputE := (A.inputs.of_keep ((kd.trans (ke.mono (ivSub (by decide)))).mono
      (ivSub (by decide))))
    refine index_call h hidx ef pcE (o := 6744) (j := 1) (by decide) (by decide)
      inputE.pt_size inputE.pointAt gE (reg_ptr (x := .X0) 6744 he rfl) (reg_ptr (x := .X1) 5064 he rfl)
      (UInt64.toBitVec_inj.mp ((he.regs .X2 _ rfl).trans
        (by
          change (d.regs.getXReg .X23).toBitVec = _
          rw [Rd .X23 (by simp), Rc .X23 (by simp)]; exact v23))) ?_
      fun f ff ii hsF hkF hcsF ↦ ?_
    · rw [show e.data.regs.X3 = e.data.regs.getXReg .X3 from rfl, reg_of he (r' := .X25) rfl]
      apply UInt64.toNat_inj.mp
      rw [d25, UInt64.toNat_ofNat_of_lt']
      have : UInt64.size = 2 ^ 64 := rfl
      omega
    have Rf : RegsEq (.X23 :: IndexRegs) e.data f := regsEq_call hcsF (by decide)
    have KF := keep_call h ef le_idx (fun _ hq ↦ hq.elim
      (loc_frame hS (by decide)) (loc_frame hS (by decide))) hkF hsF KE.1 KE.2.1 KE.2.2.1 KE.2.2.2
    have kf : KeepIv (LateIv ++ [(6672, 6744)]) m0 e.data.dmem f.dmem :=
      keepIv_call hS ef.sp le_idx hsF (by decide) fun j hj hq ↦
        hq.elim (not_iv hS (o := 6744) (n := 24) (by decide) (by decide) (by decide) j hj)
          (not_iv hS (o := 5064) (n := 24) (by decide) (by decide) (by decide) j hj)
    have f21 : f.regs.getXReg .X21 = 2 := (hcsF .X21 rfl).trans e21
    -- `b50`: the memory index.
    have wfF := Bus.wf_frame hS N_ge ff.kept
    refine exec_then (b50_in_code.trans hp.1 (by simp [b50])) run_b50 wfF
      (Bus.match_frame hS N_ge rfl ff.sp) fun g hg pcG ↦ ?_
    have gf := Bus.Fr.block ff hS.2.1 N_ge hg wfF rfl (by decide) nofun slots_le
    have Rg : RegsEq (.X23 :: IndexRegs) f g.data := regsEq_block hg (by decide)
    have wsG := Bus.same_of_writes_in hg wfF (r := 0) rfl (base_noWrap (N_ge.trans hS.2.1))
      (lo := 5064) (hi := 5088) (by decide) (by decide) (by decide)
    have KG := keep_blk h hg wfF (o := 5064) (n := 24) (by decide) wsG KF.1 KF.2.1 KF.2.2.1 KF.2.2.2
    have kg : KeepIv (LateIv ++ [(6672, 6744), (6744, 6768)]) m0 f.dmem g.data.dmem :=
      keepIv_block hg wfF (sizes := [7184]) rfl (by decide) (by decide)
    have gG := gen_stored hg (v := .reg .X21) (by decide) (by decide) (by decide) (by
      simp only [Sym.eval, Env.ofMachine_regs, f21]; rfl)
    have kvg : KeepIv ValueIv m0 m.dmem g.data.dmem :=
      (((kd.trans (ke.mono (ivSub (by decide)))).trans (kf.mono (ivSub (by decide)))).trans
        (kg.mono (ivSub (by decide))))
    have inputG := A.inputs.of_keep (kvg.mono (ivSub (by decide)))
    have g23 : (g.data.regs.getXReg .X23).toBitVec = loc m0 3552 := by
      rw [Rg .X23 (by simp), Rf .X23 (by simp), Re .X23 (by simp), Rd .X23 (by simp),
        Rc .X23 (by simp)]; exact v23
    refine index_call h hidx gf pcG (o := 6768) (j := L.logMemory) (by decide) (by decide)
      inputG.pt_size inputG.pointAt gG (reg_ptr (x := .X0) 6768 hg rfl) (reg_ptr (x := .X1) 5064 hg rfl)
      (UInt64.toBitVec_inj.mp ((hg.regs .X2 _ rfl).trans
        (by
          change (f.regs.getXReg .X23).toBitVec = _
          rw [Rf .X23 (by simp), Re .X23 (by simp), Rd .X23 (by simp), Rc .X23 (by simp)]
          exact v23))) ?_
      fun i jf mi hsI hkI hcsI ↦ ?_
    · rw [show g.data.regs.X3 = g.data.regs.getXReg .X3 from rfl, reg_of hg (r' := .X27) rfl]
      apply UInt64.toNat_inj.mp
      rw [Rf .X27 (by simp), Re .X27 (by simp), Rd .X27 (by simp), Rc .X27 (by simp), v27,
        UInt64.toNat_ofNat_of_lt']
      have : UInt64.size = 2 ^ 64 := rfl
      omega
    have Ri : RegsEq (.X23 :: IndexRegs) g.data i := regsEq_call hcsI (by decide)
    have KI := keep_call h gf le_idx (fun _ hq ↦ hq.elim
      (loc_frame hS (by decide)) (loc_frame hS (by decide))) hkI hsI KG.1 KG.2.1 KG.2.2.1 KG.2.2.2
    have ki : KeepIv (LateIv ++ [(6672, 6744), (6744, 6768)]) m0 g.data.dmem i.dmem :=
      keepIv_call hS gf.sp le_idx hsI (by decide) fun j hj hq ↦
        hq.elim (not_iv hS (o := 6768) (n := 24) (by decide) (by decide) (by decide) j hj)
          (not_iv hS (o := 5064) (n := 24) (by decide) (by decide) (by decide) j hj)
    have i21 : i.regs.getXReg .X21 = 2 := by
      rw [hcsI .X21 rfl, reg_of hg (r := .X21) (r' := .X21) rfl]; exact f21
    -- `b51`: the bytecode index.
    have wfI := Bus.wf_frame hS N_ge jf.kept
    refine exec_then (b51_in_code.trans hp.1 (by simp [b51])) run_b51 wfI
      (Bus.match_frame hS N_ge rfl jf.sp) fun q hq pcQ ↦ ?_
    have qf := Bus.Fr.block jf hS.2.1 N_ge hq wfI rfl (by decide) nofun slots_le
    have Rq : RegsEq [.X19, .X20, .X21, .X22, .X23, .X24, .X27, .X28, .X29] i q.data :=
      regsEq_block hq (by decide)
    have wsQ := Bus.same_of_writes_in hq wfI (r := 0) rfl (base_noWrap (N_ge.trans hS.2.1))
      (lo := 5064) (hi := 5088) (by decide) (by decide) (by decide)
    have KQ := keep_blk h hq wfI (o := 5064) (n := 24) (by decide) wsQ KI.1 KI.2.1 KI.2.2.1 KI.2.2.2
    have kq : KeepIv (LateIv ++ [(6672, 6744), (6744, 6768), (6768, 6792)]) m0 i.dmem q.data.dmem :=
      keepIv_block hq wfI (sizes := [7184]) rfl (by decide) (by decide)
    have gQ := gen_stored hq (v := .reg .X21) (by decide) (by decide) (by decide) (by
      simp only [Sym.eval, Env.ofMachine_regs, i21]; rfl)
    have kvq : KeepIv ValueIv m0 m.dmem q.data.dmem :=
      (kvg.trans (ki.mono (ivSub (by decide)))).trans (kq.mono (ivSub (by decide)))
    have inputQ := A.inputs.of_keep (kvq.mono (ivSub (by decide)))
    have i26 : (i.regs.getXReg .X26).toNat = min L.logBytecode pt.size := by
      rw [Ri .X26 (by simp), Rg .X26 (by simp), Rf .X26 (by simp), Re .X26 (by simp),
        Rd .X26 (by simp), Rc .X26 (by simp)]; exact v26
    have q26 : (q.data.regs.getXReg .X26).toBitVec = loc m0 5064 := reg_ptr (x := .X26) 5064 hq rfl
    refine index_call h hidx qf pcQ (o := 6792) (j := L.logBytecode) (by decide) (by decide)
      inputQ.pt_size inputQ.pointAt gQ (reg_ptr (x := .X0) 6792 hq rfl) (reg_ptr (x := .X1) 5064 hq rfl)
      (UInt64.toBitVec_inj.mp ((hq.regs .X2 _ rfl).trans
        (by
          change (i.regs.getXReg .X23).toBitVec = _
          rw [Ri .X23 (by simp)]; exact g23))) ?_
      fun x xf bi hsX hkX hcsX ↦ ?_
    · rw [show q.data.regs.X3 = q.data.regs.getXReg .X3 from rfl, reg_of hq (r' := .X26) rfl]
      apply UInt64.toNat_inj.mp
      rw [i26, UInt64.toNat_ofNat_of_lt']
      have : UInt64.size = 2 ^ 64 := rfl
      omega
    have Rx : RegsEq [.X19, .X20, .X22, .X23, .X24, .X28, .X29] q.data x := regsEq_call hcsX (by decide)
    have KX := keep_call h qf le_idx (fun _ hq ↦ hq.elim
      (loc_frame hS (by decide)) (loc_frame hS (by decide))) hkX hsX KQ.1 KQ.2.1 KQ.2.2.1 KQ.2.2.2
    have kx : KeepIv (LateIv ++ [(6672, 6744), (6744, 6768), (6768, 6792)]) m0 q.data.dmem x.dmem :=
      keepIv_call hS qf.sp le_idx hsX (by decide) fun j hj hq ↦
        hq.elim (not_iv hS (o := 6792) (n := 24) (by decide) (by decide) (by decide) j hj)
          (not_iv hS (o := 5064) (n := 24) (by decide) (by decide) (by decide) j hj)
    have x26 : (x.regs.getXReg .X26).toBitVec = loc m0 5064 := by rw [hcsX .X26 rfl]; exact q26
    have x28 : (x.regs.getXReg .X28).toNat = L.logBytecode := by
      rw [Rx .X28 (by simp), Rq .X28 (by simp), Ri .X28 (by simp), Rg .X28 (by simp),
        Rf .X28 (by simp), Re .X28 (by simp), Rd .X28 (by simp), Rc .X28 (by simp)]; exact v28
    -- `b52`: `kpow` of the bytecode's last index.
    refine Fr.runBlock hS N_ge rfl xf (b52_in_code.trans hp.1 (by simp [b52])) run_b52 rfl rfl rfl rfl
      fun y yf hd hy pcY ↦ ?_
    have y0 : y.data.regs.X0.toNat = 2 ^ L.logBytecode - 1 := by
      rw [show y.data.regs.X0 = y.data.regs.getXReg .X0 from rfl, ← UInt64.toNat_toBitVec,
        hy.regs .X0 _ rfl]
      have hx : (x.regs.getXReg .X28).toBitVec = BitVec.ofNat 64 L.logBytecode := bv_of_toNat x28
      simp only [Sym.eval, Env.ofMachine_regs, hx]
      exact mask_arg _ (by omega)
    have Ry : RegsEq [.X19, .X20, .X22, .X23, .X24, .X26, .X29] x y.data := regsEq_block hy (by decide)
    refine kpow_call h hkp yf pcY y0 fun z zf z0 hsZ hkZ hcsZ ↦ ?_
    have hsZ' : SameOutside x.dmem z.dmem (InRange (stackBelow y.data kpowStack) kpowStack) :=
      hd ▸ hsZ
    have KZ := keep_call h yf le_kpow (X := fun _ ↦ False) (fun _ hq ↦ hq.elim) hkZ
      (NativeRustcVm.SameOutside.mono hsZ fun _ hq ↦ .inl hq) (hd ▸ KX.1) (hd ▸ KX.2.1)
      (hd ▸ KX.2.2.1) (hd ▸ KX.2.2.2)
    have hsbe : stackBelow y.data kpowStack = stackBelow x kpowStack := by
      rw [stackBelow_eq yf.sp (le_kpow.trans hS.2.1), stackBelow_eq xf.sp (le_kpow.trans hS.2.1)]
    have kz : KeepIv (LateIv ++ [(6672, 6744), (6744, 6768), (6768, 6816)]) m0 x.dmem z.dmem :=
      keepIv_call hS xf.sp le_kpow (X := fun _ ↦ False)
        (NativeRustcVm.SameOutside.mono hsZ' fun _ hq ↦ .inl (hsbe ▸ hq))
        (by decide) (fun _ _ hn ↦ hn.elim)
    have kxz : KeepIv (LateIv ++ [(6672, 6744), (6744, 6768), (6768, 6792)]) m0 q.data.dmem z.dmem :=
      kx.trans (kz.mono (ivSub (by decide)))
    have final : KeepIv ValueIv m0 m.dmem z.dmem := kvq.trans (kxz.mono (ivSub (by decide)))
    have inputZ : NativeRustcVm.EWsAt z.dmem (loc m0 6672) (inputLimbs pub (pt.getD 0 0)).toList :=
      NativeRustcVm.Tables.EWsAt.of_same inp
        (((((((ke.mono (ivSub (by decide))).trans (kf.mono (ivSub (by decide)))).trans
          (kg.mono (ivSub (by decide)))).trans (ki.mono (ivSub (by decide)))).trans
          (kq.mono (ivSub (by decide)))).trans (kxz.mono (ivSub (by decide))) :
            KeepIv [(6672, 6744)] m0 d.dmem z.dmem).sameIn
          (lo := 6672) (hi := 6744) (n := 72) (by decide) (by decide) (by decide))
        (by rw [Array.length_toList]; rfl)
    have spZ : Spilled m0 z.dmem := spU.of_keep
      (((((((kl.mono (ivSub (by decide))).trans (ke.mono (ivSub (by decide)))).trans
        (kf.mono (ivSub (by decide)))).trans (kg.mono (ivSub (by decide)))).trans
        (ki.mono (ivSub (by decide)))).trans (kq.mono (ivSub (by decide)))).trans
        (kxz.mono (ivSub (by decide))))
    have iiZ := NativeRustcVm.Layout.EWAt.of_same ii
      (((((kg.mono (ivSub (by decide))).trans (ki.mono (ivSub (by decide)))).trans
        (kq.mono (ivSub (by decide)))).trans (kxz.mono (ivSub (by decide))) :
          KeepIv [(6744, 6768)] m0 f.dmem z.dmem).sameIn
        (lo := 6744) (hi := 6768) (n := 24) (by decide) (by decide) (by decide)) le_rfl
    have miZ := NativeRustcVm.Layout.EWAt.of_same mi
      (((kq.mono (ivSub (by decide))).trans (kxz.mono (ivSub (by decide))) :
          KeepIv [(6768, 6792)] m0 i.dmem z.dmem).sameIn
        (lo := 6768) (hi := 6792) (n := 24) (by decide) (by decide) (by decide)) le_rfl
    have biZ := NativeRustcVm.Layout.EWAt.of_same bi
      ((kz.sameIn (lo := 6768) (hi := 6816) (o := 6792) (n := 24) (by decide) (by decide) (by decide))) le_rfl
    have Rz : RegsEq [.X19, .X20, .X22, .X23, .X24, .X26, .X29] x z :=
      Ry.trans (regsEq_call hcsZ (by decide))
    refine cont z ⟨zf, A.hr, KZ.1, KZ.2.1, KZ.2.2.1, KZ.2.2.2,
      A.inputs.of_keep (final.mono (ivSub (by decide))),
      A.scalars.of_keep (final.mono (ivSub (by decide))), inputZ, iiZ, miZ, biZ,
      NativeRustcVm.Layout.EWAt.of_same A.valueAt (final.sameIn (lo := 6648) (hi := 6672) (n := 24)
        (by decide) (by decide) (by decide)) le_rfl,
      z0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, spZ⟩
    · rw [Rz .X19 (by simp), Rx .X19 (by simp), Rq .X19 (by simp), Ri .X19 (by simp),
        Rg .X19 (by simp), Rf .X19 (by simp), Re .X19 (by simp), Rd .X19 (by simp),
        Rc .X19 (by simp)]; exact v19
    · rw [Rz .X20 (by simp), Rx .X20 (by simp), Rq .X20 (by simp), Ri .X20 (by simp),
        Rg .X20 (by simp), Rf .X20 (by simp), Re .X20 (by simp), Rd .X20 (by simp),
        Rc .X20 (by simp)]; exact v20
    · rw [Rz .X22 (by simp), Rx .X22 (by simp), Rq .X22 (by simp), Ri .X22 (by simp),
        Rg .X22 (by simp), Rf .X22 (by simp), Re .X22 (by simp), Rd .X22 (by simp),
        Rc .X22 (by simp)]; exact v22
    · rw [Rz .X23 (by simp), Rx .X23 (by simp), Rq .X23 (by simp), Ri .X23 (by simp)]; exact g23
    · rw [Rz .X24 (by simp), Rx .X24 (by simp), Rq .X24 (by simp), Ri .X24 (by simp),
        Rg .X24 (by simp), Rf .X24 (by simp), Re .X24 (by simp), Rd .X24 (by simp),
        Rc .X24 (by simp)]; exact v24
    · rw [Rz .X26 (by simp)]; exact x26
    · rw [Rz .X29 (by simp), Rx .X29 (by simp), Rq .X29 (by simp), Ri .X29 (by simp),
        Rg .X29 (by simp), Rf .X29 (by simp), Re .X29 (by simp), Rd .X29 (by simp),
        Rc .X29 (by simp)]; exact v29
  -- `b45`'s branch: the point's first coordinate to `5064`.
  have test : (SBool.cmp .eq .W64 (.reg .X22) (.lit 0)).eval
      (Env.ofMachine m [(base m0 7184, 7184), (m0.regs.X3.toBitVec, lit% busBytes)]) = decide (pt.size = 0) := by
    have hx : (m.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 pt.size := bv_of_toNat A.x22
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, Sym.low_W64, hx]
    rcases Nat.eq_zero_or_pos pt.size with h0 | h0
    · rw [h0]; rfl
    · rw [decide_eq_false (by omega)]
      exact beq_eq_false_iff_ne.mpr fun hh ↦ by
        have := congrArg BitVec.toNat hh
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        omega
  have wfU := Bus.wf_frame hS N_ge uf.kept
  by_cases h0 : pt.size = 0
  · have to47 : u.pc = Host.addrOf (k + b47Offset) :=
      ((pc_of_cond pc).1 (test.trans (decide_eq_true h0))).trans
        (hp.label (label_of_infix b47_in_code rfl))
    refine exec_at (b47_in_code.trans hp.1 (by simp [b47])) run_b47 wfU to47
      (Bus.match_frame hS N_ge rfl uf.sp) fun v hv pcV ↦ ?_
    have vf := Bus.Fr.block uf hS.2.1 N_ge hv wfU rfl (by decide) nofun slots_le
    have wsV := Bus.same_of_writes_in hv wfU (r := 0) rfl (base_noWrap (N_ge.trans hS.2.1))
      (lo := 5064) (hi := 5088) (by decide) (by decide) (by decide)
    have KV := keep_blk h hv wfU (o := 5064) (n := 24) (by decide) wsV tsU clU bpU bvU
    have kv : KeepIv LateIv m0 u.data.dmem v.data.dmem :=
      keepIv_block hv wfU (sizes := [7184]) rfl (by decide) (by decide)
    have zv : NativeRustcVm.EWAt v.data.dmem (loc m0 5064) (pt.getD 0 0) := by
      have hz : pt.getD 0 0 = 0 := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
      rw [hz]
      exact write_ew hv (r := 0) (o := 5064) (n := 7184) (v0 := .lit 0) (v1 := .lit 0) (v2 := .lit 0)
        rfl (by decide) (by decide) (by decide) (by decide)
    have hnext : v.pc = Host.addrOf (k + b48Offset) := by
      simp only [PcOk] at pcV
      rw [pcV, Nat.add_assoc, b47_next]
    exact at_pc hnext (rest v.data vf zv kv (regsEq_block hv (by decide))
      (by rw [reg_of hv (r := .X23) (r' := .X23) rfl, Ru .X23 (by simp)]; exact A.x23)
      KV.1 KV.2.1 KV.2.2.1 KV.2.2.2)
  · have to46 : u.pc = Host.addrOf (k + b46Offset) := by
      refine (pass_cond pc (test.trans (decide_eq_false h0))).trans ?_
      rw [Nat.add_assoc, b45_next]
    have x23u : (u.data.regs.getXReg .X23).toBitVec = loc m0 3552 := by
      rw [Ru .X23 (by simp)]; exact A.x23
    have hmP : Match (Env.ofMachine u.data [(base m0 7184, 7184)]) pointS u.data :=
      match_ofMachine ⟨rfl, fun _ ↦ Bus.base_aligned hS N_ge rfl, trivial⟩
        (by change u.data.regs.SP.toBitVec = base m0 7184 + 0#64; rw [BitVec.add_zero]; exact uf.sp)
        ⟨x23u.trans ((ptr_eval (m := u.data) (rs := []) 3552).symm), trivial⟩ trivial trivial trivial
    refine exec_at (b46_in_code.trans hp.1 (by simp [b46])) run_b46 wfU to46 hmP fun v hv pcV ↦ ?_
    have vf := Bus.Fr.block uf hS.2.1 N_ge hv wfU rfl (by decide) nofun slots_le
    have wsV := Bus.same_of_writes_in hv wfU (r := 0) rfl (base_noWrap (N_ge.trans hS.2.1))
      (lo := 5064) (hi := 5088) (by decide) (by decide) (by decide)
    have KV := keep_blk h hv wfU (o := 5064) (n := 24) (by decide) wsV tsU clU bpU bvU
    have kv : KeepIv LateIv m0 u.data.dmem v.data.dmem :=
      keepIv_block hv wfU (sizes := [7184]) rfl (by decide) (by decide)
    have zv : NativeRustcVm.EWAt v.data.dmem (loc m0 5064) (pt.getD 0 0) := by
      have hlt : 0 < pt.size := by omega
      have P := (A.inputs.of_keep (ui.mono (ivSub (by decide)))).pointAt
      have hw := P.getElem (i := 0) (by rwa [Array.length_toList])
      have hz : pt.getD 0 0 = pt[0] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
      have h3616 : NativeRustcVm.EWAt u.data.dmem (loc m0 3552) (pt.getD 0 0) := by
        rw [hz]
        simpa only [Nat.mul_zero, Bus.add_zero', List.getElem_toArray, Array.getElem_toList] using hw
      exact frame_value hv (by decide) (s := 3552) h3616 (by decide) (by decide) (by decide)
    have hnext : v.pc = Host.addrOf (k + b48Offset) := by
      simp only [PcOk] at pcV
      exact pcV.trans (hp.label (label_of_infix b48_in_code rfl))
    exact at_pc hnext (rest v.data vf zv kv (regsEq_block hv (by decide))
      (reg_ptr (x := .X23) 3552 hv rfl) KV.1 KV.2.1 KV.2.2.1 KV.2.2.2)

private theorem value_tag {m : MachineData} {n : UInt64}
    (hw : NativeRustcVm.WordAt m.dmem (loc m0 5064) n) :
    (SBool.cmp .eq .W64 (.load 0 5064 8) (.lit 0)).eval (Env.ofMachine m [(base m0 7184, 7184)]) =
      decide (n = 0) := by
  have hh := Transcript.load_ofMachine (rs := [(base m0 7184, 7184)]) (vs := fun _ ↦ 0) (r := 0) rfl hw
  simp only [SBool.eval, Sym.eval, hh, CmpOp.apply, Sym.low_W64]
  by_cases hn : n = 0
  · subst n; rfl
  · rw [decide_eq_false hn]; exact beq_eq_false_iff_ne.mpr (fun e ↦ hn (UInt64.toBitVec_inj.mp e))

private theorem reg_nat' {m st : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState} {x : XReg}
    {j : Nat} (hm : Match (Env.ofMachine m rs) S st) (hx : S.reg x = some (.lit j)) (hj : j < 2 ^ 64) :
    (st.regs.getXReg x).toNat = j := by
  rw [← UInt64.toNat_toBitVec, reg_lit hm hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]

private abbrev ValueRegs := [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X26, .X27, .X28]

/-- Read the bytecode's value, then set the bus's bytecode point to `bytecode_low` extended by the
slot point, before the indices. -/
theorem value_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hext67 : Spec (Labels.label NativeRustcVmArm.Vm.BufEW67Extend.entryLabel) (BufEWExtendPre 67) (BufEWExtendPost 67))
    (hidx : Spec (Labels.label NativeRustcVmArm.Vm.IndexMleFrom.entryLabel) IndexMleFromPre IndexMleFromPost)
    (hkp : Spec (Labels.label NativeRustcVmArm.Vm.Kpow.entryLabel) KpowPre KpowPost)
    (hil : ∀ pub, Spec (Labels.label NativeRustcVmArm.Vm.InputLimbs.entryLabel) (InputLimbsPre pub)
      (InputLimbsPost pub))
    {s : TState} {m : MachineData} (A : AtValue a s0 L pub m0 sp w pt tv mem beta mf bf s m)
    (cont : ∀ value s' d, AtFinal a s0 L pub m0 sp w pt tv mem beta mf bf value s' d →
      Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d, Host.addrOf (k + b53Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨m, Host.addrOf (k + b39Offset)⟩ := by
  have hS := pre_stack h
  have hpb := A.inputs.pt_size
  have hb := pre_bus h
  have hlb := (pre_lay h).log_bytecode_le
  refine Fr.runBlock hS N_ge rfl A.fr (b39_in_code.trans hp.1 (by simp [b39])) run_b39 rfl rfl
    (by decide) (by decide) fun u uf ud hu pcU ↦ ?_
  simp only [PcOk] at pcU
  rw [Nat.add_assoc, b39_next] at pcU
  refine rs_call h hrs uf pcU (reg_ptr (x := .X0) 5064 hu rfl)
    ((reg_of hu (r := .X1) (r' := .X24) rfl).trans A.x24) (ud ▸ A.ts)
    fun d df hopt hnext hk hcs hs ↦ ?_
  have Rd : RegsEq ValueRegs m d := (regsEq_block hu (by decide)).trans (regsEq_call hcs (by decide))
  have kd : KeepIv (inputIv ++ scalarIv) m0 m.dmem d.dmem := (KeepIv.rfl' ud).trans
    (keepIv_callT h uf.sp le_rs (by decide) hs (by decide) (by decide))
  have clD := keep_claims h (ud ▸ A.cl) hs fun q hq hc ↦ by
    rcases hq with hq | hq | hq
    · exact (callee_apart h uf le_rs hq).2.1 (.inr (.inr hc))
    · exact cl_not_loc h hc (by decide) hq
    · exact NativeRustcVm.Apart.not_inRange (pre_cl h).2.2.1 (pre_cl h).2.1 (pre_ts h).footprint.1.2 hc hq
  cases hr : readScalar.run s with
  | none =>
    rw [hr] at hopt
    refine Fr.runBlock hS N_ge rfl df (b40_in_code.trans hp.1 (by simp [b40])) run_b40 rfl rfl rfl rfl
      fun st sf _ _ spc ↦ ?_
    exact fail_cond hp h spc ((value_tag (n := 0) hopt).trans rfl) sf (by rw [A.run, hr]; rfl)
  | some p =>
    obtain ⟨value, s'⟩ := p
    rw [hr] at hopt
    have tsD := hnext value s' hr
    have vIn : NativeRustcVm.EWAt d.dmem (loc m0 5072) value := by
      have hv : NativeRustcVm.EWAt d.dmem (off (loc m0 5064) 8) value := hopt.2
      simpa only [off_off] using hv
    have hrun : (verifyBusBalance L pub).run s0 = some (resultOf L pub sp w beta pt tv mem mf bf value, s') := by
      rw [A.run, hr]; rfl
    refine Fr.runBlock hS N_ge rfl df (b40_in_code.trans hp.1 (by simp [b40])) run_b40 rfl rfl rfl rfl
      fun st sf sd sh spc ↦ ?_
    have hs7 := pass_cond spc ((value_tag (n := 1) hopt.1).trans rfl)
    rw [Nat.add_assoc, b40_next] at hs7
    have r8 : RegsEq ValueRegs m st.data := Rd.trans (regsEq_block sh (by decide))
    have wf9 : (Env.ofMachine st.data [(base m0 7184, 7184), (m0.regs.X3.toBitVec, lit% busBytes)]).WF := by
      rw [← busBytes_eq]
      exact Bus.wf_frame2 hS N_ge sf.kept ⟨hb.1, hb.2.1⟩ hb.2.2.2.2.1
    have hm9 := match_frameW (n := lit% busBytes) hS N_ge rfl sf.sp (r := .X19)
      (congrArg UInt64.toBitVec ((r8 .X19 (by simp)).trans A.x19))
    refine exec_at (b41_in_code.trans hp.1 (by simp [b41])) run_b41 wf9 hs7 hm9 fun u9 m9 pc9 ↦ ?_
    have f9 := Fr.ofBlockW sf hm9 m9 wf9 rfl rfl nofun rfl N_ge hS.2.1 slots_le (bus_writeOk h (by decide))
    have k9 : KeepIv (inputIv ++ scalarIv) m0 st.data.dmem u9.data.dmem :=
      keepIv_block m9 wf9 (sizes := [7184, lit% busBytes]) rfl (by decide) (by decide)
    have v9 : NativeRustcVm.EWAt u9.data.dmem (loc m0 6648) value :=
      frame_value m9 (by decide) (s := 5072) (by rw [sd]; exact vIn) (by decide) (by decide) (by decide)
    have w9 : ∀ q, Written (Env.ofMachine st.data [(base m0 7184, 7184), (m0.regs.X3.toBitVec, lit% busBytes)])
        (after b41 busS) q → InRange (base m0 7184) 7184 q ∨ InRange m0.regs.X3.toBitVec busBytes q :=
      fun _ hq ↦ block_bus_written h (by decide) hq
    have ts9 := (sd ▸ tsD).frame (m9.kept wf9) (fun q hq ↦ (w9 q hq).elim
      (frame_not_tstate (ctx h)) (bus_not_tsw h)) (m9.sameOutside wf9)
    have cl9 := keep_claims h (sd ▸ clD) (m9.sameOutside wf9) fun q hq hc ↦ (w9 q hq).elim
      (outs_not_frame h q (.inr (.inr hc))) (fun hb ↦ bus_not_cl h hb hc)
    have K9 : KeepIv (inputIv ++ scalarIv) m0 m.dmem u9.data.dmem :=
      (kd.trans (KeepIv.rfl' sd)).trans k9
    have I9 := A.inputs.of_keep (K9.mono (ivSub (by decide)))
    have z9 : NativeRustcVm.WordAt u9.data.dmem (busPointBuf m0) 0 :=
      Transcript.wordAt_write m9 (r := 1) (o := lit% busBytecodePointOff) (sz := lit% busBytes) rfl (by decide)
        (v := .lit 0) (by decide)
    have e9x0 : u9.data.regs.X0.toBitVec = busPointBuf m0 :=
      (m9.regs .X0 _ rfl).trans (eval_ptr_off rfl lit% busBytecodePointOff)
    have s23 : (st.data.regs.getXReg .X23).toBitVec = loc m0 3552 := by
      rw [r8 .X23 (by simp)]; exact A.x23
    have e9x1 : u9.data.regs.X1.toBitVec = loc m0 3552 := (m9.regs .X1 _ rfl).trans s23
    have e9x2 : u9.data.regs.X2.toNat = min L.logBytecode pt.size := by
      change (u9.data.regs.getXReg .X2).toNat = _
      rw [reg_of m9 rfl, r8 .X26 (by simp)]; exact A.x26
    have e9x24 : (u9.data.regs.getXReg .X24).toBitVec = off m0.regs.X3.toBitVec lit% busPointOff :=
      (m9.regs .X24 _ rfl).trans (eval_ptr_off rfl lit% busPointOff)
    have r9 : RegsEq [.X20, .X21, .X22, .X23, .X26, .X27, .X28] st.data u9.data := regsEq_block m9 (by decide)
    have e9x19 : u9.data.regs.getXReg .X19 = m0.regs.X3 := UInt64.toBitVec_inj.mp (by
      rw [m9.regs .X19 _ rfl, eval_ptr_off rfl]; simp)
    have hlow : (bytecodeLow L pt).size = min L.logBytecode pt.size := by
      simp only [bytecodeLow, Array.size_extract]; omega
    have hsl1 : slice u9.data u9.data.regs.X1 u9.data.regs.X2 = bytecodeLow L pt := by
      have h1 : u9.data.regs.X1 = UInt64.ofBitVec (loc m0 3552) := UInt64.toBitVec_inj.mp e9x1
      have h2 : u9.data.regs.X2 = (min L.logBytecode pt.size).toUInt64 := UInt64.toNat_inj.mp (by
        rw [e9x2, UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)])
      rw [h1, h2]; exact claim_slice_prefix I9.pointAt hpb _
    have nil9 : NativeRustcVm.BufEWAt u9.data.dmem (busPointBuf m0) 67 [] :=
      ⟨by simp, z9, NativeRustcVm.ewsAt_iff.mpr fun i hi ↦ by simp at hi⟩
    refine extend_call h hext67 f9 pc9 (src := 3552) (by rw [hlow]; omega) (by simp; omega)
      e9x0 e9x1 (by rw [e9x2, hlow]) hsl1 nil9 fun e ef e0 bpE hsE hkE hcsE ↦ ?_
    have tcE := keep_through h f9 le_ext (fun _ hq ↦ .inr
      (bus_sub hb.2.1 (o := lit% busBytecodePointOff) (n := 1616) (by rw [busBytes_eq]; decide) hq)) hkE hsE ts9 cl9
    have kE : KeepIv ValueIv m0 u9.data.dmem e.dmem :=
      keepIv_call hS f9.sp le_ext hsE (by decide) fun j hj hq ↦
        outs_not_frame h _ (.inr (.inl (bus_sub hb.2.1 (o := lit% busBytecodePointOff) (n := 1616)
          (by rw [busBytes_eq]; decide) hq)))
          (loc_in j (inIv_lt (by decide) hj))
    have Ke : RegsEq [.X19, .X20, .X21, .X22, .X23, .X26, .X27, .X28] u9.data e := regsEq_call hcsE (by decide)
    have e24 : (e.regs.getXReg .X24).toBitVec = off m0.regs.X3.toBitVec lit% busPointOff := by
      rw [hcsE .X24 rfl]; exact e9x24
    rw [Nat.add_assoc, b41_next]
    refine Fr.runBlock hS N_ge rfl ef (b42_in_code.trans hp.1 (by simp [b42])) run_b42 rfl rfl rfl rfl
      fun z zf zd zm zp ↦ ?_
    have zpc := pass_cond zp (claims_ok_test _ _ e0).2
    refine at_pc zpc (Fr.runBlock hS N_ge rfl zf (b43_in_code.trans hp.1 (by simp [b43])) run_b43 rfl rfl
      (by decide) (by decide) fun y yf yd ym ypc ↦ ?_)
    have Ry : RegsEq [.X19, .X20, .X21, .X22, .X23, .X24, .X26, .X27, .X28] e y.data :=
      (regsEq_block zm (by decide)).trans (regsEq_block ym (by decide))
    simp only [PcOk] at ypc
    rw [Nat.add_assoc k b42Offset b42.length, b42_next, Nat.add_assoc, b43_next] at ypc
    have yx0 : y.data.regs.X0.toBitVec = busPointBuf m0 := by
      have z24 : (z.data.regs.getXReg .X24).toBitVec = off m0.regs.X3.toBitVec lit% busPointOff := by
        rw [regsEq_block zm (L := [.X24]) (by decide) .X24 (by simp)]; exact e24
      change (y.data.regs.getXReg .X0).toBitVec = _
      rw [ym.regs .X0 _ rfl]
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs, z24]
      unfold busPointBuf off
      rw [NativeRustcVm.addr_add_add]
    have yx1 : y.data.regs.X1.toBitVec = loc m0 2992 := reg_ptr (x := .X1) 2992 ym rfl
    have yx2 : y.data.regs.X2.toNat = 4 := reg_nat' (x := .X2) (j := 4) ym rfl (by decide)
    have ky : KeepIv ValueIv m0 u9.data.dmem y.data.dmem :=
      (kE.trans (KeepIv.rfl' zd)).trans (KeepIv.rfl' yd)
    have spY : NativeRustcVm.EWsAt y.data.dmem (loc m0 2992) sp.toList :=
      (I9.of_keep (ky.mono (ivSub (by decide)))).slotAt
    have hspz := I9.sp_size
    have hsl2 : slice y.data y.data.regs.X1 y.data.regs.X2 = sp := by
      have he := NativeRustcVm.ewsOf_of_ewsAt spY
      rw [Array.length_toList, hspz] at he
      unfold slice
      rw [yx1, yx2, he, Array.toArray_toList]
    have bpY : NativeRustcVm.BufEWAt y.data.dmem (busPointBuf m0) 67 ([] ++ (bytecodeLow L pt).toList) := by
      rw [yd, zd]; exact bpE
    refine extend_call h hext67 yf ypc (src := 2992) (by rw [hspz]; decide) (by simp; omega)
      yx0 yx1 (by rw [yx2, hspz]) hsl2 bpY fun f ff f0 bpF hsF hkF hcsF ↦ ?_
    have tcF := keep_through h yf le_ext (fun _ hq ↦ .inr
      (bus_sub hb.2.1 (o := lit% busBytecodePointOff) (n := 1616) (by rw [busBytes_eq]; decide) hq)) hkF hsF
      (yd ▸ zd ▸ tcE.1) (yd ▸ zd ▸ tcE.2)
    have kF : KeepIv ValueIv m0 y.data.dmem f.dmem :=
      keepIv_call hS yf.sp le_ext hsF (by decide) fun j hj hq ↦
        outs_not_frame h _ (.inr (.inl (bus_sub hb.2.1 (o := lit% busBytecodePointOff) (n := 1616)
          (by rw [busBytes_eq]; decide) hq)))
          (loc_in j (inIv_lt (by decide) hj))
    have Ry' : RegsEq [.X19, .X20, .X21, .X22, .X23, .X26, .X27, .X28] e y.data := fun r hr ↦
      Ry r ((show List.Sublist [XReg.X19, .X20, .X21, .X22, .X23, .X26, .X27, .X28]
        [.X19, .X20, .X21, .X22, .X23, .X24, .X26, .X27, .X28] by decide).subset hr)
    have Kf := (Ke.trans Ry').trans (regsEq_call hcsF (L := [.X19, .X20, .X21, .X22, .X23, .X26, .X27, .X28]) (by decide))
    have f24 : (f.regs.getXReg .X24).toBitVec = off m0.regs.X3.toBitVec lit% busPointOff := by
      rw [hcsF .X24 rfl, Ry .X24 (by simp)]; exact e24
    refine Fr.runBlock hS N_ge rfl ff (b44_in_code.trans hp.1 (by simp [b44])) run_b44 rfl rfl rfl rfl
      fun g gf gd gm gp ↦ ?_
    have gpc := pass_cond gp (claims_ok_test _ _ f0).1
    rw [Nat.add_assoc, b44_next] at gpc
    have G := Kf.trans (regsEq_block gm (by decide))
    have KG : KeepIv ValueIv m0 u9.data.dmem g.data.dmem :=
      ((ky.trans kF).trans (KeepIv.rfl' gd))
    have K : KeepIv (inputIv ++ scalarIv) m0 m.dmem g.data.dmem := K9.trans (KG.mono (ivSub (by decide)))
    have bpG : NativeRustcVm.BufEWAt g.data.dmem (busPointBuf m0) 67 (bytecodeLow L pt ++ sp).toList := by
      rw [gd, Array.toList_append, ← List.nil_append (bytecodeLow L pt).toList]; exact bpF
    refine at_pc gpc (index_phase hp h hil hidx hkp ⟨gf, hrun, gd ▸ tcF.1, gd ▸ tcF.2, bpG,
      A.inputs.of_keep (K.mono (ivSub (by decide))), A.scalars.of_keep (K.mono (ivSub (by decide))),
      NativeRustcVm.Layout.EWAt.of_same v9 (KG.sameIn (lo := 6648) (hi := 6672)
        (n := 24) (by decide) (by decide) (by decide)) le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        (cont value s'))
    · rw [G .X19 (by simp)]; exact e9x19
    · rw [G .X20 (by simp), r9 .X20 (by simp), r8 .X20 (by simp)]; exact A.x20
    · rw [G .X21 (by simp), r9 .X21 (by simp), r8 .X21 (by simp)]; exact A.x21
    · rw [G .X22 (by simp), r9 .X22 (by simp), r8 .X22 (by simp)]; exact A.x22
    · rw [G .X23 (by simp), r9 .X23 (by simp), r8 .X23 (by simp)]; exact A.x23
    · rw [regsEq_block gm (L := [.X24]) (by decide) .X24 (by simp)]; exact f24
    · rw [G .X26 (by simp), r9 .X26 (by simp), r8 .X26 (by simp)]; exact A.x26
    · rw [G .X27 (by simp), r9 .X27 (by simp), r8 .X27 (by simp)]; exact A.x27
    · rw [G .X28 (by simp), r9 .X28 (by simp), r8 .X28 (by simp)]; exact A.x28

/-- The post-GKR claims and value phase, up to the first side's fingerprint call. -/
theorem claims_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hrss : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hpcl : ∀ cs, Spec (Labels.label NativeRustcVmArm.Vm.PushClaim.entryLabel)
      (PushClaimPre cs) (PushClaimPost cs))
    (hext67 : Spec (Labels.label NativeRustcVmArm.Vm.BufEW67Extend.entryLabel)
      (BufEWExtendPre 67) (BufEWExtendPost 67))
    (hidx : Spec (Labels.label NativeRustcVmArm.Vm.IndexMleFrom.entryLabel)
      IndexMleFromPre IndexMleFromPost)
    (hkp : Spec (Labels.label NativeRustcVmArm.Vm.Kpow.entryLabel) KpowPre KpowPost)
    (hil : ∀ pub, Spec (Labels.label NativeRustcVmArm.Vm.InputLimbs.entryLabel) (InputLimbsPre pub)
      (InputLimbsPost pub))
    {s : TState} {m : MachineData}
    (cont : ∀ mem mf bf value s' d, AtFinal a s0 L pub m0 sp w pt tv mem beta mf bf value s' d →
      Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d, Host.addrOf (k + b53Offset)⟩)
    (A : AtClaims a s0 L pub m0 sp w pt tv beta s m) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨m, Host.addrOf (k + b22Offset)⟩ :=
  scalar_claim_spec hp h hms hrss hrs hpcl (fun mem mf bf _ _ hr P ↦
    claims_rest hp h hpcl P hr fun _ B ↦
      value_spec hp h hrs hext67 hidx hkp hil B (cont mem mf bf)) A

end

end NativeRustcVmArm.Bus.VerifyBusBalance
