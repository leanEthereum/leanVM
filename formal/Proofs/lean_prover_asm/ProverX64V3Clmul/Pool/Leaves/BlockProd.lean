module

public import ProverX64V3Clmul.Pool.Leaves.BlockFill

/-!
# `build_leaves`' trampoline: a block's products

`filled_step`: from after `fill`, `products_into` of the live leaves into the stage of four
(`ProductsIntoSpec`), then `prod1`, or a stop entry; `prod1_step`: the products of sixteen, then
`prod2`, or a stop entry.

`liveOf_eval`: the code's `live`, `min (roundUp16 (rows - z0)) len`, by the bits of its mask
(`and_mask16`), not by evaluating it.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Lin ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 (RodataPre ProductsIntoSpec ProductsIntoPre ProductsIntoPost)
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Model.Bus.Leaves (Levels Stages LeafBlock roundUp16)
open LeanVM.Parameters (E)

public section

/-! ## `live` -/

/-- Clearing the low `a` bits of a number below `2 ^ (a + k)`. -/
theorem nat_and_low {n a k : Nat} (hn : n < 2 ^ (a + k)) : n &&& 2 ^ a * (2 ^ k - 1) = n / 2 ^ a * 2 ^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.mul_comm, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases ha : a ≤ i
  · rw [Nat.sub_add_cancel ha]
    by_cases hk : i - a < k
    · simp [ha, hk]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp [ha]

theorem and_mask16 {n : Nat} (hn : n < 2 ^ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551600) =
      BitVec.ofNat 64 (n / 16 * 16) := by
  rw [and_apply]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat_lt hn, show (BitVec.ofNat 64 18446744073709551600).toNat = 2 ^ 4 * (2 ^ 60 - 1)
    from rfl, nat_and_low (a := 4) (k := 60) hn, toNat_ofNat_lt (by omega)]
  rfl

/-- **The code's `live`**: the block's rows past `z0`, to a multiple of `16`, at most `len`. -/
theorem liveOf_eval [Kraken.Labels] {env : Env} {rb : Sym} {rows z L : Nat}
    (hrb : rb.eval env = BitVec.ofNat 64 rows) (h29 : env.vars 29 = BitVec.ofNat 64 z)
    (h33 : env.vars 33 = BitVec.ofNat 64 L) (hr : rows + 15 < 2 ^ 64) (hz : z < 2 ^ 64) (hL : L < 2 ^ 64) :
    (liveOf rb).eval env = BitVec.ofNat 64 (min (roundUp16 (rows - z)) L) := by
  have hd : (if !(CmpOp.apply .ult .W64 (rb.eval env) (env.vars 29)) then
      BinOp.apply .sub .W64 (rb.eval env) (env.vars 29) else BitVec.ofNat 64 0) = BitVec.ofNat 64 (rows - z) := by
    rw [hrb, h29, ult_ofNat' (by omega) hz]
    by_cases h : rows < z
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; exact sub_ofNat (by omega) (by omega)
  have hR : BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 15) (BitVec.ofNat 64 (rows - z)))
      (BitVec.ofNat 64 18446744073709551600) = BitVec.ofNat 64 (roundUp16 (rows - z)) := by
    rw [add_ofNat, and_mask16 (by omega), roundUp16, Nat.add_comm 15]
  show (if CmpOp.apply .ult .W64 (env.vars 33) (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 15)
      (if !(CmpOp.apply .ult .W64 (rb.eval env) (env.vars 29)) then
        BinOp.apply .sub .W64 (rb.eval env) (env.vars 29) else BitVec.ofNat 64 0))
      (BitVec.ofNat 64 18446744073709551600)) then env.vars 33 else BinOp.apply .and .W64
      (BinOp.apply .add .W64 (BitVec.ofNat 64 15) (if !(CmpOp.apply .ult .W64 (rb.eval env) (env.vars 29)) then
        BinOp.apply .sub .W64 (rb.eval env) (env.vars 29) else BitVec.ofNat 64 0))
      (BitVec.ofNat 64 18446744073709551600)) = _
  rw [hd, hR, h33, ult_ofNat' hL (by unfold roundUp16; omega)]
  by_cases h : L < roundUp16 (rows - z)
  · simp only [h, decide_true, ↓reduceIte]; congr 1; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; congr 1; omega

/-! ## Slots in memory -/

theorem SlotsAt.extract0 {d : DataMem} {a : BitVec 64} {xs : Array (Option E)} (h : SlotsAt d a xs) {n : Nat}
    (hn : n ≤ xs.size) : SlotsAt d a (xs.extract 0 n) := by
  obtain ⟨hnw, hm, hb⟩ := h
  have hs : (xs.extract 0 n).size = n := by rw [Array.size_extract]; omega
  refine ⟨by rw [hs]; unfold NoWrap at hnw ⊢; omega, fun i hi ↦ hm i (by rw [hs] at hi; omega),
    fun i hi v hv ↦ hb i (by omega) v (by rw [Array.getElem_extract] at hv; simpa using hv)⟩

/-! ## `products_into`'s constants -/

section
variable [Host] {x : Ctx}

/-- **`memcpy`'s GOT slot at a call** from RSP the frame's base, apart from two frame ranges: from the
slot's apartness from the frame's first `fsz + 7` bytes (`RtPre.gotAt`). -/
theorem Ok.gotMemcpyF (hx : Ok x) {σ : RtState} {m1 : MachineData} (hrt : RtPre x.rt x.S' σ m1)
    {o1 n1 o2 n2 : Nat} (h1 : o1 + n1 < fsz + 8) (h2 : o2 + n2 < fsz + 8) :
    GotAt m1 x.S' [(off x.fb o1, n1), (off x.fb o2, n2)] ["memcpy"] := by
  have hfb := hx.frameNoWrap
  unfold NoWrap at hfb
  have e : ∀ o, o < fsz + 8 → (off x.fb o).toNat = x.fb.toNat + o := fun o ho ↦ toNat_off (by omega)
  obtain ⟨⟨hg, hpw⟩, -⟩ := RtPre.gotAt hrt (syms := ["memcpy"]) (by decide)
    (areas := [(off x.fb 0, fsz + 7)]) fun a ha ↦ by
      rw [List.mem_singleton] at ha
      subst ha
      exact ⟨by unfold NoWrap; rw [e 0 (by omega)]; omega, by omega, hx.gotApartF (by omega)⟩
  refine ⟨fun l hl ↦ ?_, hpw⟩
  obtain ⟨hb, hnw, hst, hA⟩ := hg l hl
  have hF := hA _ (List.mem_singleton_self _)
  refine ⟨hb, hnw, hst, fun a ha ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  unfold Apart at hF ⊢
  rw [e 0 (by omega)] at hF
  rcases ha with rfl | rfl
  · rw [e o1 (by omega)]; omega
  · rw [e o2 (by omega)]; omega

/-- **`products_into`'s constants at a call** from RSP the frame's base, apart from frame ranges. -/
theorem Ok.prodRodata (hx : Ok x) {m1 : MachineData} (hrs : rspOf m1 = x.fb) (hr1 : x.y.ReadsAt m1.dmem)
    {o1 n1 o2 n2 : Nat} (h1 : o1 + n1 < fsz + 8) (h2 : o2 + n2 < fsz + 8) :
    RodataPre x.S' productsIntoRodata [(off x.fb o1, n1), (off x.fb o2, n2)] m1 := by
  have hrod := hx.inv.2.2.2.2.2.2.1
  refine ⟨fun t ht ↦ ⟨⟨R.rodata hr1 t ht, (hrod t ht).2.1⟩, fun i hi ↦ ?_, (hrod t ht).1, ?_⟩, ?_⟩
  · have := R.rodata hr1 t ht i hi
    show (m1.dmem.get? (addrOf t.1 + _)).isSome = true
    rw [this]; rfl
  · have hpos : 0 < t.2.length := by
      simp only [productsIntoRodata, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> decide
    refine ProverAsm.Runtime.LibcWitness.apart_of_disjoint (hrod t ht).1 ?_ (by omega) fun i hi j hj e ↦ ?_
    · unfold NoWrap ProverAsm.Statement.stackOf
      have := hx.callRsp; rw [hrs, this]
      have := hx.fb_toNat; have := hx.big; have := hx.rsp_toNat
      omega
    · have hin := (hrod t ht).2.2 i (by have := hpos; omega)
      have hs : scratchRet m1 x.S' (ProverAsm.Statement.stackOf m1 x.S' + BitVec.ofNat 64 j) := by
        unfold scratchRet InRange ProverAsm.Statement.stackOf
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj
      exact (hx.inputOff hin).2.1 (by
        have e' : addrOf t.1 + BitVec.ofNat 64 i = ProverAsm.Statement.stackOf m1 x.S' + BitVec.ofNat 64 j := e
        rw [e']; exact hx.calleeRet' hrs hs)
  · intro p ⟨r, hr, hp⟩ ⟨r', hr', hp'⟩
    simp only [ProverAsm.Statement.tableRegions, List.mem_map] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
    have hin := (hrod t ht).2.2 i hi
    have hs : scratchRet x.m0 x.S ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact (hx.frameIn h1 hp').1
      · exact (hx.frameIn h2 hp').1
    exact (hx.inputOff hin).2.1 hs

end

/-! ## The products' steps -/

section
variable [Host] {k : Nat} {x : Ctx}

theorem blkOf_rows (hx : Ok x) {t j : Nat} (hg : (task x.y t).1 < x.y.groups.length) (hj : j < (grpOf x.y t).length) :
    (blkOf x.y t j).rows + 15 < 2 ^ 64 := by
  have hgl := grpOf_eq hg
  refine hx.inv.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hg) _ ?_
  rw [blkOf_eq hj, ← hgl]
  exact List.getElem_mem hj

/-- The block's rows, read from its fields' region. -/
theorem blkRows_eval {c : Cut2} (hrs : c.rs = rsB) {g : Nat → BitVec 64} {d : MachineData} {ci j : Nat}
    (hC : BlockCtx x g ci j) (hr : x.y.ReadsAt d.dmem) :
    rowsS.eval (c.envAt k g d) = BitVec.ofNat 64 (blkOf x.y (tk g) j).rows := by
  obtain ⟨-, -, -, -, ⟨hgrp, -, -, -⟩, ⟨hj, -, f85, -⟩⟩ := hC
  have hgl := grpOf_eq hgrp
  have hb := ((R.group hr hgrp).2.2.2 j (by rw [← hgl]; exact hj)).2.2.2.2.1
  have e : blkOf x.y (tk g) j = x.y.groups[(task x.y (tk g)).1][j]'(by rw [← hgl]; exact hj) := by
    rw [blkOf_eq hj]; exact List.getElem_of_eq hgl _
  rw [e]
  refine load_usize ?_
  rw [base_of (by rw [hrs]; rfl : c.rs[11]? = some (85, 32)), f85]
  show UsizeAt _ (off (off _ _) 24) _
  rw [off_off] at hb ⊢
  rw [show 88 * j + 24 + 24 = 88 * j + 48 by omega]
  exact hb

/-- **A leaf writing the frame's words below the stages keeps a block's facts.** -/
theorem Ok.bpLow (hx : Ok x) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH c P g st (rtRel x.σ0.own)) (hr0 : c.rs[0]? = some (17, fsz + 8))
    {S : SState} {d' : MachineData} (hm : Match (c.envAt k g st.data) S d') (hw : writesWithin S limW = true)
    {ci j : Nat} {lv : Levels} {s1 s4 s16 : Array (Option E)} (h : BP x ci j lv s1 s4 s16 g st.data)
    (h1 : s1.size ≤ 2048) (h4 : s4.size ≤ 512) (h16 : s16.size ≤ 128) :
    BP x ci j lv s1 s4 s16 g d' := by
  obtain ⟨hC, hrt, hdf, hlv, hs1, hs4, hs16⟩ := h
  obtain ⟨hs, hk⟩ := hx.lowWrites hA hr0 hm hw
  have hnw := hx.frameNoWrap
  unfold NoWrap at hnw
  have hf : fsz = 64752 := rfl
  have hs' : SameOutside st.data.dmem d'.dmem (scratchRet x.m0 x.S) := hs.mono fun a h ↦ by
    have := (inRange_iff (by omega)).mp h
    exact hx.frameRet this.1 (by omega)
  refine ⟨hC, (hx.stackKeep hs' hk hrt).1, hm.df.trans hdf, fun p hp ↦ ?_,
    SlotsAt.keep hs1 hs fun i hi ↦ hx.notLow (by decide) (by omega),
    SlotsAt.keep hs4 hs fun i hi ↦ hx.notLow (by decide) (by omega),
    SlotsAt.keep hs16 hs fun i hi ↦ hx.notLow (by decide) (by omega)⟩
  rw [hs p fun hin ↦ hx.apart p (hx.frameRet ((inRange_iff (by omega)).mp hin).1 (by
    have := ((inRange_iff (by omega)).mp hin).2; omega)) (.inr hp)]
  exact hlv p hp

/-- A call's writes to the frame's `[o, o + n)` and its stack: a step's, on the claim's stack. -/
theorem Ok.callFrameW (hx : Ok x) {m1 : MachineData} (hrs : rspOf m1 = x.fb) {o n : Nat} (h : o + n < fsz + 8)
    {a : BitVec 64} (ha : InRange (off x.fb o) n a ∨ scratch m1 x.S' a) :
    StepW x o (o + n) a ∧ scratchRet x.m0 x.S a := by
  rcases ha with ha | ha
  · obtain ⟨hs, h1, h2⟩ := hx.frameIn h ha
    exact ⟨.inl ⟨h1, by omega⟩, hs⟩
  · exact ⟨hx.callee_stepW hrs ha, hx.calleeRet' hrs (scratch_ret ha)⟩

omit [Host] in
theorem ro_prod1 : ∀ r < prod1.rs.length, r ∉ prod1.ro → r = 0 := by decide

/-- **After `fill`**: the products of four, then `prod1`, or a stop entry. -/
theorem filled_step (hp : Placed code k) (hx : Ok x) (hps : ProductsIntoSpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH filled (Pf x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH prod1 (Pp1 x) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st') st := by
  obtain ⟨ci, j, ⟨hC, hrt, hdf, hlv, h1, h4, h16⟩, f40, f41⟩ := hA.p
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have h17 := g17_of hA
  have hstop : ∀ st' : MachineState, (∀ S, Match (filled.envAt k g st.data) S st'.data →
      S.reg .rsp = some (.ptr 0 8) → ∀ i ∈ stopSites, st'.pc = Host.addrOf (k + i) →
      Eventually (step1 Host.exe) AtStop st') := fun st' S hm hrsp i hi hpc ↦
    hx.stopLeaf hp hA rfl hm hrsp hi hpc
  have hsr := stops_rsp
  simp only [Bool.and_eq_true, beq_iff_eq] at hsr
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wFilled ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (hstop st' _ hm hsr.1.1.1.1.1.1.2 _ (by decide) hpc).mono fun _ h ↦ .inr h,
     fun st' ⟨hm, _, hpc⟩ ↦ (hstop st' _ hm hsr.1.1.1.1.1.2 _ (by decide) hpc).mono fun _ h ↦ .inr h,
     fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := filled.envAt k g st.data
  have hf : fsz = 64752 := rfl
  have hC' := hC
  obtain ⟨⟨f20, f21, f81⟩, ⟨ht1, ht2, f22, f23⟩, ⟨f24, f25, f82, f26, f83, f27, f86, f28, f29, hci⟩,
    hne, ⟨hgrp, f30, f33, f34⟩, ⟨hj, f31, f85, f32⟩⟩ := hC
  set t := (g 22).toNat with ht
  have ht2' : t < x.stop := ht2
  have htl : t < x.y.tasks.length := by have := hx.stopLe; omega
  have hlen := lenOf_le x.y t
  have hz : z0Of x.y t ci < 2 ^ 64 :=
    z0_lt (by have := (R.task hx.reads0 htl).2.2.1; rwa [← task_eq htl] at this) hci
  have hrows := blkOf_rows hx hgrp hj
  have hlive : liveB x.y t ci j ≤ lenOf x.y t := liveB_le
  have hbp1 := hx.bpLow hA rfl hm low_wFilled_S2 ⟨hC', hrt, hdf, hlv, h1, h4, h16⟩
    (by rw [size_lvsB]; exact hlen) (by rw [size_s4B]; exact Nat.div_le_div_right hlen)
    (by rw [size_s16B]; exact Nat.div_le_div_right hlen)
  obtain ⟨-, hrt1, hdf1, hlv1, h1', h4', h16'⟩ := hbp1
  obtain ⟨-, hk1', hin1, hr1⟩ := hx.leaf hA (.inl rfl) rfl hm (writes_call e_filled_prod1)
  have hk1 : KeptRel (rtRel x.σ0.own) x.m0.dmem st1.data.dmem := hA.kept.trans hk1'
  have ha := prod_args
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrsp, hrdi⟩, hrsi⟩, hrdx⟩, hrcx⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := ha
  have hrs : rspOf st1.data = x.fb := by
    rw [rsp_leaf (o := 0) rfl hm hrsp, h17]; exact BitVec.add_zero _
  have hrt1c := hrt1
  obtain ⟨σ, hrtσ, htls, -, hown, -, -⟩ := hrt1
  have hlv0 : (liveOf rowsS).eval env = BitVec.ofNat 64 (liveB x.y t ci j) :=
    liveOf_eval (blkRows_eval rfl hC' hr) f29 f33 hrows hz (by omega)
  let cur := vals ((lvsB x.y t ci j).extract 0 (liveB x.y t ci j))
  have hsz : ((lvsB x.y t ci j).extract 0 (liveB x.y t ci j)).size = liveB x.y t ci j := by
    rw [Array.size_extract, size_lvsB]; omega
  have hcl : cur.length = liveB x.y t ci j := by
    show (vals _).length = _
    simp only [vals, List.length_map, Array.length_toList, hsz]
  have e_rdi : reg st1.data .rdi = off x.fb 15552 := (var_leaf hm hrdi).trans f40
  have e_rsi : reg st1.data .rsi = BitVec.ofNat 64 (liveB x.y t ci j) := (hm.regs .rsi _ hrsi).trans hlv0
  have e_rdx : reg st1.data .rdx = off x.fb 3264 := by
    rw [show reg st1.data .rdx = _ from ptr_leaf (o := 3264) rfl hm hrdx, h17]
  have e_rcx : reg st1.data .rcx = BitVec.ofNat 64 (liveB x.y t ci j / 4) := by
    show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ hrcx]
    show BinOp.apply .shr .W64 ((liveOf rowsS).eval env) (BitVec.ofNat 64 2) = _
    rw [hlv0, shr_ofNat (by omega) (by decide)]
  have hfr1 : 15552 + 24 * liveB x.y t ci j < fsz + 8 := by omega
  have hfr4 : 3264 + 24 * (liveB x.y t ci j / 4) < fsz + 8 := by omega
  have hpre : ProductsIntoPre x.S' cur st1.data := by
    refine ⟨hdf1, (hx.rtPreF hrs hk1 hrtσ hown).1, ?_, by rw [e_rsi, hcl, toNat_ofNat_lt (by omega)], ?_,
      by rw [e_rcx, hcl, toNat_ofNat_lt (by omega)], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e_rdi, e_rdx, hcl]; exact hx.prodRodata hrs hr1 hfr1 hfr4
    · rw [e_rdi]
      have := esAt_vals (SlotsAt.extract0 h1' (n := liveB x.y t ci j) (by rw [size_lvsB]; omega))
        (by rw [hsz]; exact written_live hx.filled hj)
      exact this
    · rw [e_rdx, hcl]
      exact fun i hi ↦ hx.stackKept hk1 ((hx.framePart (o := 3264) (n := 24 * (liveB x.y t ci j / 4))
        (by omega)).2.2 i hi)
    · rw [e_rdi, hcl]; exact hx.offStackF hrs (by decide) hfr1
    · rw [e_rdx, hcl]; exact hx.offStackF hrs (by decide) hfr4
    · rw [e_rdi, e_rdx, hcl]
      have hnw := hx.frameNoWrap
      unfold NoWrap at hnw
      unfold Apart
      rw [toNat_off (by omega), toNat_off (by omega)]
      omega
    · rw [e_rdi, e_rdx, hcl]; exact hx.gotMemcpyF (hx.rtPreF hrs hk1 hrtσ hown) hfr1 hfr4
    · rw [hcl]; omega
  refine (frameCall hA rfl rfl rfl (hx.blockMap hA rfl rfl hC') hm hpc (hps cur) hpre rfl
      (σ := σP) (res := [(.rax, 42), (.rdx, 43)]) (p := 12) (clim := [(0, 3264, 15552)])
      e_filled_prod1 (by decide) rfl rfl fun st2 hpost ↦ ?_).mono
    fun st2 h ↦ h.imp (fun h ↦ ⟨_, h, keep_gC (by simp [σP]) (by simp)⟩) id
  obtain ⟨hdf2, hrax, hrdx', hes, hso0, hsv⟩ := hpost
  have hso : SameOutside st1.data.dmem st2.data.dmem (StepW x 3264 (3264 + 24 * (liveB x.y t ci j / 4))) :=
    hso0.mono fun a h ↦ (hx.callFrameW hrs hfr4 (by rw [e_rdx, hcl] at h; exact h)).1
  have hsoS : SameOutside st1.data.dmem st2.data.dmem (scratchRet x.m0 x.S) :=
    hso0.mono fun a h ↦ (hx.callFrameW hrs hfr4 (by rw [e_rdx, hcl] at h; exact h)).2
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2
  let g2 := gC σP [(.rax, 42), (.rdx, 43)] [] env st2.data
  have hkeep : KeepCtx g g2 := keep_gC (by simp [σP]) (by simp)
  have hC2 : BlockCtx x g2 ci j := hC'.congr hkeep
  have h22 : tk g2 = t := by simp only [tk, hkeep 22 (by decide)]; rfl
  have hin2 : ∀ p, x.y.inputs p → st2.data.dmem.get? p = x.m0.dmem.get? p := fun p hp ↦
    (hso p fun h ↦ hx.stepW_in (by omega) h hp).trans (hin1 p hp)
  have hr2 : x.y.ReadsAt st2.data.dmem := hx.reads hin2
  have e40 : g2 40 = g 40 := gC_var (by decide) rfl
  have e41 : g2 41 = g 41 := gC_var (by decide) rfl
  have e42 : g2 42 = stage4 x := by
    show gC σP [(.rax, 42), (.rdx, 43)] [] env st2.data 42 = _
    rw [gC_res (r := .rax) rfl]; exact hrax.trans e_rdx
  have e43 : g2 43 = BitVec.ofNat 64 (liveB x.y t ci j / 4) := by
    show gC σP [(.rax, 42), (.rdx, 43)] [] env st2.data 43 = _
    rw [gC_res (r := .rdx) rfl]
    show reg st2.data .rdx = _
    rw [← ofNat_toNat' (reg st2.data .rdx), hrdx', hcl]
  have e44 : g2 44 = BitVec.ofNat 64 (liveB x.y t ci j) := (gC_some (by decide) rfl).trans hlv0
  have e46 : g2 46 = BitVec.ofNat 64 (blkOf x.y t j).rows := (gC_some (by decide) rfl).trans (blkRows_eval rfl hC' hr)
  refine ⟨hso.mono fun a h ↦ stepW_call rfl h17 (List.mem_singleton_self _)
      (stepW_mono h le_rfl (by omega)),
    Kept.toRel hk2, hsv.1, fresh2_none (by decide), fun q hq ↦ blockAl_ok rfl hC2 hr2 q hq,
    fun q hq ↦ absurd hq List.not_mem_nil, ?_⟩
  show Pp1 x g2 st2.data
  unfold Pp1
  rw [h22]
  refine ⟨ci, j, ⟨hC2, (hx.stackKeep hsoS hk2 hrt1c).1,
    hdf2, hx.lvAt_stepW (by omega) hlv1 hso, ?_, ?_, ?_⟩, ⟨e40.trans f40, e41.trans f41, e44, e46⟩, e42, e43⟩
  · exact hx.slots_stepW (o := 15552) h1' hso (by right; omega) (by rw [size_lvsB]; omega)
  · show SlotsAt _ (off x.fb 3264) _
    rw [← e_rdx]
    refine slotsAt_products (cur := (lvsB x.y t ci j).extract 0 (liveB x.y t ci j)) (out := s4B x t ci j)
      (by rw [hsz]; exact written_live hx.filled hj) (by rw [e_rdx]; exact h4')
      hk2 hes (W := scratch st1.data x.S') (by rw [hsz, ← hcl]; exact hso0) fun i hi hs ↦ ?_
    rw [e_rdx] at hs
    rw [size_s4B] at hi
    have := Nat.div_le_div_right (c := 4) hlen
    have hb := (hx.frameByte (i := 3264 + i) (by omega)).1
    have hc := (hx.calleeOut hrs hs).1
    have e : (x.fb - x.lo).toNat = x.fb.toNat - x.lo.toNat := by
      have := hx.fb_toNat; have := hx.lo_toNat; have := hx.big
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    have := hx.fb_toNat; have := hx.lo_toNat; have := hx.big; have := hx.rsp_toNat
    rw [e, inRange_iff (by omega), offA, hb] at hc
    omega
  · exact hx.slots_stepW (o := 192) h16' hso (by left; rw [size_s16B]; omega) (by rw [size_s16B]; omega)


omit [Host] in
theorem ro_prod2 : ∀ r < prod2.rs.length, r ∉ prod2.ro → r = 0 := by decide

/-- **After the products of four**: the products of sixteen, then `prod2`, or a stop entry. -/
theorem prod1_step (hp : Placed code k) (hx : Ok x) (hps : ProductsIntoSpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH prod1 (Pp1 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH prod2 (Pp2 x) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st') st := by
  obtain ⟨ci, j, ⟨hC, hrt, hdf, hlv, h1, h4, h16⟩, ⟨f40, f41, f44, f46⟩, f42, f43⟩ := hA.p
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have h17 := g17_of hA
  have hsr := stops_rsp
  simp only [Bool.and_eq_true, beq_iff_eq] at hsr
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wProd1 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (hx.stopLeaf hp hA rfl hm hsr.1.1.1.1.2 (by decide) hpc).mono fun _ h ↦ .inr h,
     fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := prod1.envAt k g st.data
  have hf : fsz = 64752 := rfl
  have hC' := hC
  obtain ⟨-, ⟨ht1, ht2, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, hci⟩, -, ⟨hgrp, -, -, -⟩, ⟨hj, -, -, -⟩⟩ := hC
  set t := (g 22).toNat with ht
  have hlen := lenOf_le x.y t
  have hlive : liveB x.y t ci j ≤ lenOf x.y t := liveB_le
  have hlen' := lenOf_le x.y (tk g)
  have hlive' : liveB x.y (tk g) ci j ≤ lenOf x.y (tk g) := liveB_le
  have hbp1 := hx.bpLow hA rfl hm low_wProd1_S1 ⟨hC', hrt, hdf, hlv, h1, h4, h16⟩
    (by rw [size_lvsB]; exact hlen) (by rw [size_p4B]; exact Nat.div_le_div_right hlen)
    (by rw [size_s16B]; exact Nat.div_le_div_right hlen)
  obtain ⟨-, hrt1, hdf1, hlv1, h1', h4', h16'⟩ := hbp1
  obtain ⟨-, hk1', hin1, hr1⟩ := hx.leaf hA (.inl rfl) rfl hm (writes_call e_prod1_prod2)
  have hk1 : KeptRel (rtRel x.σ0.own) x.m0.dmem st1.data.dmem := hA.kept.trans hk1'
  have ha := prod_args
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨⟨⟨⟨_, hrsp⟩, hrdi⟩, hrsi⟩, hrdx⟩, hrcx⟩ := ha
  have hrs : rspOf st1.data = x.fb := by
    rw [rsp_leaf (o := 0) rfl hm hrsp, h17]; exact BitVec.add_zero _
  have hrt1c := hrt1
  obtain ⟨σ, hrtσ, -, -, hown, -, -⟩ := hrt1
  let cur := vals ((p4B x.y t ci j).extract 0 (liveB x.y t ci j / 4))
  have hsz : ((p4B x.y t ci j).extract 0 (liveB x.y t ci j / 4)).size = liveB x.y t ci j / 4 := by
    rw [Array.size_extract, size_p4B]; have := Nat.div_le_div_right (c := 4) hlive; omega
  have hcl : cur.length = liveB x.y t ci j / 4 := by
    show (vals _).length = _
    simp only [vals, List.length_map, Array.length_toList, hsz]
  have e_rdi : reg st1.data .rdi = off x.fb 3264 := (var_leaf hm hrdi).trans f42
  have e_rsi : reg st1.data .rsi = BitVec.ofNat 64 (liveB x.y t ci j / 4) := (var_leaf hm hrsi).trans f43
  have e_rdx : reg st1.data .rdx = off x.fb 192 := by
    rw [show reg st1.data .rdx = _ from ptr_leaf (o := 192) rfl hm hrdx, h17]
  have e_rcx : reg st1.data .rcx = BitVec.ofNat 64 (liveB x.y t ci j / 4 / 4) := by
    show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ hrcx]
    show BinOp.apply .shr .W64 (g 44) (BitVec.ofNat 64 4) = _
    rw [f44, shr_ofNat (by omega) (by decide), Nat.div_div_eq_div_mul]
  have hfr1 : 3264 + 24 * (liveB x.y t ci j / 4) < fsz + 8 := by omega
  have hfr4 : 192 + 24 * (liveB x.y t ci j / 4 / 4) < fsz + 8 := by omega
  have hpre : ProductsIntoPre x.S' cur st1.data := by
    refine ⟨hdf1, (hx.rtPreF hrs hk1 hrtσ hown).1, ?_, by rw [e_rsi, hcl, toNat_ofNat_lt (by omega)], ?_,
      by rw [e_rcx, hcl, toNat_ofNat_lt (by omega)], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e_rdi, e_rdx, hcl]; exact hx.prodRodata hrs hr1 hfr1 hfr4
    · rw [e_rdi]
      exact esAt_vals (SlotsAt.extract0 h4' (n := liveB x.y t ci j / 4)
        (by rw [size_p4B]; exact Nat.div_le_div_right hlive)) (by rw [hsz]; exact (written_p4 hx.filled hj).extract le_rfl)
    · rw [e_rdx, hcl]
      exact fun i hi ↦ hx.stackKept hk1 ((hx.framePart (o := 192) (n := 24 * (liveB x.y t ci j / 4 / 4))
        (by omega)).2.2 i hi)
    · rw [e_rdi, hcl]; exact hx.offStackF hrs (by decide) hfr1
    · rw [e_rdx, hcl]; exact hx.offStackF hrs (by decide) hfr4
    · rw [e_rdi, e_rdx, hcl]
      have hnw := hx.frameNoWrap
      unfold NoWrap at hnw
      unfold Apart
      rw [toNat_off (by omega), toNat_off (by omega)]
      omega
    · rw [e_rdi, e_rdx, hcl]; exact hx.gotMemcpyF (hx.rtPreF hrs hk1 hrtσ hown) hfr1 hfr4
    · rw [hcl]; omega
  refine (frameCall hA rfl rfl rfl (hx.blockMap hA rfl rfl hC') hm hpc (hps cur) hpre rfl
      (σ := []) (res := []) (p := 12) (clim := [(0, 192, 3264)])
      e_prod1_prod2 (by decide) rfl rfl fun st2 hpost ↦ ?_).mono
    fun st2 h ↦ h.imp (fun h ↦ ⟨_, h, keep_gC (by simp) (by simp)⟩) id
  obtain ⟨hdf2, -, -, hes, hso0, hsv⟩ := hpost
  have hso : SameOutside st1.data.dmem st2.data.dmem (StepW x 192 (192 + 24 * (liveB x.y t ci j / 4 / 4))) :=
    hso0.mono fun a h ↦ (hx.callFrameW hrs hfr4 (by rw [e_rdx, hcl] at h; exact h)).1
  have hsoS : SameOutside st1.data.dmem st2.data.dmem (scratchRet x.m0 x.S) :=
    hso0.mono fun a h ↦ (hx.callFrameW hrs hfr4 (by rw [e_rdx, hcl] at h; exact h)).2
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2
  have hg2 : gC [] [] [] env st2.data = g := funext fun _ ↦ gC_var rfl rfl
  have hin2 : ∀ p, x.y.inputs p → st2.data.dmem.get? p = x.m0.dmem.get? p := fun p hp ↦
    (hso p fun h ↦ hx.stepW_in (by omega) h hp).trans (hin1 p hp)
  have hr2 : x.y.ReadsAt st2.data.dmem := hx.reads hin2
  refine ⟨hso.mono fun a h ↦ stepW_call rfl h17 (List.mem_singleton_self _)
      (stepW_mono h le_rfl (by omega)),
    Kept.toRel hk2, hsv.1, fresh2_none (by decide), fun q hq ↦ by rw [hg2]; exact blockAl_ok rfl hC' hr2 q hq,
    fun q hq ↦ absurd hq List.not_mem_nil, ?_⟩
  show Pp2 x (gC [] [] [] env st2.data) st2.data
  rw [hg2]
  refine ⟨ci, j, ⟨hC', (hx.stackKeep hsoS hk2 hrt1c).1, hdf2, hx.lvAt_stepW (by omega) hlv1 hso, ?_, ?_, ?_⟩,
    ⟨f40, f41, f44, f46⟩⟩
  · exact hx.slots_stepW (o := 15552) h1' hso (by right; omega) (by rw [size_lvsB]; omega)
  · exact hx.slots_stepW (o := 3264) h4' hso (by right; omega) (by rw [size_p4B]; omega)
  · show SlotsAt _ (off x.fb 192) _
    rw [← e_rdx]
    refine slotsAt_products (cur := (p4B x.y t ci j).extract 0 (liveB x.y t ci j / 4)) (out := s16B x t ci j)
      (by rw [hsz]; exact (written_p4 hx.filled hj).extract le_rfl) (by rw [e_rdx]; exact h16')
      hk2 hes (W := scratch st1.data x.S') (by rw [hsz, ← hcl]; exact hso0) fun i hi hs ↦ ?_
    rw [e_rdx] at hs
    rw [size_s16B] at hi
    have := Nat.div_le_div_right (c := 16) hlen
    have hb := (hx.frameByte (i := 192 + i) (by omega)).1
    have hc := (hx.calleeOut hrs hs).1
    have e : (x.fb - x.lo).toNat = x.fb.toNat - x.lo.toNat := by
      have := hx.fb_toNat; have := hx.lo_toNat; have := hx.big
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    have := hx.fb_toNat; have := hx.lo_toNat; have := hx.big; have := hx.rsp_toNat
    rw [e, inRange_iff (by omega), offA, hb] at hc
    omega

end

end

end ProverX64V3Clmul.Pool.Leaves
