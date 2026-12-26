module

public import ProverX64V3Clmul.Pool.Leaves.Copies
public import ProverX64V3Clmul.Pool.Leaves.NtLoop

/-!
# `build_leaves`' trampoline: a block's copies, their calls

- `Ok.memcpyCall`: `memcpy` of `n` output bytes from the frame, called from the frame's base
  between block cuts (`MemcpySpec`);
- `Ok.copyHead`: copy `l`'s head, `memcpy` of `cH` bytes, then a cut after it with `Pmh`;
- `ones16_side`: the side checked (`Pside`), or a panic;
- `side_step`: the leaves' head copied (`m1`, `Pmh 0`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Lin ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Model.Bus.Leaves (Levels Stages LeafBlock)
open ProverAsm.Witness.X64.Tramp (Copied toNat_add_ofNat_of eq_add_of_inRange)
open LeanVM.Parameters (E)

public section

theorem stackOk_zero {m : MachineData} {S : Nat} (h : StackOk m S) : StackOk m 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.zero_le _, h2, fun i hi ↦ ?_⟩
  have := h3 (S + i) (by omega)
  rw [show rspOf m - BitVec.ofNat 64 0 = rspOf m from BitVec.sub_zero _]
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this

section
variable [Kraken.Labels] {x : Ctx}

/-- `PCb` under ghosts that keep the context and the products'. -/
theorem PCb.congr {l c ci j : Nat} {g g' : Nat → BitVec 64} {d : MachineData} (h : PCb x l c ci j g d)
    (hk : KeepCtx g g') (hp : ∀ q ∈ [40, 41, 44, 46], g' q = g q) : PCb x l c ci j g' d := by
  have h22 : tk g' = tk g := by simp only [tk, hk 22 (by decide)]
  obtain ⟨hC, hrt, hdf, hlc, h1, h4, h16, ⟨f40, f41, f44, f46⟩, hs⟩ := h
  unfold PCb
  rw [h22]
  exact ⟨hC.congr hk, hrt, hdf, hlc, h1, h4, h16,
    ⟨(hp 40 (by simp)).trans f40, (hp 41 (by simp)).trans f41, (hp 44 (by simp)).trans f44,
      (hp 46 (by simp)).trans f46⟩, hs⟩

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- An output byte is data memory wherever the entry's memory is kept. -/
theorem Ok.outKept (hx : Ok x) {d : DataMem} (hk : KeptRel (rtRel x.σ0.own) x.m0.dmem d) {p : BitVec 64}
    (ho : x.y.Out p) :
    (d.get? p).isSome := by
  have hu := hx.outMapped ho
  unfold Unm at hu
  exact hk.getRt (hx.offRt p (.inl (.inr ho))).1 (by
    cases h : x.m0.dmem.get? p
    · rw [h] at hu; exact absurd rfl hu
    · rfl)

/-- **A copy cut's bound**: the block's side below `3`. -/
theorem ccut_bounds {c : Cut2} (hrs : c.rs = rsB) (hbd : c.bounds = [(sideS, 3)]) {g : Nat → BitVec 64}
    {d : MachineData} {ci j : Nat} (hC : BlockCtx x g ci j) (hr : x.y.ReadsAt d.dmem)
    (hs : (blkOf x.y (tk g) j).side < 3) :
    ∀ q ∈ c.bounds, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  rw [hbd]
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  rw [side_eval hrs hC hr, toNat_ofNat_lt (Nat.lt_trans hs (by decide))]
  exact hs

/-- **A leaf below the stages keeps a copy's facts.** -/
theorem Ok.pcbLow (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out H c P g st (rtRel x.σ0.own)) (hr0 : c.rs[0]? = some (17, fsz + 8)) {S : SState}
      {d' : MachineData}
    (hm : Match (c.envAt k g st.data) S d') (hw : writesWithin S limW = true) {l c' ci j : Nat} (hl : l < 3)
    (h : PCb x l c' ci j g st.data) (hc : c' ≤ cN x.y (tk g) l) : PCb x l c' ci j g d' := by
  obtain ⟨hs, hk⟩ := hx.lowWrites hA hr0 hm hw
  have := hx.pcbStep h hl (n := 0) (d' := d') (fun i hi ↦ absurd hi (Nat.not_lt_zero _))
    (hs.mono fun _ h ↦ .inr (.inl h)) hk hm.df (by omega)
  rwa [Nat.add_zero] at this

/-- **`memcpy` of output bytes from the frame**, called from the frame's base between block cuts:
the `n` bytes at `D` those at the frame's offset `o`, memory written only there and on the outer
stack, the callee-saved registers kept; then `B`, or a stop entry. -/
theorem Ok.memcpyCall (hx : Ok x) (hms : MemcpySpec x.S') {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st (rtRel x.σ0.own)) (hArs : A.rs = rsB) (hAl : A.labels = labsAt)
    (hAd : A.dirty = [(0, 0, fsz)]) (hAb : A.born = []) {ci j : Nat} (hC : BlockCtx x g ci j)
    (hrt : Rt x st1.data) (hdf : st1.data.df = false) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [] A B 12 S limF [] [] = true) (hBrs : B.rs = rsB) (hBd : B.dirty = [(0, 0, fsz)])
    {D : BitVec 64} {o n : Nat} (hrdi : reg st1.data .rdi = D) (hrsi : reg st1.data .rsi = off x.fb o)
    (hrdx : (reg st1.data .rdx).toNat = n) (hon : o + n ≤ fsz)
    (hDo : ∀ i < n, x.y.Out (D + BitVec.ofNat 64 i)) (hDnw : NoWrap D n) (hap : Apart D n (off x.fb o) n)
    (hapR : Apart D n x.fb 8)
    (hB : ∀ st2 : MachineState, Copied st1.data.dmem st2.data.dmem D (off x.fb o) n →
      SameOutside st1.data.dmem st2.data.dmem (fun p ↦ InRange D n p ∨ CopyW x p) →
      Kept st1.data.dmem st2.data.dmem →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → st2.data.df = false →
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st2.data) =
        (B.envAt k (gOf σ (A.envAt k g st.data)) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st2.data)).toNat < q.2) ∧
      P' (gOf σ (A.envAt k g st.data)) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k x.m0 fsz x.Out NoH B P' (gOf σ (A.envAt k g st.data)) st2 (rtRel x.σ0.own) ∨ AtStop st2) st1 := by
  have h17 := g17_of hA
  have hrs : rspOf st1.data = x.fb := by
    rw [rsp_leaf (o := 0) (by rw [hArs]; rfl) hm hrsp, h17]; exact BitVec.add_zero _
  have hk1 : KeptRel (rtRel x.σ0.own) x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨σr, hrtσ, -, -, hown, -, -⟩ := hrt
  have hstk : StackOk st1.data x.S' := (hx.rtPreF hrs hk1 hrtσ hown).1
  obtain ⟨hfnw, -, hfs⟩ := hx.framePart (o := o) (n := n) hon
  have hfm : Mapped st1.data.dmem (off x.fb o) n := fun i hi ↦ hx.stackKept hk1 (hfs i hi)
  have hmapD : Mapped st1.data.dmem D n := fun i hi ↦ hx.outKept hk1 (hDo i hi)
  have hpre : MemcpyPre st1.data := by
    unfold MemcpyPre
    simp only [hrdi, hrsi, hrdx, hrs]
    exact ⟨stackOk_zero hstk, hmapD, hfm, hDnw, hfnw, hap, hapR⟩
  refine (frameCall hA (by rw [hArs]; rfl) hAd hAb (hx.blockMap hA hArs hAl hC) hm hpc
      (Pc := fun m ↦ MemcpyPre m ∧ StackOk m x.S' ∧ m.df = false)
      (Qc := fun m m' ↦ UpToScratch x.S' MemcpyPost m m' ∧ m'.df = false) (Stp := AtStop)
      (fun m hPm ↦ (hms m hPm).mono fun _ h ↦ .inl h) ⟨hpre, hstk, hdf⟩ hi hok
      (fun q hq ↦ absurd hq List.not_mem_nil) (by rw [hBrs]; rfl) hBd fun st2 ⟨hpost, hdf2⟩ ↦ ?_).mono
    fun st2 h ↦ by rwa [gC_nil] at h
  have hsrc : Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat := by
    rw [hrsi, hrdx]; exact hfm
  have hsc : ∀ i < (reg st1.data .rdx).toNat,
      ¬ scratch st1.data x.S' (reg st1.data .rdi + BitVec.ofNat 64 i) := by
    rw [hrdi, hrdx]
    intro i hi hs
    exact hx.apart _ (hx.calleeOut hrs hs).2 (.inr (hDo i hi))
  obtain ⟨hcp, hso, hk2, hsv⟩ := Copied.of_memcpy hpost hsrc hsc
  rw [hrdi, hrsi, hrdx] at hcp
  rw [hrdi, hrdx] at hso
  have hso' : SameOutside st1.data.dmem st2.data.dmem (fun p ↦ InRange D n p ∨ CopyW x p) :=
    hso.mono fun p h ↦ h.imp_right fun h ↦ .inr (hx.calleeOut hrs h).1
  obtain ⟨hal, hbd, hP⟩ := hB st2 hcp hso' hk2 hsv hdf2
  rw [gC_nil]
  refine ⟨hso.mono fun p h ↦ ?_, Kept.toRel hk2, hsv, fresh2_none (by rw [hBrs]; decide), hal, hbd, hP⟩
  rcases h with h | h
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
    exact .inr (.inl (.inr (.inr (hDo i hi))))
  · exact .inr (.inl (.inl (hx.calleeOut hrs h).1))

/-- The inputs after a copy's part, as at the entry. -/
theorem Ok.inputs_copy (hx : Ok x) {d1 d2 : DataMem} {D : BitVec 64} {n : Nat}
    (hin : ∀ p, x.y.inputs p → d1.get? p = x.m0.dmem.get? p)
    (hDo : ∀ i < n, x.y.Out (D + BitVec.ofNat 64 i))
    (hso : SameOutside d1 d2 (fun p ↦ InRange D n p ∨ CopyW x p)) :
    ∀ p, x.y.inputs p → d2.get? p = x.m0.dmem.get? p := fun p hp ↦ by
  refine (hso p fun h ↦ ?_).trans (hin p hp)
  rcases h with h | h
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
    exact hx.inv.2.2.2.1 _ (hDo i hi) hp
  · exact (hx.inputOff hp).2.1 (hx.copyW_ret h)

/-- **Copy `l`'s head**: `memcpy` of its `cH` bytes from the stage, then `B` with `Pmh`, or a stop
entry. -/
theorem Ok.copyHead (hx : Ok x) (hms : MemcpySpec x.S') {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st (rtRel x.σ0.own)) (hArs : A.rs = rsB) (hAl : A.labels = labsAt)
    (hAd : A.dirty = [(0, 0, fsz)]) (hAb : A.born = []) {l ci j : Nat} (hl : l < 3)
    (h0 : PCb x l 0 ci j g st1.data) (hin : ∀ p, x.y.inputs p → st1.data.dmem.get? p = x.m0.dmem.get? p)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [] A B 12 S limF [] [] = true) (hBrs : B.rs = rsB) (hBd : B.dirty = [(0, 0, fsz)])
    (hBal : B.aliases = blockAl) (hBbd : B.bounds = [(sideS, 3)])
    (hrdi : reg st1.data .rdi = cDst x.y (tk g) ci j l) (hrsi : reg st1.data .rsi = off x.fb (cSo l))
    (hrdx : (reg st1.data .rdx).toNat = cH x.y (tk g) ci j l) {gd gh gr gb : Nat}
    (hG : CopyG x l gd gh gr gb (tk g) ci j (gOf σ (A.envAt k g st.data)))
    (hkeep : KeepCtx g (gOf σ (A.envAt k g st.data)))
    (hpg : ∀ q ∈ [40, 41, 44, 46], gOf σ (A.envAt k g st.data) q = g q) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH B (Pmh x l gd gh gr gb) g' st2 (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st2)
        st1 := by
  obtain ⟨hC, hrt, hdf, -, -, -, -, -, hs⟩ := id h0
  have hcN : cH x.y (tk g) ci j l ≤ cN x.y (tk g) l := Nat.min_le_left _ _
  obtain ⟨h8, hnw, hout⟩ := hx.dstOut hC hs hl
  unfold NoWrap at hnw
  obtain ⟨h192, hso⟩ := cSo_fit l (y := x.y) (t := tk g)
  obtain ⟨hap, hapR⟩ := hx.dstApart hC hs hl (c := 0) (n := cH x.y (tk g) ci j l) (by omega) rfl
  rw [BitVec.add_zero, BitVec.add_zero] at hap
  rw [BitVec.add_zero] at hapR
  have h22 : tk (gOf σ (A.envAt k g st.data)) = tk g := by simp only [tk, hkeep 22 (by decide)]
  refine (hx.memcpyCall hms hA hArs hAl hAd hAb hC hrt hdf hm hpc hi hrsp hok hBrs hBd hrdi hrsi hrdx
      (by omega) (fun i hi ↦ hout i (by omega)) (by unfold NoWrap; omega) hap hapR
      fun st2 hcp hso2 hk2 _ hdf2 ↦ ?_).mono fun st2 h ↦ h.imp_left fun h ↦ ⟨_, h, hkeep⟩
  have hin2 := hx.inputs_copy hin (fun i hi ↦ hout i (by omega)) hso2
  have hr2 : x.y.ReadsAt st2.data.dmem := hx.reads hin2
  have hC2 : BlockCtx x (gOf σ (A.envAt k g st.data)) ci j := hC.congr hkeep
  have hs2 : (blkOf x.y (tk (gOf σ (A.envAt k g st.data))) j).side < 3 := by rw [h22]; exact hs
  refine ⟨by rw [hBal]; exact blockAl_ok hBrs hC2 hr2, ccut_bounds hBrs hBbd hC2 hr2 hs2, ?_⟩
  have hp := hx.pcbStep h0 hl (c := 0) (n := cH x.y (tk g) ci j l) (d' := st2.data)
    (by rw [BitVec.add_zero, BitVec.add_zero]; exact hcp)
    (by rw [BitVec.add_zero]; exact hso2) hk2 (hdf2.trans hdf.symm) (by omega)
  rw [Nat.zero_add] at hp
  refine ⟨ci, j, ?_, by rw [h22]; exact hG⟩
  rw [h22]
  exact hp.congr hkeep hpg

/-! ## The leaves' copy's head -/

/-- The block's offset, and its side and offset below `2 ^ 64`. -/
theorem offS_eval {c : Cut2} (hrs : c.rs = rsB) {g : Nat → BitVec 64} {d : MachineData} {ci j : Nat}
    (hC : BlockCtx x g ci j) (hr : x.y.ReadsAt d.dmem) :
    offS.eval (c.envAt k g d) = BitVec.ofNat 64 (blkOf x.y (g 22).toNat j).offset ∧
      (blkOf x.y (g 22).toNat j).side < 2 ^ 64 ∧ (blkOf x.y (g 22).toNat j).offset < 2 ^ 64 := by
  obtain ⟨-, -, -, -, ⟨hgrp, -, -, -⟩, ⟨hj, -, f85, -⟩⟩ := hC
  have hgl := grpOf_eq hgrp
  have hb := (R.group hr hgrp).2.2.2 j (by rw [← hgl]; exact hj)
  have e : blkOf x.y (g 22).toNat j = x.y.groups[(task x.y (g 22).toNat).1][j]'(by rw [← hgl]; exact hj) := by
    rw [blkOf_eq hj]; exact List.getElem_of_eq hgl _
  rw [e]
  refine ⟨load_usize ?_, hb.2.1.1, hb.2.2.1.1⟩
  rw [base_of (by rw [hrs]; rfl : c.rs[11]? = some (85, 32)), f85]
  have := hb.2.2.1
  show UsizeAt _ (off (off _ _) 8) _
  rw [off_off, show 88 * j + 24 + 8 = 88 * j + 32 by omega, ← off_off]
  exact this

/-- Level `l`'s buffer of side `s`, from the level pointers' table. -/
theorem baseS_eval {env : Env} {S : Sym} {l s o : Nat} (hS : S.eval env = BitVec.ofNat 64 s) (hs : s < 3)
    (hl : l < 3) (ho : o = 24 * l) (h9 : env.base 9 = x.y.pv) (hr : x.y.ReadsAt env.mem0) :
    (baseS S o).eval env = x.y.bases l s := by
  have e : (baseS S o).eval env = (Sym.load 9 (24 * l + 8 * s) 8).eval env := by
    show env.load 9 (o + (BinOp.apply .mul .W64 (S.eval env) (BitVec.ofNat 64 8)).toNat) 8 =
      env.load 9 (24 * l + 8 * s) 8
    rw [hS, mul_ofNat, toNat_ofNat_lt (by omega), ho, Nat.mul_comm s]
  rw [e, load_usize (by rw [h9]; exact R.bases hr hl hs), ofNat_toNat']

theorem m24'_eval {env : Env} {S : Sym} {a : Nat} (h : S.eval env = BitVec.ofNat 64 a) :
    (m24' S).eval env = BitVec.ofNat 64 (24 * a) := by
  show BinOp.apply .mul .W64 (BinOp.apply .add .W64 (S.eval env)
    (BinOp.apply .mul .W64 (S.eval env) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) = _
  rw [h, m24_eval]

theorem m24var_eval {env : Env} {S : Sym} {a : Nat} (h : S.eval env = BitVec.ofNat 64 a) :
    (m24 S).eval env = BitVec.ofNat 64 (24 * a) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (S.eval env) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (S.eval env) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [h, mul_ofNat, mul_ofNat, add_ofNat]
  congr 1
  ring

/-- **The side checked**: after the paddings, the side below `3`, or a panic. -/
theorem ones16_side (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH ones16 (Po16 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH side (Pside x) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st') st := by
  obtain ⟨ci, j, hbp, ⟨f40, f41, f44, f46⟩⟩ := hA.p
  have hC := hbp.1
  have hsr := stops_rsp
  simp only [Bool.and_eq_true, beq_iff_eq] at hsr
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have hlen := lenOf_le x.y (tk g)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wOnes16 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (hx.stopLeaf hp hA rfl hm hsr.1.1.1.2 (by decide) hpc).mono fun _ h ↦ .inr h,
     fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := ones16.envAt k g st.data
  obtain ⟨-, hside, -⟩ := offS_eval (c := ones16) rfl hC hr (d := st.data) (k := k)
  have hs3 : (blkOf x.y (tk g) j).side < 3 := by
    have h1 : SBool.eval env (SBool.and (SBool.cmp .ult .W64 sideS (.lit 2)).not
        (SBool.cmp .eq .W64 sideS (.lit 2)).not) = false := hc.1
    change (!CmpOp.apply .ult .W64 (sideS.eval env) (BitVec.ofNat 64 2) &&
      !CmpOp.apply .eq .W64 (sideS.eval env) (BitVec.ofNat 64 2)) = false at h1
    rw [side_eval rfl hC hr, ult_ofNat' hside (by decide), eq_ofNat' hside (by decide)] at h1
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at h1
    show (blkOf x.y (g 22).toNat j).side < 3
    omega
  let σ := σS
  have hkeep : KeepCtx g (gOf σ env) := keep_gOf (env := env) (by decide)
  have hpg : ∀ q ∈ [40, 41, 44, 46], gOf σ env q = g q := fun q hq ↦
    gOf_var (lookup_none_of (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide))
  have hbp1 := hx.bpLow hA rfl hm low_wOnes16_S1 hbp (by rw [size_lvsB]; exact hlen)
    (by rw [size_f4B]; exact Nat.div_le_div_right hlen) (by rw [size_f16B]; exact Nat.div_le_div_right hlen)
  have hr1 := (hx.leaf hA (.inl rfl) rfl hm (writes_edge e_ones16_side)).2.2.2
  have hC2 : BlockCtx x (gOf σ env) ci j := hC.congr hkeep
  have h22 : tk (gOf σ env) = tk g := by simp only [tk, hkeep 22 (by decide)]
  have e50 : gOf σ env 50 = BitVec.ofNat 64 (blkOf x.y (tk g) j).side := by
    rw [gOf_some rfl]; exact side_eval rfl hC hr
  have e51 : gOf σ env 51 = BitVec.ofNat 64 (blkOf x.y (tk g) j).offset := by
    rw [gOf_some rfl]; exact (offS_eval rfl hC hr).1
  refine .done _ (.inl ⟨gOf σ env, frameEdge (B := side) (σ := σ) (p := 12) (P' := Pside x) hA rfl
    (fun q hq ↦ by simp only [ones16, bcut, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
    e_ones16_side rfl rfl (fresh2_none (by decide)) (blockAl_ok rfl hC2 hr1) ?_ ?_, hkeep⟩)
  · intro q hq
    simp only [side, ccut, bcut, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [side_eval rfl hC2 hr1, hkeep 22 (by decide), toNat_ofNat_lt (Nat.lt_trans hs3 (by decide))]
      exact hs3
    · show (gOf σ env 50).toNat < 3
      rw [e50, toNat_ofNat_lt (Nat.lt_trans hs3 (by decide))]; exact hs3
  · obtain ⟨-, hrt1, hdf1, hlv1, h1', h4', h16'⟩ := hbp1
    show Pside x (gOf σ env) st1.data
    unfold Pside
    rw [h22]
    refine ⟨ci, j, ?_, e50, e51⟩
    have hpcb : PCb x 0 0 ci j g st1.data :=
      ⟨hC, hrt1, hdf1, LvCopy.start hlv1 _ _, h1', h4', h16', ⟨f40, f41, f44, f46⟩, hs3⟩
    have := hpcb.congr hkeep hpg
    unfold PCb at this
    rwa [h22] at this

/-- The leaves' destination, as the code forms it. -/
theorem dst1_eval {c : Cut2} (hrs : c.rs = rsB) {g : Nat → BitVec 64} {d : MachineData} {ci j : Nat}
    (hC : BlockCtx x g ci j) (hr : x.y.ReadsAt d.dmem) (hs : (blkOf x.y (tk g) j).side < 3)
    (f50 : g 50 = BitVec.ofNat 64 (blkOf x.y (tk g) j).side)
    (f51 : g 51 = BitVec.ofNat 64 (blkOf x.y (tk g) j).offset) :
    dst1S.eval (c.envAt k g d) = cDst x.y (tk g) ci j 0 ∧
      (baseS (.var 50) 0).eval (c.envAt k g d) = x.y.bases 0 (blkOf x.y (tk g) j).side ∧
      (Sym.bin .add .W64 (.var 29) (.var 51)).eval (c.envAt k g d) = BitVec.ofNat 64 (posB x.y (tk g) ci j) := by
  obtain ⟨-, -, ⟨-, -, -, -, -, f27, -, -, f29, -⟩, -, -, -⟩ := hC
  have hb := baseS_eval (x := x) (env := c.envAt k g d) (S := .var 50) (l := 0) (o := 0) f50 hs (by decide) rfl
    ((base_of (by rw [hrs]; rfl : c.rs[9]? = some (27, 72))).trans f27) hr
  have hp : (Sym.bin .add .W64 (.var 29) (.var 51)).eval (c.envAt k g d) = BitVec.ofNat 64 (posB x.y (tk g) ci j) := by
    show BinOp.apply .add .W64 (g 29) (g 51) = _
    rw [f29, f51, add_ofNat, posB, Nat.add_comm]
  refine ⟨?_, hb, hp⟩
  show BinOp.apply .add .W64 ((baseS (.var 50) 0).eval _) ((m24' (.bin .add .W64 (.var 29) (.var 51))).eval _) = _
  rw [hb, m24'_eval hp, add_apply, cDst, cPos, pow_zero, Nat.div_one]

/-- **The leaves' head**: `memcpy` of its bytes into the side's leaves, then `m1`, or a panic. -/
theorem side_step (hp : Placed code k) (hx : Ok x) (hms : MemcpySpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH side (Pside x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH m1 (Pmh x 0 53 56 54 57) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st')
        st := by
  obtain ⟨ci, j, h0, f50, f51⟩ := hA.p
  obtain ⟨hC, -, -, -, -, -, -, -, hs⟩ := id h0
  have hsr := stops_rsp
  simp only [Bool.and_eq_true, beq_iff_eq] at hsr
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have hregs := copy1_regs
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hregs
  obtain ⟨hrsp, hrdi, hrsi, hrdx, hrbx, hr12, hr14, hr15, hrbp, -⟩ := hregs
  have hlen := lenOf_le x.y (tk g)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSide ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (hx.stopLeaf hp hA rfl hm hsr.1.1.2 (by decide) hpc).mono fun _ h ↦ .inr h,
     fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := side.envAt k g st.data
  have f40 : g 40 = stage x := h0.2.2.2.2.2.2.2.1.1
  have h0' := hx.pcbLow hA rfl hm low_wSide_S1 (by decide) h0 (Nat.zero_le _)
  have hin1 := (hx.leaf hA (.inl rfl) rfl hm (writes_call e_side_m1)).2.2.1
  obtain ⟨hD, hB0, hP⟩ := dst1_eval (c := side) rfl hC hr hs f50 f51 (k := k) (d := st.data)
  obtain ⟨h8, -, -⟩ := hx.dstOut hC hs (by decide : 0 < 3)
  have h33 : g 33 = BitVec.ofNat 64 (lenOf x.y (tk g)) := hC.2.2.2.2.1.2.2.1
  have hcN : cN x.y (tk g) 0 = 24 * lenOf x.y (tk g) := by rw [cN_eq, pow_zero, Nat.div_one]
  have hn : n1S.eval env = BitVec.ofNat 64 (cN x.y (tk g) 0) := by
    rw [hcN]; exact m24var_eval (env := env) (S := .var 33) h33
  have hh : h1S.eval env = BitVec.ofNat 64 (cH x.y (tk g) ci j 0) :=
    head_eval hn (al1_eval hD h8) (by omega) (by have := toAlign_lt (cDst x.y (tk g) ci j 0).toNat; omega)
  have hcH : cH x.y (tk g) ci j 0 ≤ cN x.y (tk g) 0 := Nat.min_le_left _ _
  let σ := σOf wSide.S1 [(.rbx, 53), (.r12, 54), (.r14, 55), (.r15, 56), (.rbp, 57)]
  have hkeep : KeepCtx g (gOf σ env) := keep_gOf (env := env) (by simp [σ, σOf_fst])
  have hpg : ∀ q ∈ [40, 41, 44, 46], gOf σ env q = g q := fun q hq ↦
    gOf_var (lookup_none_of (by
      rw [σOf_fst]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide))
  refine hx.copyHead hms hA rfl rfl rfl rfl (l := 0) (by decide) h0' hin1 hm hpc rfl hrsp e_side_m1 rfl rfl rfl rfl
    ((hm.regs .rdi _ hrdi).trans hD) ((hm.regs .rsi _ hrsi).trans f40)
    (by show (st1.data.regs.get64 .rdx).toNat = _; rw [hm.regs .rdx _ hrdx, hh, toNat_ofNat_lt (by omega)]) ⟨?_, ?_, ?_, ?_, ?_⟩ hkeep hpg
  · rw [gOf_some (e := dst1S) (by simp [σOf, hrbx])]; exact hD
  · rw [gOf_some (e := h1S) (by simp [σOf, hr15, List.lookup])]; exact hh
  · rw [gOf_some (e := .bin .sub .W64 n1S h1S) (by simp [σOf, hr12, List.lookup])]
    show BinOp.apply .sub .W64 (n1S.eval env) (h1S.eval env) = _
    rw [hn, hh, sub_ofNat hcH (by omega)]
  · rw [gOf_some (e := baseS (.var 50) 0) (by simp [σOf, hrbp, List.lookup])]; exact hB0
  · rw [gOf_some (e := .bin .add .W64 (.var 29) (.var 51)) (by simp [σOf, hr14, List.lookup])]; exact hP

/-! ## A copy's loop -/

/-- A block cut's word bytes are no output bytes. -/
theorem Ok.bwordsNotOut (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rsB) (hl : c.labels = labsAt) {ci j : Nat}
    (hC : BlockCtx x g ci j) {ws : List Write} (hwd : ∀ w ∈ ws, w.off + w.n ≤ sizeAt c.toCut w.r)
    {R : BitVec 64 → Prop} (hR : ∀ p, R p → x.y.Out p) :
    ∀ w ∈ ws, ∀ i < w.n, ¬ R ((c.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) := by
  intro w hw i hiw hin
  obtain ⟨b, n, hb, hn⟩ := regions_of_sizeAt (g := g) (A := c.toCut) (j := w.r) (n := w.off + w.n)
    (hwd w hw) (by omega)
  have hbase : (c.envAt k g st.data).base w.r = b := by
    show (((c.regions g)[w.r]?).map (·.1)).getD 0 = b
    rw [hb]; rfl
  rw [hbase] at hin
  have ho := hR _ hin
  have hwn := hwd w hw
  rw [hn] at hwn
  rcases hx.blockIn hA hrs hl hC hb (i := w.off + i) (by omega) with ⟨-, rfl, hi'⟩ | ⟨rfl, hi'⟩ | hinp
  · exact hx.apart _ (hx.frameByte hi').2 (.inr ho)
  · exact (hx.gotOff hi').2 (.inr (.inr ho))
  · exact hx.inv.2.2.2.1 _ ho hinp

/-- **Copy `l`'s loop**: from its head, with `cB > 0`, the 64-byte blocks after the head copied,
then `B` with `Pmx`. -/
theorem Ok.copyLoop (hp : Placed code k) (hx : Ok x) {L : NtLoop} (hL : L.Ok) (hw : L.Walk) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st (rtRel x.σ0.own)) (hAi : A.i = L.head) (hBi : B.i = L.out)
    (hArs : A.rs = rsB) (hAl : A.labels = labsAt) (hAd : A.dirty = [(0, 0, fsz)])
    (hBrs : B.rs = A.rs) (hBro : B.ro = A.ro) (hBborn : B.born = A.born) (hBd : B.dirty = A.dirty)
    (hBl : ∀ p ∈ B.labels, A.labels.lookup p.1 = some p.2) (hBv : B.vregs = [])
    (hBw : ∀ w ∈ B.words, w ∈ A.words ∧ pureS w.v = true)
    (hBr : ∀ p ∈ B.regs, A.S.reg p.1 = some p.2 ∧ (p.1 ≠ L.cr ∧ p.1 ≠ L.clob) ∧ pureS p.2 = true)
    (hBws : ∀ w ∈ B.words, w.off + w.n ≤ sizeAt A.toCut w.r) (hBal : B.aliases = blockAl)
    (hBbd : B.bounds = [(sideS, 3)]) {l ci j gd gh gr gb gB : Nat} (hl : l < 3)
    (h0 : PCb x l (cH x.y (tk g) ci j l) ci j g st.data) (hG : CopyG x l gd gh gr gb (tk g) ci j g)
    (hB0 : g gB = BitVec.ofNat 64 (cB x.y (tk g) ci j l)) (hpos : 0 < cB x.y (tk g) ci j l)
    (hhead : NtHead L (cDst x.y (tk g) ci j l + BitVec.ofNat 64 (cH x.y (tk g) ci j l))
      (off x.fb (cSo l) + BitVec.ofNat 64 (cH x.y (tk g) ci j l)) (cB x.y (tk g) ci j l) 0 st.data) :
    Eventually (step1 Host.exe) (At2 k x.m0 fsz x.Out NoH B (Pmx x l gd gh gr gb gB) g · (rtRel x.σ0.own)) st := by
  obtain ⟨hC, -, -, -, -, -, -, -, hs⟩ := id h0
  have hcHN : cH x.y (tk g) ci j l ≤ cN x.y (tk g) l := Nat.min_le_left _ _
  have hcB : cB x.y (tk g) ci j l = (cN x.y (tk g) l - cH x.y (tk g) ci j l) -
      (cN x.y (tk g) l - cH x.y (tk g) ci j l) % 64 := rfl
  have hcN : cH x.y (tk g) ci j l + cB x.y (tk g) ci j l ≤ cN x.y (tk g) l := by omega
  obtain ⟨h8, hnw, hout⟩ := hx.dstOut hC hs hl
  unfold NoWrap at hnw
  obtain ⟨h192, hso⟩ := cSo_fit l (y := x.y) (t := tk g)
  have hfb := hx.frameNoWrap
  unfold NoWrap at hfb
  have hf : fsz = 64752 := rfl
  have hcN' := cN_eq (y := x.y) (t := tk g) (l := l)
  -- the head is the destination's alignment, the rest being at least 64 bytes
  have hhA : cH x.y (tk g) ci j l = toAlign (cDst x.y (tk g) ci j l).toNat := by
    have := toAlign_lt (cDst x.y (tk g) ci j l).toNat
    unfold cH at hcB hcHN ⊢
    omega
  have hh8 : cH x.y (tk g) ci j l % 8 = 0 := by rw [hhA]; exact toAlign_mod8 h8
  have hDh : (cDst x.y (tk g) ci j l + BitVec.ofNat 64 (cH x.y (tk g) ci j l)).toNat =
      (cDst x.y (tk g) ci j l).toNat + cH x.y (tk g) ci j l := toNat_add_ofNat_of (by omega)
  have hSh : (off x.fb (cSo l) + BitVec.ofNat 64 (cH x.y (tk g) ci j l)).toNat =
      x.fb.toNat + cSo l + cH x.y (tk g) ci j l := by
    rw [toNat_add_ofNat_of (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]
  obtain ⟨hap, -⟩ := hx.dstApart hC hs hl hcN hh8
  have hok : NtOk (cDst x.y (tk g) ci j l + BitVec.ofNat 64 (cH x.y (tk g) ci j l))
      (off x.fb (cSo l) + BitVec.ofNat 64 (cH x.y (tk g) ci j l)) (cB x.y (tk g) ci j l) :=
    ⟨by rw [hDh, hhA]; exact toAlign_add _, by rw [hcB]; omega, by unfold NoWrap; omega,
      by unfold NoWrap; omega, hap, by omega⟩
  have hin0 := hx.inputsAt hA hAd (by rw [hArs]; rfl) fun _ h ↦ h
  obtain ⟨d, pc⟩ := st
  have hpc := hA.pc
  simp only at hpc
  rw [hAi] at hpc
  subst hpc
  refine (ntLoop_spec hp hL hw hok hpos hhead).mono fun st2 ⟨hpc2, hcp, hso2, hk2, hkeep⟩ ↦ ?_
  have hso2' : SameOutside d.dmem st2.data.dmem (fun p ↦ InRange (cDst x.y (tk g) ci j l +
      BitVec.ofNat 64 (cH x.y (tk g) ci j l)) (cB x.y (tk g) ci j l) p ∨ CopyW x p) :=
    hso2.mono fun _ h ↦ .inl h
  have hp2 := hx.pcbStep h0 hl hcp hso2' hk2 hkeep.2 hcN
  have hRo : ∀ p, InRange (cDst x.y (tk g) ci j l + BitVec.ofNat 64 (cH x.y (tk g) ci j l))
      (cB x.y (tk g) ci j l) p → x.y.Out p := fun p hp' ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp'
    rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]
    exact hout _ (by omega)
  have hin2 := hx.inputs_copy hin0 (fun i hi ↦ by
    rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]; exact hout _ (by omega)) hso2'
  have hr2 : x.y.ReadsAt st2.data.dmem := hx.reads hin2
  refine At2.stayR hA (fun r ↦ r ≠ L.cr ∧ r ≠ L.clob) hBrs hBro hBborn hBd hBl hBv hBw hBr
    (by rw [hpc2, hBi]) hk2 hso2 (fun a h ↦ .inr (.inr (.inr (hRo a h))))
    (hx.bwordsNotOut hA hArs hAl hC hBws hRo) (fun r hr ↦ hkeep.1 r hr.1 hr.2)
    (by rw [hBal]; exact blockAl_ok (hBrs.trans hArs) hC hr2)
    (ccut_bounds (hBrs.trans hArs) hBbd hC hr2 hs) ⟨ci, j, hp2, hG, hB0⟩

/-! ## The leaves' loop -/

/-- The leaves' head as the loop recomputes it. -/
theorem hl1_eval {env : Env} {D B : BitVec 64} {pos len : Nat} (hD : D = B + BitVec.ofNat 64 (24 * pos))
    (h8 : D.toNat % 8 = 0) (h57 : env.vars 57 = B) (h55 : env.vars 55 = BitVec.ofNat 64 pos)
    (h33 : env.vars 33 = BitVec.ofNat 64 len) (hlen : len ≤ 2048) :
    hl1S.eval env = BitVec.ofNat 64 (min (24 * len) (toAlign D.toNat)) := by
  have hQ : (m24 (.var 55)).eval env = BitVec.ofNat 64 (24 * pos) := m24var_eval (S := .var 55) h55
  have hS : (Sym.bin .add .W64 (m24 (.var 55)) (.var 57)).eval env = B + BitVec.ofNat 64 (24 * pos) := by
    show BinOp.apply .add .W64 ((m24 (.var 55)).eval env) (env.vars 57) = _
    rw [hQ, h57, add_apply, BitVec.add_comm]
  have ha := alL_eval (SS := .bin .add .W64 (m24 (.var 55)) (.var 57)) (BS := .var 57) (QS := m24 (.var 55))
    h57 hQ hS (by rw [← hD]; exact h8)
  rw [← hD] at ha
  exact head_eval (m24var_eval (S := .var 33) h33) ha (by omega)
    (by have := toAlign_lt D.toNat; omega)

/-- **A copy's rest without a 64-byte block**: the cut after the loop straight after the head. -/
theorem Ok.midSkip (hx : Ok x) {A X : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState}
    {l gd gh gr gb gB : Nat} (hl : l < 3) (hA : At2 k x.m0 fsz x.Out NoH A (Pmh x l gd gh gr gb) g st (rtRel x.σ0.own))
    (hArs : A.rs = rsB) (hAd : A.dirty = [(0, 0, fsz)]) (hXrs : X.rs = rsB) (hXd : X.dirty = [(0, 0, fsz)])
    (hXal : X.aliases = blockAl) (hXbd : X.bounds = [(sideS, 3)]) {ci j : Nat}
    (h0 : PCb x l (cH x.y (tk g) ci j l) ci j g st.data) (hG : CopyG x l gd gh gr gb (tk g) ci j g)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) (hw : writesWithin S limW = true)
    (hrax : S.reg .rax = some (.bin .and .W64 (.var gr) (.lit mask64)))
    (hok : edgeOk2 (σOf S [(.rax, gB)]) A X 12 S limF = true) (hgB : 35 ≤ gB ∧ gB ≤ 80)
    (hne : gB ∉ [gd, gh, gr, gb, 55, 40, 41, 44, 46])
    (hc : SBool.eval (A.envAt k g st.data)
      (SBool.cmp .eq .W64 (.bin .and .W64 (.var gr) (.lit mask64)) (.lit 0)) = true)
    (hpc : st1.pc = Host.addrOf (k + X.i)) :
    At2 k x.m0 fsz x.Out NoH X (Pmx x l gd gh gr gb gB) (gOf (σOf S [(.rax, gB)]) (A.envAt k g st.data)) st1
      (rtRel x.σ0.own) := by
  obtain ⟨hC, -, -, -, -, -, -, -, hs⟩ := id h0
  obtain ⟨g53, g56, g54, g57, g55⟩ := hG
  let env := A.envAt k g st.data
  have hr0 : A.rs[0]? = some (17, fsz + 8) := by rw [hArs]; rfl
  have hcHN : cH x.y (tk g) ci j l ≤ cN x.y (tk g) l := Nat.min_le_left _ _
  have hcN' := cN_eq (y := x.y) (t := tk g) (l := l)
  have hlen := lenOf_le x.y (tk g)
  have hrl : cN x.y (tk g) l - cH x.y (tk g) ci j l < 2 ^ 64 := by
    have : lenOf x.y (tk g) / 4 ^ l ≤ lenOf x.y (tk g) := Nat.div_le_self _ _
    omega
  have hB : cB x.y (tk g) ci j l = 0 := by
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g gr) (BitVec.ofNat 64 mask64)) (BitVec.ofNat 64 0) = true at hc
    rw [g54, and64_ofNat hrl, eq_ofNat' (by omega) (by decide)] at hc
    simp only [decide_eq_true_eq] at hc
    exact hc
  let σ := σOf S [(.rax, gB)]
  have hkeep : KeepCtx g (gOf σ env) := keep_gOf (env := env) (by rw [σOf_fst]; simpa using hgB)
  have hov : ∀ q, q ≠ gB → gOf σ env q = g q := fun q hq ↦
    gOf_var (lookup_none_of (by rw [σOf_fst]; simpa using hq))
  have hne' : ∀ q ∈ [gd, gh, gr, gb, 55, 40, 41, 44, 46], q ≠ gB := fun q hq he ↦ hne (he ▸ hq)
  have eB : gOf σ env gB = BitVec.ofNat 64 (cB x.y (tk g) ci j l) := by
    rw [gOf_some (e := .bin .and .W64 (.var gr) (.lit mask64))
      (by show List.lookup gB (σOf S [(.rax, gB)]) = _; simp [σOf, hrax])]
    show BinOp.apply .and .W64 (g gr) (BitVec.ofNat 64 mask64) = _
    rw [g54, and64_ofNat hrl]; rfl
  have h0' := hx.pcbLow hA hr0 hm hw hl h0 hcHN
  have hr1 := (hx.leaf hA (.inl hAd) hr0 hm (writes_edge hok)).2.2.2
  have hC2 : BlockCtx x (gOf σ env) ci j := hC.congr hkeep
  have h22 : tk (gOf σ env) = tk g := by simp only [tk, hkeep 22 (by decide)]
  have hs2 : (blkOf x.y (tk (gOf σ env)) j).side < 3 := by rw [h22]; exact hs
  refine frameEdge (B := X) (σ := σ) (p := 12) (P' := Pmx x l gd gh gr gb gB) hA hr0
    (fun q hq ↦ by rw [hAd, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
    hok (by rw [hXrs]; rfl) hXd (fresh2_none (by rw [hXrs]; decide)) (by rw [hXal]; exact blockAl_ok hXrs hC2 hr1)
    (ccut_bounds hXrs hXbd hC2 hr1 hs2) ?_
  show Pmx x l gd gh gr gb gB (gOf σ env) st1.data
  unfold Pmx
  rw [h22]
  refine ⟨ci, j, ?_, ⟨(hov gd (hne' _ (by simp))).trans g53, (hov gh (hne' _ (by simp))).trans g56,
    (hov gr (hne' _ (by simp))).trans g54, (hov gb (hne' _ (by simp))).trans g57,
    (hov 55 (hne' _ (by simp))).trans g55⟩, eB⟩
  rw [hB, Nat.add_zero]
  have := h0'.congr hkeep fun q hq ↦ hov q (hne' q (by simp at hq ⊢; omega))
  unfold PCb at this ⊢
  rw [h22] at this ⊢
  exact this

/-- **A copy's loop, from after its head**: the edge to the loop's head `N`, then the loop
(`Ok.copyLoop`) to `X`. The loop's registers at `N` are given by the edge's ghosts (`hregs`). -/
theorem Ok.midLoop (hp : Placed code k) (hx : Ok x) {L : NtLoop} (hL : L.Ok) (hwk : L.Walk) {A N X : Cut2}
    {g : Nat → BitVec 64} {st st1 : MachineState} {l gd gh gr gb gB : Nat} (hl : l < 3)
    (hA : At2 k x.m0 fsz x.Out NoH A (Pmh x l gd gh gr gb) g st (rtRel x.σ0.own))
    (hArs : A.rs = rsB) (hAd : A.dirty = [(0, 0, fsz)]) (hNrs : N.rs = rsB) (hNd : N.dirty = [(0, 0, fsz)])
    (hNl : N.labels = labsAt) (hNal : N.aliases = blockAl) (hNbd : N.bounds = [(sideS, 3)]) (hNi : N.i = L.head)
    (hXi : X.i = L.out) (hXrs : X.rs = N.rs) (hXro : X.ro = N.ro) (hXborn : X.born = N.born)
    (hXd : X.dirty = N.dirty) (hXl : ∀ p ∈ X.labels, N.labels.lookup p.1 = some p.2) (hXv : X.vregs = [])
    (hXw : ∀ w ∈ X.words, w ∈ N.words ∧ pureS w.v = true)
    (hXr : ∀ p ∈ X.regs, N.S.reg p.1 = some p.2 ∧ (p.1 ≠ L.cr ∧ p.1 ≠ L.clob) ∧ pureS p.2 = true)
    (hXws : ∀ w ∈ X.words, w.off + w.n ≤ sizeAt N.toCut w.r) (hXal : X.aliases = blockAl)
    (hXbd : X.bounds = [(sideS, 3)]) {ci j : Nat}
    (h0 : PCb x l (cH x.y (tk g) ci j l) ci j g st.data) (hG : CopyG x l gd gh gr gb (tk g) ci j g)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) (hw : writesWithin S limW = true)
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A N 12 S limF = true)
    (hσ : ∀ q ∈ σ.map Prod.fst, 35 ≤ q ∧ q ≤ 80)
    (hov : ∀ q ∈ [gd, gh, gr, gb, 55, 40, 41, 44, 46], gOf σ (A.envAt k g st.data) q = g q)
    (hgB : gOf σ (A.envAt k g st.data) gB = BitVec.ofNat 64 (cB x.y (tk g) ci j l))
    (hpos : 0 < cB x.y (tk g) ci j l) (hpc : st1.pc = Host.addrOf (k + N.i))
    (hregs : ∀ p ∈ L.T.regs, ∀ jj, p.2 = .var jj → ∃ e, N.S.reg p.1 = some e ∧
      e.eval (N.envAt k (gOf σ (A.envAt k g st.data)) st1.data) =
        ntVars (cDst x.y (tk g) ci j l + BitVec.ofNat 64 (cH x.y (tk g) ci j l))
          (off x.fb (cSo l) + BitVec.ofNat 64 (cH x.y (tk g) ci j l)) (cB x.y (tk g) ci j l) 0 jj) :
    Eventually (step1 Host.exe) (At2 k x.m0 fsz x.Out NoH X (Pmx x l gd gh gr gb gB)
      (gOf σ (A.envAt k g st.data)) · (rtRel x.σ0.own)) st1 := by
  obtain ⟨hC, -, -, -, -, -, -, -, hs⟩ := id h0
  obtain ⟨g53, g56, g54, g57, g55⟩ := hG
  let env := A.envAt k g st.data
  have hr0 : A.rs[0]? = some (17, fsz + 8) := by rw [hArs]; rfl
  have hcHN : cH x.y (tk g) ci j l ≤ cN x.y (tk g) l := Nat.min_le_left _ _
  obtain ⟨h8, hnw, hout⟩ := hx.dstOut hC hs hl
  have hkeep : KeepCtx g (gOf σ env) := keep_gOf (env := env) hσ
  have h0' := hx.pcbLow hA hr0 hm hw hl h0 hcHN
  have hr1 := (hx.leaf hA (.inl hAd) hr0 hm (writes_edge hok)).2.2.2
  have hk1 : KeptRel (rtRel x.σ0.own) x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hC2 : BlockCtx x (gOf σ env) ci j := hC.congr hkeep
  have h22 : tk (gOf σ env) = tk g := by simp only [tk, hkeep 22 (by decide)]
  have hs2 : (blkOf x.y (tk (gOf σ env)) j).side < 3 := by rw [h22]; exact hs
  have hA' := frameEdge (B := N) (σ := σ) (p := 12) (P' := fun _ _ ↦ True) hA hr0
    (fun q hq ↦ by rw [hAd, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
    hok (by rw [hNrs]; rfl) hNd (fresh2_none (by rw [hNrs]; decide)) (by rw [hNal]; exact blockAl_ok hNrs hC2 hr1)
    (ccut_bounds hNrs hNbd hC2 hr1 hs2) trivial
  have hpcb : PCb x l (cH x.y (tk (gOf σ env)) ci j l) ci j (gOf σ env) st1.data := by
    have := h0'.congr hkeep fun q hq ↦ hov q (by simp at hq ⊢; omega)
    rw [h22]
    exact this
  obtain ⟨-, hso⟩ := cSo_fit l (y := x.y) (t := tk g)
  have hfr := hx.framePart (o := cSo l) (n := cN x.y (tk g) l) hso
  have hcB : cH x.y (tk g) ci j l + cB x.y (tk g) ci j l ≤ cN x.y (tk g) l := by unfold cB; omega
  have hhead : NtHead L (cDst x.y (tk g) ci j l + BitVec.ofNat 64 (cH x.y (tk g) ci j l))
      (off x.fb (cSo l) + BitVec.ofNat 64 (cH x.y (tk g) ci j l)) (cB x.y (tk g) ci j l) 0 st1.data := by
    refine ⟨fun p hp' jj hj ↦ ?_, rfl, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨e, he, hev⟩ := hregs p hp' jj hj
      rw [hA'.m.regs p.1 e he]; exact hev
    · rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]
      exact hx.outKept hk1 (hout (cH x.y (tk g) ci j l + i) (by omega))
    · rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]
      exact hx.stackKept hk1 (hfr.2.2 _ (by omega))
  have hG' : CopyG x l gd gh gr gb (tk (gOf σ env)) ci j (gOf σ env) := by
    rw [h22]
    exact ⟨(hov gd (by simp)).trans g53, (hov gh (by simp)).trans g56, (hov gr (by simp)).trans g54,
      (hov gb (by simp)).trans g57, (hov 55 (by simp)).trans g55⟩
  rw [← h22] at hhead hgB hpos
  exact hx.copyLoop (B := X) hp hL hwk hA' hNi hXi hNrs hNl hNd hXrs hXro hXborn hXd hXl hXv hXw hXr
    hXws hXal hXbd hl hpcb hG' hgB hpos hhead

omit [Host] in
theorem x1_labels : ∀ p ∈ x1.labels, nt1.labels.lookup p.1 = some p.2 := by decide
omit [Host] in
theorem x1_pure : ∀ w ∈ x1.words, w ∈ nt1.words ∧ pureS w.v = true := by decide
omit [Host] in
theorem x1_regs : ∀ p ∈ x1.regs, nt1.S.reg p.1 = some p.2 ∧ (p.1 ≠ ntA.cr ∧ p.1 ≠ ntA.clob) ∧
    pureS p.2 = true := by decide
omit [Host] in
theorem x1_words : ∀ w ∈ x1.words, w.off + w.n ≤ sizeAt nt1.toCut w.r := by decide

/-- **The leaves' loop**: the rest's 64-byte blocks copied, then `x1`. -/
theorem m1_loop (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH m1 (Pmh x 0 53 56 54 57) g st (rtRel x.σ0.own)) {ci j : Nat}
    (h0 : PCb x 0 (cH x.y (tk g) ci j 0) ci j g st.data) (hG : CopyG x 0 53 56 54 57 (tk g) ci j g)
    (hm : Match (m1.envAt k g st.data) wM1.S1 st1.data)
    (hc : SBool.eval (m1.envAt k g st.data)
      (SBool.cmp .eq .W64 (.bin .and .W64 (.var 54) (.lit mask64)) (.lit 0)) = false)
    (hpc : st1.pc = Host.addrOf (k + nt1.i)) :
    Eventually (step1 Host.exe) (At2 k x.m0 fsz x.Out NoH x1 (Pmx x 0 53 56 54 57 58)
      (gOf (σOf wM1.S1 [(.rax, 58), (.rbp, 59), (.rcx, 60)]) (m1.envAt k g st.data)) · (rtRel x.σ0.own)) st1 := by
  obtain ⟨hC, -, -, -, -, -, -, ⟨f40, -, -, -⟩, hs⟩ := id h0
  obtain ⟨g53, g56, g54, g57, g55⟩ := hG
  let env := m1.envAt k g st.data
  have hcHN : cH x.y (tk g) ci j 0 ≤ cN x.y (tk g) 0 := Nat.min_le_left _ _
  have hcN' := cN_eq (y := x.y) (t := tk g) (l := 0)
  have hlen := lenOf_le x.y (tk g)
  have hrl : cN x.y (tk g) 0 - cH x.y (tk g) ci j 0 < 2 ^ 64 := by rw [hcN'] at hcHN ⊢; omega
  have hpos : 0 < cB x.y (tk g) ci j 0 := by
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 54) (BitVec.ofNat 64 mask64)) (BitVec.ofNat 64 0) = false at hc
    rw [g54, and64_ofNat hrl, eq_ofNat' (by omega) (by decide)] at hc
    simp only [decide_eq_false_iff_not] at hc
    exact Nat.pos_of_ne_zero hc
  have hregs := copy1_regs
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hregs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrax, hrbp, hrcx, -⟩ := hregs
  obtain ⟨h8, -, -⟩ := hx.dstOut hC hs (by decide : 0 < 3)
  have hD : cDst x.y (tk g) ci j 0 = x.y.bases 0 (blkOf x.y (tk g) j).side +
      BitVec.ofNat 64 (24 * posB x.y (tk g) ci j) := by
    rw [cDst, cPos, pow_zero, Nat.div_one]
  have h33 : g 33 = BitVec.ofNat 64 (lenOf x.y (tk g)) := hC.2.2.2.2.1.2.2.1
  have hh : hl1S.eval env = BitVec.ofNat 64 (cH x.y (tk g) ci j 0) := by
    rw [hl1_eval (env := env) hD h8 g57 g55 h33 hlen]
    rw [cH, hcN', pow_zero, Nat.div_one]
  let σ := σOf wM1.S1 [(.rax, 58), (.rbp, 59), (.rcx, 60)]
  have hov : ∀ q, q ≠ 58 → q ≠ 59 → q ≠ 60 → gOf σ env q = g q := fun q h1 h2 h3 ↦
    gOf_var (lookup_none_of (by rw [σOf_fst]; simp [h1, h2, h3]))
  have e58 : gOf σ env 58 = BitVec.ofNat 64 (cB x.y (tk g) ci j 0) := by
    rw [gOf_some (e := .bin .and .W64 (.var 54) (.lit mask64)) (by show List.lookup 58 (σOf _ _) = _; simp [σOf, hrax])]
    show BinOp.apply .and .W64 (g 54) (BitVec.ofNat 64 mask64) = _
    rw [g54, and64_ofNat hrl]; rfl
  have e59 : gOf σ env 59 = cDst x.y (tk g) ci j 0 + BitVec.ofNat 64 (cH x.y (tk g) ci j 0) := by
    rw [gOf_some (e := .bin .add .W64 hl1S (.bin .add .W64 (m24 (.var 55)) (.var 57)))
      (by show List.lookup 59 (σOf _ _) = _; simp [σOf, hrbp, List.lookup])]
    show BinOp.apply .add .W64 (hl1S.eval env) (BinOp.apply .add .W64 ((m24 (.var 55)).eval env) (g 57)) = _
    rw [hh, m24var_eval (env := env) (S := .var 55) g55, g57, Lin.add_apply, Lin.add_apply, hD]
    ac_rfl
  have e60 : gOf σ env 60 = off x.fb (cSo 0) + BitVec.ofNat 64 (cH x.y (tk g) ci j 0) + 32#64 := by
    rw [gOf_some (e := .bin .add .W64 (.lit 32) (.bin .add .W64 hl1S (.var 40)))
      (by show List.lookup 60 (σOf _ _) = _; simp [σOf, hrcx, List.lookup])]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (hl1S.eval env) (g 40)) = _
    rw [hh, f40, Lin.add_apply, Lin.add_apply]
    show _ = off x.fb 15552 + _ + _
    rw [BitVec.add_comm (BitVec.ofNat 64 32), BitVec.add_comm (BitVec.ofNat 64 (cH x.y (tk g) ci j 0))]
    rfl
  refine hx.midLoop (N := nt1) (X := x1) hp ntA_ok ntA_walk (by decide) hA rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl x1_labels rfl x1_pure x1_regs x1_words rfl rfl h0 ⟨g53, g56, g54, g57, g55⟩ hm low_wM1_S1 e_m1_nt1
    (by rw [σOf_fst]; decide) (fun q hq ↦ hov q (by simp at hq; omega) (by simp at hq; omega)
      (by simp at hq; omega)) e58 hpos hpc ?_
  intro p hp' jj hj
  simp only [ntA, ntAT, List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl <;> simp only [Sym.var.injEq] at hj <;> subst hj
  · exact ⟨_, rfl, e59⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, e60⟩
  · exact ⟨_, rfl, e58⟩

/-- **After the leaves' head**: the leaves' loop when the rest holds a 64-byte block, then `x1`. -/
theorem m1_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH m1 (Pmh x 0 53 56 54 57) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 fsz x.Out NoH x1 (Pmx x 0 53 56 54 57 58) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') st := by
  obtain ⟨ci, j, h0, ⟨g53, g56, g54, g57, g55⟩⟩ := hA.p
  obtain ⟨hC, -, -, -, -, -, -, -, hs⟩ := id h0
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM1 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no 64-byte block: straight to `x1`
    have hregs := copy1_regs
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hregs
    obtain ⟨-, -, -, -, -, -, -, -, -, hrax, -⟩ := hregs
    exact .done _ ⟨_, hx.midSkip (X := x1) (by decide) hA rfl rfl rfl rfl rfl rfl h0 ⟨g53, g56, g54, g57, g55⟩ hm
      low_wM1_S0 hrax e_m1_x1 (by decide) (by decide) hc.1 hpc, keep_gOf (by simp [σOf_fst])⟩
  · -- the loop
    exact (m1_loop hp hx hA h0 ⟨g53, g56, g54, g57, g55⟩ hm hc.1 hpc).mono fun st2 h ↦
      ⟨_, h, keep_gOf (by simp [σOf_fst])⟩

end

end

end ProverX64V3Clmul.Pool.Leaves
