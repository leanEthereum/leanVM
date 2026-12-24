module

public import ProverX64V3Clmul.Pool.Leaves.BlockP

/-!
# `build_leaves`' trampoline: a block's `fill`

`block_step`: from a block's head, `fill` of the stage's first `len` slots (`FillSpec`), then the
cut after it (`filled`, `Pf`), or a stop entry.

The frame's ranges at a call from RSP the frame's base (`Ok.frameIn`, `Ok.offStackF`,
`Ok.gotApartF`), and a call's writes as a step's (`Ok.rtW`, `stepW_call`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Model.Bus.Leaves (Levels Stages LeafBlock)
open LeanVM.Parameters (E)

public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A byte of the frame's `[o, o + n)`**: on the claim's stack, its offset. -/
theorem Ok.frameIn (hx : Ok x) {o n : Nat} (h : o + n < fsz + 8) {p : BitVec 64}
    (hp : InRange (off x.fb o) n p) :
    scratchRet x.m0 x.S p ∧ x.fb.toNat + o ≤ p.toNat ∧ p.toNat < x.fb.toNat + o + n := by
  have hfb := hx.frameNoWrap
  unfold NoWrap at hfb
  have e : (off x.fb o).toNat = x.fb.toNat + o := toNat_off (by omega)
  rw [inRange_iff (by omega), e] at hp
  exact ⟨hx.frameRet (by omega) (by omega), by omega, by omega⟩

/-- A frame range from `8` on is off the stack of a call from RSP the frame's base. -/
theorem Ok.offStackF (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fb) {o n : Nat}
    (h8 : 8 ≤ o) (h : o + n < fsz + 8) : OffStack m1 x.S' (off x.fb o) n := by
  have hfb := hx.frameNoWrap
  unfold NoWrap at hfb
  have e : (off x.fb o).toNat = x.fb.toNat + o := toNat_off (by omega)
  have e2 := hx.callRsp
  refine ⟨by unfold NoWrap; omega, ?_⟩
  unfold Apart
  rw [hr, e, e2]
  have := hx.fb_toNat; have := hx.big; have := hx.rsp_toNat
  omega

/-- A frame range holds no byte of the runtime's GOT slots. -/
theorem Ok.gotApartF (hx : Ok x) {o n : Nat} (h : o + n < fsz + 8) : GotApart (off x.fb o) n :=
  fun l hl i hi hin ↦ (hx.offRt _ (.inr (hx.frameIn h hin).1)).2.1 l hl i hi
    (ProverAsm.Witness.X64.Tramp.inRange_one.mpr rfl)

/-- A frame byte is not the runtime's now. -/
theorem Ok.frameOwn (hx : Ok x) {σ : RtState} (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p)
    {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : ¬ σ.own p := fun ho ↦ by
  rcases hown p ho with h | h
  · exact (hx.stackOff hp).1 h
  · exact (hx.stackOff hp).2.1 h

/-- **A call's writes into the runtime**, from RSP the frame's base, writing the frame's
`[o, o + n)`: a step's. -/
theorem Ok.rtW (hx : Ok x) {σ : RtState} (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p)
    {m1 : MachineData} (hr : rspOf m1 = x.fb) (hk1 : Kept x.m0.dmem m1.dmem) {o n : Nat}
    (h : o + n < fsz + 8) {a : BitVec 64}
    (ha : σ.own a ∨ scratch m1 x.S' a ∨ InRange (off x.fb o) n a ∨ (m1.dmem.get? a).isNone) :
    StepW x o (o + n) a := by
  unfold StepW
  rcases ha with ha | ha | ha | ha
  · rcases hown a ha with h' | h'
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
  · exact hx.callee_stepW hr ha
  · obtain ⟨-, h1, h2⟩ := hx.frameIn h ha
    exact .inl ⟨h1, by omega⟩
  · refine .inr (.inr (.inr ?_))
    unfold Unm
    cases h0 : x.m0.dmem.get? a
    · rfl
    · have := hk1 a (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp ha] at this; cases this

/-- **A step's write as a call's**: in the frame's `[lo, hi)` of the cut's ranges `clim`, the outer
memory, or not data memory at the entry. -/
theorem stepW_call {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hA0 : A.rs[0]? = some (17, fsz + 8))
    (h17 : g 17 = x.fb) {lo hi : Nat} {clim : List (Nat × Nat × Nat)} (hc : (0, lo, hi) ∈ clim)
    {a : BitVec 64} (h : StepW x lo hi a) :
    InLim (A.envAt k g d) clim a ∨ x.Out a ∨ Unm x.m0 a := by
  unfold StepW at h
  rcases h with ⟨h1, h2⟩ | h | h | h
  · exact .inl ⟨(0, lo, hi), hc, x.fb, fsz + 8, by rw [regions_of hA0, h17], h1, h2⟩
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr (.inl h)))
  · exact .inr (.inr h)

omit [Host] in
theorem stepW_mono [Kraken.Labels] {lo hi lo' hi' : Nat} {a : BitVec 64} (h : StepW x lo hi a) (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') : StepW x lo' hi' a := by
  unfold StepW at h ⊢
  rcases h with ⟨a1, a2⟩ | h | h | h
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- A block cut's region bytes are data memory at the entry. -/
theorem Ok.blockMap (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out H c P g st) (hrs : c.rs = rsB) (hl : c.labels = labsAt) {ci j : Nat}
    (hC : BlockCtx x g ci j) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ i < n,
      ¬ Unm x.m0 (b + BitVec.ofNat 64 i) :=
  fun _ _ _ hb _ hi ↦ (hx.blockMapped hA hrs hl hC hb hi).1

omit [Host] in
theorem scratch_ret {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) : scratchRet m S p := by
  unfold scratch scratchRet InRange at *; omega

/-- RSP of a leaf whose RSP is the frame's word `o`. -/
theorem rsp_leaf {c : Cut2} {g : Nat → BitVec 64} {d d' : MachineData} {S : SState}
    (hc0 : c.rs[0]? = some (17, fsz + 8)) (hm : Match (c.envAt k g d) S d') {o : Nat}
    (h : S.reg .rsp = some (.ptr 0 (o : Int))) : rspOf d' = g 17 + BitVec.ofNat 64 o := by
  rw [show rspOf d' = _ from hm.regs .rsp _ h, eval_ptr (regions_of hc0)]

theorem ptr_leaf {c : Cut2} {g : Nat → BitVec 64} {d d' : MachineData} {S : SState}
    (hc0 : c.rs[0]? = some (17, fsz + 8)) (hm : Match (c.envAt k g d) S d') {r : Reg64} {o : Nat}
    (h : S.reg r = some (.ptr 0 (o : Int))) : d'.regs.get64 r = off (g 17) o := by
  rw [hm.regs r _ h, eval_ptr (regions_of hc0)]

theorem var_leaf {c : Cut2} {g : Nat → BitVec 64} {d d' : MachineData} {S : SState}
    (hm : Match (c.envAt k g d) S d') {r : Reg64} {j : Nat}
    (h : S.reg r = some (.var j)) : d'.regs.get64 r = g j :=
  hm.regs r _ h

end

/-! ## `fill` -/

section
variable [Host] {k : Nat} {x : Ctx}

omit [Host] in
theorem ro_filled : ∀ r < filled.rs.length, r ∉ filled.ro → r = 0 := by decide

theorem block_blkAt {d : DataMem} (hr : x.y.ReadsAt d) {g : Nat → BitVec 64} {ci j : Nat}
    (hC : BlockCtx x g ci j) :
    LeafBlockAt d (g 31) (x.y.tps (task x.y (tk g)).1 j) (blkOf x.y (tk g) j) := by
  obtain ⟨-, -, -, -, ⟨hgrp, -, -, -⟩, ⟨hj, f31, -, -⟩⟩ := hC
  have hgl := grpOf_eq hgrp
  have e : blkOf x.y (tk g) j = x.y.groups[(task x.y (tk g)).1][j]'(by rw [← hgl]; exact hj) := by
    rw [blkOf_eq hj]; exact List.getElem_of_eq hgl _
  rw [e, f31]
  exact (R.group hr hgrp).2.2.2 j _

/-- **A block's head**: `fill`, then `filled`, or a stop entry. -/
theorem block_step (hp : Placed code k) (hdk : DfKept) (hx : Ok x) (hfs : FillSpec x.rt x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH block (Pb x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH filled (Pf x) g' st' ∧ KeepCtx g g') ∨ AtStop st') st := by
  obtain ⟨ci, j, hC, hrt, hst, hdf⟩ := hA.p
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have h17 := g17_of hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wBlock ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := block.envAt k g st.data
  obtain ⟨hrt1, hst1⟩ := hx.lowKeep hA rfl hm low_wBlock_S0 hrt hst
  obtain ⟨-, hk1', hin1, hr1⟩ := hx.leaf hA (.inl rfl) rfl hm (writes_call e_block_filled)
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans hk1'
  have ha := fill_args
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨hrsp, hrdi⟩, hrsi⟩, hrdx⟩, hrcx⟩, hr8⟩, hr9⟩ := ha
  have hrs : rspOf st1.data = x.fb := by
    rw [rsp_leaf (o := 0) rfl hm hrsp, h17]; exact BitVec.add_zero _
  obtain ⟨⟨σ, hrtσ, htls, hlive, hown, -⟩, hh1⟩ := hrt1
  obtain ⟨⟨f20, f21, f81⟩, ⟨ht1, ht2, f22, f23⟩, ⟨f24, f25, f82, f26, f83, f27, f86, f28, f29, hci⟩,
    hne, ⟨hgrp, f30, f33, f34⟩, ⟨hj, f31, f85, f32⟩⟩ := hC
  have hC' : BlockCtx x g ci j := ⟨⟨f20, f21, f81⟩, ⟨ht1, ht2, f22, f23⟩,
    ⟨f24, f25, f82, f26, f83, f27, f86, f28, f29, hci⟩, hne, ⟨hgrp, f30, f33, f34⟩, ⟨hj, f31, f85, f32⟩⟩
  set t := (g 22).toNat with ht
  have ht2' : t < x.stop := ht2
  have hf : fsz = 64752 := rfl
  have htl : t < x.y.tasks.length := by have := hx.stopLe; omega
  have hlen := lenOf_le x.y t
  have hstk := stageOk_stB (y := x.y) t ci j
  have hz : z0Of x.y t ci < 2 ^ 64 :=
    z0_lt (by have := (R.task hx.reads0 htl).2.2.1; rwa [← task_eq htl] at this) hci
  have hout : (s1B x t ci j).size = lenOf x.y t := size_s1B
  have b8 : env.base 8 = off x.y.cv 8 := (base_of rfl).trans f83
  have hcp : (Sym.load 8 0 8).eval env = x.y.cp := by
    rw [load_usize (by rw [b8, BitVec.add_zero]; exact R.cp hr), ofNat_toNat']
  have hcl : (Sym.load 8 8 8).eval env = BitVec.ofNat 64 x.y.cols.length :=
    load_usize (by rw [b8]; show UsizeAt _ (off (off _ _) 8) _; rw [off_off]; exact R.clen hr)
  have e_rdi : reg st1.data .rdi = g 31 := var_leaf hm hrdi
  have e_rsi : reg st1.data .rsi = g 29 := var_leaf hm hrsi
  have e_rdx : reg st1.data .rdx = stage x := by
    rw [show reg st1.data .rdx = _ from ptr_leaf (o := 15552) rfl hm hrdx, h17]; rfl
  have e_rcx : reg st1.data .rcx = g 33 := var_leaf hm hrcx
  have e_r8 : reg st1.data .r8 = x.y.cp := (hm.regs .r8 _ hr8).trans hcp
  have e_r9 : reg st1.data .r9 = BitVec.ofNat 64 x.y.cols.length := (hm.regs .r9 _ hr9).trans hcl
  have hclL : x.y.cols.length < 2 ^ 64 := (R.clen hr).1
  have hinp : ∀ d : DataMem, x.y.ReadsAt d →
      LeafBlockAt d (reg st1.data .rdi) (x.y.tps (task x.y t).1 j) (blkOf x.y t j) ∧
        ProverAsm.Statement.Bus.ColsAt d (reg st1.data .r8) x.y.cs x.y.cols := fun d hd ↦
    ⟨by rw [e_rdi]; exact block_blkAt hd hC', by rw [e_r8]; exact R.cols hd⟩
  have hfr : 15552 + 24 * (s1B x t ci j).size < fsz + 8 := by rw [hout]; omega
  have hpre : FillPre x.rt x.S' σ (blkOf x.y t j) (x.y.tps (task x.y t).1 j) (z0Of x.y t ci)
      (s1B x t ci j) x.y.cols x.y.cs x.y.inputs st1.data := by
    refine ⟨hx.rtPreF hrs hk1 hrtσ hown, hinp _ hr1, fun d hd ↦ hinp d (hx.reads fun p hp ↦
      (hd p hp).trans (hin1 p hp)), by rw [e_rsi, f29, toNat_ofNat_lt hz],
      by rw [e_rcx, f33, toNat_ofNat_lt (by omega), hout],
      by rw [e_rdx]; exact hst1.2.1, by rw [e_r9, toNat_ofNat_lt hclL],
      ⟨fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩, fun p hp ↦ ?_⟩
    · simp only [List.mem_singleton] at hr'
      subst hr'
      rw [e_rdx]
      exact ⟨hx.offStackF hrs (by decide) hfr, fun i hi ↦ hx.frameOwn hown
        (by rw [stage, off_off]; exact (hx.frameByte (by omega)).2),
        hx.gotApartF hfr⟩
    · obtain ⟨hmp, hsr, ho, -⟩ := hx.inputOff hp
      refine ⟨fun h ↦ ?_, fun h ↦ hsr (hx.calleeRet' hrs (scratch_ret h)),
        fun h ↦ hsr (by rw [e_rdx] at h; exact (hx.frameIn hfr h).1)⟩
      rcases hown p h with h | h
      · exact ho.1 h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hmp; cases hmp
  refine (frameCall hA rfl rfl rfl (hx.blockMap hA rfl rfl hC') hm hpc
      (Qc := fun m m' ↦ FillPost x.rt x.S' σ (blkOf x.y t j) (z0Of x.y t ci) (s1B x t ci j) x.y.cols m m' ∧
        m'.df = m.df)
      (fun m hPm ↦ ((hfs σ _ _ _ _ _ _ _ m hPm).dfKept hdk).mono fun st' ⟨h, hd⟩ ↦
        h.imp (fun ⟨a, b, c⟩ ↦ ⟨a, b, c, hd⟩) id) hpre rfl
      (σ := []) (res := [(.rax, 40), (.rdx, 41)]) (p := 12) (clim := [(0, 15552, 64704)])
      e_block_filled (by decide) rfl rfl fun st2 ⟨hpost, hdf2⟩ ↦ ?_).mono
    fun st2 h ↦ h.imp (fun h ↦ ⟨_, h, keep_gC (by simp) (by simp)⟩) id
  obtain ⟨σ', hrp, hng, hlv, hrax, hrdx', hsl, hhk⟩ := hpost
  have hso : SameOutside st1.data.dmem st2.data.dmem (StepW x 15552 (15552 + 24 * (s1B x t ci j).size)) :=
    hrp.2.2.2.1.mono fun a h ↦ hx.rtW hown hrs hk1 hfr (by rw [e_rdx] at h; exact h)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hrp.1.2
  let g2 := gC [] [(.rax, 40), (.rdx, 41)] [] env st2.data
  have hkeep : KeepCtx g g2 := keep_gC (by simp) (by simp)
  have hC2 : BlockCtx x g2 ci j := hC'.congr hkeep
  have h22 : tk g2 = t := by simp only [tk, hkeep 22 (by decide)]; rfl
  have hin2 : ∀ p, x.y.inputs p → st2.data.dmem.get? p = x.m0.dmem.get? p := fun p hp ↦
    (hso p fun h ↦ hx.stepW_in (by rw [hout]; omega) h hp).trans (hin1 p hp)
  have hr2 : x.y.ReadsAt st2.data.dmem := hx.reads hin2
  have e40 : g2 40 = stage x := by
    show gC [] [(.rax, 40), (.rdx, 41)] [] env st2.data 40 = _
    rw [gC_res (r := .rax) rfl]; exact hrax.trans e_rdx
  have e41 : g2 41 = BitVec.ofNat 64 (lenOf x.y t) := by
    show gC [] [(.rax, 40), (.rdx, 41)] [] env st2.data 41 = _
    rw [gC_res (r := .rdx) rfl, ← hout, ← hrdx', ofNat_toNat']
  have hrt2 : Rt x st2.data := ⟨RtNow.noGift hx.tls htls hown hk1 hrp hng
    (fun i hi p hp hG ↦ (hx.offRt p (.inr (by rw [e_rdx] at hG; exact (hx.frameIn hfr hG).1))).2.2 i hi (.inl hp))
    (fun i hi p hp hs ↦ (hx.offRt p (.inr (hx.calleeRet' hrs (scratch_ret hs)))).2.2 i hi (.inl hp))
    (by rw [hlv, hlive]) (fun b hb ↦ absurd hb List.not_mem_nil),
    ProverAsm.Witness.X64.Tramp.HoleNow.call hh1 hhk⟩
  refine ⟨hso.mono fun a h ↦ stepW_call rfl h17 (List.mem_singleton_self _)
      (stepW_mono h le_rfl (by rw [hout]; omega)),
    hk2, hrp.1.1, fresh2_none (by decide), fun q hq ↦ blockAl_ok rfl hC2 hr2 q hq,
    fun q hq ↦ absurd hq List.not_mem_nil, ?_⟩
  show Pf x g2 st2.data
  unfold Pf
  rw [h22]
  refine ⟨ci, j, ⟨hC2, hrt2, hdf2.trans (hm.df.trans hdf), hx.lvAt_stepW (by rw [hout]; omega) hst1.1 hso,
    ?_, ?_, ?_⟩, e40, e41⟩
  · rw [← e_rdx]; exact hsl
  · exact hx.slots_stepW (o := 3264) hst1.2.2.1 hk2 hso (by left; rw [size_s4B]; omega)
      (by rw [size_s4B]; omega)
  · exact hx.slots_stepW (o := 192) hst1.2.2.2 hk2 hso (by left; rw [size_s16B]; omega)
      (by rw [size_s16B]; omega)

end

end

end ProverX64V3Clmul.Pool.Leaves
