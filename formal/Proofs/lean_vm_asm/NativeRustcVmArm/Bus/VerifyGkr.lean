module

public import Bridge.NativeRustcVmArm.Code.Vm.GkrLayers.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyGkrGrandProducts.Names
public import NativeRustcVmArm.Bus.VerifyGkr.Exec
public import NativeRustcVmArm.Bus.GkrCommon
public import NativeRustcVmArm.Bus.GkrModel

/-!
# `verify_gkr_grand_products`

The 128-byte frame keeps the two roots in separate slots while `read_scalar` reuses its output.
The count root survives `gkr_layers` in the frame and becomes the returned payload on success.
The two return blocks write the result tag, including the early return after a missing count root.
-/

namespace NativeRustcVmArm.Bus.VerifyGkr

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyGkrGrandProducts
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr
open NativeRustcVmArm.Sumcheck (Ctx At)

public section

/-- The frame's saved registers. -/
abbrev slots : List (Nat × XReg) :=
  [(80, .X30), (96, .X22), (104, .X21), (112, .X20), (120, .X19)]

/-- The callee-saved registers it does not save. -/
abbrev keep : List XReg := [.X23, .X24, .X25, .X26, .X27, .X28, .X29]

theorem keep_callee : ∀ r ∈ keep, calleeSaved r = true := by native_decide

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 128 := by native_decide

/-- The outputs: the `Option<EW>` (X0), the `TState` (X1), the `GkrStateW` (X3). -/
@[expose] def outs (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange m0.regs.X0.toBitVec 32 q ∨ InRange m0.regs.X1.toBitVec tstateBytes q ∨
    InRange m0.regs.X3.toBitVec gkrStateBytes q

theorem N_ge : 128 ≤ verifyGkrStack := by unfold verifyGkrStack; omega

theorem le_rs : 128 + readScalarStack ≤ verifyGkrStack := by unfold verifyGkrStack; omega

theorem le_gl : 128 + gkrLayersStack ≤ verifyGkrStack := by unfold verifyGkrStack; omega

/-- Where a block's writes are: between offsets `lo` and `hi` of region `r`. -/
theorem written_in [Labels] {env : Env} {S : SState} {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {lo hi : Nat}
    (hS : ∀ w ∈ S.mem, w.r = r ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) {q : BitVec 64}
    (h : Written env S q) : b.toNat + lo ≤ q.toNat ∧ q.toNat < b.toNat + hi := by
  obtain ⟨w, hw, b', sz', hb', h1, h2⟩ := h
  obtain ⟨hr, hlo, hhi⟩ := hS w hw
  rw [hr, hb] at hb'
  cases hb'
  omega

/-- A subrange of the returned option. -/
theorem o_mono {o q : BitVec 64} {n : Nat} (hn : n ≤ 32) (hq : InRange o n q) : InRange o 32 q := by
  unfold InRange at *; omega

end

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {m0 : MachineData} {k : Nat}

/-- What `verify_gkr_grand_products` reaches. -/
abbrev Goal (a : NativeRustcVm.Region) (s0 : TState) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ VerifyGkrPost a s0 m0 st.data

/-- The entry's context. -/
theorem ctx (h : VerifyGkrPre a s0 m0) : Ctx m0 m0.regs.X1.toBitVec a verifyGkrStack 128 :=
  ctx_of h.1 h.2.1 h.2.2.1 h.2.2.2.1 N_ge rfl

theorem outs_not_rc (h : VerifyGkrPre a s0 m0) : ∀ q, outs m0 q → ¬InRange rcAddr 192 q :=
  fun _ hq ↦ by
    rcases hq with hq | hq | hq
    · exact out_not_rc (ctx h) h.2.2.2.2.2.1 hq
    · exact (ctx h).not_rc_tstate hq
    · exact out_not_rc (ctx h) h.2.2.2.2.2.2.1 hq

theorem outs_not_frame (h : VerifyGkrPre a s0 m0) :
    ∀ q, outs m0 q → ¬InRange (base m0 128) 128 q := fun _ hq ↦ by
  rcases hq with hq | hq | hq
  · exact out_not_frame (ctx h) h.2.2.2.2.2.1 hq
  · exact tstate_not_frame (ctx h) hq
  · exact out_not_frame (ctx h) h.2.2.2.2.2.2.1 hq

/-- A byte of the output is neither the `TState`'s, its decoded area's nor the `GkrStateW`'s. -/
theorem o_apart (h : VerifyGkrPre a s0 m0) {q : BitVec 64} (hq : InRange m0.regs.X0.toBitVec 32 q) :
    (¬InRange m0.regs.X1.toBitVec tstateBytes q ∧ ¬InRange a.addr a.size q) ∧
      ¬InRange m0.regs.X3.toBitVec gkrStateBytes q := by
  have hoo := h.2.2.2.2.2.1
  have fp := h.2.2.1.footprint
  exact ⟨⟨NativeRustcVm.Apart.not_inRange hoo.2.2.1 hoo.2.1 fp.1.2 hq,
    NativeRustcVm.Apart.not_inRange hoo.2.2.2.1 hoo.2.1 fp.2.1.2 hq⟩,
    NativeRustcVm.Apart.not_inRange h.2.2.2.2.2.2.2 hoo.2.1 h.2.2.2.2.2.2.1.2.1 hq⟩

/-- A byte of the `GkrStateW` is neither the `TState`'s nor its decoded area's. -/
theorem p_apart (h : VerifyGkrPre a s0 m0) {q : BitVec 64}
    (hq : InRange m0.regs.X3.toBitVec gkrStateBytes q) :
    ¬InRange m0.regs.X1.toBitVec tstateBytes q ∧ ¬InRange a.addr a.size q := by
  have hgo := h.2.2.2.2.2.2.1
  have fp := h.2.2.1.footprint
  exact ⟨NativeRustcVm.Apart.not_inRange hgo.2.2.1 hgo.2.1 fp.1.2 hq,
    NativeRustcVm.Apart.not_inRange hgo.2.2.2.1 hgo.2.1 fp.2.1.2 hq⟩

private abbrev Frame (m0 m : MachineData) := Fr m0 128 verifyGkrStack slots keep (outs m0) m
private abbrev loc (m0 : MachineData) (o : Nat) := base m0 128 + BitVec.ofNat 64 o
private abbrev ReadBuf (m0 : MachineData) (q : BitVec 64) :=
  InRange (loc m0 24) 32 q ∨ InRange m0.regs.X1.toBitVec tstateBytes q

private theorem word_copy {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m rs) S m') {r o n o' : Nat} {b b' : BitVec 64}
    (hb : rs[r]? = some (b, n)) (hb' : rs[0]? = some (b', 128)) (hle : o + 8 ≤ n)
    {w : UInt64} (hw : NativeRustcVm.WordAt m.dmem (b' + BitVec.ofNat 64 o') w)
    (hc : ∀ i < 8, findWrite r (o + i) S.mem = some (.load 0 o' 8, i)) :
    NativeRustcVm.WordAt m'.dmem (b + BitVec.ofNat 64 o) w := by
  have hw' := Transcript.wordAt_write hm hb hle hc
  rw [show (Sym.load 0 o' 8).eval (Env.ofMachine m rs) = w.toBitVec from
    Transcript.load_ofMachine hb' hw, UInt64.ofBitVec_toBitVec] at hw'
  exact hw'

private theorem frame_writes {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S S' : SState}
    (h : VerifyGkrPre a s0 m0) (hf : Frame m0 m)
    (hm : Match (Env.ofMachine m ((base m0 128, 128) :: rs)) S m)
    (hm' : Match (Env.ofMachine m ((base m0 128, 128) :: rs)) S' m')
    (hwf : (Env.ofMachine m ((base m0 128, 128) :: rs)).WF)
    (hsp : S'.sp = S.sp)
    (hk : keep.all (fun r ↦ S.reg r == some (.reg r) && S'.reg r == some (.reg r)) = true)
    {b : BitVec 64} {n : Nat}
    (hwrite : ∀ w ∈ S'.mem, (w.r = 0 ∧ w.off + w.n ≤ 80) ∨ (w.r = 1 ∧ w.off + w.n ≤ n))
    (hr : ∀ b' n', rs[0]? = some (b', n') → b' = b ∧ n' = n)
    (hout : ∀ i < n, outs m0 (b + BitVec.ofNat 64 i)) :
    Frame m0 m' := by
  refine Fr.ofBlockW hf hm hm' hwf rfl hsp (fun r hr ↦ ?_) rfl N_ge h.1.2.1 slots_le ?_
  · have hh := List.all_eq_true.mp hk r hr
    rw [Bool.and_eq_true] at hh
    exact ⟨.reg r, beq_iff_eq.mp hh.1, beq_iff_eq.mp hh.2⟩
  · intro w hw
    rcases hwrite w hw with ⟨h0, hn⟩ | ⟨h1, hn⟩
    · refine .inl ⟨h0, by omega, fun p hp ↦ .inl ?_⟩
      exact hn.trans ((by decide : ∀ p ∈ slots, 80 ≤ p.1) p hp)
    · refine .inr ⟨by omega, fun b' n' hb ↦ ?_⟩
      rw [h1] at hb
      change rs[0]? = some (b', n') at hb
      obtain ⟨rfl, rfl⟩ := hr _ _ hb
      exact ⟨hn, hout⟩

private theorem exit_spec {D : List Directive} {j : Nat} {S : SState} {tag : Sym} {w : UInt64}
    (h : VerifyGkrPre a s0 m0) {m : MachineData} (hf : Frame m0 m)
    (h19 : m.regs.getXReg .X19 = m0.regs.X0)
    (hin : D.IsInfixAt Host.prog j) (hrun : exec D frO = some (S, .ret))
    (hexit : exitOk S 128 slots keep = true)
    (hwrites : ∀ b ∈ S.mem, b.r = 1 ∧ 0 ≤ b.off ∧ b.off + b.n ≤ 8)
    (hstore : ∀ i < 8, findWrite 1 i S.mem = some (tag, i))
    (htag : tag.eval (Env.ofMachine m [(base m0 128, 128), (m0.regs.X0.toBitVec, 32)]) = w.toBitVec)
    (hpost : ∀ d : DataMem, Kept m.dmem d →
      NativeRustcVm.SameOutside m.dmem d (InRange m0.regs.X0.toBitVec 8) →
      NativeRustcVm.WordAt d m0.regs.X0.toBitVec w →
      OptEWAt d m0.regs.X0.toBitVec (((verifyGkrGrandProducts m0.regs.X2.toNat).run s0).map (·.1.1)) ∧
      (∀ c pt vs s', (verifyGkrGrandProducts m0.regs.X2.toNat).run s0 = some ((c, pt, vs), s') →
        TStateAt d m0.regs.X1.toBitVec a s' ∧ GkrStateWAt d m0.regs.X3.toBitVec ⟨vs, pt⟩)) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨m, Host.addrOf j⟩ := by
  have hoo := h.2.2.2.2.2.1
  have hwf := Bus.wf_frame2 h.1 N_ge hf.kept ⟨hoo.1, hoo.2.1⟩ hoo.2.2.2.2.1
  have hm := match_frameW (n := 32) h.1 N_ge rfl hf.sp (r := .X19) (by rw [h19])
  refine exec_then hin hrun hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨hret, hsv⟩ := hf.exit hm' hwf hexit
  have hnw : m0.regs.X0.toBitVec.toNat + 32 ≤ 2 ^ 64 := hoo.2.1
  have hs : NativeRustcVm.SameOutside m.dmem st.data.dmem (InRange m0.regs.X0.toBitVec 8) :=
    NativeRustcVm.SameOutside.mono (hm'.sameOutside hwf) fun q hq ↦ by
      have hw := written_in (r := 1) rfl hwrites hq
      rw [Sym.inRange_iff (by omega)]
      omega
  have hw := Transcript.wordAt_write hm' (r := 1) (o := 0) rfl (by omega)
    (fun i hi ↦ by rw [Nat.zero_add]; exact hstore i hi)
  rw [htag, UInt64.ofBitVec_toBitVec, off, NativeRustcVm.addr_add_zero] at hw
  obtain ⟨h1, h2⟩ := hpost _ (hm'.kept hwf) hs hw
  refine .done _ ⟨by simp only [PcOk] at hpc; rw [hpc, hret], h1, h2, fun q hq ↦ ?_, hsv⟩
  rw [hs q fun h' ↦ hq (.inl (o_mono (by omega) h'))]
  refine hf.same q fun h' ↦ hq ?_
  rcases h' with h' | h' | h' | h'
  · exact .inr (.inr (.inr h'))
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))

private theorem exit_none (hp : Placed code k) (h : VerifyGkrPre a s0 m0) {m : MachineData}
    (hf : Frame m0 m) (h19 : m.regs.getXReg .X19 = m0.regs.X0)
    (h8 : m.regs.getXReg .X8 = 0) (hr : (verifyGkrGrandProducts m0.regs.X2.toNat).run s0 = none) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨m, Host.addrOf (k + b7Offset)⟩ :=
  exit_spec (tag := .reg .X8) (w := 0) h hf h19 (b7_in_code.trans hp.1 (by simp [b7]))
    run_b7 (by native_decide) (by native_decide) (by native_decide) (by simp only [Sym.eval, Env.ofMachine_regs, h8])
    fun _ _ _ hw ↦ by rw [hr]; exact ⟨hw, fun _ _ _ _ he ↦ by cases he⟩

private theorem exit_none_count (hp : Placed code k) (h : VerifyGkrPre a s0 m0) {m : MachineData}
    (hf : Frame m0 m) (h19 : m.regs.getXReg .X19 = m0.regs.X0)
    (hr : (verifyGkrGrandProducts m0.regs.X2.toNat).run s0 = none) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨m, Host.addrOf (k + b8Offset)⟩ :=
  exit_spec (tag := .lit 0) (w := 0) h hf h19 (b8_in_code.trans hp.1 (by simp [b8]))
    run_b8 (by native_decide) (by native_decide) (by native_decide) rfl
    fun _ _ _ hw ↦ by rw [hr]; exact ⟨hw, fun _ _ _ _ he ↦ by cases he⟩

omit [Host] in
private theorem ew_words {d : DataMem} {b : BitVec 64} {o : Nat} {x : EW}
    (h : NativeRustcVm.EWAt d (b + BitVec.ofNat 64 o) x) :
    NativeRustcVm.WordAt d (b + BitVec.ofNat 64 o) x.c0 ∧
    NativeRustcVm.WordAt d (b + BitVec.ofNat 64 (o + 8)) x.c1 ∧
    NativeRustcVm.WordAt d (b + BitVec.ofNat 64 (o + 16)) x.c2 := by
  rwa [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add] at h

private theorem after_layers (hp : Placed code k) (h : VerifyGkrPre a s0 m0) {cnt : EW}
    {r : Option (GkrStateW × TState)} {m : MachineData} (hf : Frame m0 m)
    (h19 : m.regs.getXReg .X19 = m0.regs.X0) (hcnt : NativeRustcVm.EWAt m.dmem (loc m0 56) cnt)
    (hr : (verifyGkrGrandProducts m0.regs.X2.toNat).run s0 =
      r.bind fun z ↦ some ((cnt, z.1.point, z.1.values), z.2))
    (hx0 : m.regs.X0 = okWord r.isSome)
    (hok : ∀ g' s', r = some (g', s') →
      TStateAt m.dmem m0.regs.X1.toBitVec a s' ∧ GkrStateWAt m.dmem m0.regs.X3.toBitVec g') :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  refine Fr.runBlock h.1 N_ge rfl hf (b5_in_code.trans hp.1 (by simp [b5])) run_b5 rfl rfl
    (by native_decide) (by native_decide) fun st hf5 hd5 hm5 hpc5 ↦ ?_
  have hc : SBool.eval (Env.ofMachine m [(base m0 128, 128)]) (.not (.bit .W32 (.reg .X0) 0)) =
      !r.isSome := by
    show (!(low .W32 m.regs.X0.toBitVec).getLsbD 0) = _
    rw [hx0, okWord_bit]
  simp only [PcOk, hc] at hpc5
  have e19 : st.data.regs.getXReg .X19 = m0.regs.X0 := (reg_of hm5 rfl).trans h19
  cases r with
  | none =>
    simp only [Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc5
    exact at_pc (hpc5.trans (hp.label (j := b7Offset) label_4_at))
      (exit_none hp h hf5 e19 (UInt64.toBitVec_inj.mp (reg_lit hm5 (r := .X8) (n := 0) rfl))
        (by rw [hr]; rfl))
  | some z =>
    obtain ⟨g', s'⟩ := z
    simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc5
    obtain ⟨hts, hgs⟩ := hok g' s' rfl
    rw [← hd5] at hts hgs hcnt
    obtain ⟨c0, c1, c2⟩ := ew_words hcnt
    have hoo := h.2.2.2.2.2.1
    have hwf := Bus.wf_frame2 h.1 N_ge hf5.kept ⟨hoo.1, hoo.2.1⟩ hoo.2.2.2.2.1
    have hm := match_frameW (n := 32) h.1 N_ge rfl hf5.sp (r := .X19) (by rw [e19])
    refine exec_at (b6_in_code.trans hp.1 (by simp [b6])) run_b6 hwf hpc5 hm
      fun st6 hm6 hpc6 ↦ ?_
    have hfr6 := frame_writes h hf5 hm hm6 hwf rfl (by native_decide) (b := m0.regs.X0.toBitVec)
      (n := 32) (by native_decide) (fun _ _ hb ↦ Prod.mk.inj (Option.some.inj hb).symm)
      fun _ hi ↦ .inl (NativeRustcVm.inRange_add hi (by omega))
    have hnw : m0.regs.X0.toBitVec.toNat + 32 ≤ 2 ^ 64 := hoo.2.1
    have hs6 : NativeRustcVm.SameOutside st.data.dmem st6.data.dmem (InRange m0.regs.X0.toBitVec 32) :=
      NativeRustcVm.SameOutside.mono (hm6.sameOutside hwf) fun q hq ↦ by
        have hw := written_in (r := 1) (lo := 8) (hi := 32) rfl (by native_decide) hq
        rw [Sym.inRange_iff hnw]
        omega
    have w8 := word_copy hm6 (r := 1) (o := 8) rfl rfl (by native_decide) c0 (by native_decide)
    have w16 := word_copy hm6 (r := 1) (o := 16) rfl rfl (by native_decide) c1 (by native_decide)
    have w24 := word_copy hm6 (r := 1) (o := 24) rfl rfl (by native_decide) c2 (by native_decide)
    have e6x19 : st6.data.regs.getXReg .X19 = m0.regs.X0 :=
      UInt64.toBitVec_inj.mp ((hm6.regs .X19 _ rfl).trans (Transcript.eval_ptr rfl))
    simp only [PcOk] at hpc6
    refine at_pc hpc6 (exit_spec (tag := .reg .X8) (w := 1) h hfr6 e6x19
      (b7_in_code.trans hp.1 (by simp [b7])) run_b7 (by native_decide) (by native_decide) (by native_decide)
      ((hm6.regs .X8 _ rfl).trans rfl) fun d hkd hd hw ↦ ?_)
    have hsd : NativeRustcVm.SameOutside st.data.dmem d (InRange m0.regs.X0.toBitVec 32) :=
      fun q hq ↦ (hd q fun h' ↦ hq (o_mono (by omega) h')).trans (hs6 q hq)
    have kw {o : Nat} {w : UInt64} (ho : 8 ≤ o) (ho' : o + 8 ≤ 32)
        (hh : NativeRustcVm.WordAt st6.data.dmem (off m0.regs.X0.toBitVec o) w) :
        NativeRustcVm.WordAt d (off m0.regs.X0.toBitVec o) w :=
      NativeRustcVm.BytesAt.of_sameOutside hh hd fun i hi hq ↦ by
        rw [NativeRustcVm.length_wordBytes] at hi
        rw [off, NativeRustcVm.addr_add_add, inRange_add_iff (by omega)] at hq
        omega
    simp only [hr, Option.bind_some, Option.map_some]
    refine ⟨⟨hw, NativeRustcVm.ewAt_iff.mpr ⟨kw (by native_decide) (by native_decide) w8, ?_, ?_⟩⟩,
      fun _ _ _ _ he ↦ ?_⟩
    · rw [off, NativeRustcVm.addr_add_add]
      exact kw (by native_decide) (by native_decide) w16
    · rw [off, NativeRustcVm.addr_add_add]
      exact kw (by native_decide) (by native_decide) w24
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨⟨-, rfl, rfl⟩, rfl⟩ := he
      exact ⟨hts.frame (fun q hq ↦ hkd q (hm6.kept hwf q hq)) (fun q hq ↦ (o_apart h hq).1) hsd,
        gkrStateWAt_keep hgs hsd fun q hq ↦ (o_apart h hq).2⟩

private theorem after_count (hp : Placed code k) (h : VerifyGkrPre a s0 m0)
    (hgl : ∀ s g, Spec (Labels.label NativeRustcVmArm.Vm.GkrLayers.entryLabel) (GkrLayersPre a s g) (GkrLayersPost a s g))
    {sh : EW} {s1 : TState} {m : MachineData} (hf : Frame m0 m)
    (h19 : m.regs.getXReg .X19 = m0.regs.X0) (h20 : m.regs.getXReg .X20 = m0.regs.X3)
    (h21 : m.regs.getXReg .X21 = m0.regs.X2) (h22 : m.regs.getXReg .X22 = m0.regs.X1)
    (hsh : NativeRustcVm.EWAt m.dmem (loc m0 0) sh)
    (hr : (verifyGkrGrandProducts m0.regs.X2.toNat).run s0 =
      (readScalar.run s1).bind fun y ↦
        ((gkrLayers m0.regs.X2.toNat ⟨#[sh, sh, y.1], #[]⟩).run y.2).bind fun z ↦
          some ((y.1, z.1.point, z.1.values), z.2))
    (hopt : OptEWAt m.dmem (loc m0 24) ((readScalar.run s1).map (·.1)))
    (hnext : NextAt m.dmem m0.regs.X1.toBitVec a (readScalar.run s1)) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  refine Fr.runBlock h.1 N_ge rfl hf (b3_in_code.trans hp.1 (by simp [b3])) run_b3 rfl rfl
    (by native_decide) (by native_decide) fun st hf3 hd3 hm3 hpc3 ↦ ?_
  have e19 : st.data.regs.getXReg .X19 = m0.regs.X0 := (reg_of hm3 rfl).trans h19
  cases hrs : readScalar.run s1 with
  | none =>
    rw [hrs] at hopt
    have hl : (Env.ofMachine m [(base m0 128, 128)]).load 0 24 4 = BitVec.ofNat 64 0 :=
      Transcript.load4_of_tag (w := 0) (.inl rfl) hopt
    have hc : SBool.eval (Env.ofMachine m [(base m0 128, 128)])
        (.not (.bit .W32 (.load 0 24 4) 0)) = true := by
      simp only [SBool.eval, Sym.eval, hl]; rfl
    simp only [PcOk, hc, ↓reduceIte] at hpc3
    exact at_pc (hpc3.trans (hp.label (j := b8Offset) label_5_at))
      (exit_none_count hp h hf3 e19 (by rw [hr, hrs]; rfl))
  | some y =>
    obtain ⟨cnt, s2⟩ := y
    rw [hrs] at hopt hnext
    simp only [Option.map_some, OptEWAt] at hopt
    have hl : (Env.ofMachine m [(base m0 128, 128)]).load 0 24 4 = BitVec.ofNat 64 1 :=
      Transcript.load4_of_tag (w := 1) (.inr rfl) hopt.1
    have hc : SBool.eval (Env.ofMachine m [(base m0 128, 128)])
        (.not (.bit .W32 (.load 0 24 4) 0)) = false := by
      simp only [SBool.eval, Sym.eval, hl]; rfl
    simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc3
    have hts2 := hnext cnt s2 rfl
    have hcnt : NativeRustcVm.EWAt m.dmem (loc m0 32) cnt := by
      simpa only [loc, off, NativeRustcVm.addr_add_add] using hopt.2
    rw [← hd3] at hsh hcnt hts2
    obtain ⟨s0w, s1w, s2w⟩ := ew_words hsh
    obtain ⟨c0w, c1w, c2w⟩ := ew_words hcnt
    have e20 : st.data.regs.getXReg .X20 = m0.regs.X3 := (reg_of hm3 rfl).trans h20
    have hgo := h.2.2.2.2.2.2.1
    have hwf4 := Bus.wf_frame2 h.1 N_ge hf3.kept ⟨hgo.1, hgo.2.1⟩ hgo.2.2.2.2.1
    have hm4 := match_frameW (n := 1592) h.1 N_ge rfl hf3.sp (r := .X20) (by rw [e20])
    refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hwf4 hpc3 hm4
      fun st4 hm4' hpc4 ↦ ?_
    have hf4 := frame_writes h hf3 hm4 hm4' hwf4 rfl (by native_decide) (b := m0.regs.X3.toBitVec)
      (n := 1592) (by native_decide) (fun _ _ hb ↦ Prod.mk.inj (Option.some.inj hb).symm)
      fun i hi ↦ .inr (.inr (show InRange m0.regs.X3.toBitVec 1592 _ from
        NativeRustcVm.inRange_add hi (by native_decide)))
    have hts4 : TStateAt st4.data.dmem m0.regs.X1.toBitVec a s2 := by
      refine hts2.frame (hm4'.kept hwf4) (fun q hq ↦ ?_) (hm4'.sameOutside hwf4)
      rcases hq with ⟨w, hw, b, sz, hb, h1, h2⟩
      have H : ∀ w ∈ (Bus.after b4 frP).mem,
          (w.r = 0 ∧ w.off + w.n ≤ 128) ∨ (w.r = 1 ∧ w.off + w.n ≤ 1592) := by
        rw [Bus.after_eq run_b4]
        native_decide
      rcases H w hw with ⟨h0, hle⟩ | ⟨h1', hle⟩
      · rw [h0] at hb
        obtain ⟨rfl, rfl⟩ := Option.some.inj hb
        exact frame_not_tstate (ctx h) ((Sym.inRange_iff (Bus.frame_mapped h.1 N_ge).2).2 ⟨by omega, by omega⟩)
      · rw [h1'] at hb
        obtain ⟨rfl, rfl⟩ := Option.some.inj hb
        have hnw : NativeRustcVm.NoWrap m0.regs.X3.toBitVec 1592 := hgo.2.1
        exact p_apart h ((Sym.inRange_iff hnw).2 ⟨by omega, by omega⟩)
    have w0 := word_copy hm4' (r := 1) (o := 0) rfl rfl (by native_decide) s0w (by native_decide)
    have w8 := word_copy hm4' (r := 1) (o := 8) rfl rfl (by native_decide) s1w (by native_decide)
    have w16 := word_copy hm4' (r := 1) (o := 16) rfl rfl (by native_decide) s2w (by native_decide)
    have w24 := word_copy hm4' (r := 1) (o := 24) rfl rfl (by native_decide) s0w (by native_decide)
    have w32 := word_copy hm4' (r := 1) (o := 32) rfl rfl (by native_decide) s1w (by native_decide)
    have w40 := word_copy hm4' (r := 1) (o := 40) rfl rfl (by native_decide) s2w (by native_decide)
    have w48 := word_copy hm4' (r := 1) (o := 48) rfl rfl (by native_decide) c0w (by native_decide)
    have w56 := word_copy hm4' (r := 1) (o := 56) rfl rfl (by native_decide) c1w (by native_decide)
    have w64 := word_copy hm4' (r := 1) (o := 64) rfl rfl (by native_decide) c2w (by native_decide)
    have w72 := Transcript.wordAt_write hm4' (r := 1) (o := 72) rfl (by native_decide) (v := .lit 0)
      (by native_decide)
    have hgs : GkrStateWAt st4.data.dmem m0.regs.X3.toBitVec ⟨#[sh, sh, cnt], #[]⟩ := by
      refine ⟨rfl, Bus.ewsAt_of_words [sh, sh, cnt] fun i hi ↦ ?_, ⟨Nat.zero_le _, w72,
        NativeRustcVm.ewsAt_nil _ _⟩⟩
      simp only [List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact ⟨w0, w8, w16⟩
      · exact ⟨w24, w32, w40⟩
      · exact ⟨w48, w56, w64⟩
    have w0' := word_copy hm4' (r := 0) (o := 56) rfl rfl (by native_decide) c0w (by native_decide)
    have w1' := word_copy hm4' (r := 0) (o := 64) rfl rfl (by native_decide) c1w (by native_decide)
    have w2' := word_copy hm4' (r := 0) (o := 72) rfl rfl (by native_decide) c2w (by native_decide)
    have hsave : Bus.FrameWords st4.data.dmem (base m0 128) [(56, cnt.c0), (64, cnt.c1), (72, cnt.c2)] := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact w0'
      · exact w1'
      · exact w2'
    have f0 : st4.data.regs.X0 = m0.regs.X1 :=
      (reg_of hm4' (r := .X0) (r' := .X22) rfl).trans ((reg_of hm3 rfl).trans h22)
    have f1 : st4.data.regs.X1 = m0.regs.X2 :=
      (reg_of hm4' (r := .X1) (r' := .X21) rfl).trans ((reg_of hm3 rfl).trans h21)
    have f2 : st4.data.regs.X2 = m0.regs.X3 :=
      UInt64.toBitVec_inj.mp ((hm4'.regs .X2 _ rfl).trans (Transcript.eval_ptr rfl))
    have f19 : st4.data.regs.getXReg .X19 = m0.regs.X0 := (reg_of hm4' rfl).trans e19
    have c := ctx h
    have hat := Fr.at_ c hf4 (outs_not_rc h)
    simp only [PcOk] at hpc4
    have confined : ∀ m', GkrLayersPost a s2 ⟨#[sh, sh, cnt], #[]⟩ st4.data m' →
        NativeRustcVm.SameOutside st4.data.dmem m'.dmem
          (fun q ↦ InRange (stackBelow st4.data gkrLayersStack) gkrLayersStack q ∨ outs m0 q) := by
      intro m' hq
      refine NativeRustcVm.SameOutside.mono hq.2.2.1 fun q hq' ↦ ?_
      rw [f0, f2] at hq'
      rcases hq' with hq' | hq' | hq'
      · exact .inr (.inr (.inl hq'))
      · exact .inr (.inr (.inr hq'))
      · exact .inl hq'
    refine Fr.callSpec hf4 h.1.2.1 le_gl keep_callee slots_le (outs_not_frame h)
      (hgl s2 ⟨#[sh, sh, cnt], #[]⟩) hpc4 ?_ (fun m' hq ↦ ⟨confined m' hq, hq.2.2.2⟩)
      fun m5 hf5 hq5 hcs5 ↦ ?_
    · refine ⟨hf4.stackOk h.1 rfl le_gl, c.rcAt hat le_gl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [f0]; exact hts4
      · rw [f0]; exact c.tstateOk hat le_gl
      · rw [f1]; exact (Nat.zero_add _).trans_le h.2.2.2.2.1
      · rw [f0, f2]; exact c.outOk_sub hat le_gl hgo
      · rw [f2]; exact hgs
    · have hwords := hsave.call hf4.sp (le_gl.trans h.1.2.1) (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> simp) (outs_not_frame h) (confined m5 hq5)
      have hroot : NativeRustcVm.EWAt m5.dmem (loc m0 56) cnt := by
        rw [NativeRustcVm.ewAt_iff, loc, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
        exact ⟨hwords (56, _) (by simp), hwords (64, _) (by simp), hwords (72, _) (by simp)⟩
      obtain ⟨hx0, hok, -, -⟩ := hq5
      rw [f1] at hx0 hok
      rw [f0, f2] at hok
      exact after_layers hp h hf5 ((hcs5 .X19 rfl).trans f19) hroot (by rw [hr, hrs]; rfl) hx0 hok

private theorem read_call (h : VerifyGkrPre a s0 m0) {s : TState} {st : MachineState} {next : Int64}
    (hrs : Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hf : Frame m0 st.data) (e0 : st.data.regs.X0.toBitVec = loc m0 24) (e1 : st.data.regs.X1 = m0.regs.X1)
    (hts : TStateAt st.data.dmem m0.regs.X1.toBitVec a s)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel ∧ retOf st.data = next)
    (cont : ∀ m, Frame m0 m →
      OptEWAt m.dmem (loc m0 24) ((readScalar.run s).map (·.1)) →
      NextAt m.dmem m0.regs.X1.toBitVec a (readScalar.run s) →
      (∀ r, calleeSaved r = true → m.regs.getXReg r = st.data.regs.getXReg r) →
      NativeRustcVm.SameOutside st.data.dmem m.dmem
        (fun q ↦ InRange (stackBelow st.data readScalarStack) readScalarStack q ∨ ReadBuf m0 q) →
      Eventually (step1 Host.exe) (Goal a s0 m0) ⟨m, next⟩) :
    Eventually (step1 Host.exe) (Goal a s0 m0) st := by
  have c := ctx h
  have hat := Fr.at_ c hf (outs_not_rc h)
  refine Fr.callLocal (o := 24) (n := 32) (X := ReadBuf m0) hf h.1.2.1 le_rs keep_callee
    (by native_decide) (by omega) (outs_not_frame h)
    (fun q hq ↦ hq.elim .inr fun h' ↦ .inl (.inr (.inl h'))) hrs hpc ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun q hq' ↦ ?_, hq.2.2.2⟩)
    fun m hfm hq hcs hs ↦ ?_
  · refine ⟨hf.stackOk h.1 rfl le_rs, c.rcAt hat le_rs, ?_, ?_, ?_⟩
    · rw [e1]; exact hts
    · rw [e1]; exact c.tstateOk hat le_rs
    · rw [e1, e0]; exact c.outOk hat le_rs (o := 24) (n := 32) (by omega)
  · rw [e0, e1] at hq'
    rcases hq' with hq' | hq' | hq'
    · exact .inr (.inl hq')
    · exact .inr (.inr hq')
    · exact .inl hq'
  · obtain ⟨ho, hn, -, -⟩ := hq
    rw [e0] at ho
    rw [e1] at hn
    exact cont m hfm ho hn hcs hs

private theorem keep_shared {m m' : MachineData} {sh : EW} (h : VerifyGkrPre a s0 m0)
    (hf : Frame m0 m) (hsh : NativeRustcVm.EWAt m.dmem (loc m0 0) sh)
    (hs : NativeRustcVm.SameOutside m.dmem m'.dmem
      (fun q ↦ InRange (stackBelow m readScalarStack) readScalarStack q ∨ ReadBuf m0 q)) :
    NativeRustcVm.EWAt m'.dmem (loc m0 0) sh := by
  have hF := N_ge.trans h.1.2.1
  refine keep_frame hf.sp (le_rs.trans h.1.2.1) hs
    (by rw [NativeRustcVm.length_ewBytes]; native_decide) (fun i hi hq ↦ ?_) hsh
  rw [NativeRustcVm.length_ewBytes] at hi
  rcases hq with hq | hq
  · exact not_loc hF (o := 24) (n := 32) (j := 0 + i) (by native_decide) (by omega) (.inl (by omega)) hq
  · exact outs_not_frame h _ (.inr (.inl hq))
      (NativeRustcVm.inRange_add (by omega) (by omega))

/-- **`verify_gkr_grand_products`'s contract.** -/
theorem verifyGkr_spec (hp : Placed code k)
    (hrs : ∀ s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s))
    (hgl : ∀ s g, Spec (Labels.label NativeRustcVmArm.Vm.GkrLayers.entryLabel) (GkrLayersPre a s g) (GkrLayersPost a s g)) :
    Spec (Labels.label NativeRustcVmArm.Vm.VerifyGkrGrandProducts.entryLabel) (VerifyGkrPre a s0) (VerifyGkrPost a s0) := by
  intro m0 h
  have hS := h.1
  have c := ctx h
  have hwf := Bus.wf_env0 hS (F := 128) N_ge
  have hm : Match (Bus.env0 m0 128) entryS m0 := Bus.match_entry hS N_ge rfl
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from
    hp.label (j := entryOffset) entry_at]
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm fun st hm1 hpc ↦ ?_
  have hf : Frame m0 st.data :=
    Fr.ofPrologue hS.2.1 N_ge hm1 hwf rfl (by native_decide) slots_le (by native_decide) (by native_decide)
  have hsame : NativeRustcVm.SameOutside m0.dmem st.data.dmem (InRange (base m0 128) 128) :=
    NativeRustcVm.SameOutside.mono (hm1.sameOutside hwf) fun q hq ↦
      Written.inRange (r := 0) rfl (Bus.frame_mapped hS N_ge).2 (by native_decide) hq
  have hts := h.2.2.1.frame (hm1.kept hwf) (fun q hq ↦ frame_not_tstate c hq) hsame
  have e0 : st.data.regs.X0.toBitVec = loc m0 24 := hm1.regs .X0 _ rfl
  have e1 : st.data.regs.X1 = m0.regs.X1 := reg_of hm1 (r := .X1) (r' := .X1) rfl
  have e19 : st.data.regs.getXReg .X19 = m0.regs.X0 := reg_of hm1 (r' := .X0) rfl
  have e20 : st.data.regs.getXReg .X20 = m0.regs.X3 := reg_of hm1 (r' := .X3) rfl
  have e21 : st.data.regs.getXReg .X21 = m0.regs.X2 := reg_of hm1 (r' := .X2) rfl
  have e22 : st.data.regs.getXReg .X22 = m0.regs.X1 := reg_of hm1 (r' := .X1) rfl
  refine read_call h (hrs s0) hf e0 e1 hts hpc fun m2 hf2 hopt hnext hs2 _ ↦ ?_
  refine Fr.runBlock hS N_ge rfl hf2 (b1_in_code.trans hp.1 (by simp [b1])) run_b1 rfl rfl
    (by native_decide) (by native_decide) fun st1 hf1 hd1 hm1' hpc1 ↦ ?_
  have g19 : st1.data.regs.getXReg .X19 = m0.regs.X0 := (reg_of hm1' rfl).trans ((hs2 .X19 rfl).trans e19)
  cases hr1 : readScalar.run s0 with
  | none =>
    rw [hr1] at hopt
    have hw : (Sym.load 0 24 8).eval (Env.ofMachine m2 [(base m0 128, 128)]) = 0#64 :=
      Transcript.load_ofMachine rfl hopt
    have hc : SBool.eval (Env.ofMachine m2 [(base m0 128, 128)])
        (.cmp .eq .W64 (.load 0 24 8) (.lit 0)) = true := by
      simp only [SBool.eval, hw]; rfl
    simp only [PcOk, hc, ↓reduceIte] at hpc1
    exact at_pc (hpc1.trans (hp.label (j := b7Offset) label_4_at))
      (exit_none hp h hf1 g19 (UInt64.toBitVec_inj.mp ((hm1'.regs .X8 _ rfl).trans hw))
        (by rw [verifyGkr_run, hr1]; rfl))
  | some y =>
    obtain ⟨sh, s1⟩ := y
    rw [hr1] at hopt hnext
    simp only [Option.map_some, OptEWAt] at hopt
    have hw : (Sym.load 0 24 8).eval (Env.ofMachine m2 [(base m0 128, 128)]) = 1#64 :=
      Transcript.load_ofMachine rfl hopt.1
    have hc : SBool.eval (Env.ofMachine m2 [(base m0 128, 128)])
        (.cmp .eq .W64 (.load 0 24 8) (.lit 0)) = false := by
      simp only [SBool.eval, hw]; rfl
    simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hsh : NativeRustcVm.EWAt m2.dmem (loc m0 32) sh := by
      simpa only [loc, off, NativeRustcVm.addr_add_add] using hopt.2
    have ht := hnext sh s1 rfl
    rw [← hd1] at hsh ht
    obtain ⟨sw0, sw1, sw2⟩ := ew_words hsh
    have hwf2 := Bus.wf_frame hS N_ge hf1.kept
    have hm2 := Bus.match_frame hS N_ge rfl hf1.sp
    refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf2 hpc1 hm2
      fun st2 hm2' hpc2 ↦ ?_
    have hf2' := frame_writes h hf1 hm2 hm2' hwf2 rfl (by native_decide) (b := 0) (n := 0)
      (by native_decide) (by simp) (by simp)
    have hs : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem (InRange (base m0 128) 128) :=
      NativeRustcVm.SameOutside.mono (hm2'.sameOutside hwf2) fun q hq ↦
        Written.inRange (r := 0) rfl (Bus.frame_mapped hS N_ge).2 (by native_decide) hq
    have ht2 := ht.frame (hm2'.kept hwf2) (fun q hq ↦ frame_not_tstate c hq) hs
    have w0 := word_copy hm2' (r := 0) (o := 0) rfl rfl (by native_decide) sw0 (by native_decide)
    have w1 := word_copy hm2' (r := 0) (o := 8) rfl rfl (by native_decide) sw1 (by native_decide)
    have w2 := word_copy hm2' (r := 0) (o := 16) rfl rfl (by native_decide) sw2 (by native_decide)
    have hshared : NativeRustcVm.EWAt st2.data.dmem (loc m0 0) sh := by
      rw [NativeRustcVm.ewAt_iff, loc, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
      exact ⟨w0, w1, w2⟩
    have k0 : st2.data.regs.X0.toBitVec = loc m0 24 := hm2'.regs .X0 _ rfl
    have k22 : st2.data.regs.getXReg .X22 = m0.regs.X1 :=
      (reg_of hm2' rfl).trans ((reg_of hm1' rfl).trans ((hs2 .X22 rfl).trans e22))
    have k1 : st2.data.regs.X1 = m0.regs.X1 :=
      (reg_of hm2' (r := .X1) (r' := .X22) rfl).trans ((reg_of hm1' rfl).trans ((hs2 .X22 rfl).trans e22))
    have k19 : st2.data.regs.getXReg .X19 = m0.regs.X0 := (reg_of hm2' rfl).trans g19
    have k20 : st2.data.regs.getXReg .X20 = m0.regs.X3 :=
      (reg_of hm2' rfl).trans ((reg_of hm1' rfl).trans ((hs2 .X20 rfl).trans e20))
    have k21 : st2.data.regs.getXReg .X21 = m0.regs.X2 :=
      (reg_of hm2' rfl).trans ((reg_of hm1' rfl).trans ((hs2 .X21 rfl).trans e21))
    refine read_call h (hrs s1) hf2' k0 k1 ht2 hpc2 fun m3 hf3 ho hn hcs3 hs3 ↦ ?_
    exact after_count hp h hgl hf3 ((hcs3 .X19 rfl).trans k19) ((hcs3 .X20 rfl).trans k20)
      ((hcs3 .X21 rfl).trans k21) ((hcs3 .X22 rfl).trans k22) (keep_shared h hf2' hshared hs3)
      (by rw [verifyGkr_run, hr1]; rfl) ho hn

end

end NativeRustcVmArm.Bus.VerifyGkr
