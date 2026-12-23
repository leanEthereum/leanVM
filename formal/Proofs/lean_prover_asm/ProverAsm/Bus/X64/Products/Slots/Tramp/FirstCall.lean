module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.First

/-!
# A slot trampoline's first task

After `b3` (`b23_run`, in `env2` of the state `stB` at `b2`), the slot's tag picks the branch.
`head_set` (a value): `b4` spills the slot's words and calls the closure on the claim's first task
(`first_call`), `b5` folds its value into them. `head_clear` (none): `b7` calls the closure, `b8`
takes its value. Both end at `FirstAt`, at `b9` (another task left) or, the claim's only task done,
at `b6` or the epilogue.
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open LeanVM.Parameters

public section

theorem ofNat_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  rw [beq_eq_decide, decide_eq_decide]
  exact ⟨fun he ↦ by
    have := congrArg BitVec.toNat he
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this,
    fun he ↦ by rw [he]⟩

section
variable [Host] {tc : TrampCode} {k S S' : Nat} {y : SlotView} {cell : BitVec 64} {tasks : Nat}
  {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {σ : RtState} {c : Claim} {m : MachineData}
  {val : Nat → List E} {out : Nat → DataMem → DataMem} {outs : Nat → List (BitVec 64 × Nat)}
  {Q : Nat → DataMem → Prop} {rt : Runtime}

/-- **The first task's call**, after `b4` or `b7` (`S0` in `env2` of `stB`), its buffer at
`fb + buf`. -/
theorem first_call (hcl : SlotTaskSpec S' tc.cl y tasks P inputs val outs Q)
    (hok : OutsOk y tasks W val out outs Q) (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m)
    (hrt : ProverAsm.Runtime.RtAt rt σ m.dmem) {stB : MachineData} (hT : MemOk (3 * tc.m3) S σ m stB.dmem)
    (hr15 : reg stB .r15 = BitVec.ofNat 64 c.start) {ret : BitVec 64} {S0 : SState} {st : MachineState}
    (hm : Match (env2 (3 * tc.m3) m y c.worker stB ret) S0 st.data) (hpc : st.pc = Kraken.label! tc.cl)
    {buf : Nat} (hb1 : 8 ≤ buf) (hb2 : buf + 32 * (3 * tc.m3) + 48 ≤ fr (3 * tc.m3))
    (hrdi : S0.reg .rdi = some (.ptr 0 buf)) (hrsi : S0.reg .rsi = some (.load 3 0 8))
    (hrdx : S0.reg .rdx = some (.reg .r15)) (hrsp : S0.reg .rsp = some (.ptr 0 0))
    (hwr : ∀ w ∈ S0.mem, (w.r = 0 ∧ w.off + w.n ≤ fr (3 * tc.m3) - 48) ∨ (w.r = 4 ∧ w.off + w.n ≤ 8))
    (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧
      rspOf st'.data = fb (3 * tc.m3) m + 8#64 ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧
      EsAt st'.data.dmem (fb (3 * tc.m3) m + BitVec.ofNat 64 buf) (val c.start) ∧
      Mid S y c.worker m (eT out c stB.dmem (c.start + 1)) st'.data.dmem ∧
      (∀ o, 8 ≤ o → o < fr (3 * tc.m3) + 8 → (o < buf ∨ buf + 32 * (3 * tc.m3) ≤ o) →
        st'.data.dmem.get? (fb (3 * tc.m3) m + BitVec.ofNat 64 o) =
          st.data.dmem.get? (fb (3 * tc.m3) m + BitVec.ofNat 64 o)) ∧
      st'.data.df = false) ∨ AtStop st') st := by
  have hwf := hx.env2_wf hT.kept (fun p hp ↦ hx.JS_dT hT hp) ret
  have hmid : Mid S y c.worker m stB.dmem st.data.dmem := hx.mid_slot hm hwf rfl rfl hwr
  rw [← eT_start (out := out) (c := c) (dT := stB.dmem)] at hmid
  have hreg : ∀ r v, S0.reg r = some v → reg st.data r = v.eval (env2 (3 * tc.m3) m y c.worker stB ret) :=
    fun r v h ↦ hm.regs r v h
  refine task_call hcl hok hx hrt hT hpc ?_ hb1 hb2 ?_ ?_ (le_refl _) hx.claim.1 ?_ hmid hdf
  · show reg st.data .rsp = _
    rw [hreg _ _ hrsp]
    exact BitVec.add_zero _
  · rw [hreg _ _ hrdi]
    show fb (3 * tc.m3) m + BitVec.ofInt 64 ((buf : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]
  · rw [hreg _ _ hrsi]; exact hx.env2_env hT ret
  · rw [hreg _ _ hrdx]; exact hr15

/-- **The first task, the slot holding a value**: `b4`, the call, `b5`. -/
theorem head_set (hp : Placed tc.code k) (hcl : SlotTaskSpec S' tc.cl y tasks P inputs val outs Q)
    (hok : OutsOk y tasks W val out outs Q) (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m)
    (hrt : ProverAsm.Runtime.RtAt rt σ m.dmem) {stB : MachineData} (hT : MemOk (3 * tc.m3) S σ m stB.dmem)
    (hstride : y.stride = tc.stride) (hrax : reg stB .rax = BitVec.ofNat 64 c.worker)
    (hbx : reg stB .rbx = BitVec.ofNat 64 c.stop) (hr15 : reg stB .r15 = BitVec.ofNat 64 c.start)
    (htag : wordOf stB.dmem (y.slot c.worker) 8 % 2 = 1) {st : MachineState}
    (hm : Match (env2 (3 * tc.m3) m y c.worker stB (Host.addrOf (k + tc.o 4 + (tc.b 4).length)).toBitVec)
      (tc.s 3) st.data)
    (hpc : st.pc = Host.addrOf (k + tc.o 4)) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ (FirstAt tc S y val out c m stB.dmem st' ∧
      (st'.pc = Host.addrOf (k + tc.o 9) ∧ c.start + 1 < c.stop ∨
        st'.pc = Host.addrOf (k + tc.o 6) ∧ c.start + 1 = c.stop)) ∨ AtStop st') st := by
  have hn := hx.hn
  have hk3 := hx.hk
  have hstop : c.stop < 2 ^ 64 := by rw [← hx.rdx]; exact (reg m .rdx).isLt
  let n := 3 * tc.m3
  let E := env2 n m y c.worker stB (Host.addrOf (k + tc.o 4 + (tc.b 4).length)).toBitVec
  have hwf : E.WFRo := hx.env2_wf hT.kept (fun p hp ↦ hx.JS_dT hT hp) _
  refine exec_at_ro (blk_at hp (i := 4) (by decide)) tc.r4 hwf (fun _ _ ↦ rfl) hpc hm
    fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hrdi, hrsi, hrdx, hrsp, hr12, hr13, hr14, hrbp, hkeep, hsp, hwr⟩ := tc.f4
  have hreg4 : ∀ r v, (tc.s 4).reg r = some v → reg st4.data r = v.eval E := fun r v h ↦ hm4.regs r v h
  have hb0 : E.regions[0]? = some (fb n m, fr n + 8) := rfl
  -- The spills: the slot's words.
  have hspill : ∀ r < n, ∀ j < 4, WordAt st4.data.dmem (fb n m + BitVec.ofNat 64 (sp n r + 8 * j)) 8
      (accW (y.vals stB.dmem (y.slot c.worker)) (4 * r + j)).toNat := fun r hr j hj ↦ by
    have hw := wordAt_spill hm4 hb0 (by unfold sp fr; omega) (hsp r hr j hj)
    have he : (Sym.load 4 (8 + 32 * r + 8 * j) 8).eval E = accW (y.vals stB.dmem (y.slot c.worker)) (4 * r + j) := by
      rw [accW_vals _ _ _ (by omega), ite_eq_left_of_eq_true _ _ (eq_true htag)]
      simp only [Sym.eval]
      rw [load_eq_wordOf]
      show BitVec.ofNat 64 (wordOf stB.dmem (y.slot c.worker + _) 8) = _
      rw [off, show 8 + 8 * (4 * r + j) = 8 + 32 * r + 8 * j by omega]
    rwa [he] at hw
  have hr12' : reg st4.data .r12 = y.slot c.worker := by
    rw [hreg4 _ _ hr12]; exact hx.env2_sa hT hstride hrax _
  have hr14' : reg st4.data .r14 = y.env := by rw [hreg4 _ _ hr14]; exact hx.env2_env hT _
  have hbp' : reg st4.data .rbp = BitVec.ofNat 64 (c.start + 1) := by
    rw [hreg4 _ _ hrbp]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg stB .r15 + _ = _
    rw [hr15]
    exact (BitVec.ofNat_add _ _).symm
  have hbx' : reg st4.data .rbx = BitVec.ofNat 64 c.stop :=
    (reg_of_keepsAll hreg4 hkeep (r := .rbx) (by simp)).trans hbx
  refine Eventually.bind (first_call hcl hok hx hrt hT hr15 hm4 hpc4.1 (buf := bufA n)
    (by unfold bufA; omega) (by unfold bufA fr; omega) hrdi hrsi hrdx hrsp hwr (hm4.df.trans (hm.df.symm.trans hdf)))
    fun st5 h5 ↦ h5.elim (fun ⟨hpc5, hrsp5, hsv5, hes5, hmid5, hfr5, hdf5⟩ ↦ ?_) fun hs ↦ .done _ (.inr hs)
  have hpc5' : st5.pc = Host.addrOf (k + tc.o 5) := by
    rw [hpc5, hpc4.2, Nat.add_assoc, tc.next 4 (by simp)]
  let E5 := Env.ofMachine st5.data [(fb n m, fr n + 8)] (fun _ ↦ 0) 0
  have hwf5 : E5.WF := envF_wf (hx.frame_mid hok hT hmid5) hx.frame_noWrap 0
  have hm5 : Match E5 (frS n) st5.data :=
    match_ofMachine (m := st5.data) (regions := [(fb n m, fr n + 8)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [fr n + 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := []) ⟨rfl, trivial⟩ ⟨by show rspOf st5.data = _ + BitVec.ofInt 64 8; rw [hrsp5]; rfl, trivial⟩
      trivial trivial trivial
  refine exec_at (blk_at hp (i := 5) (by decide)) tc.r5 hwf5 (fun _ h ↦ by cases h) hpc5' hm5
    fun st6 hm6 hpc6 ↦ ?_
  obtain ⟨hrsp6, hr136, hkeep6, hmem6, hv6⟩ := tc.f5
  have hreg6 : ∀ r v, (tc.s 5).reg r = some v → reg st6.data r = v.eval E5 := fun r v h ↦ hm6.regs r v h
  have k6 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg st6.data r = reg st5.data r :=
    fun r hr ↦ reg_of_keepsAll hreg6 hkeep6 hr
  have hL : ∀ o, E5.load 0 o 8 = BitVec.ofNat 64 (wordOf st5.data.dmem (fb n m + BitVec.ofNat 64 o) 8) :=
    fun o ↦ load_eq_wordOf _ 0 o
  have hv0len : (y.vals stB.dmem (y.slot c.worker)).length = y.k := SlotView.length_vals _ _
  have hym : YAt n st6.data (accW (acc y val c stB.dmem (c.start + 1))) := fun r hr j hj ↦ by
    rw [lane_of_match hm6 (hv6 r hr) hj]
    split
    · rename_i hj4
      have hw : 4 * r + j < 3 * y.k := by omega
      have hs5 : WordAt st5.data.dmem (fb n m + BitVec.ofNat 64 (sp n r + 8 * j)) 8
          (accW (y.vals stB.dmem (y.slot c.worker)) (4 * r + j)).toNat :=
        (hspill r hr j hj4).of_agree fun t ht ↦ by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hfr5 _ (by unfold sp; omega) (by unfold sp fr; omega) (.inl (by unfold sp bufA; omega))
      have hbuf : BitVec.ofNat 64 (wordOf st5.data.dmem (fb n m + BitVec.ofNat 64 (bufA n + 32 * r + 8 * j)) 8) =
          accW (val c.start) (4 * r + j) := by
        have := wordOf_esAt hes5 (w := 4 * r + j) (by rw [hok.len]; omega)
        rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add,
          show bufA n + 8 * (4 * r + j) = bufA n + 32 * r + 8 * j by omega] at this
      simp only [xorLane, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hL, hL, ofNat_wordOf hs5, hbuf, accW_accAt_succ hok.len (le_refl _) hv0len hw, accAt_start]
    · rfl
  have hbx5 : reg st5.data .rbx = BitVec.ofNat 64 c.stop := by rw [hsv5 .rbx rfl, hbx']
  have hbp5 : reg st5.data .rbp = BitVec.ofNat 64 (c.start + 1) := by rw [hsv5 .rbp rfl, hbp']
  have hF : FirstAt tc S y val out c m stB.dmem st6 :=
    ⟨by show reg st6.data .rsp = _; rw [hreg6 _ _ hrsp6]; rfl, by rw [k6 .rbx (by simp), hbx5],
      by rw [k6 .rbp (by simp), hbp5], by rw [k6 .r12 (by simp), hsv5 .r12 rfl, hr12'],
      by rw [hreg6 _ _ hr136]; rfl, by rw [k6 .r14 (by simp), hsv5 .r14 rfl, hr14'], hym,
      (hm6.dmem_eq hwf5 hmem6) ▸ hmid5, hm6.df.trans hdf5⟩
  have hs1 : c.start + 1 < 2 ^ 64 := by have := hx.claim.1; omega
  have hcond : (SBool.not (.cmp .eq .W64 (.reg .rbp) (.reg .rbx))).eval E5 = !decide (c.start + 1 = c.stop) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    show (!(reg st5.data .rbp == reg st5.data .rbx)) = _
    rw [hbp5, hbx5, ofNat_beq hs1 hstop]
  by_cases hlast : c.start + 1 = c.stop
  · have hpc6' := pc_cond_false hpc6 (by rw [hcond, decide_eq_true hlast]; rfl)
    rw [Nat.add_assoc, tc.next 5 (by simp)] at hpc6'
    exact .done _ (.inl ⟨hF, .inr ⟨hpc6', hlast⟩⟩)
  · have hpc6' := pc_cond_true hpc6 (by rw [hcond, decide_eq_false hlast]; rfl)
    exact .done _ (.inl ⟨hF, .inl ⟨by rw [hpc6', hp.label tc.l6_at], by have := hx.claim.1; omega⟩⟩)

/-- **The first task, the slot holding none**: `b7`, the call, `b8`. -/
theorem head_clear (hp : Placed tc.code k) (hcl : SlotTaskSpec S' tc.cl y tasks P inputs val outs Q)
    (hok : OutsOk y tasks W val out outs Q) (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m)
    (hrt : ProverAsm.Runtime.RtAt rt σ m.dmem) {stB : MachineData} (hT : MemOk (3 * tc.m3) S σ m stB.dmem)
    (hstride : y.stride = tc.stride) (hrax : reg stB .rax = BitVec.ofNat 64 c.worker)
    (hbx : reg stB .rbx = BitVec.ofNat 64 c.stop) (hr15 : reg stB .r15 = BitVec.ofNat 64 c.start)
    (htag : ¬ wordOf stB.dmem (y.slot c.worker) 8 % 2 = 1) {st : MachineState}
    (hm : Match (env2 (3 * tc.m3) m y c.worker stB (Host.addrOf (k + tc.o 7 + (tc.b 7).length)).toBitVec)
      (tc.s 3) st.data)
    (hpc : st.pc = Host.addrOf (k + tc.o 7)) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ (FirstAt tc S y val out c m stB.dmem st' ∧
      (st'.pc = Host.addrOf (k + tc.o 9) ∧ c.start + 1 < c.stop ∨
        st'.pc = Host.addrOf (k + tc.o 12) ∧ c.start + 1 = c.stop)) ∨ AtStop st') st := by
  have hn := hx.hn
  have hk3 := hx.hk
  have hstop : c.stop < 2 ^ 64 := by rw [← hx.rdx]; exact (reg m .rdx).isLt
  let n := 3 * tc.m3
  let E := env2 n m y c.worker stB (Host.addrOf (k + tc.o 7 + (tc.b 7).length)).toBitVec
  have hwf : E.WFRo := hx.env2_wf hT.kept (fun p hp ↦ hx.JS_dT hT hp) _
  refine exec_at_ro (blk_at hp (i := 7) (by decide)) tc.r7 hwf (fun _ _ ↦ rfl) hpc hm
    fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hrdi, hrsi, hrdx, hrsp, hr12, hr13, hr14, hrbp, hkeep, hwr⟩ := tc.f7
  have hreg4 : ∀ r v, (tc.s 7).reg r = some v → reg st4.data r = v.eval E := fun r v h ↦ hm4.regs r v h
  have hr12' : reg st4.data .r12 = y.slot c.worker := by
    rw [hreg4 _ _ hr12]; exact hx.env2_sa hT hstride hrax _
  have hr14' : reg st4.data .r14 = y.env := by rw [hreg4 _ _ hr14]; exact hx.env2_env hT _
  have hbp' : reg st4.data .rbp = BitVec.ofNat 64 (c.start + 1) := by
    rw [hreg4 _ _ hrbp]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg stB .r15 + _ = _
    rw [hr15]
    exact (BitVec.ofNat_add _ _).symm
  have hbx' : reg st4.data .rbx = BitVec.ofNat 64 c.stop :=
    (reg_of_keepsAll hreg4 hkeep (r := .rbx) (by simp)).trans hbx
  refine Eventually.bind (first_call hcl hok hx hrt hT hr15 hm4 hpc4.1 (buf := bufB n)
    (by unfold bufB; omega) (by unfold bufB fr; omega) hrdi hrsi hrdx hrsp hwr (hm4.df.trans (hm.df.symm.trans hdf)))
    fun st5 h5 ↦ h5.elim (fun ⟨hpc5, hrsp5, hsv5, hes5, hmid5, _, hdf5⟩ ↦ ?_) fun hs ↦ .done _ (.inr hs)
  have hpc5' : st5.pc = Host.addrOf (k + tc.o 8) := by
    rw [hpc5, hpc4.2, Nat.add_assoc, tc.next 7 (by simp)]
  let E5 := Env.ofMachine st5.data [(fb n m, fr n + 8)] (fun _ ↦ 0) 0
  have hwf5 : E5.WF := envF_wf (hx.frame_mid hok hT hmid5) hx.frame_noWrap 0
  have hm5 : Match E5 (frS n) st5.data :=
    match_ofMachine (m := st5.data) (regions := [(fb n m, fr n + 8)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [fr n + 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := []) ⟨rfl, trivial⟩ ⟨by show rspOf st5.data = _ + BitVec.ofInt 64 8; rw [hrsp5]; rfl, trivial⟩
      trivial trivial trivial
  refine exec_at (blk_at hp (i := 8) (by decide)) tc.r8 hwf5 (fun _ h ↦ by cases h) hpc5' hm5
    fun st6 hm6 hpc6 ↦ ?_
  obtain ⟨hrsp6, hr136, hkeep6, hmem6, hv6⟩ := tc.f8
  have hreg6 : ∀ r v, (tc.s 8).reg r = some v → reg st6.data r = v.eval E5 := fun r v h ↦ hm6.regs r v h
  have k6 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg st6.data r = reg st5.data r :=
    fun r hr ↦ reg_of_keepsAll hreg6 hkeep6 hr
  have hv0len : (y.vals stB.dmem (y.slot c.worker)).length = y.k := SlotView.length_vals _ _
  have hym : YAt n st6.data (accW (acc y val c stB.dmem (c.start + 1))) := fun r hr j hj ↦ by
    rw [lane_of_match hm6 (hv6 r hr) hj]
    split
    · rename_i hj4
      have hw : 4 * r + j < 3 * y.k := by omega
      have hbuf := wordOf_esAt hes5 (w := 4 * r + j) (by rw [hok.len]; omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add,
        show bufB n + 8 * (4 * r + j) = bufB n + 32 * r + 8 * j by omega] at hbuf
      simp only [Sym.eval]
      rw [load_eq_wordOf]
      show BitVec.ofNat 64 (wordOf st5.data.dmem (fb n m + _) 8) = _
      rw [hbuf, accW_accAt_succ hok.len (le_refl _) hv0len hw, accAt_start, accW_vals _ _ _ hw,
        ite_eq_right_iff.mpr fun h ↦ absurd h htag]
      exact BitVec.zero_xor.symm
    · rfl
  have hbx5 : reg st5.data .rbx = BitVec.ofNat 64 c.stop := by rw [hsv5 .rbx rfl, hbx']
  have hbp5 : reg st5.data .rbp = BitVec.ofNat 64 (c.start + 1) := by rw [hsv5 .rbp rfl, hbp']
  have hF : FirstAt tc S y val out c m stB.dmem st6 :=
    ⟨by show reg st6.data .rsp = _; rw [hreg6 _ _ hrsp6]; rfl, by rw [k6 .rbx (by simp), hbx5],
      by rw [k6 .rbp (by simp), hbp5], by rw [k6 .r12 (by simp), hsv5 .r12 rfl, hr12'],
      by rw [hreg6 _ _ hr136]; rfl, by rw [k6 .r14 (by simp), hsv5 .r14 rfl, hr14'], hym,
      (hm6.dmem_eq hwf5 hmem6) ▸ hmid5, hm6.df.trans hdf5⟩
  have hs1 : c.start + 1 < 2 ^ 64 := by have := hx.claim.1; omega
  have hcond : (SBool.cmp .eq .W64 (.reg .rbp) (.reg .rbx)).eval E5 = decide (c.start + 1 = c.stop) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    show (reg st5.data .rbp == reg st5.data .rbx) = _
    rw [hbp5, hbx5, ofNat_beq hs1 hstop]
  by_cases hlast : c.start + 1 = c.stop
  · have hpc6' := pc_cond_true hpc6 (by rw [hcond, decide_eq_true hlast])
    exact .done _ (.inl ⟨hF, .inr ⟨by rw [hpc6', hp.label tc.l8_at], hlast⟩⟩)
  · have hpc6' := pc_cond_false hpc6 (by rw [hcond, decide_eq_false hlast])
    rw [Nat.add_assoc, tc.next 8 (by simp)] at hpc6'
    exact .done _ (.inl ⟨hF, .inl ⟨hpc6', by have := hx.claim.1; omega⟩⟩)

end

end

end ProverAsm.Bus.X64.Products.Tramp
