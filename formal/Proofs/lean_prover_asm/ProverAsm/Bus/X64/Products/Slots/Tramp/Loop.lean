module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.Call
public import ProverAsm.Bus.X64.Products.Slots.Words

/-!
# A slot trampoline's loop over the claim's tasks

`acc`: the slot's values after the claim's tasks before `i` (`accAt`), from the slot's values after
`__tls_get_addr`. `YAt`: the `ymm`s hold its words (`accW`), lane `j` of `ymm r` word `4 r + j`, the
upper lanes zero. `LoopAt`: the machine at the loop's head (`L7`, `b10`) before task `i`; `EpiAt`: at
the epilogue (`L8`, `b12`) with every task folded in. `loop_step`: `b10` spills the `ymm`s and calls
the closure on task `i` (`task_call`), `b11` folds its value in and branches back, or past the last
task on to the epilogue. `loop_run`: by induction on the tasks left.
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open LeanVM.Parameters

@[expose] public section

/-- The `ymm`s hold the words `a`: lane `j < 4` of `ymm r` word `4 r + j`, the upper lanes zero. -/
def YAt (n : Nat) (st : MachineData) (a : Nat → BitVec 64) : Prop :=
  ∀ r < n, ∀ j < 8, lane64 (st.zmms.get512 (ymm r)) j = if j < 4 then a (4 * r + j) else 0

/-- The slot's values after the claim's tasks before `i`, from its values in `dT`. -/
abbrev acc (y : SlotView) (val : Nat → List E) (c : Claim) (dT : DataMem) (i : Nat) : List E :=
  accAt val c.start (y.vals dT (y.slot c.worker)) i

/-- At the loop's head (`L7`) before task `i`. -/
structure LoopAt [Host] (tc : TrampCode) (k S : Nat) (y : SlotView) (val : Nat → List E)
    (out : Nat → DataMem → DataMem) (c : Claim) (m : MachineData) (dT : DataMem) (i : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + tc.o 10)
  sp : rspOf st.data = fb (3 * tc.m3) m + 8#64
  bx : reg st.data .rbx = BitVec.ofNat 64 c.stop
  dx : reg st.data .rdx = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = y.slot c.worker
  r13 : reg st.data .r13 = 1#64
  r14 : reg st.data .r14 = y.env
  r15 : reg st.data .r15 = fb (3 * tc.m3) m + BitVec.ofNat 64 (bufA (3 * tc.m3))
  ym : YAt (3 * tc.m3) st.data (accW (acc y val c dT i))
  mid : Mid S y c.worker m (eT out c dT i) st.data.dmem
  df : st.data.df = false
  lo : c.start ≤ i
  hi : i < c.stop

/-- At the epilogue (`L8`), every task done. -/
structure EpiAt [Host] (tc : TrampCode) (k S : Nat) (y : SlotView) (val : Nat → List E)
    (out : Nat → DataMem → DataMem) (c : Claim) (m : MachineData) (dT : DataMem) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + tc.o 12)
  sp : rspOf st.data = fb (3 * tc.m3) m + 8#64
  r12 : reg st.data .r12 = y.slot c.worker
  r13 : reg st.data .r13 = 1#64
  ym : YAt (3 * tc.m3) st.data (accW (acc y val c dT c.stop))
  mid : Mid S y c.worker m (eT out c dT c.stop) st.data.dmem
  df : st.data.df = false

end

public section

theorem withY_succ (n : Nat) (S : SState) :
    withY (n + 1) S = (withY n S).setVReg (ymm n) (mkLanes 4 (.vreg (ymm n))) := by
  unfold withY
  rw [List.range_succ, List.foldl_append]
  rfl

/-- **The `ymm`s' lanes as atoms** may be added, their upper lanes zero. -/
theorem match_withY [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hz : ∀ r, env.zmms r = m.zmms.get512 r) {a : Nat → BitVec 64} :
    ∀ {n : Nat}, YAt n m a → Match env (withY n S) m
  | 0, _ => hm
  | n + 1, hy => by
    rw [withY_succ]
    refine (match_withY hm hz (n := n) fun r hr ↦ hy r (by omega)).withVReg _ fun j hj ↦ ?_
    have hj8 : j < 8 := by have : AvxWidth.W512.bits = 512 := rfl; omega
    rw [vlaneAt_mkLanes]
    split
    · show _ = lane64 (env.zmms (ymm n)) j
      rw [hz]
    · rename_i hj4
      rw [hy n (by omega) j hj8, ite_eq_right_iff.mpr fun h ↦ absurd h hj4]
      rfl

/-- A `ymm`'s lanes after a block that leaves four of them. -/
theorem lane_of_match [Kraken.Labels] {env : Env} {S : SState} {st : MachineData} (hm : Match env S st)
    {r : RegMm} {f : Nat → Sym} (h : S.vreg r = some (mkLanes 4 f)) {j : Nat} (hj : j < 8) :
    lane64 (st.zmms.get512 r) j = if j < 4 then (f j).eval env else 0 := by
  rw [hm.vregs r _ h j (by show 64 * j < 512; omega), vlaneAt_mkLanes]
  split <;> rfl

/-- A spill's word. -/
theorem wordAt_spill [Kraken.Labels] {env : Env} {S : SState} {st : MachineData} (hm : Match env S st)
    {b : BitVec 64} {sz o : Nat} (hb : env.regions[0]? = some (b, sz)) (ho : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ t < 8, findWrite 0 (o + t) S.mem = some (v, t)) :
    WordAt st.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
  wordAt_of_bytesAt (hm.bytesAt_write hb ho hw)

/-- The frame's environment is well formed while its bytes are mapped. -/
theorem envF_wf {n : Nat} {m st : MachineData} (hmap : Mapped st.dmem (fb n m) (fr n + 8))
    (hnw : (fb n m).toNat + (fr n + 8) ≤ 2 ^ 64) (ret : BitVec 64) :
    (Env.ofMachine st [(fb n m, fr n + 8)] (fun _ ↦ 0) ret).WF :=
  Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)

section
variable [Host] {tc : TrampCode} {k S S' : Nat} {y : SlotView} {cell : BitVec 64} {tasks : Nat}
  {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {σ : RtState} {c : Claim} {m : MachineData}
  {val : Nat → List E} {out : Nat → DataMem → DataMem} {outs : Nat → List (BitVec 64 × Nat)}
  {Q : Nat → DataMem → Prop} {rt : Runtime} {dT : DataMem}

/-- The frame is mapped along the claim. -/
theorem Ctx.frame_mid (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m)
    (hok : OutsOk y tasks W val out outs Q) (hT : MemOk (3 * tc.m3) S σ m dT) {i : Nat}
    {d : DataMem} (hmid : Mid S y c.worker m (eT out c dT i) d) :
    Mapped d (fb (3 * tc.m3) m) (fr (3 * tc.m3) + 8) := fun j hj ↦
  hmid.2 _ (eT_kept hok.loc i _ (hT.kept _ (hx.frame_off hj) (hx.frame_mapped j hj)))

/-- A block that writes only the frame below its saved registers keeps `Mid`. -/
theorem Ctx.mid_frame (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m) {env : Env}
    {S0 : SState} {st : MachineData} (hm : Match env S0 st) (hwf : env.WF)
    (hb : env.regions[0]? = some (fb (3 * tc.m3) m, fr (3 * tc.m3) + 8))
    (hwr : ∀ w ∈ S0.mem, w.r = 0 ∧ w.off + w.n ≤ fr (3 * tc.m3) - 48) {e : DataMem}
    (hmid : Mid S y c.worker m e env.mem0) : Mid S y c.worker m e st.dmem := by
  have h1 := hx.rsp_ge
  have hfb := hx.fb_toNat
  have hfS := hx.fr_le
  refine ⟨fun p hp ↦ ?_, fun q hq ↦ hm.kept hwf q (hmid.2 q hq)⟩
  have hnw : ¬ Written env S0 p := fun ⟨w, hw, b, sz, hbs, hb1, hb2⟩ ↦ hp (.inl (by
    obtain ⟨hr, hle⟩ := hwr w hw
    rw [hr, hb, Option.some.injEq, Prod.mk.injEq] at hbs
    obtain ⟨rfl, rfl⟩ := hbs
    rw [low_iff hx]
    omega))
  rw [hm.get?_mem0 hwf hnw]
  exact hmid.1 p hp

/-- **One turn of the loop**: from `L7` before task `i`, task `i`'s value folded in, at `L7` before
task `i + 1` or, past the last task, at the epilogue; or at a stop entry. -/
theorem loop_step (hp : Placed tc.code k) (hcl : SlotTaskSpec S' tc.cl y tasks P inputs val outs Q)
    (hok : OutsOk y tasks W val out outs Q) (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m)
    (hrt : ProverAsm.Runtime.RtAt rt σ m.dmem) (hT : MemOk (3 * tc.m3) S σ m dT) {i : Nat} {st : MachineState}
    (h : LoopAt tc k S y val out c m dT i st) :
    Eventually (step1 Host.exe) (fun st' ↦ LoopAt tc k S y val out c m dT (i + 1) st' ∨
      EpiAt tc k S y val out c m dT st' ∨ AtStop st') st := by
  have hn := hx.hn
  have hk3 := hx.hk
  have hfb := hx.fb_toNat
  have h1 := hx.rsp_ge
  have hfS := hx.fr_le
  have hstop : c.stop < 2 ^ 64 := by rw [← hx.rdx]; exact (reg m .rdx).isLt
  let n := 3 * tc.m3
  let ret := (Host.addrOf (k + tc.o 10 + (tc.b 10).length)).toBitVec
  let E0 := Env.ofMachine st.data [(fb n m, fr n + 8)] (fun _ ↦ 0) ret
  have hwf : E0.WF := envF_wf (hx.frame_mid hok hT h.mid) hx.frame_noWrap ret
  have hm : Match E0 (yS n) st.data :=
    match_withY (match_ofMachine (m := st.data) (regions := [(fb n m, fr n + 8)]) (vars := fun _ ↦ 0)
      (ret := ret) (sregions := [fr n + 8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show rspOf st.data = fb n m + BitVec.ofInt 64 8; rw [h.sp]; rfl, trivial⟩ trivial trivial
      trivial) (fun _ ↦ rfl) h.ym
  refine exec_at (blk_at hp (i := 10) (by decide)) tc.r10 hwf (fun _ _ ↦ rfl) h.pc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hrdi, hrsi, hrsp, hrbp, hkeep, hsp, hwr⟩ := tc.f10
  have hreg1 : ∀ r v, (tc.s 10).reg r = some v → reg st1.data r = v.eval E0 := fun r v hv ↦ hm1.regs r v hv
  have kreg : ∀ r ∈ [Reg64.rdx, .rbx, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll hreg1 hkeep hr
  have hb0 : E0.regions[0]? = some (fb n m, fr n + 8) := rfl
  -- The spills: `ymm r`'s lanes at `sp n r`.
  have hspill : ∀ r < n, ∀ j < 4, WordAt st1.data.dmem (fb n m + BitVec.ofNat 64 (sp n r + 8 * j)) 8
      (lane64 (st.data.zmms.get512 (ymm r)) j).toNat := fun r hr j hj ↦
    wordAt_spill hm1 hb0 (by unfold sp fr; omega) (hsp r hr j hj)
  have hmid1 : Mid S y c.worker m (eT out c dT i) st1.data.dmem :=
    hx.mid_frame hm1 hwf hb0 (fun w hw ↦ hwr w hw) h.mid
  have hrsp1 : rspOf st1.data = fb n m := by
    show reg st1.data .rsp = _; rw [hreg1 _ _ hrsp]; exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = fb n m + BitVec.ofNat 64 (bufA n) := by
    rw [hreg1 _ _ hrdi]; exact h.r15
  have hrsi1 : reg st1.data .rsi = y.env := by rw [hreg1 _ _ hrsi]; exact h.r14
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 i := (kreg .rdx (by simp)).trans h.dx
  have hrbp1 : reg st1.data .rbp = BitVec.ofNat 64 (i + 1) := by
    rw [hreg1 _ _ hrbp]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg st.data .rdx + _ = _
    rw [h.dx]
    exact (BitVec.ofNat_add _ _).symm
  refine Eventually.bind (task_call hcl hok hx hrt hT hpc1.1 hrsp1 (buf := bufA n) (by unfold bufA; omega)
    (by unfold bufA fr; omega) hrdi1 hrsi1 h.lo h.hi hrdx1 hmid1 (hm1.df.trans h.df))
    fun st2 h2 ↦ h2.elim (fun ⟨hpc2, hrsp2, hsv2, hes2, hmid2, hfr2, hdf2⟩ ↦ ?_) fun hs ↦ .done _ (.inr (.inr hs))
  -- After the call: `b11` from the frame.
  have hpc2' : st2.pc = Host.addrOf (k + tc.o 11) := by
    rw [hpc2, hpc1.2, Nat.add_assoc, tc.next 10 (by simp)]
  let E2 := Env.ofMachine st2.data [(fb n m, fr n + 8)] (fun _ ↦ 0) 0
  have hwf2 : E2.WF := envF_wf (hx.frame_mid hok hT hmid2) hx.frame_noWrap 0
  have hm2 : Match E2 (frS n) st2.data :=
    match_ofMachine (m := st2.data) (regions := [(fb n m, fr n + 8)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [fr n + 8]) (known := [(.rsp, .ptr 0 8)]) (labels := [])
      (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show rspOf st2.data = fb n m + BitVec.ofInt 64 8; rw [hrsp2]; rfl, trivial⟩ trivial trivial
      trivial
  refine exec_at (blk_at hp (i := 11) (by decide)) tc.r11 hwf2 (fun _ h ↦ by cases h) hpc2' hm2
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hrdx3, hrsp3, hkeep3, hmem3, hv3⟩ := tc.f11
  have hreg3 : ∀ r v, (tc.s 11).reg r = some v → reg st3.data r = v.eval E2 := fun r v hv ↦ hm3.regs r v hv
  have k3 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st3.data r = reg st2.data r :=
    fun r hr ↦ reg_of_keepsAll hreg3 hkeep3 hr
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
  -- The fold: the spill XOR the task's value.
  have hL : ∀ o, E2.load 0 o 8 = BitVec.ofNat 64 (wordOf st2.data.dmem (fb n m + BitVec.ofNat 64 o) 8) :=
    fun o ↦ load_eq_wordOf _ 0 o
  have hv0len : (y.vals dT (y.slot c.worker)).length = y.k := SlotView.length_vals _ _
  have hym3 : YAt n st3.data (accW (acc y val c dT (i + 1))) := fun r hr j hj ↦ by
    rw [lane_of_match hm3 (hv3 r hr) hj]
    split
    · rename_i hj4
      have hw : 4 * r + j < 3 * y.k := by omega
      have hsp2 : BitVec.ofNat 64 (wordOf st2.data.dmem (fb n m + BitVec.ofNat 64 (sp n r + 8 * j)) 8) =
          accW (acc y val c dT i) (4 * r + j) := by
        have hs := hspill r hr j hj4
        have hs2 : WordAt st2.data.dmem (fb n m + BitVec.ofNat 64 (sp n r + 8 * j)) 8
            (lane64 (st.data.zmms.get512 (ymm r)) j).toNat :=
          hs.of_agree fun t ht ↦ by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact hfr2 _ (by unfold sp; omega) (by unfold sp fr; omega) (.inl (by unfold sp bufA; omega))
        rw [ofNat_wordOf hs2, h.ym r hr j (by omega), ite_eq_left_of_eq_true _ _ (eq_true hj4)]
      have hbuf2 : BitVec.ofNat 64 (wordOf st2.data.dmem (fb n m + BitVec.ofNat 64 (bufA n + 32 * r + 8 * j)) 8) =
          accW (val i) (4 * r + j) := by
        have := wordOf_esAt hes2 (w := 4 * r + j) (by rw [hok.len]; omega)
        rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show bufA n + 8 * (4 * r + j) = bufA n + 32 * r + 8 * j by
          omega] at this
      simp only [xorLane, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hL, hL, show sp n r + 8 * j = sp n r + 8 * j from rfl, hsp2, hbuf2,
        accW_accAt_succ hok.len h.lo hv0len hw]
    · rfl
  have hrsp3' : rspOf st3.data = fb n m + 8#64 := by
    show reg st3.data .rsp = _; rw [hreg3 _ _ hrsp3]; rfl
  have hbx2 : reg st2.data .rbx = BitVec.ofNat 64 c.stop := by
    rw [hsv2 .rbx rfl, kreg .rbx (by simp), h.bx]
  have hbp2 : reg st2.data .rbp = BitVec.ofNat 64 (i + 1) := by rw [hsv2 .rbp rfl, hrbp1]
  have hmid3 : Mid S y c.worker m (eT out c dT (i + 1)) st3.data.dmem := hd3 ▸ hmid2
  have hdf3 : st3.data.df = false := hm3.df.trans hdf2
  have hr12 : reg st3.data .r12 = y.slot c.worker := by
    rw [k3 .r12 (by simp), hsv2 .r12 rfl, kreg .r12 (by simp), h.r12]
  have hr13 : reg st3.data .r13 = 1#64 := by
    rw [k3 .r13 (by simp), hsv2 .r13 rfl, kreg .r13 (by simp), h.r13]
  have hi1 : i + 1 < 2 ^ 64 := by have := h.hi; omega
  have hcond : (SBool.not (.cmp .eq .W64 (.reg .rbx) (.reg .rbp))).eval E2 = !decide (c.stop = i + 1) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    show (!(reg st2.data .rbx == reg st2.data .rbp)) = _
    rw [hbx2, hbp2]
    congr 1
    rw [beq_eq_decide, decide_eq_decide]
    exact ⟨fun he ↦ by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop, Nat.mod_eq_of_lt hi1] at this,
      fun he ↦ by rw [he]⟩
  by_cases hlast : i + 1 = c.stop
  · have hpc3' := pc_cond_false hpc3 (by rw [hcond, decide_eq_true (Eq.symm hlast)]; rfl)
    rw [Nat.add_assoc, tc.next 11 (by simp)] at hpc3'
    rw [hlast] at hym3 hmid3
    exact .done _ (.inr (.inl ⟨hpc3', hrsp3', hr12, hr13, hym3, hmid3, hdf3⟩))
  · have hpc3' := pc_cond_true hpc3 (by rw [hcond, decide_eq_false (Ne.symm hlast)]; rfl)
    refine .done _ (.inl ⟨by rw [hpc3', hp.label tc.l7_at], hrsp3', ?_, (hreg3 _ _ hrdx3).trans hbp2, hr12,
      hr13, ?_, ?_, hym3, hmid3, hdf3, by have := h.lo; omega, by have := h.hi; omega⟩)
    · rw [k3 .rbx (by simp), hbx2]
    · rw [k3 .r14 (by simp), hsv2 .r14 rfl, kreg .r14 (by simp), h.r14]
    · rw [k3 .r15 (by simp), hsv2 .r15 rfl, kreg .r15 (by simp), h.r15]

/-- **The loop**: from `L7` before task `i`, the epilogue with every task folded in, or a stop
entry. -/
theorem loop_run (hp : Placed tc.code k) (hcl : SlotTaskSpec S' tc.cl y tasks P inputs val outs Q)
    (hok : OutsOk y tasks W val out outs Q) (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m)
    (hrt : ProverAsm.Runtime.RtAt rt σ m.dmem) (hT : MemOk (3 * tc.m3) S σ m dT) :
    ∀ (l i : Nat) (st : MachineState), c.stop - i = l → LoopAt tc k S y val out c m dT i st →
      Eventually (step1 Host.exe) (fun st' ↦ EpiAt tc k S y val out c m dT st' ∨ AtStop st') st := by
  intro l
  induction l with
  | zero => intro i st hl h; exact absurd h.hi (by omega)
  | succ l ih =>
    intro i st hl h
    exact Eventually.bind (loop_step hp hcl hok hx hrt hT h) fun st' h' ↦
      h'.elim (fun hl' ↦ ih (i + 1) st' (by omega) hl') fun h'' ↦ .done _ h''

end

end

end ProverAsm.Bus.X64.Products.Tramp
