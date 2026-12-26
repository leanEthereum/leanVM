module

public import ProverX64V3Clmul.Pool.MleEvalPar.Loop
public meta import ProverX64V3Clmul.Pool.MleEvalPar.TrampExec

/-!
# The trampoline's first row and its epilogue (x86-64)

`epi_run`: the epilogue (`b13`) puts back the slot, `Some` of the accumulator (`slotBytes`), pops the
saved registers and returns. `head_pre`: from `b1`, after `__tls_get_addr`, in the environment
`envB` (the frame, the environment, the view, `WORKER_ID`, `cl` and the worker's slot), `b1` to `b3`:
the worker's chunk is not empty, the range is not empty, and the slot's tag bit picks the branch.
`head_set` (`b4`, `b5`) and `head_clear` (`b7`, `b8`) call the row evaluation on row `start` and fold
its value into the slot's, or take it (`FirstAt`), then `b6` to the epilogue on the claim's last
row (`first_b6`, `FirstAt.epi`) or `b9` into the loop (`first_b9`).
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure1
open ProverAsm.Runtime
open ProverX64V3Clmul.Calib (load_ret frame_add)

public section

/-- Byte `t` of lane `j` of a 192-bit word is the word's byte `8 j + t`. -/
theorem byteOf_lane (acc : BitVec 192) (j t : Nat) (ht : t < 8) :
    Sym.byteOf (acc.extractLsb' (64 * j) 64) t = byte192 acc (8 * j + t) := by
  unfold Sym.byteOf byte192
  have h1 : (2 : Nat) ^ 64 = 2 ^ (8 * t) * 2 ^ (64 - 8 * t) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2 : (256 : Nat) ^ (8 * j + t) = 2 ^ (64 * j) * 2 ^ (8 * t) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  have h3 : (256 : Nat) ∣ 2 ^ (64 - 8 * t) :=
    ⟨2 ^ (64 - 8 * t - 8), by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega⟩
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    h1, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h3, h2, Nat.div_div_eq_div_mul]

end

public section
variable [Host] {k S S' : Nat} {y : MleLayout} {cell : BitVec 64} {m : MachineData}
  {c : Claim} {dT : DataMem} {Rd Wr : BitVec 64 → Prop}

/-- **The epilogue**: the slot put back, `Some` of the accumulator, the saved registers popped,
and back at the return address. -/
theorem epi_run (hx : Ctx S S' y cell m c) (ha : MleIn S y cell c.worker m Rd Wr) (hT : MemIn S y cell c.worker m dT)
    (hp : Placed code k) {st : MachineState} (h : EpiAt k S y c m dT st) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧
      (∀ i < 32, st'.data.dmem.get? (y.slot c.worker + BitVec.ofNat 64 i) =
        some (slotBytes (accAt y m c c.stop) i)) ∧
      SameOutside st.data.dmem st'.data.dmem (InRange (y.slot c.worker) 32) ∧
      Kept st.data.dmem st'.data.dmem ∧ st'.data.df = false) st := by
  have hS := hx.hS
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hfb := fb_toNat (m := m) (by omega)
  have hslJ : ∀ i < 32, MleJ y cell (y.slot c.worker + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (slot_in hx.inv.ok hx.claim.2.2 (inRange_self_add hi (by decide)))
  let env := ProverX64V3Clmul.Calib.frameEnv m st.data 152 [(y.slot c.worker, 32)]
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun j hj ↦ h.mid.2 _ (hT.kept _ (.inl (frame_inStack hx.st (by omega) hj))), by
      show (fb m).toNat + 160 ≤ 2 ^ 64; omega⟩,
      ⟨fun j hj ↦ h.mid.2 _ (hT.kept _ (.inr (hslJ j hj))), slot_lt hx⟩, trivial⟩ ?_
    exact List.pairwise_pair.mpr (frame_apart hx (n := 32) (by decide) hslJ)
  have hm : Match env exitS st.data :=
    (match_ofMachine (m := st.data) (regions := [(fb m, 160), (y.slot c.worker, 32)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [160, 32])
      (known := [(.rsp, .ptr 0 16), (.r12, .ptr 1 0)]) (labels := []) (bounds := []) (aliases := [])
      ⟨rfl, rfl, trivial⟩ ⟨by
      show rspOf st.data = fb m + BitVec.ofInt 64 16; rw [h.sp]; rfl, by
      show reg st.data .r12 = y.slot c.worker + BitVec.ofInt 64 0; rw [h.r12]; exact (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial).withVReg .mm0 (vecOk_vreg .mm0)
  have hk : b13.IsInfixAt Host.prog (k + b13Offset) := b13_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atIn hk q13.run hwf.toWFRo (EnvIn.of ⟨rwIn fun _ hi ↦ ha.stk _ (frame_inStack hx.st (by omega) hi),
    rwIn fun _ hi ↦ ha.slot _ (inRange_self_add hi (by decide)), trivial⟩) (fun _ h ↦ by rw [q13_out.1] at h; cases h) h.pc hm
    fun st' hm' hpc' ↦ .done _ ?_
  obtain ⟨hx13, hrbx, hrsp, hrbp, hr12, hr13, hr14, hr15, hmem⟩ := q13_out
  rw [hx13] at hpc'
  -- The frame's top, the saved registers and the return address, is as at `dT`.
  have htop : ∀ o, 104 ≤ o → o < 160 →
      st.data.dmem.get? (fb m + BitVec.ofNat 64 o) = dT.get? (fb m + BitVec.ofNat 64 o) :=
    fun o ho1 ho2 ↦ h.mid.1 _ fun hl ↦ by
      rcases hl with hl | hl
      · unfold Low InRange fb stackBelow at hl; bv_omega
      · exact frame_notJ hx (inRange_self_add ho2 (by decide))
          (.inl (slot_in hx.inv.ok hx.claim.2.2 hl))
  have hsv : Saves m st.data.dmem := by
    have hw : ∀ o (r : Reg64), 104 ≤ o → o + 8 ≤ 152 → WordAt dT (fb m + BitVec.ofNat 64 o) 8 (reg m r).toNat →
        WordAt st.data.dmem (fb m + BitVec.ofNat 64 o) 8 (reg m r).toNat := fun o r h1 h2 hw ↦
      hw.of_agree fun t ht ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact htop _ (by omega) (by omega)
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hT.saves
    exact ⟨hw 104 _ (by decide) (by decide) s1, hw 112 _ (by decide) (by decide) s2,
      hw 120 _ (by decide) (by decide) s3, hw 128 _ (by decide) (by decide) s4,
      hw 136 _ (by decide) (by decide) s5, hw 144 _ (by decide) (by decide) s6⟩
  have hload : ∀ (o : Nat) (r : Reg64),
      WordAt st.data.dmem (fb m + BitVec.ofNat 64 o) 8 (reg m r).toNat →
        (Sym.load 0 o 8).eval env = reg m r := fun o r h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf h
  have hb1 : env.regions[1]? = some (y.slot c.worker, 32) := rfl
  have hwr : ∀ (o : Nat) (v : Sym), o + 8 ≤ 32 →
      (∀ t < 8, findWrite 1 (o + t) q13.out.mem = some (v, t)) → ∀ t < 8,
        st'.data.dmem.get? (y.slot c.worker + BitVec.ofNat 64 (o + t)) =
          some (Sym.byteOf (v.eval env) t) := by
    intro o v ho hw t ht
    have := hm'.bytesAt_write hb1 ho hw t (by simp only [List.length_map, List.length_range]; exact ht)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [this, List.getElem_map, List.getElem_range]
  refine ⟨?_, ?_, fun r hr ↦ ?_, fun i hi ↦ ?_, fun p hp ↦ ?_, hm'.kept hwf, hm'.df.trans h.df⟩
  · simp only [PcOk, Sym.eval] at hpc'
    rw [hpc']
    refine load_ret (F := 152) ⟨by omega, h2, frame_mapped hx⟩ fun j hj ↦ ?_
    rw [← frame_add (m0 := m) 152 j, htop _ (by omega) (by omega), frame_add]
    exact hT.ret j hj
  · show reg st'.data .rsp = _
    exact (hm'.regs .rsp _ hrsp).trans (ProverX64V3Clmul.Calib.frame_rsp (m := st.data) 152 8)
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsv
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm'.regs _ _ hrbx).trans (hload 104 _ s1)
    · exact (hm'.regs _ _ hrbp).trans (hload 144 _ s6)
    · exact (hm'.regs _ _ hr12).trans (hload 112 _ s2)
    · exact (hm'.regs _ _ hr13).trans (hload 120 _ s3)
    · exact (hm'.regs _ _ hr14).trans (hload 128 _ s4)
    · exact (hm'.regs _ _ hr15).trans (hload 136 _ s5)
  · obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 8 ∧ i = 8 * q + t :=
      ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), by omega⟩
    have hq : q < 4 := by omega
    interval_cases q
    · rw [hwr 0 (.reg .rbp) (by decide) (by rw [hmem]; intro t ht; interval_cases t <;> decide) t ht]
      show some (Sym.byteOf (reg st.data .rbp) t) = _
      rw [h.bp, slotBytes, ite_eq_left (by omega)]
      interval_cases t <;> decide
    · rw [hwr 8 (.vreg .mm0 0) (by decide) (by rw [hmem]; intro t ht; interval_cases t <;> decide) t ht]
      show some (Sym.byteOf (Sym.lane64 (st.data.zmms.get512 .mm0) 0) t) = _
      rw [h.x0, slotBytes, ite_eq_right (by omega), show 8 * 1 + t - 8 = 8 * 0 + t by omega,
        ← byteOf_lane _ 0 t ht]
    · rw [hwr 16 (.vreg .mm0 1) (by decide) (by rw [hmem]; intro t ht; interval_cases t <;> decide) t ht]
      show some (Sym.byteOf (Sym.lane64 (st.data.zmms.get512 .mm0) 1) t) = _
      rw [h.x1, slotBytes, ite_eq_right (by omega), show 8 * 2 + t - 8 = 8 * 1 + t by omega,
        ← byteOf_lane _ 1 t ht]
    · rw [hwr 24 (.reg .r13) (by decide) (by rw [hmem]; intro t ht; interval_cases t <;> decide) t ht]
      show some (Sym.byteOf (reg st.data .r13) t) = _
      rw [h.r13, slotBytes, ite_eq_right (by omega), show 8 * 3 + t - 8 = 8 * 2 + t by omega,
        ← byteOf_lane _ 2 t ht]
  · refine hm'.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, hb1, hb2⟩ ↦ hp ?_
    rw [hmem] at hw
    have hsl := slot_lt hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    unfold InRange
    rcases hw with rfl | rfl | rfl | rfl <;> simp only at hbs <;>
      obtain ⟨rfl, rfl⟩ := hbs <;> simp only at hb1 hb2 <;> bv_omega


/-- After the first row (`L5`/`L8` done): the accumulator `accAt (start + 1)`, the slot's address in
R12, the next row in RDX. -/
structure FirstAt [Host] (S : Nat) (y : MleLayout) (c : Claim) (m : MachineData) (dT : DataMem)
    (st : MachineState) : Prop where
  sp : rspOf st.data = fb m + 16#64
  bx : reg st.data .rbx = BitVec.ofNat 64 c.stop
  dx : reg st.data .rdx = BitVec.ofNat 64 (c.start + 1)
  r12 : reg st.data .r12 = y.slot c.worker
  r14 : reg st.data .r14 = y.mc
  bp : reg st.data .rbp = 1#64
  x0 : Sym.lane64 (st.data.zmms.get512 .mm0) 0 = (accAt y m c (c.start + 1)).extractLsb' 0 64
  x1 : Sym.lane64 (st.data.zmms.get512 .mm0) 1 = (accAt y m c (c.start + 1)).extractLsb' 64 64
  r13 : reg st.data .r13 = (accAt y m c (c.start + 1)).extractLsb' 128 64
  mid : Mid S y c.worker m dT st.data.dmem
  df : st.data.df = false

end

set_option Elab.async false

-- `b6` and `b9` with XMM0's lanes their atoms, so that their runs keep them.
sym_part q6v := exec b6 (noneS.setVReg .mm0 (mkLanes 8 (.vreg .mm0)))
sym_part q9v := exec b9 (frS.setVReg .mm0 (mkLanes 8 (.vreg .mm0)))

public section

theorem q6v_out : q6v.exit = .jump label_9 ∧ q6v.out.mem = [] ∧
    keepsAll q6v.out [.rsp, .rdx, .rbx, .rbp, .r12, .r13, .r14] = true ∧
    q6v.out.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) := by decide +kernel

theorem q9v_out : q9v.exit = .fall ∧ q9v.out.reg .rsp = some (.ptr 0 16) ∧
    q9v.out.reg .r15 = some (.ptr 0 32) ∧ keepsAll q9v.out [.rdx, .rbx, .rbp, .r12, .r13, .r14] = true ∧
    q9v.out.mem = [⟨0, 64, 8, .reg .r12⟩] ∧ q9v.out.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) := by
  decide +kernel

end


public section
variable [Host] {k S S' : Nat} {y : MleLayout} {cell : BitVec 64} {m : MachineData}
  {c : Claim} {dT : DataMem} {Rd Wr : BitVec 64 → Prop}

/-- After the first row, the claim's last: at the epilogue. -/
theorem FirstAt.epi {st : MachineState} (h : FirstAt S y c m dT st)
    (hpc : st.pc = Host.addrOf (k + b13Offset)) (hlast : c.start + 1 = c.stop) :
    EpiAt k S y c m dT st := by
  exact ⟨hpc, h.sp, h.r12, h.bp, hlast ▸ h.x0, hlast ▸ h.x1, hlast ▸ h.r13, h.mid, h.df⟩

/-- `b6` jumps to the epilogue. -/
theorem first_b6 (hp : Placed code k) {st : MachineState} (h : FirstAt S y c m dT st)
    (hpc : st.pc = Host.addrOf (k + b6Offset)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b13Offset) ∧
      FirstAt S y c m dT st') st := by
  let env := Env.ofMachine st.data [] (fun _ ↦ 0) 0
  have hwf : env.WF := Env.wf_of trivial List.Pairwise.nil
  have hm : Match env (noneS.setVReg .mm0 (mkLanes 8 (.vreg .mm0))) st.data :=
    (match_ofMachine (m := st.data) (regions := []) (vars := fun _ ↦ 0) (ret := 0) (sregions := [])
      (known := []) (labels := []) (bounds := []) (aliases := []) trivial trivial trivial trivial
      trivial).withVReg .mm0 (vecOk_vreg .mm0)
  have hk : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atIn hk q6v.run hwf.toWFRo (EnvIn.of trivial) (fun _ h ↦ by rw [q6v_out.1] at h; cases h) hpc hm
    fun st' hm' hpc' ↦ .done _ ?_
  obtain ⟨hx6, hmem, hkeep, hv⟩ := q6v_out
  rw [hx6] at hpc'
  have kr : ∀ r ∈ [Reg64.rsp, .rdx, .rbx, .rbp, .r12, .r13, .r14], reg st'.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v hv ↦ hm'.regs r v hv) hkeep hr
  have hlane : ∀ j < 2, Sym.lane64 (st'.data.zmms.get512 .mm0) j =
      Sym.lane64 (st.data.zmms.get512 .mm0) j := fun j hj ↦ by
    rw [hm'.vregs .mm0 _ hv j (by simp; omega)]
    interval_cases j <;> rfl
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  refine ⟨by rw [hpc', hp.label label_9_at, show label_9Offset = b13Offset by decide],
    (kr .rsp (by simp)).trans h.sp, (kr .rbx (by simp)).trans h.bx, (kr .rdx (by simp)).trans h.dx,
    (kr .r12 (by simp)).trans h.r12, (kr .r14 (by simp)).trans h.r14, (kr .rbp (by simp)).trans h.bp, (hlane 0 (by decide)).trans h.x0,
    (hlane 1 (by decide)).trans h.x1, (kr .r13 (by simp)).trans h.r13, hd ▸ h.mid, hm'.df.trans h.df⟩


/-- `b9` spills the slot's address and enters the loop before row `start + 1`. -/
theorem first_b9 (hp : Placed code k) (hx : Ctx S S' y cell m c)
    (ha : MleIn S y cell c.worker m Rd Wr)
    (hT : MemIn S y cell c.worker m dT) {st : MachineState} (h : FirstAt S y c m dT st)
    (hpc : st.pc = Host.addrOf (k + b9Offset)) (hlt : c.start + 1 < c.stop) :
    Eventually (step1Acc Rd Wr Host.exe) (LoopAt k S y c m dT (c.start + 1)) st := by
  have hS := hx.hS
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hfb := fb_toNat (m := m) (by omega)
  have hwf := envF_wf hx hT h.mid 0
  have hm : Match (envF m st.data 0) (frS.setVReg .mm0 (mkLanes 8 (.vreg .mm0))) st.data :=
    (match_ofMachine (m := st.data) (regions := [(fb m, 160)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [160]) (known := [(.rsp, .ptr 0 16)]) (labels := [])
      (bounds := [alignFact 0 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show rspOf st.data = _; rw [h.sp]; rfl, trivial⟩ trivial
      ⟨envF_align hx st.data 0, trivial⟩ trivial).withVReg .mm0 (vecOk_vreg .mm0)
  have hk : b9.IsInfixAt Host.prog (k + b9Offset) := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atIn hk q9v.run hwf.toWFRo (envF_in hx ha _ _) (fun _ h ↦ by rw [q9v_out.1] at h; cases h) hpc hm
    fun st' hm' hpc' ↦ .done _ ?_
  obtain ⟨hx9, hrsp, hr15, hkeep, hmem, hv⟩ := q9v_out
  rw [hx9] at hpc'
  have hreg : ∀ r v, q9v.out.reg r = some v → reg st'.data r = v.eval (envF m st.data 0) :=
    fun r v hv ↦ hm'.regs r v hv
  have kr : ∀ r ∈ [Reg64.rdx, .rbx, .rbp, .r12, .r13, .r14], reg st'.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v hv ↦ hm'.regs r v hv) hkeep hr
  have hlane : ∀ j < 2, Sym.lane64 (st'.data.zmms.get512 .mm0) j =
      Sym.lane64 (st.data.zmms.get512 .mm0) j := fun j hj ↦ by
    rw [hm'.vregs .mm0 _ hv j (by simp; omega)]
    interval_cases j <;> rfl
  have hb0 : (envF m st.data 0).regions[0]? = some (fb m, 160) := rfl
  have hsl : WordAt st'.data.dmem (fb m + 64#64) 8 (y.slot c.worker).toNat := by
    have := hm'.bytesAt_write hb0 (o := 64) (n := 8) (v := .reg .r12) (by decide)
      (fun t ht ↦ by rw [hmem]; interval_cases t <;> decide)
    rw [← h.r12]
    exact wordAt_of_bytesAt this
  have hso : ∀ p, ¬ InRange (fb m + 64#64) 8 p → st'.data.dmem.get? p = st.data.dmem.get? p := by
    intro p hp
    refine hm'.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, hb1, hb2⟩ ↦ hp ?_
    rw [hmem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    simp only at hbs
    obtain ⟨rfl, rfl⟩ := hbs
    simp only at hb1 hb2
    unfold InRange fb stackBelow at *
    bv_omega
  refine ⟨by rw [hpc', Nat.add_assoc, b9_next], ?_, (kr .rbx (by simp)).trans h.bx,
    (kr .rdx (by simp)).trans h.dx, (kr .r14 (by simp)).trans h.r14, ?_,
    (kr .rbp (by simp)).trans h.bp, hsl, (hlane 0 (by decide)).trans h.x0,
    (hlane 1 (by decide)).trans h.x1, (kr .r13 (by simp)).trans h.r13,
    ⟨fun p hp ↦ (hso p fun hin ↦ hp (.inl (by unfold Low InRange fb stackBelow at *; bv_omega))).trans
      (h.mid.1 p hp), fun q hq ↦ hm'.kept hwf q (h.mid.2 q hq)⟩, hm'.df.trans h.df, hlt⟩
  · show reg st'.data .rsp = _; rw [hreg _ _ hrsp]; rfl
  · rw [hreg _ _ hr15]; rfl


/-- The environment after `__tls_get_addr`, at `b1`. -/
abbrev envB (m : MachineData) (y : MleLayout) (cell : BitVec 64) (w : Nat) (st : MachineData)
    (ret : BitVec 64) : Env :=
  { Env.ofMachine st (regs1 m y cell w) (fun _ ↦ 0) ret with roRegions := [1, 2, 3, 4] }

/-- The job's bytes after `__tls_get_addr` are as at the claim's start. -/
theorem J_dT (hT : MemIn S y cell c.worker m dT) {p : BitVec 64}
    (hp : MleJ y cell p) (hs : ¬ y.Slots p ∨ InRange (y.slot c.worker) 32 p) : dT.get? p = m.dmem.get? p :=
  hT.same p hp hs

/-- The environment `envB`'s loads: a word of memory at `b1`. -/
theorem envB_load {w : Nat} {st : MachineData} {ret : BitVec 64} {r o : Nat} {a x : BitVec 64}
    (hb : (envB m y cell w st ret).base r = a) (hw : WordAt st.dmem (a + BitVec.ofNat 64 o) 8 x.toNat) :
    (envB m y cell w st ret).load r o 8 = x := by
  rw [load_eq_wordOf, hb]; exact ofNat_wordOf hw

/-- `b2`'s slot address in `envB`: the worker's slot. -/
theorem envB_slotA (hx : Ctx S S' y cell m c) {st : MachineData}
    (hT : MemIn S y cell c.worker m st.dmem) (ret : BitVec 64) :
    slotA.eval (envB m y cell c.worker st ret) = y.slot c.worker := by
  have hT64 : y.T < 2 ^ 64 := by have := hx.inv.ok.slots_lt; omega
  have hw64 : c.worker < 2 ^ 64 := by have := hx.claim.2.2; omega
  have hW : ∀ {a : BitVec 64} {v : Nat}, (a, v) ∈ y.words → WordAt st.dmem a 8 v := fun h ↦
    (hx.inv.words _ h).of_agree fun i hi ↦ J_dT hT (word_inJ h hi) (.inl ((hx.inv.words_apart _ h).2 i hi))
  have l20 : (envB m y cell c.worker st ret).load 2 0 8 = y.slots :=
    envB_load (a := y.s) rfl (by rw [BitVec.add_zero]; exact hW (by simp [MleLayout.words]))
  have l28 : (envB m y cell c.worker st ret).load 2 8 8 = 1#64 :=
    envB_load (a := y.s) rfl (hW (by simp [MleLayout.words]))
  have l30 : (envB m y cell c.worker st ret).load 3 0 8 = BitVec.ofNat 64 c.worker :=
    envB_load (a := cell) rfl (by
      rw [BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw64]
      exact hx.cw.of_agree fun i hi ↦ J_dT hT (.inr (.inr (.inr (.inr (.inr (.inr
        (inRange_self_add hi (by decide)))))))) (.inl (hx.cellSl i hi)))
  simp only [slotA, Sym.eval, BinOp.apply, low_W64, ext_W64, l20, l30, l28, MleLayout.slot,
    shiftCount, BitVec.mul_one]
  rw [show (BitVec.toNat (low Width.W8 7#64) &&& shiftMask Width.W64) = 7 by decide]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hw64]
  congr 1
  omega

/-- **From `b1` to the first call**: the worker's chunk is not empty, the claim's range is not
empty, and the slot's tag bit picks `b4` (set) or `b7` (clear). -/
theorem head_pre (hp : Placed code k) (hx : Ctx S S' y cell m c)
    (ha : MleIn S y cell c.worker m Rd Wr)
    {tb : BitVec 64} (hcell : tb + addrOf mleWorkerDtpoff = cell) {st : MachineState}
    (hT : MemIn S y cell c.worker m st.data.dmem) (ret : BitVec 64)
    (hpc : st.pc = Host.addrOf (k + b1Offset)) (hsp : rspOf st.data = fb m + 16#64)
    (hbx : reg st.data .rbx = reg m .rdx) (hr15 : reg st.data .r15 = reg m .rsi)
    (hr14 : reg st.data .r14 = y.data) (hr12 : reg st.data .r12 = y.s) (hrax : reg st.data .rax = tb) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st3 ↦ Match (envB m y cell c.worker st.data ret) p3.out st3.data ∧
      st3.pc = (if wordOf st.data.dmem (y.slot c.worker) 8 % 2 = 1 then Host.addrOf (k + b4Offset)
        else Host.addrOf (k + b7Offset))) st := by
  have hS := hx.hS
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hfb := fb_toNat (m := m) (by omega)
  let E := envB m y cell c.worker st.data ret
  have hwf : E.WFRo := env1_wf hx hT.kept ret
  have hinvT : MleInv y st.data.dmem := hT.inv hx.inv
  have hL : ∀ r o, E.load r o 8 = BitVec.ofNat 64 (wordOf st.data.dmem (E.base r + BitVec.ofNat 64 o) 8) :=
    fun r o ↦ load_eq_wordOf E r o
  have hW : ∀ {a : BitVec 64} {v : Nat}, (a, v) ∈ y.words → WordAt st.data.dmem a 8 v :=
    fun h ↦ hinvT.words _ h
  have hLw : ∀ (r o : Nat) (a x : BitVec 64), E.base r = a →
      WordAt st.data.dmem (a + BitVec.ofNat 64 o) 8 x.toNat → E.load r o 8 = x :=
    fun r o a x hb hw ↦ by rw [hL, hb]; exact ofNat_wordOf hw
  have hT64 : y.T < 2 ^ 64 := by have := hinvT.ok.slots_lt; omega
  have l28 : E.load 2 8 8 = 1#64 := hLw 2 8 y.s _ rfl (hW (by simp [MleLayout.words]))
  have l216 : E.load 2 16 8 = BitVec.ofNat 64 y.T := hLw 2 16 y.s _ rfl (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT64]; exact hW (by simp [MleLayout.words]))
  have l18 : E.load 1 8 8 = y.cl := hLw 1 8 y.data _ rfl (hW (by simp [MleLayout.words]))
  have hw64 : c.worker < 2 ^ 64 := by have := hx.claim.2.2; omega
  have l30 : E.load 3 0 8 = BitVec.ofNat 64 c.worker := hLw 3 0 cell _ rfl (by
    rw [BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw64]
    exact hx.cw.of_agree fun i hi ↦ J_dT hT (.inr (.inr (.inr (.inr (.inr (.inr
      (inRange_self_add hi (by decide)))))))) (.inl (hx.cellSl i hi)))
  have hslotA : slotA.eval E = y.slot c.worker := envB_slotA hx hT ret
  have hm : Match E backS st.data :=
    match_ofMachine_ro (m := st.data) (regions := regs1 m y cell c.worker) (vars := fun _ ↦ 0)
      (ret := ret) (ro := [1, 2, 3, 4]) (sregions := [160, 16, 24, 8, 8, 32])
      (known := [(.rsp, .ptr 0 16), (.r14, .ptr 1 0), (.r12, .ptr 2 0)]) (labels := [])
      (bounds := [alignFact 0 16])
      (aliases := [(.bin .add .W64 (.reg .rax) (.label mleWorkerDtpoff), 3, 0), (.load 1 8 8, 4, 0),
        (slotA, 5, 0)])
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨by show rspOf st.data = fb m + BitVec.ofInt 64 16; rw [hsp]; rfl,
        by show reg st.data .r14 = y.data + BitVec.ofInt 64 0; rw [hr14]; exact (BitVec.add_zero _).symm,
        by show reg st.data .r12 = y.s + BitVec.ofInt 64 0; rw [hr12]; exact (BitVec.add_zero _).symm,
        trivial⟩ trivial ⟨by
        show ((Sym.bin .and .W64 (.ptr 0 0) (.lit 15)).eval E).toNat < 1
        have h := fb_and15 hx.al (by omega)
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        show ((fb m + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 15).toNat < 1
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact h ▸ Nat.zero_lt_one, trivial⟩
      ⟨by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        show reg st.data .rax + addrOf mleWorkerDtpoff = cell + BitVec.ofInt 64 0
        rw [hrax, hcell]; exact (BitVec.add_zero _).symm, by show E.load 1 8 8 = y.cl + BitVec.ofInt 64 0; rw [l18]; exact (BitVec.add_zero _).symm,
        by show slotA.eval E = y.slot c.worker + BitVec.ofInt 64 0; rw [hslotA]; exact (BitVec.add_zero _).symm,
        trivial⟩
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atIn hk1 p1.run hwf (env1_in hx ha _) (fun _ h ↦ by rw [p1_out.1] at h; cases h) hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  rw [p1_out.1] at hpc1
  have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 minS minS) (.lit 0)).eval E = false := by
    simp only [SBool.eval, Sym.eval, minS, remS, prodS, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      l28, l216, l30]
    rw [show BitVec.ult (BitVec.ofNat 64 y.T - BitVec.ofNat 64 c.worker * 1#64) 1#64 = false by
      simp only [BitVec.ult, BitVec.mul_one, decide_eq_false_iff_not, BitVec.toNat_sub,
        BitVec.toNat_ofNat]
      have := hx.claim.2.2
      omega]
    simp only [Bool.not_false, ↓reduceIte]
    decide
  have hpc1' := pc_cond_false hpc1 hc1
  rw [Nat.add_assoc, b1_next] at hpc1'
  have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atIn hk2 p2.run hwf (env1_in hx ha _) (fun _ h ↦ by rw [p2_exit] at h; cases h) hpc1' hm1
    fun st2 hm2 hpc2 ↦ ?_
  rw [p2_exit] at hpc2
  have hc2 : (SBool.not (.cmp .ult .W64 (.reg .r15) (.reg .rbx))).eval E = false := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    show (!(BitVec.ult (reg st.data .r15) (reg st.data .rbx))) = false
    rw [hr15, hbx]
    simp only [BitVec.ult, hx.rsi, hx.rdx, hx.claim.1, decide_true, Bool.not_true]
  have hpc2' := pc_cond_false hpc2 hc2
  rw [Nat.add_assoc, b2_next] at hpc2'
  have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atIn hk3 p3.run hwf (env1_in hx ha _) (fun _ h ↦ by rw [p3_exit] at h; cases h) hpc2' hm2
    fun st3 hm3 hpc3 ↦ .done _ ⟨hm3, ?_⟩
  rw [p3_exit] at hpc3
  have hc3 : (SBool.cmp .eq .W8 (.bin .and .W8 (.load 5 0 8) (.lit 1)) (.lit 0)).eval E =
      decide (wordOf st.data.dmem (y.slot c.worker) 8 % 2 = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply]
    rw [hL, show E.base 5 = y.slot c.worker from rfl, BitVec.add_zero]
    simp only [low, ext, Width.bits]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 by norm_num, Nat.and_one_is_mod]
    omega
  simp only [PcOk, hc3] at hpc3
  rw [hpc3]
  by_cases ht : wordOf st.data.dmem (y.slot c.worker) 8 % 2 = 1
  · simp only [ht, ↓reduceIte, show ¬ (1 = 0) by decide, decide_false, Bool.false_eq_true]
    rw [Nat.add_assoc, b3_next]
  · simp only [show wordOf st.data.dmem (y.slot c.worker) 8 % 2 = 0 by omega, decide_true,
      ↓reduceIte, show ¬ ((0 : Nat) = 1) by decide]
    rw [hp.label label_3_at, show label_3Offset = b7Offset by decide]

/-- The slot's value at the claim's start, its tag set, lane by lane, as `envB` loads it. -/
theorem envB_slot_lane (hx : Ctx S S' y cell m c) {st : MachineData}
    (hT : MemIn S y cell c.worker m st.dmem) (ret : BitVec 64)
    (htag : wordOf st.dmem (y.slot c.worker) 8 % 2 = 1) (j : Nat) (hj : j < 3) :
    (envB m y cell c.worker st ret).load 5 (8 + 8 * j) 8 =
      (slotVal m.dmem (y.slot c.worker)).extractLsb' (64 * j) 64 := by
  have hJ : ∀ i < 32, st.dmem.get? (y.slot c.worker + BitVec.ofNat 64 i) =
      m.dmem.get? (y.slot c.worker + BitVec.ofNat 64 i) := fun i hi ↦
    J_dT hT (.inl (slot_in hx.inv.ok hx.claim.2.2 (inRange_self_add hi (by decide)))) (.inr (inRange_self_add hi (by decide)))
  have htag' : wordOf m.dmem (y.slot c.worker) 8 % 2 = 1 := by
    rwa [← wordOf_congr fun i hi ↦ hJ i (by omega)]
  have hsl := slot_mapped hx
  have h24 : WordAt m.dmem (y.slot c.worker + 8#64) 24 (word192 m.dmem (y.slot c.worker + 8#64)).toNat := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsl _ (by omega)
    · have := GPowers.wordOf_lt m.dmem (y.slot c.worker + 8#64) 24
      rw [word192, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by norm_num at this ⊢; omega)]
  rw [slotVal, ite_eq_left htag', ← lane_of_wordAt24 h24 j hj, load_eq_wordOf,
    show (envB m y cell c.worker st ret).base 5 = y.slot c.worker from rfl, BitVec.add_assoc,
    ← BitVec.ofNat_add]
  congr 1
  refine wordOf_congr fun i hi ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hJ _ (by omega)

/-- Memory after blocks from `b1` that write only the frame's locals and the slot is `Mid`. -/
theorem mid_envB (hx : Ctx S S' y cell m c) {st : MachineData}
    (hT : MemIn S y cell c.worker m st.dmem) {ret : BitVec 64} {Sx : SState} {d : MachineData}
    (hm : Match (envB m y cell c.worker st ret) Sx d)
    (hw : ∀ w ∈ Sx.mem, (w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 104) ∨ (w.r = 5 ∧ w.off + w.n ≤ 32)) :
    Mid S y c.worker m st.dmem d.dmem := by
  have hwf := env1_wf hx hT.kept ret
  have hS := hx.hS
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hsl := slot_lt hx
  refine ⟨fun p hp ↦ hm.get?_mem0_ro hwf fun ⟨w, hwm, b, sz, hbs, hb1, hb2⟩ ↦ hp ?_, hm.kept_ro hwf⟩
  rcases hw w hwm with ⟨hr, ho1, ho2⟩ | ⟨hr, ho⟩ <;> rw [hr] at hbs <;>
    simp only [Env.ofMachine_regions, regs1, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at hbs <;> obtain ⟨rfl, rfl⟩ := hbs
  · left
    unfold Low InRange fb stackBelow at *
    bv_omega
  · right
    unfold InRange
    bv_omega

omit [Host] in
theorem acc_first (y : MleLayout) (m : MachineData) (c : Claim) :
    accAt y m c (c.start + 1) = slotVal m.dmem (y.slot c.worker) ^^^ mleEv y m.dmem c.start := by
  rw [accAt_succ y m c le_rfl]
  simp [accAt, xorFold]

/-- **The first row, the slot's tag set** (`b4`, `b5`): the row's value folded into the slot's,
then the loop or, the claim's last row, the epilogue. -/
theorem head_set (hp : Placed code k) (hev : EvalSpec S') (hx : Ctx S S' y cell m c)
    (ha : MleIn S y cell c.worker m Rd Wr)
    {st : MachineState} (hT : MemIn S y cell c.worker m st.data.dmem) (hdf : st.data.df = false)
    (hbx : reg st.data .rbx = reg m .rdx) (hr15 : reg st.data .r15 = reg m .rsi)
    (htag : wordOf st.data.dmem (y.slot c.worker) 8 % 2 = 1) {st3 : MachineState}
    (hm3 : Match (envB m y cell c.worker st.data (Host.addrOf (k + b4Offset + b4.length)).toBitVec)
      p3.out st3.data)
    (hpc3 : st3.pc = Host.addrOf (k + b4Offset)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ LoopAt k S y c m st.data.dmem (c.start + 1) st' ∨
      EpiAt k S y c m st.data.dmem st') st3 := by
  have hS := hx.hS
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hfb := fb_toNat (m := m) (by omega)
  let E := envB m y cell c.worker st.data (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  have hwf : E.WFRo := env1_wf hx hT.kept _
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atIn hk4 p4.run hwf (env1_in hx ha _) (fun _ _ ↦ rfl) hpc3 hm3 fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hx4, hrdx, hrsi, hrdi, hrsp, hrbp, hr12, hr13, hr14, hkeep, hmem⟩ := p4_out
  rw [hx4] at hpc4
  have hreg4 : ∀ r v, p4.out.reg r = some v → reg st4.data r = v.eval E := fun r v hv ↦ hm4.regs r v hv
  have k4 : ∀ r ∈ [Reg64.rbx, .r15], reg st4.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll hreg4 hkeep hr
  have hstart : reg m .rsi = BitVec.ofNat 64 c.start := by
    rw [← hx.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hstop : reg m .rdx = BitVec.ofNat 64 c.stop := by
    rw [← hx.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l40 : E.load 4 0 8 = y.mc := envB_load (a := y.cl) rfl (by
    rw [BitVec.add_zero]
    exact (hx.inv.words (y.cl, y.mc.toNat) (by simp [MleLayout.words])).of_agree fun i hi ↦
      J_dT hT (word_inJ (v := y.mc.toNat) (by simp [MleLayout.words]) hi)
        (.inl ((hx.inv.words_apart (y.cl, y.mc.toNat) (by simp [MleLayout.words])).2 i hi)))
  have hmid4 : Mid S y c.worker m st.data.dmem st4.data.dmem :=
    mid_envB hx hT hm4 (by rw [hmem]; decide)
  have hb0 : E.regions[0]? = some (fb m, 160) := rfl
  have hfw : ∀ o v, (∀ t < 8, findWrite 0 (o + t) p4.out.mem = some (v, t)) → o + 8 ≤ 160 →
      WordAt st4.data.dmem (fb m + BitVec.ofNat 64 o) 8 (v.eval E).toNat := fun o v hw ho ↦
    wordAt_of_bytesAt (hm4.bytesAt_write hb0 ho hw)
  have f16 := hfw 16 (.load 5 8 8) (by rw [hmem]; intro t ht; interval_cases t <;> decide) (by decide)
  have f24 := hfw 24 (.load 5 16 8) (by rw [hmem]; intro t ht; interval_cases t <;> decide) (by decide)
  have f72 := hfw 72 (.bin .add .W64 (.reg .r15) (.lit 1))
    (by rw [hmem]; intro t ht; interval_cases t <;> decide) (by decide)
  refine eval_call hev hx ha hT hpc4.1 hpc4.2 (by show reg st4.data .rsp = _; rw [hreg4 _ _ hrsp]; rfl)
    (o := 32) (by decide) (by decide) (by rw [hreg4 _ _ hrdi]; rfl) (by rw [hreg4 _ _ hrsi]; exact l40)
    hx.claim.1 (by rw [hreg4 _ _ hrdx]; show reg st.data .r15 = _; rw [hr15, hstart]) hmid4
    (hm4.df.trans hdf) fun st5 hpc5 hrsp5 hsv5 hw5 hmid5 hkeep5 hdf5 ↦ ?_
  have hk5 : ∀ o v, 8 ≤ o → o + 8 ≤ 32 ∨ (56 ≤ o ∧ o + 8 ≤ 160) →
      WordAt st4.data.dmem (fb m + BitVec.ofNat 64 o) 8 v →
      WordAt st5.data.dmem (fb m + BitVec.ofNat 64 o) 8 v := fun o v ho1 ho2 hw ↦
    hw.of_agree fun t ht ↦ hkeep5 _ (fun hin ↦ by unfold InRange fb stackBelow at hin; bv_omega)
      (fun hin ↦ by unfold InRange fb stackBelow at hin; bv_omega)
  have hpc5' : st5.pc = Host.addrOf (k + b5Offset) := by rw [hpc5, Nat.add_assoc, b4_next]
  have hwf5 := envF_wf hx hT hmid5 0
  have hm5 : Match (envF m st5.data 0) frS st5.data :=
    match_ofMachine (m := st5.data) (regions := [(fb m, 160)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [160]) (known := [(.rsp, .ptr 0 16)]) (labels := [])
      (bounds := [alignFact 0 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show rspOf st5.data = _; rw [hrsp5]; rfl, trivial⟩ trivial
      ⟨envF_align hx st5.data 0, trivial⟩ trivial
  have hkb5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atIn hkb5 q5.run hwf5.toWFRo (envF_in hx ha _ _) (fun _ h ↦ by rw [q5_out.1] at h; cases h) hpc5' hm5
    fun st6 hm6 hpc6 ↦ ?_
  obtain ⟨hx5, hrdx6, hrsp6, hrbp6, hr136, hkeep6, hmem6, hv6⟩ := q5_out
  rw [hx5] at hpc6
  have hL : ∀ o, (envF m st5.data 0).load 0 o 8 =
      BitVec.ofNat 64 (wordOf st5.data.dmem (fb m + BitVec.ofNat 64 o) 8) := fun o ↦
    load_eq_wordOf _ 0 o
  have hev5 : ∀ j < 3, BitVec.ofNat 64 (wordOf st5.data.dmem (fb m + BitVec.ofNat 64 (32 + 8 * j)) 8) =
      (mleEv y m.dmem c.start).extractLsb' (64 * j) 64 := fun j hj ↦ by
    have := lane_of_wordAt24 hw5 j hj
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hsl0 : (Sym.load 5 8 8).eval E = (slotVal m.dmem (y.slot c.worker)).extractLsb' 0 64 :=
    envB_slot_lane hx hT _ htag 0 (by decide)
  have hsl1 : (Sym.load 5 16 8).eval E = (slotVal m.dmem (y.slot c.worker)).extractLsb' 64 64 :=
    envB_slot_lane hx hT _ htag 1 (by decide)
  have hsl2 : E.load 5 24 8 = (slotVal m.dmem (y.slot c.worker)).extractLsb' 128 64 :=
    envB_slot_lane hx hT _ htag 2 (by decide)
  have hreg6 : ∀ r v, q5.out.reg r = some v → reg st6.data r = v.eval (envF m st5.data 0) :=
    fun r v hv ↦ hm6.regs r v hv
  have k6 : ∀ r ∈ [Reg64.rbx, .r12, .r14, .r15], reg st6.data r = reg st5.data r :=
    fun r hr ↦ reg_of_keepsAll hreg6 hkeep6 hr
  have hacc := acc_first y m c
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq hwf5 hmem6
  have h72 : BitVec.ofNat 64 (wordOf st5.data.dmem (fb m + BitVec.ofNat 64 72) 8) =
      BitVec.ofNat 64 (c.start + 1) := by
    rw [ofNat_wordOf (hk5 72 _ (by decide) (by decide) f72)]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg st.data .r15 + _ = _
    rw [hr15, hstart]
    exact (BitVec.ofNat_add _ _).symm
  have hF : FirstAt S y c m st.data.dmem st6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd6 ▸ hmid5, hm6.df.trans hdf5⟩
    · show reg st6.data .rsp = _; rw [hreg6 _ _ hrsp6]; rfl
    · rw [k6 .rbx (by simp), hsv5 .rbx rfl, k4 .rbx (by simp), hbx, hstop]
    · rw [hreg6 _ _ hrdx6]; exact (hL 72).trans h72
    · rw [k6 .r12 (by simp), hsv5 .r12 rfl, hreg4 _ _ hr12]; exact envB_slotA hx hT _
    · rw [k6 .r14 (by simp), hsv5 .r14 rfl, hreg4 _ _ hr14]; exact l40
    · rw [hreg6 _ _ hrbp6]; rfl
    · rw [hm6.vregs .mm0 _ hv6 0 (by decide)]
      simp only [vlaneAt, List.getD_cons_zero, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hL, hL, ofNat_wordOf (hk5 16 _ (by decide) (by decide) f16), hev5 0 (by decide), hsl0,
        hacc, BitVec.extractLsb'_xor]
    · rw [hm6.vregs .mm0 _ hv6 1 (by decide)]
      simp only [vlaneAt, List.getD_cons_succ, List.getD_cons_zero, Sym.eval, BinOp.apply,
        low_W64, ext_W64]
      rw [hL, hL, ofNat_wordOf (hk5 24 _ (by decide) (by decide) f24), hev5 1 (by decide), hsl1,
        hacc, BitVec.extractLsb'_xor]
    · rw [hreg6 _ _ hr136]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hL]
      show reg st5.data .r13 ^^^ _ = _
      rw [hsv5 .r13 rfl, hreg4 _ _ hr13, hev5 2 (by decide)]
      show E.load 5 24 8 ^^^ _ = _
      rw [hsl2, hacc, BitVec.extractLsb'_xor]
  have hstop64 : c.stop < 2 ^ 64 := by
    have := hx.claim.2.1
    have := hx.inv.ok.tp_lt
    have : y.rows ≤ y.tl := Nat.div_le_self _ _
    omega
  have hcond : (SBool.not (.cmp .eq .W64 (.load 0 72 8) (.reg .rbx))).eval (envF m st5.data 0) =
      !decide (c.start + 1 = c.stop) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    rw [hL, h72]
    show (!(BitVec.ofNat 64 (c.start + 1) == reg st5.data .rbx)) = _
    rw [hsv5 .rbx rfl, k4 .rbx (by simp), hbx, hstop]
    congr 1
    rw [beq_eq_decide, decide_eq_decide]
    exact ⟨fun he ↦ by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop64,
        Nat.mod_eq_of_lt (by have := hx.claim.1; omega)] at this,
      fun he ↦ by rw [he]⟩
  by_cases hlast : c.start + 1 = c.stop
  · have hpc6' := pc_cond_false hpc6 (by rw [hcond, decide_eq_true hlast]; rfl)
    rw [Nat.add_assoc, b5_next] at hpc6'
    exact Eventually.bindR (first_b6 hp hF hpc6') fun st7 ⟨hpc7, hF7⟩ ↦ .done _ (.inr (hF7.epi hpc7 hlast))
  · have hpc6' := pc_cond_true hpc6 (by rw [hcond, decide_eq_false hlast]; rfl)
    rw [hp.label label_6_at, show label_6Offset = b9Offset by decide] at hpc6'
    exact (first_b9 hp hx ha hT hF hpc6' (by have := hx.claim.1; omega)).monoR fun _ h ↦ .inl h

/-- **The first row, the slot's tag clear** (`b7`, `b8`): the row's value taken as the slot's,
then the loop or, the claim's last row, the epilogue. -/
theorem head_clear (hp : Placed code k) (hev : EvalSpec S') (hx : Ctx S S' y cell m c)
    (ha : MleIn S y cell c.worker m Rd Wr)
    {st : MachineState} (hT : MemIn S y cell c.worker m st.data.dmem) (hdf : st.data.df = false)
    (hbx : reg st.data .rbx = reg m .rdx) (hr15 : reg st.data .r15 = reg m .rsi)
    (htag : wordOf st.data.dmem (y.slot c.worker) 8 % 2 = 0) {st3 : MachineState}
    (hm3 : Match (envB m y cell c.worker st.data (Host.addrOf (k + b7Offset + b7.length)).toBitVec)
      p3.out st3.data)
    (hpc3 : st3.pc = Host.addrOf (k + b7Offset)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ LoopAt k S y c m st.data.dmem (c.start + 1) st' ∨
      EpiAt k S y c m st.data.dmem st') st3 := by
  have hS := hx.hS
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hfb := fb_toNat (m := m) (by omega)
  let E := envB m y cell c.worker st.data (Host.addrOf (k + b7Offset + b7.length)).toBitVec
  have hwf : E.WFRo := env1_wf hx hT.kept _
  have hk7 : b7.IsInfixAt Host.prog (k + b7Offset) := b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atIn hk7 p7.run hwf (env1_in hx ha _) (fun _ _ ↦ rfl) hpc3 hm3 fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hx7, hrdx, hrsi, hrdi, hrsp, hrbp, hr12, hr13, hr14, hkeep, hmem⟩ := p7_out
  rw [hx7] at hpc4
  have hreg4 : ∀ r v, p7.out.reg r = some v → reg st4.data r = v.eval E := fun r v hv ↦ hm4.regs r v hv
  have k4 : ∀ r ∈ [Reg64.rbx, .r15], reg st4.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll hreg4 hkeep hr
  have hstart : reg m .rsi = BitVec.ofNat 64 c.start := by
    rw [← hx.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hstop : reg m .rdx = BitVec.ofNat 64 c.stop := by
    rw [← hx.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l40 : E.load 4 0 8 = y.mc := envB_load (a := y.cl) rfl (by
    rw [BitVec.add_zero]
    exact (hx.inv.words (y.cl, y.mc.toNat) (by simp [MleLayout.words])).of_agree fun i hi ↦
      J_dT hT (word_inJ (v := y.mc.toNat) (by simp [MleLayout.words]) hi)
        (.inl ((hx.inv.words_apart (y.cl, y.mc.toNat) (by simp [MleLayout.words])).2 i hi)))
  have hmid4 : Mid S y c.worker m st.data.dmem st4.data.dmem :=
    mid_envB hx hT hm4 (by rw [hmem]; decide)
  have hb0 : E.regions[0]? = some (fb m, 160) := rfl
  have hfw : ∀ o v, (∀ t < 8, findWrite 0 (o + t) p7.out.mem = some (v, t)) → o + 8 ≤ 160 →
      WordAt st4.data.dmem (fb m + BitVec.ofNat 64 o) 8 (v.eval E).toNat := fun o v hw ho ↦
    wordAt_of_bytesAt (hm4.bytesAt_write hb0 ho hw)
  have f72 := hfw 72 (.bin .add .W64 (.reg .r15) (.lit 1))
    (by rw [hmem]; intro t ht; interval_cases t <;> decide) (by decide)
  refine eval_call hev hx ha hT hpc4.1 hpc4.2 (by show reg st4.data .rsp = _; rw [hreg4 _ _ hrsp]; rfl)
    (o := 80) (by decide) (by decide) (by rw [hreg4 _ _ hrdi]; rfl) (by rw [hreg4 _ _ hrsi]; exact l40)
    hx.claim.1 (by rw [hreg4 _ _ hrdx]; show reg st.data .r15 = _; rw [hr15, hstart]) hmid4
    (hm4.df.trans hdf) fun st5 hpc5 hrsp5 hsv5 hw5 hmid5 hkeep5 hdf5 ↦ ?_
  have hk5 : ∀ o v, 8 ≤ o → o + 8 ≤ 80 →
      WordAt st4.data.dmem (fb m + BitVec.ofNat 64 o) 8 v →
      WordAt st5.data.dmem (fb m + BitVec.ofNat 64 o) 8 v := fun o v ho1 ho2 hw ↦
    hw.of_agree fun t ht ↦ hkeep5 _ (fun hin ↦ by unfold InRange fb stackBelow at hin; bv_omega)
      (fun hin ↦ by unfold InRange fb stackBelow at hin; bv_omega)
  have hpc5' : st5.pc = Host.addrOf (k + b8Offset) := by rw [hpc5, Nat.add_assoc, b7_next]
  have hwf5 := envF_wf hx hT hmid5 0
  have hm5 : Match (envF m st5.data 0) frS st5.data :=
    match_ofMachine (m := st5.data) (regions := [(fb m, 160)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [160]) (known := [(.rsp, .ptr 0 16)]) (labels := [])
      (bounds := [alignFact 0 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show rspOf st5.data = _; rw [hrsp5]; rfl, trivial⟩ trivial
      ⟨envF_align hx st5.data 0, trivial⟩ trivial
  have hkb8 : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atIn hkb8 q8.run hwf5.toWFRo (envF_in hx ha _ _) (fun _ h ↦ by rw [q8_out.1] at h; cases h) hpc5' hm5
    fun st6 hm6 hpc6 ↦ ?_
  obtain ⟨hx8, hrdx6, hrsp6, hrbp6, hr136, hkeep6, hmem6, hv6⟩ := q8_out
  rw [hx8] at hpc6
  have hL : ∀ o, (envF m st5.data 0).load 0 o 8 =
      BitVec.ofNat 64 (wordOf st5.data.dmem (fb m + BitVec.ofNat 64 o) 8) := fun o ↦
    load_eq_wordOf _ 0 o
  have hev5 : ∀ j < 3, BitVec.ofNat 64 (wordOf st5.data.dmem (fb m + BitVec.ofNat 64 (80 + 8 * j)) 8) =
      (mleEv y m.dmem c.start).extractLsb' (64 * j) 64 := fun j hj ↦ by
    have := lane_of_wordAt24 hw5 j hj
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hsv0 : slotVal m.dmem (y.slot c.worker) = 0 := by
    have htag' : wordOf m.dmem (y.slot c.worker) 8 % 2 = 0 := by
      rwa [← wordOf_congr fun i hi ↦ J_dT hT
        (.inl (slot_in hx.inv.ok hx.claim.2.2 (inRange_self_add (n := 32) (by omega) (by decide))))
        (.inr (inRange_self_add (n := 32) (by omega) (by decide)))]
    rw [slotVal, ite_eq_right (by omega)]
  have hacc : accAt y m c (c.start + 1) = mleEv y m.dmem c.start := by
    rw [acc_first, hsv0]
    exact (commOp_xor 192).e_op _
  have hreg6 : ∀ r v, q8.out.reg r = some v → reg st6.data r = v.eval (envF m st5.data 0) :=
    fun r v hv ↦ hm6.regs r v hv
  have k6 : ∀ r ∈ [Reg64.rbx, .r12, .r14, .r15], reg st6.data r = reg st5.data r :=
    fun r hr ↦ reg_of_keepsAll hreg6 hkeep6 hr
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq hwf5 hmem6
  have h72 : BitVec.ofNat 64 (wordOf st5.data.dmem (fb m + BitVec.ofNat 64 72) 8) =
      BitVec.ofNat 64 (c.start + 1) := by
    rw [ofNat_wordOf (hk5 72 _ (by decide) (by decide) f72)]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg st.data .r15 + _ = _
    rw [hr15, hstart]
    exact (BitVec.ofNat_add _ _).symm
  have hF : FirstAt S y c m st.data.dmem st6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd6 ▸ hmid5, hm6.df.trans hdf5⟩
    · show reg st6.data .rsp = _; rw [hreg6 _ _ hrsp6]; rfl
    · rw [k6 .rbx (by simp), hsv5 .rbx rfl, k4 .rbx (by simp), hbx, hstop]
    · rw [hreg6 _ _ hrdx6]; exact (hL 72).trans h72
    · rw [k6 .r12 (by simp), hsv5 .r12 rfl, hreg4 _ _ hr12]; exact envB_slotA hx hT _
    · rw [k6 .r14 (by simp), hsv5 .r14 rfl, hreg4 _ _ hr14]; exact l40
    · rw [hreg6 _ _ hrbp6]; rfl
    · rw [hm6.vregs .mm0 _ hv6 0 (by decide)]
      simp only [vlaneAt, List.getD_cons_zero, Sym.eval]
      rw [hL, hev5 0 (by decide), hacc]
    · rw [hm6.vregs .mm0 _ hv6 1 (by decide)]
      simp only [vlaneAt, List.getD_cons_succ, List.getD_cons_zero, Sym.eval]
      rw [hL, hev5 1 (by decide), hacc]
    · rw [hreg6 _ _ hr136]
      simp only [Sym.eval]
      rw [hL, hev5 2 (by decide), hacc]
  have hstop64 : c.stop < 2 ^ 64 := by
    have := hx.claim.2.1
    have := hx.inv.ok.tp_lt
    have : y.rows ≤ y.tl := Nat.div_le_self _ _
    omega
  have hcond : (SBool.cmp .eq .W64 (.load 0 72 8) (.reg .rbx)).eval (envF m st5.data 0) =
      decide (c.start + 1 = c.stop) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    rw [hL, h72]
    show (BitVec.ofNat 64 (c.start + 1) == reg st5.data .rbx) = _
    rw [hsv5 .rbx rfl, k4 .rbx (by simp), hbx, hstop]
    rw [beq_eq_decide, decide_eq_decide]
    exact ⟨fun he ↦ by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop64,
        Nat.mod_eq_of_lt (by have := hx.claim.1; omega)] at this,
      fun he ↦ by rw [he]⟩
  by_cases hlast : c.start + 1 = c.stop
  · have hpc6' := pc_cond_true hpc6 (by rw [hcond, decide_eq_true hlast])
    rw [hp.label label_9_at, show label_9Offset = b13Offset by decide] at hpc6'
    exact .done _ (.inr (hF.epi hpc6' hlast))
  · have hpc6' := pc_cond_false hpc6 (by rw [hcond, decide_eq_false hlast])
    rw [Nat.add_assoc, b8_next] at hpc6'
    exact (first_b9 hp hx ha hT hF hpc6' (by have := hx.claim.1; omega)).monoR fun _ h ↦ .inl h

/-- **From the return of `__tls_get_addr` to the epilogue**: the first row by the slot's tag bit, then the loop. -/
theorem run_epi (hp : Placed code k) (hev : EvalSpec S') (hx : Ctx S S' y cell m c)
    (ha : MleIn S y cell c.worker m Rd Wr) {tb : BitVec 64} (hcell : tb + addrOf mleWorkerDtpoff = cell) {st : MachineState}
    (hT : MemIn S y cell c.worker m st.data.dmem) (hpc : st.pc = Host.addrOf (k + b1Offset)) (hsp : rspOf st.data = fb m + 16#64)
    (hbx : reg st.data .rbx = reg m .rdx) (hr15 : reg st.data .r15 = reg m .rsi) (hr14 : reg st.data .r14 = y.data)
    (hr12 : reg st.data .r12 = y.s) (hrax : reg st.data .rax = tb) (hdf : st.data.df = false) :
    Eventually (step1Acc Rd Wr Host.exe) (EpiAt k S y c m st.data.dmem) st := by
  have hafter : ∀ st4, LoopAt k S y c m st.data.dmem (c.start + 1) st4 ∨ EpiAt k S y c m st.data.dmem st4 →
      Eventually (step1Acc Rd Wr Host.exe) (EpiAt k S y c m st.data.dmem) st4 := fun st4 h4 ↦
    h4.elim (fun hl ↦ loop_run hp hev hx ha hT _ _ _ rfl (Nat.le_succ _) hl) (fun he ↦ .done _ he)
  by_cases htag : wordOf st.data.dmem (y.slot c.worker) 8 % 2 = 1
  · refine Eventually.bindR (head_pre hp hx ha hcell hT
      (Host.addrOf (k + b4Offset + b4.length)).toBitVec hpc hsp hbx hr15 hr14 hr12 hrax)
      fun st3 ⟨hm3, hpc3⟩ ↦ ?_
    rw [ite_eq_left htag] at hpc3
    exact Eventually.bindR (head_set hp hev hx ha hT hdf hbx hr15 htag hm3 hpc3) hafter
  · refine Eventually.bindR (head_pre hp hx ha hcell hT
      (Host.addrOf (k + b7Offset + b7.length)).toBitVec hpc hsp hbx hr15 hr14 hr12 hrax)
      fun st3 ⟨hm3, hpc3⟩ ↦ ?_
    rw [ite_eq_right htag] at hpc3
    exact Eventually.bindR (head_clear hp hev hx ha hT hdf hbx hr15 (Nat.mod_two_ne_one.mp htag) hm3 hpc3) hafter

end

end ProverX64V3Clmul.Pool.MleEvalPar
