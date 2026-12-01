module

public import X86.Pilot.GPow
public import X86.Spec.CallStep
public import X86.Code.F.New_call_390ccfe5
public meta import X86.Code.F.New_call_390ccfe5
public meta import X86.Sym

/-!
# Pilot: `field::g_powers`' pool task

The task of `g_powers(n)` (`map_collect(n, |i| F64(isa::g_pow(i as u32)))`, `crates/stable_prover/primitives`) over
its range `s..e`: `g_pow(i as u32)` into slot `i` of the output, whose base is the closure's first word. A loop around
a call: the head at directive 12 (`Head`), `g_pow`'s contract to directive 16 (`After`), the slot's write back to the
head or to the return. The caller's words (the four pushes, the return address) ride in a `CallFrame`.
-/

namespace X86.Pilot.GPowersTask

open X86.Sym X86.Code.F.New_call_390ccfe5

@[expose] public section

def gpowL : Label := "_RNvNtCsbGroKH0PH6o_3isa7program5g_pow"

/-- The stack from 152 below the return address (region 0: `g_pow`'s frame, its return address, the pushes, the
return address), the closure (region 1). -/
def SE : SState := init [160, 8] [(.rsp, .ptr 0 152), (.rdi, .ptr 1 0)]
/-- At the loop's head: the stack. -/
def SL : SState := init [160] [(.rsp, .ptr 0 112)]
/-- The slot's address, `R15 + 8 R14`. -/
def slotS : Sym := .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r14) (.lit 8))
/-- Back from `g_pow`: the stack, the slot (region 1). -/
def SC : SState := (init [160, 8] [(.rsp, .ptr 0 112)]).withAlias slotS 1 0

sym_walk wA := run code jumps [12] 0 SE
sym_walk wL := run code jumps [12] 12 SL
sym_walk wC := run code jumps [12] 16 SC

def kept2 : List Reg64 := [.rbp, .r13]

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 160) && csOk wA.S0 && wA.S0.mem == [] &&
    wA.S1.reg .rbx == some (.reg .rdx) && wA.S1.reg .r14 == some (.reg .rsi) && wA.S1.reg .r15 == some (.load 1 0 8) &&
    wA.S1.reg .rsp == some (.ptr 0 112) && kept2.all (fun q => wA.S1.reg q == some (.reg q)) &&
    loadSym wA.S1.mem 0 120 8 == .reg .rbx && loadSym wA.S1.mem 0 128 8 == .reg .r12 &&
    loadSym wA.S1.mem 0 136 8 == .reg .r14 && loadSym wA.S1.mem 0 144 8 == .reg .r15 &&
    loadSym wA.S1.mem 0 152 8 == .load 0 152 8 && writesWithin wA.S1 [(0, 112, 152)] &&
    wA.S1.regions == [160, 8]) = true := by decide +kernel

theorem wL_ok : (wL.S0.reg .rdi == some (.un .trunc .W32 (.reg .r14)) && wL.S0.reg .rsp == some (.ptr 0 104) &&
    wL.S0.reg .r12 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && wL.S0.reg .rbx == some (.reg .rbx) &&
    wL.S0.reg .r14 == some (.reg .r14) && wL.S0.reg .r15 == some (.reg .r15) &&
    kept2.all (fun q => wL.S0.reg q == some (.reg q)) && writesWithin wL.S0 [(0, 104, 112)] &&
    wL.S0.regions == [160]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 112) && wC.S0.reg .r14 == some (.reg .r12) &&
    wC.S0.reg .rbx == some (.reg .rbx) && wC.S0.reg .r12 == some (.reg .r12) && wC.S0.reg .r15 == some (.reg .r15) &&
    kept2.all (fun q => wC.S0.reg q == some (.reg q)) && loadSym wC.S0.mem 1 0 8 == .reg .rax &&
    writesWithin wC.S0 [(1, 0, 8)] && wC.S0.regions == [160, 8] &&
    wC.S1.reg .rsp == some (.ptr 0 160) && popsOk wC.S1 0 [(.rbx, 120), (.r12, 128), (.r14, 136), (.r15, 144)] &&
    loadSym wC.S1.mem 1 0 8 == .reg .rax && writesWithin wC.S1 [(1, 0, 8)] && wC.S1.regions == [160, 8]) = true := by
  decide +kernel

/-- The task's range and output. -/
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def baseOf (m : MachineData) : BitVec 64 := word m.dmem (m.regs.get64 .rdi)
/-- The slots of the range. -/
def outOf (m : MachineData) : BitVec 64 := baseOf m + BitVec.ofNat 64 (8 * sOf m)
/-- Slot `i`. -/
def slotA (m : MachineData) (i : Nat) : BitVec 64 := baseOf m + BitVec.ofNat 64 (8 * i)
/-- The stack, from 152 below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 152
/-- The bytes a point of the task may have changed: the first `n` bytes of the slots, the stack below the return
address. -/
def Xr (m : MachineData) (n : Nat) (q : BitVec 64) : Prop := InRange (outOf m) n q ∨ InRange (F m) 152 q

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(120, m.regs.get64 .rbx), (128, m.regs.get64 .r12), (136, m.regs.get64 .r14), (144, m.regs.get64 .r15),
    (152, word m.dmem (rspOf m))]

theorem fk (m : MachineData) : F m + BitVec.ofNat 64 152 = rspOf m := below_add _ _

theorem slot_eq {m : MachineData} {t : Nat} (h : sOf m ≤ t) :
    slotA m t = outOf m + BitVec.ofNat 64 (8 * (t - sOf m)) := by
  unfold slotA outOf
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * sOf m + 8 * (t - sOf m) = 8 * t by omega]

theorem trunc_mod (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat % 2 ^ 32 = x.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

section
variable [XHostV]

/-- `g_pow(e)` for `e < 2^32`, as `GPow.gpowM` reads the tables of `m`. -/
def gpowE (m : MachineData) (e : Nat) : BitVec 64 :=
  if e / 65536 = 0 then GPow.gLo m e else XmulXAt.mulF64 (GPow.gLo m (e % 65536)) (GPow.gHi m (e / 65536))

theorem gpowM_eq (m : MachineData) : GPow.gpowM m = gpowE m (GPow.eOf m) := rfl

theorem gpowE_congr {d m : MachineData} (h1 : ∀ i < 65536, GPow.gLo d i = GPow.gLo m i)
    (h2 : ∀ i < 65536, GPow.gHi d i = GPow.gHi m i) {e : Nat} (he : e < 2 ^ 32) : gpowE d e = gpowE m e := by
  unfold gpowE
  split
  · exact h1 e (by omega)
  · rw [h1 _ (Nat.mod_lt _ (by decide)), h2 _ (by omega)]

/-- The precondition: the stack (152 bytes below the return address, which `g_pow`'s frames use) aligned as at a
call, the closure, `g_pow`'s tables and matrix, and the range's slots data memory, not wrapping; the slots and the
closure apart from the stack, the slots apart from the tables. -/
structure Pre (m : MachineData) : Prop where
  kLo : 152 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (F m) 160
  kNw : NoWrap (F m) 160
  cMap : Mapped m.dmem (m.regs.get64 .rdi) 8
  cNw : NoWrap (m.regs.get64 .rdi) 8
  cK : Apart (m.regs.get64 .rdi) 8 (F m) 160
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  mNw : NoWrap GPow.mT 8
  lk : Apart GPow.loT 524288 (F m) 160
  hk : Apart GPow.hiT 524288 (F m) 160
  mF : Apart GPow.mT 8 (F m) 160
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  oMap : Mapped m.dmem (outOf m) (8 * (eOf m - sOf m))
  oNw : NoWrap (outOf m) (8 * (eOf m - sOf m))
  oK : Apart (outOf m) (8 * (eOf m - sOf m)) (F m) 160
  oL : Apart (outOf m) (8 * (eOf m - sOf m)) GPow.loT 524288
  oH : Apart (outOf m) (8 * (eOf m - sOf m)) GPow.hiT 524288
  oM : Apart (outOf m) (8 * (eOf m - sOf m)) GPow.mT 8

/-- The postcondition: slot `t` of the range holds `g_pow(t as u32)`; every byte outside the slots and the stack below
the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ t, sOf m ≤ t → t < eOf m → word m'.dmem (slotA m t) = gpowE m (t % 2 ^ 32)) ∧
    SameOutside m.dmem m'.dmem (Xr m (8 * (eOf m - sOf m))) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

theorem f_nat {m : MachineData} (hpre : Pre m) : (F m).toNat = (rspOf m).toNat - 152 := toNat_below hpre.kLo

theorem notX {m : MachineData} (hpre : Pre m) {a : BitVec 64} {N : Nat} (hna : NoWrap a N)
    (ho : Apart a N (outOf m) (8 * (eOf m - sOf m))) (hf : Apart a N (F m) 160) {n j : Nat}
    (hn : n ≤ 8 * (eOf m - sOf m)) (hj : j < N) : ¬Xr m n (a + BitVec.ofNat 64 j) := by
  rintro (h | h)
  · exact not_inRange_of_apart (ho.mono (Nat.le_refl _) hn) hna (hpre.oNw.mono hn) hj h
  · exact not_inRange_of_apart (hf.mono (Nat.le_refl _) (by omega)) hna (hpre.kNw.mono (by omega)) hj h

theorem tbl {m d : MachineData} (hpre : Pre m) {n : Nat} (hn : n ≤ 8 * (eOf m - sOf m))
    (hf : SameOutside m.dmem d.dmem (Xr m n)) :
    (∀ i < 65536, GPow.gLo d i = GPow.gLo m i) ∧ (∀ i < 65536, GPow.gHi d i = GPow.gHi m i) := by
  refine ⟨fun i hi => hf.word fun j hj => ?_, fun i hi => hf.word fun j hj => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact notX hpre hpre.lNw hpre.oL.symm hpre.lk hn (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact notX hpre hpre.hNw hpre.oH.symm hpre.hk hn (by omega)

theorem slot_notF {m : MachineData} (hpre : Pre m) {t j : Nat} (h1 : sOf m ≤ t) (h2 : t < eOf m) (hj : j < 8) :
    ¬InRange (F m) 152 (slotA m t + BitVec.ofNat 64 j) := by
  rw [slot_eq h1, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact not_inRange_of_apart (hpre.oK.mono (Nat.le_refl _) (by omega)) hpre.oNw (hpre.kNw.mono (by omega))
    (by omega)

/-- `g_pow`'s precondition at its entry, RSP 104 above the stack's base. -/
theorem gpre {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = F m + BitVec.ofNat 64 104)
    (hk : Kept m.dmem d.dmem) {n : Nat} (hn : n ≤ 8 * (eOf m - sOf m)) (hf : SameOutside m.dmem d.dmem (Xr m n)) :
    GPow.Pre d := by
  have hfn := f_nat hpre
  have k0 := hpre.kNw
  have hal := hpre.al
  have hlo := hpre.kLo
  unfold NoWrap at k0
  have hFd : GPow.F d = F m := by unfold GPow.F; rw [hsp]; exact BitVec.add_sub_cancel _ _
  have h104 : (rspOf d).toNat = (F m).toNat + 104 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  refine ⟨by omega, by omega, ?_, ?_, hpre.lMap.of_kept hk, hpre.lNw, hpre.hMap.of_kept hk, hpre.hNw,
    hpre.mAt.of_sameOutside hf fun j hj => notX hpre hpre.mNw hpre.oM.symm hpre.mF hn hj, hpre.mNw, ?_, ?_, ?_,
    hpre.lh⟩
  · rw [hFd]; exact (hpre.kMap.mono (by omega)).of_kept hk
  · rw [hFd]; exact hpre.kNw.mono (by omega)
  · rw [hFd]; exact hpre.lk.mono (Nat.le_refl _) (by omega)
  · rw [hFd]; exact hpre.hk.mono (Nat.le_refl _) (by omega)
  · rw [hFd]; exact hpre.mF.mono (Nat.le_refl _) (by omega)

/-- At the loop's head, slots `s..i` written. -/
structure Head (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 12)
  ge : sOf m ≤ i
  lt : i < eOf m
  rbx : st.data.regs.get64 .rbx = m.regs.get64 .rdx
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i
  r15 : st.data.regs.get64 .r15 = baseOf m
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .r13
  rsp : rspOf st.data = F m + BitVec.ofNat 64 112
  cf : CallFrame m (F m) (ws m) st.data
  done : ∀ t, sOf m ≤ t → t < i → word st.data.dmem (slotA m t) = gpowE m (t % 2 ^ 32)
  frame : SameOutside m.dmem st.data.dmem (Xr m (8 * (i - sOf m)))

/-- Back from `g_pow(i as u32)`. -/
structure After (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 16)
  ge : sOf m ≤ i
  lt : i < eOf m
  rax : st.data.regs.get64 .rax = gpowE m (i % 2 ^ 32)
  rbx : st.data.regs.get64 .rbx = m.regs.get64 .rdx
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (i + 1)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i
  r15 : st.data.regs.get64 .r15 = baseOf m
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .r13
  rsp : rspOf st.data = F m + BitVec.ofNat 64 112
  cf : CallFrame m (F m) (ws m) st.data
  done : ∀ t, sOf m ≤ t → t < i → word st.data.dmem (slotA m t) = gpowE m (t % 2 ^ 32)
  frame : SameOutside m.dmem st.data.dmem (Xr m (8 * (i - sOf m)))

/-- **The call**: from the head, `g_pow(i as u32)`. -/
theorem callStep {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : Head k m i st) :
    Eventually (stepX) (After k m i) st := by
  have hfn := f_nat hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hkm : Mapped st.data.dmem (F m) 160 := hpre.kMap.of_kept hH.cf.kept
  let E := Env.ofMachine st.data [(F m, 160)] (fun _ => 0) (Host.addrOf (k + 16)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hkm, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 112).symm, trivial⟩ trivial trivial trivial
  ok_split wL_ok with hdi hsp hr12 hbx h14 h15 hk2 hww hr
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hcf1 : CallFrame m (F m) (ws m) st1.data :=
    hH.cf.walk hm1 hwf hww (r := 0) (sz := 160) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m + BitVec.ofNat 64 104) 8) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 160) (lo := 104) (hi := 112) rfl (hpre.kNw.mono (by omega))
      (by decide)
  have hfr1 : SameOutside m.dmem st1.data.dmem (Xr m (8 * (i - sOf m))) :=
    (hH.frame.trans hf1).mono fun q h => h.elim id fun h => .inr (h.widen (by omega) (hpre.kNw.mono (by omega))
      (by decide))
  have hn : 8 * (i - sOf m) ≤ 8 * (eOf m - sOf m) := by have := hH.lt; omega
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 104 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 104)
  have hFd : GPow.F st1.data = F m := by unfold GPow.F; rw [hsp1]; exact BitVec.add_sub_cancel _ _
  have hP := gpre hpre hsp1 hcf1.kept hn hfr1
  have hX : ∀ p ∈ ws m, ∀ j < 8, ¬InRange (F m) 104 (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    have h := words_off (ws := ws m) (lo := 0) (n := 104) hpre.kNw rfl (by decide)
    simpa only [BitVec.add_zero] using h
  have hlt : i < 2 ^ 64 := by
    have h64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    have := hH.lt
    omega
  refine CallFrame.step hcf1 hpc1 hg hP (X := InRange (F m) 104) (fun d' hq => ⟨hFd ▸ hq.2.1, hq.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hf2, -⟩ := hq
  rw [hFd] at hf2
  have hfr2 : SameOutside m.dmem st2.data.dmem (Xr m (8 * (i - sOf m))) :=
    (hfr1.trans hf2).mono fun q h => h.elim id fun h => .inr (h.mono (by omega))
  have hst2 : SameOutside st.data.dmem st2.data.dmem (InRange (F m) 152) :=
    (hf1.trans hf2).mono fun q h => h.elim (fun h => h.widen (by omega) (hpre.kNw.mono (by omega)) (by decide))
      fun h => h.mono (by omega)
  obtain ⟨t1, t2⟩ := tbl hpre hn hfr1
  have he : GPow.eOf st1.data = i % 2 ^ 32 := by
    unfold GPow.eOf
    rw [hm1.regs .rdi _ hdi]
    show (UnOp.apply .trunc .W32 (st.data.regs.get64 .r14)).toNat % 2 ^ 32 = _
    rw [trunc_mod, hH.r14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hreg : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = st.data.regs.get64 q →
      st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq h => (hcs2 q hq).trans h
  refine ⟨hpc2, hH.ge, hH.lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf2, fun t h1 h2 => ?_, hfr2⟩
  · rw [hax, gpowM_eq, he]
    exact gpowE_congr t1 t2 (Nat.mod_lt _ (by decide))
  · exact (hreg .rbx rfl (hm1.regs .rbx _ hbx)).trans hH.rbx
  · rw [hcs2 .r12 rfl, hm1.regs .r12 _ hr12]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hH.r14, ← BitVec.ofNat_add]
  · exact (hreg .r14 rfl (hm1.regs .r14 _ h14)).trans hH.r14
  · exact (hreg .r15 rfl (hm1.regs .r15 _ h15)).trans hH.r15
  · exact (hreg .rbp rfl (hm1.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 .rbp (by simp [kept2])))))
      |>.trans hH.rbp
  · exact (hreg .r13 rfl (hm1.regs .r13 _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 .r13 (by simp [kept2])))))
      |>.trans hH.r13
  · rw [rsp_back hsp1 hsp2]
  · rw [hst2.word fun j hj => slot_notF hpre h1 (by have := hH.lt; omega) hj]
    exact hH.done t h1 h2


/-- **The slot**: `g_pow(i as u32)` into slot `i`; the head with `i + 1`, or the return. -/
theorem slotStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : After k m i st) : Eventually (stepX) (fun st' => Ret m st' ∨ Head k m (i + 1) st') st := by
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap at k0 o0
  unfold Apart at oK
  have hge := hA.ge
  have hlt' : i < (m.regs.get64 .rdx).toNat := hA.lt
  have h64 : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hkm : Mapped st.data.dmem (F m) 160 := hpre.kMap.of_kept hA.cf.kept
  have hsE := slot_eq (m := m) hge
  have hsm : Mapped st.data.dmem (slotA m i) 8 := by
    rw [hsE]; exact (hpre.oMap.shift (by unfold eOf; omega)).of_kept hA.cf.kept
  have hsn : NoWrap (slotA m i) 8 := by rw [hsE]; exact hpre.oNw.shift (by unfold eOf; omega) (by omega)
  have hap : Apart (F m) 160 (slotA m i) 8 := by
    rw [hsE]
    unfold eOf at o0 oK
    range_omega
  let E := Env.ofMachine st.data [(F m, 160), (slotA m i, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hkm, hpre.kNw⟩, ⟨hsm, hsn⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm : Match E SC st.data := by
    have h0 : Match E (init [160, 8] [(.rsp, .ptr 0 112)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 112).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BinOp.apply .mul .W64 (st.data.regs.get64 .r14)
      (BitVec.ofNat 64 8)) = E.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := slotA m i) (n := 8) rfl, hA.r15, hA.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold slotA
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
    omega
  ok_split wC_ok with hsp0 h140 hbx0 h120 h150 hk0 hw0 hww0 hr0 hsp1 hpop1 hw1 hww1 hr1
  have key : m.regs.get64 .rdx = BitVec.ofNat 64 (i + 1) ↔ i + 1 = eOf m := by
    show _ ↔ i + 1 = (m.regs.get64 .rdx).toNat
    constructor
    · intro h; rw [h, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
    · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h.symm
  have hc0 : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.reg .r12))).eval E = b →
      (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hb
    rw [← hb, show E.regs .rbx = _ from hA.rbx, show E.regs .r12 = _ from hA.r12]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, key]
  have after : ∀ (S : SState) (st' : MachineState), Match E S st'.data → loadSym S.mem 1 0 8 = .reg .rax →
      writesWithin S [(1, 0, 8)] = true → S.regions = [160, 8] →
      (∀ t, sOf m ≤ t → t < i + 1 → word st'.data.dmem (slotA m t) = gpowE m (t % 2 ^ 32)) ∧
      SameOutside m.dmem st'.data.dmem (Xr m (8 * (i + 1 - sOf m))) ∧ CallFrame m (F m) (ws m) st'.data := by
    intro S st' hm' hw hww hr
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (slotA m i) 8) := by
      have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 8) (lo := 0) (hi := 8) rfl hsn (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    refine ⟨fun t h1 h2 => ?_, (hA.frame.trans hf).mono fun q h => ?_,
      hA.cf.walk hm' hwf hww (r := 0) (sz := 160) rfl rfl fun q hq hne b sz' hb => ?_⟩
    · rcases Nat.lt_or_ge t i with h | h
      · have e : word st'.data.dmem (slotA m t) = word st.data.dmem (slotA m t) := hf.word fun j hj => by
          rw [slot_eq h1, hsE]
          unfold eOf at o0
          range_omega
        rw [e]
        exact hA.done t h1 h
      · obtain rfl : t = i := by omega
        rw [show slotA m t = slotA m t + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
          hm'.word hwf (r := 1) (sz := 8) (by rw [hr]; rfl) rfl (by decide), hw]
        exact hA.rax
    · rcases h with (h | h) | h
      · exact .inl (h.mono (by omega))
      · exact .inr h
      · rw [hsE] at h
        exact .inl (h.widen (by omega) (hpre.oNw.mono (by unfold eOf; omega)) (by decide))
    · simp only [List.mem_singleton] at hq
      subst hq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      rw [← hb.1]
      exact hap.symm
  refine walk_then hp wC hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hn := (hc0 _ hc.1).mp rfl
    obtain ⟨hdone, hfr, hcf⟩ := after _ st' hm' hw0 hww0 hr0
    exact ⟨hpc', by omega, by unfold eOf at hn ⊢; omega, (hm'.regs .rbx _ hbx0).trans hA.rbx,
      (hm'.regs .r14 _ h140).trans hA.r12, (hm'.regs .r15 _ h150).trans hA.r15,
      (hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 .rbp (by simp [kept2])))).trans hA.rbp,
      (hm'.regs .r13 _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 .r13 (by simp [kept2])))).trans hA.r13,
      (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 112), hcf, hdone, hfr⟩
  · have hn : i + 1 = eOf m := by
      have := hc0 _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hdone, hfr, hcf⟩ := after _ st' hm' hw1 hww1 hr1
    refine ⟨exit_ret (r := 0) rfl hkm (o := 152) (by decide) (hA.cf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp1 (k := 160) (by rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun t h1 h2 => hdone t h1 (by omega), by rw [← hn]; exact hfr,
      exit_saved hm' rfl hkm hpop1 (fun p hp => ?_) (fun q hq hn => ?_), hcf.kept, hcf.df⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨by decide, hA.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hA.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hA.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hA.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp) hn
      · exact hA.rbp
      · exact absurd (by simp) hn
      · exact hA.r13
      · exact absurd (by simp) hn
      · exact absurd (by simp) hn

/-- **The contract**: placed anywhere, the task writes `g_pow(t as u32)` into each slot `t` of its range. -/
theorem spec {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(F m, 160), (m.regs.get64 .rdi, 8)] (fun _ => 0) 0
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (List.pairwise_pair.mpr hpre.cK.symm)
  have hm : Match E SE m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 152).trans (fk m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hsp0 hcs0 hm0 hbx1 h141 h151 hsp1 hk1 hw120 hw128 hw136 hw144 hw152 hww1 hr1
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- An empty range.
    have hes := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm0
    exact ⟨exit_ret (r := 0) rfl hpre.kMap (o := 152) (by decide) (by rw [fk]) hpc',
      exit_rsp hm' rfl hsp0 (k := 160) (by rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun t h1 h2 => absurd h2 (by omega), SameOutside.of_eq hd _, hm'.calleeSaved hcs0, hd ▸ Kept.refl _, hm'.df⟩
  · -- The slots.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hW : ∀ o, o + 8 ≤ 160 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 160) (by rw [hr1]; rfl) rfl ho
    have hf : SameOutside m.dmem st'.data.dmem (InRange (F m + BitVec.ofNat 64 112) 40) :=
      hm'.sameOutside_range hwf hww1 (r := 0) (sz := 160) (lo := 112) (hi := 152) rfl (hpre.kNw.mono (by omega))
        (by decide)
    have hcf : CallFrame m (F m) (ws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact (hW 120 (by decide)).trans (by rw [hw120]; rfl)
      · exact (hW 128 (by decide)).trans (by rw [hw128]; rfl)
      · exact (hW 136 (by decide)).trans (by rw [hw136]; rfl)
      · exact (hW 144 (by decide)).trans (by rw [hw144]; rfl)
      · refine (hW 152 (by decide)).trans ?_
        rw [hw152]
        show E.load 0 152 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl hpre.kMap (by decide), fk]
    have h0 : Head k m (sOf m) st' :=
      ⟨hpc', Nat.le_refl _, hlt, hm'.regs .rbx _ hbx1, (hm'.regs .r14 _ h141).trans
        (BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)),
        (hm'.regs .r15 _ h151).trans ((load_eq (r := 1) rfl hpre.cMap (by decide)).trans
          (by rw [BitVec.add_zero]; rfl)),
        hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 .rbp (by simp [kept2]))),
        hm'.regs .r13 _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 .r13 (by simp [kept2]))),
        (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 112), hcf, fun t h1 h2 => absurd h2 (by omega),
        hf.mono fun q h => .inr (h.widen (by omega) (hpre.kNw.mono (by omega)) (by decide))⟩
    exact Sym.loop (Q := Ret m) (fun n st => ∃ i, n = eOf m - i ∧ Head k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (Eventually.bind (callStep hp hg hpre st hH)
        fun st2 hA => slotStep hp hpre st2 hA) fun st' h =>
          h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, h0⟩

end

end

end X86.Pilot.GPowersTask
