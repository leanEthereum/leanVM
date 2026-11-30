module

public import X86.Pilot.ExecScalarsFetchEnv
public import X86.Pilot.ExecScalarsHead
public import X86.Pilot.ExecScalarsFinWalks
public import X86.Pilot.ExecScalarsEKeep
public import X86.Cfg.Tac2
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the end's first piece, the bytecode counts' maximum (`MaxOk`)

From the end (`DoneAt`, 1058) to 1080 (`MxDone`: RAX the largest of the `B` bytecode counts, `maxBc`), through the
loop at 1069 (`MxAt i`: RAX the largest of the first `i + 1`), by `Sym.loop` over the counts left. No walk writes
memory, so `EBody` and the structures carry over (`keep_scrE`).
-/

namespace X86.Pilot.ExecScalarsFinMax

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsFin X86.Pilot.ExecScalarsFetch X86.Pilot.ExecScalarsHeadStep X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsEKeep
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem maxBc_le {bc : Nat → Nat} {c : Nat} (h : ∀ j, bc j ≤ c) : ∀ n, maxBc bc n ≤ c
  | 0 => Nat.zero_le _
  | n + 1 => Nat.max_le.mpr ⟨maxBc_le h n, h n⟩

/-- `cmova`'s running maximum of two `u32`s. -/
theorem mx_eval [Labels] {E : Env} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hx : E.regs .rax = BitVec.ofNat 64 a) (hy : E.load 1 0 4 = BitVec.ofNat 64 b) :
    mxS.eval E = BitVec.ofNat 64 (max a b) := by
  have e : UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := trunc_ofNat ha
  simp only [UnOp.apply] at e
  simp only [mxS, Sym.eval, SBool.eval, CmpOp.apply, UnOp.apply, hx, hy, e]
  have e1 : (low .W32 (BitVec.ofNat 64 a)).toNat = a := by simp [low]; omega
  have e2 : (low .W32 (BitVec.ofNat 64 b)).toNat = b := by simp [low]; omega
  apply BitVec.eq_of_toNat_eq
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq,
      BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, e1, e2] at h
    obtain ⟨h1, h3⟩ := h
    have : a ≠ b := fun h' => h3 (by rw [h'])
    simp only [BitVec.toNat_ofNat]
    omega
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq,
      BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, e1, e2, not_and, Decidable.not_not] at h
    simp only [BitVec.toNat_ofNat]
    by_cases hc : a ≤ b
    · omega
    · have h' := h (by omega)
      have := congrArg BitVec.toNat h'
      rw [← e1, ← e2, this] at hc
      omega

/-- `bzhi(B - 1, 62)` is `B - 1`. -/
theorem bz_eval [Labels] {E : Env} {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 62) (hb : E.regs .rbx = BitVec.ofNat 64 n) :
    bzS.eval E = BitVec.ofNat 64 (n - 1) := by
  simp only [bzS, Sym.eval, BinOp.apply, hb, low_W64, ext_W64, X86.Sym.Gf2.low8_replaceLow]
  have e62 : (low .W8 (BitVec.ofNat 64 62)).toNat = 62 := by simp [low]
  have esub : BitVec.ofNat 64 n - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e62, esub]
  simp only [Width.bits, show (62 : Nat) < 64 from by decide, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  have hm : ((1 : BitVec 64) <<< 62 - 1).toNat = 2 ^ 62 - 1 := by decide +kernel
  show (BitVec.ofNat 64 (n - 1) &&& ((1 : BitVec 64) <<< 62 - 1)).toNat = _
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega

variable [AllocModel] [XHost]

section
variable {S : Sem} (GR : GRep S)

/-- **The maximum's loop** (1069) after the first `i + 1` counts. -/
structure MxAt (k : Nat) (m : MachineData) (s : StW S.G) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1069)
  bd : EBody GR m st (reg st.data .rbp)
  dec : DecAt GR m st.data.dmem (s.mem, s.g, s.adv) s.tr
  ok : OkW s
  r12 : reg st.data .r12 = BitVec.ofNat 64 s.steps
  rcx : reg st.data .rcx = word st.data.dmem (at' (Fr m) 888)
  rdx : reg st.data .rdx = BitVec.ofNat 64 ((ctx m).nops - 1)
  rsi : reg st.data .rsi = BitVec.ofNat 64 i
  rax : reg st.data .rax = BitVec.ofNat 64 (maxBc s.tr.bc (i + 1))
  lt : i + 1 < (ctx m).nops

/-- **The maximum done** (1080): RAX the largest of the `B` bytecode counts. -/
structure MxDone (k : Nat) (m : MachineData) (s : StW S.G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1080)
  bd : EBody GR m st (reg st.data .rbp)
  dec : DecAt GR m st.data.dmem (s.mem, s.g, s.adv) s.tr
  ok : OkW s
  r12 : reg st.data .r12 = BitVec.ofNat 64 s.steps
  rax : reg st.data .rax = BitVec.ofNat 64 (maxBc s.tr.bc (ctx m).nops)

/-- **The maximum**: from the end to 1080. -/
def MaxOk (k : Nat) : Prop := ∀ m s st, DoneAt GR k m s st → Eventually stepX (MxDone GR k m s) st

end

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {st : MachineState}

omit [XHost] in
open X86.Pilot.ExecScalarsMemAt in
/-- `f8_map` where `EBody` holds. -/
theorem f8_mapE {tp : BitVec 64} (bd : EBody GR m st tp) :
    Mapped st.data.dmem (F8 m) 1752 ∧ NoWrap (F8 m) 1752 := by
  have hs := bd.stk
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hW := hs.wNw
  unfold NoWrap at hW
  change (Wn m).toNat + _ ≤ _ at hW
  have e : Wn m + BitVec.ofNat 64 (stack + cStk - 8) = F8 m := by
    apply BitVec.eq_of_toNat_eq
    rw [X86.Sym.toNat_add_ofNat _ _ (by omega_only [hW, hc])]
    omega_only [e1, e2, hsp, hc]
  refine ⟨?_, by unfold NoWrap; omega_only [e1, e2, hsp, hc, hW]⟩
  rw [← e]
  exact (hs.wMap.shift (by omega_only [hc])).of_kept bd.cf.kept

omit [XHost] in
/-- `agree_m` where `EBody` holds. -/
theorem agree_mE {tp : BitVec 64} (bd : EBody GR m st tp) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n)
    (hnw : NoWrap a n) (hW : Apart a n (Wn m) nWn) (hG : Apart a n base size) : Agree m.dmem st.data.dmem a n :=
  fun i hi => bd.keep _ (not_inRange_of_apart hW hnw (win_facts bd.stk).1 hi) (not_inRange_of_apart hG hnw base_nw hi)
    (hm i hi)

omit [XHost] in
/-- Count `j`: data memory, not wrapping, apart from the frame. -/
theorem elem_ok {tp : BitVec 64} (bd : EBody GR m st tp) {j : Nat} (hj : j < (ctx m).nops) :
    (Mapped st.data.dmem (bcA st.data.dmem m j) 4 ∧ NoWrap (bcA st.data.dmem m j) 4) ∧
      Apart (Fr m) 1744 (bcA st.data.dmem m j) 4 := by
  have hs := bd.stk
  have hr := bd.rep
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hFr : Mapped st.data.dmem (Fr m) 1744 ∧ NoWrap (Fr m) 1744 :=
    ⟨(fr_map hs).1.of_kept bd.cf.kept, (fr_map hs).2⟩
  have hbB : vblk st.data.dmem (at' (Fr m) 880) 4 ∈ blocksT GR st.data.dmem (Fr m) tp (ctx m).nops :=
    mem_OT GR _ _ _ _ (by simp)
  have hle := hr.bc.le
  have hbl := hr.bcLen
  have hcap : capAt st.data.dmem (at' (Fr m) 880) ≠ 0 := by omega
  obtain ⟨-, -, bM, bN, -, -⟩ := hr.bc.own hcap
  have hblk : (vblk st.data.dmem (at' (Fr m) 880) 4).2 = capAt st.data.dmem (at' (Fr m) 880) * 4 := by
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [hcap, ↓reduceIte]
  have bN' := bN
  unfold NoWrap at bN'
  have eA : (bcA st.data.dmem m j).toNat = (ptrAt st.data.dmem (at' (Fr m) 880)).toNat + 4 * j :=
    X86.Sym.toNat_add_ofNat _ _ (by omega)
  have p1 : Mapped st.data.dmem (bcA st.data.dmem m j) 4 ∧ NoWrap (bcA st.data.dmem m j) 4 :=
    part_ok bM bN (Kept.refl _) (by omega) (by omega)
  have hWb : Apart (ptrAt st.data.dmem (at' (Fr m) 880)) (capAt st.data.dmem (at' (Fr m) 880) * 4) (Wn m) nWn := by
    have h := hr.win _ hbB (by rw [hblk]; omega)
    rwa [hblk] at h
  have a01 : Apart (Fr m) 1744 (bcA st.data.dmem m j) 4 :=
    apart_sub (apart_symm hWb) (by omega_only [e1, e2, hsp, hc])
      (by unfold nWn; omega_only [e1, e2, hsp, hc]) (by omega) (by omega)
  exact ⟨p1, a01⟩

omit [XHost] in
/-- The frame and count `j`: the walks' environment. -/
theorem envM {tp : BitVec 64} (bd : EBody GR m st tp) {j : Nat} (hj : j < (ctx m).nops) :
    (Env.ofMachine st.data [(Fr m, 1744), (bcA st.data.dmem m j, 4)] (fun _ => 0) 0).WF := by
  have hs := bd.stk
  have hFr : Mapped st.data.dmem (Fr m) 1744 ∧ NoWrap (Fr m) 1744 :=
    ⟨(fr_map hs).1.of_kept bd.cf.kept, (fr_map hs).2⟩
  obtain ⟨p1, a01⟩ := elem_ok bd hj
  refine Env.wf_of ?_ ?_
  · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
    exact ⟨hFr, p1, trivial⟩
  · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, false_implies, implies_true]
    exact a01

omit [XHost] in
/-- Count `j`'s word is the trace's. -/
theorem elem_val {tp : BitVec 64} (bd : EBody GR m st tp) {x : MemW × S.G × AdvW} {tr : TrW}
    (hd : DecAt GR m st.data.dmem x tr) {j : Nat} (hj : j < (ctx m).nops) :
    wordN st.data.dmem (bcA st.data.dmem m j) 4 = BitVec.ofNat 64 (tr.bc j) := by
  have hl : j < lenAt st.data.dmem (at' (Fr m) (736 + 144)) := by rw [bd.rep.bcLen]; exact hj
  rw [← hd.2.2.2]
  simp only [trOf, at_add]
  simp only [hl, ↓reduceIte]
  exact (ofNat_toNat64 _).symm

omit [AllocModel] [XHost] in
/-- A count below `2 ^ 32`. -/
theorem bc_lt {s : StW S.G} (hok : OkW s) (j : Nat) : s.tr.bc j < 2 ^ 32 := by
  have := hok.bc j
  have := hok.steps
  unfold maxSteps at *
  omega

omit [AllocModel] [XHost] in
theorem maxBc_lt {s : StW S.G} (hok : OkW s) (n : Nat) : maxBc s.tr.bc n < 2 ^ 32 := by
  have := maxBc_le (bc := s.tr.bc) (c := s.steps) hok.bc n
  have := hok.steps
  unfold maxSteps at *
  omega

/-- A leaf that writes nothing: `EBody`, the structures, RBP's and R12's facts and the frame's words kept. -/
theorem post_m {tp : BitVec 64} (bd : EBody GR m st tp) {x : MemW × S.G × AdvW} {tr : TrW}
    (hd : DecAt GR m st.data.dmem x tr)
    {R : List (BitVec 64 × Nat)} (hR0 : R[0]? = some (Fr m, 1744)) (hwf : (Env.ofMachine st.data R (fun _ => 0) 0).WF)
    {S' : SState} {st1 : MachineState} (hm1 : Match (Env.ofMachine st.data R (fun _ => 0) 0) S' st1.data)
    (hok : okM S' = true) :
    EBody GR m st1 tp ∧ DecAt GR m st1.data.dmem x tr ∧ reg st1.data .rbp = reg st.data .rbp ∧
      reg st1.data .r12 = reg st.data .r12 ∧ word st1.data.dmem (Fr m) = word st.data.dmem (Fr m) ∧
      word st1.data.dmem (at' (Fr m) 888) = word st.data.dmem (at' (Fr m) 888) := by
  simp only [okM, keepR, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨g1, -⟩, g3⟩, g4, g5⟩ := hok
  have hs := bd.stk
  have hf : SameOutside st.data.dmem st1.data.dmem (Scr m) :=
    (frR hm1 hwf g3 (r := 0) hR0 (by decide)).mono fun q hq => scr_of hs (by decide) hq
  have hrsp : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g1).trans ((eval_ptr hR0 0).trans (BitVec.add_zero _))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scrE bd hd hf (hm1.kept hwf) hm1.df hrsp
  exact ⟨b1, d1, reg_of hm1 g4, reg_of hm1 g5, w0_eq hs hf, fw hs hf (by decide) (by decide)⟩

end

section
variable {S : Sem} (GR : GRep S)

/-- **The entry of the maximum**: `B = 1` to 1080, else the loop with the first count. -/
theorem mx0 {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G} {st : MachineState}
    (hD : DoneAt GR k m s st) : Eventually stepX (fun st' => MxAt GR k m s 0 st' ∨ MxDone GR k m s st') st := by
  have bd := hD.bd
  have hn0 := bd.pos
  have hsm := bd.prog.small
  have hok := hD.ok
  have hs := bd.stk
  have hFr : Mapped st.data.dmem (Fr m) 1744 ∧ NoWrap (Fr m) 1744 :=
    ⟨(fr_map hs).1.of_kept bd.cf.kept, (fr_map hs).2⟩
  have hwf := envM bd hn0
  let E := Env.ofMachine st.data [(Fr m, 1744), (bcA st.data.dmem m 0, 4)] (fun _ => 0) 0
  have hm : Match E SM0 st.data := by
    match_with using [SM0] [bd.rsp] []
    rw [Env.base_eq (r := 1) rfl]
    simp only [Sym.eval]
    rw [load_eq (r := 0) rfl hFr.1 (by decide)]
    simp only [ofInt_natLit, add_ofNat_zero]
    have e : ptrAt st.data.dmem (at' (Fr m) 880) = word st.data.dmem (Fr m + BitVec.ofNat 64 888) :=
      congrArg (word st.data.dmem) (at_add (Fr m) 880 8)
    unfold bcA
    rw [e, Nat.mul_zero, add_ofNat_zero]
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (ctx m).nops := hD.rbx
  have hErbx : E.regs .rbx = BitVec.ofNat 64 (ctx m).nops := hrbx
  have hL : E.load 1 0 4 = BitVec.ofNat 64 (s.tr.bc 0) := by
    rw [load_eqN (r := 1) rfl (elem_ok bd hn0).1.1 (by decide), add_ofNat_zero]
    exact elem_val bd hD.dec hn0
  walk_open hp wM0 hwf hD.pc hm [hrbx] [hn0, hsm] as st1 hm1 hc1 hpc1
  · have h := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at h
    have h' : st.data.regs.get64 .rbx = BitVec.ofNat 64 1 := h
    rw [hrbx] at h'
    have h1 : (ctx m).nops = 1 := by
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      omega
    ok_split wM0_f1 with g1 g2
    obtain ⟨b1, d1, r1, r2, -, -⟩ := post_m bd hD.dec rfl hwf hm1 g1
    refine .done _ (.inr ⟨hpc1, r1 ▸ b1, d1, hok, r2.trans hD.r12, ?_⟩)
    rw [reg, reg_of hm1 g2, h1]
    exact hL
  · have h := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq] at h
    have h' : ¬st.data.regs.get64 .rbx = BitVec.ofNat 64 1 := h
    rw [hrbx] at h'
    have h1 : (ctx m).nops ≠ 1 := fun e => h' (by rw [e])
    ok_split wM0_f2 with g1 g2 g3 g4 g5
    obtain ⟨b1, d1, r1, r2, -, w888⟩ := post_m bd hD.dec rfl hwf hm1 g1
    refine .done _ (.inl ⟨hpc1, r1 ▸ b1, d1, hok, r2.trans hD.r12, ?_, ?_, ?_, ?_,
      by omega⟩)
    · rw [reg, reg_of hm1 g3, w888]
      exact load_eq (r := 0) rfl hFr.1 (by decide)
    · rw [reg, reg_of hm1 g4]
      exact bz_eval (by omega) (by omega) hErbx
    · rw [reg, reg_of hm1 g5]
      rfl
    · rw [reg, reg_of hm1 g2]
      exact hL

omit [AllocModel] [XHost] in
theorem okT_parts {S' : SState} (h : okT S' = true) : okM S' = true ∧ S'.reg .rax = some mxS ∧
    S'.reg .rsi = some (.bin .add .W64 (.reg .rsi) (.lit 1)) ∧ S'.reg .rcx = some (.reg .rcx) ∧
    S'.reg .rdx = some (.reg .rdx) := by
  simp only [okT, keepR, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2.1, h.2.2⟩

/-- **A turn of the maximum**: count `i + 1` in, back to the loop or, the last, to 1080. -/
theorem mx1 {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G} {i : Nat} {st : MachineState}
    (hA : MxAt GR k m s i st) :
    Eventually stepX (fun st' => MxAt GR k m s (i + 1) st' ∨ MxDone GR k m s st') st := by
  have bd := hA.bd
  have hsm := bd.prog.small
  have hok := hA.ok
  have hlt := hA.lt
  have hwf := envM bd hlt
  let E := Env.ofMachine st.data [(Fr m, 1744), (bcA st.data.dmem m (i + 1), 4)] (fun _ => 0) 0
  have hrcx : st.data.regs.get64 .rcx = word st.data.dmem (at' (Fr m) 888) := hA.rcx
  have hrsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i := hA.rsi
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 ((ctx m).nops - 1) := hA.rdx
  have hm : Match E SM1 st.data := by
    match_with using [SM1] [bd.rsp] []
    rw [Env.base_eq (r := 1) rfl]
    simp only [eS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    simp only [ofInt_natLit, add_ofNat_zero]
    have hr1 : (Env.ofMachine st.data [(Fr m, 1744), (bcA st.data.dmem m (i + 1), 4)] (fun _ => 0) 0).regs .rcx =
        word st.data.dmem (at' (Fr m) 888) := hrcx
    have hr2 : (Env.ofMachine st.data [(Fr m, 1744), (bcA st.data.dmem m (i + 1), 4)] (fun _ => 0) 0).regs .rsi =
        BitVec.ofNat 64 i := hrsi
    have e : ptrAt st.data.dmem (at' (Fr m) 880) = word st.data.dmem (at' (Fr m) 888) :=
      congrArg (word st.data.dmem) (at_add (Fr m) 880 8)
    rw [hr1, hr2]
    unfold bcA
    rw [e]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  have hL : E.load 1 0 4 = BitVec.ofNat 64 (s.tr.bc (i + 1)) := by
    rw [load_eqN (r := 1) rfl (elem_ok bd hlt).1.1 (by decide), add_ofNat_zero]
    exact elem_val bd hA.dec hlt
  have hEax : E.regs .rax = BitVec.ofNat 64 (maxBc s.tr.bc (i + 1)) := hA.rax
  have hmx : mxS.eval E = BitVec.ofNat 64 (maxBc s.tr.bc (i + 2)) :=
    mx_eval (maxBc_lt hok _) (bc_lt hok _) hEax hL
  have hsi : BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    exact (Nat.add_mod i 1 _).symm
  obtain ⟨g1, g2, g3, g4, g5⟩ := okT_parts wM1_f
  walk_open hp wM1 hwf hA.pc hm [hrdx, hrsi] [hlt, hsm] as st1 hm1 hc1 hpc1
  · have h := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_eq_eq_not, Bool.not_true,
      beq_eq_false_iff_ne, ne_eq] at h
    have h' : ¬st.data.regs.get64 .rdx = BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) := h
    rw [hrdx, hrsi, hsi] at h'
    have hne : i + 1 ≠ (ctx m).nops - 1 := fun e => h' (by rw [e])
    obtain ⟨b1, d1, r1, r2, -, w888⟩ := post_m bd hA.dec rfl hwf hm1 g1
    refine .done _ (.inl ⟨hpc1, r1 ▸ b1, d1, hok, r2.trans hA.r12, ?_, ?_, ?_, ?_,
      by omega⟩)
    · rw [reg, reg_of hm1 g4, w888]
      exact hrcx
    · rw [reg, reg_of hm1 g5]
      exact hrdx
    · rw [reg, reg_of hm1 g3]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      rw [hrsi, hsi]
    · rw [reg, reg_of hm1 g2]
      exact hmx
  · have h := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_eq_eq_not, Bool.not_false,
      beq_iff_eq] at h
    have h' : st.data.regs.get64 .rdx = BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) := h
    rw [hrdx, hrsi, hsi] at h'
    have he : i + 1 = (ctx m).nops - 1 := by
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      omega
    obtain ⟨b1, d1, r1, r2, -, -⟩ := post_m bd hA.dec rfl hwf hm1 g1
    refine .done _ (.inr ⟨hpc1, r1 ▸ b1, d1, hok, r2.trans hA.r12, ?_⟩)
    rw [reg, reg_of hm1 g2, hmx, show i + 2 = (ctx m).nops by omega]

/-- **The maximum** (`MaxOk`). -/
theorem maxOk {k : Nat} (hp : Placed code k) : MaxOk GR k := by
  intro m s st hD
  refine Eventually.bind (mx0 GR hp hD) fun st1 h1 => ?_
  rcases h1 with hA | hD'
  · refine Sym.loop (Q := MxDone GR k m s) (fun n st => ∃ i, n = (ctx m).nops - (i + 2) ∧ MxAt GR k m s i st)
      (fun n st ⟨i, hn, hA⟩ => ?_) ⟨0, rfl, hA⟩
    refine Eventually.mono (mx1 GR hp hA) fun st' h' => ?_
    rcases h' with h' | h'
    · exact .inr ⟨_, by have := h'.lt; omega, i + 1, rfl, h'⟩
    · exact .inl h'
  · exact .done _ hD'

end

end

end X86.Pilot.ExecScalarsFinMax