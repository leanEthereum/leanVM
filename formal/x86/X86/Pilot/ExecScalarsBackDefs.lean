module

public import X86.Pilot.ExecScalarsMulDefs
public import X86.Pilot.ExecScalarsCellCall
public import X86.Pilot.ExecScalarsXorWalks
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the `MUL` back-solve's kit

`BK`: what every point of the back-solve (355 to 420) keeps, the `Mem` at `mw`. `bk_ret`: `BK` through a walk and a
callee whose writes are scratch and miss the kept frame words; `bk_cell`: through a walk and `Mem::cell`, the cell
at frame offset 64. The model's back-solve by cases (`bs_skip`, `bs_known`); `InvLaw`, the model's inverse is
`F128::inv`'s (a law on `Sem`'s instantiation); the byte and word tests the walks branch on (`eq8`, `or0`).
-/

namespace X86.Pilot.ExecScalarsBack

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsMulDefs
open X86.Pilot.ExecScalarsCellCall

@[expose] public section

/-- One byte loaded. -/
theorem wordN1_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) : (wordN d a 1).toNat < 2 ^ 8 := by
  have h := loadInt_of_get? d a 1 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 1 = [0] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

/-- A byte test. -/
theorem eq8 {x : BitVec 64} {n : Nat} (hx : x.toNat < 256) (hn : n < 256) :
    CmpOp.apply .eq .W8 x (BitVec.ofNat 64 n) = decide (x.toNat = n) := by
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h : x.toNat = n
  · simp only [h, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]
    omega
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

theorem or_zero_iff (x y : BitVec 64) : x ||| y = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h
    have g : ∀ i, x.getLsbD i = false ∧ y.getLsbD i = false := fun i => by
      have := congrArg (fun z => z.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this
      exact Bool.or_eq_false_iff.mp this
    exact ⟨BitVec.eq_of_getLsbD_eq fun i _ => by rw [(g i).1, BitVec.getLsbD_zero],
      BitVec.eq_of_getLsbD_eq fun i _ => by rw [(g i).2, BitVec.getLsbD_zero]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A word test: `lo | hi == 0`. -/
theorem or0 (x y : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .or .W64 x y) (BitVec.ofNat 64 0) = decide ((y, x) = (0#64, 0#64)) := by
  have e : BinOp.apply .or .W64 x y = x ||| y := by simp [BinOp.apply, low, ext, Width.bits]
  have e2 : CmpOp.apply .eq .W64 (x ||| y) (BitVec.ofNat 64 0) = (x ||| y == 0#64) := by
    simp [CmpOp.apply, low, Width.bits]
  rw [e, e2, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq, or_zero_iff, and_comm]

/-- The model's inverse is `F128::inv`'s (low half `c0`, high half `c1`): a law on `Sem`'s instantiation. -/
def InvLaw (S : Sem) : Prop := ∀ a, S.invE a = F128Inv.invF128 a.1 a.2

/-- The back-solve with nothing to solve. -/
theorem bs_skip {S : Sem} {m : MemW} {ca cb cc : Nat} (h : (m.written cc && (m.written ca != m.written cb)) = false) :
    backSolve S ca cb cc m = .ok m := by
  unfold backSolve
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- The back-solve with one known operand. -/
theorem bs_known {S : Sem} {m : MemW} {ca cb cc : Nat} (wc : m.written cc = true)
    (hne : m.written ca ≠ m.written cb) :
    backSolve S ca cb cc m = if m.get (if m.written ca then ca else cb) = (0, 0) then .error .backSolve
      else m.putS (if m.written ca then cb else ca)
        (S.mulE (m.get cc) (S.invE (m.get (if m.written ca then ca else cb)))) := by
  have h : (m.written cc && (m.written ca != m.written cb)) = true := by
    simp only [wc, Bool.true_and, bne_iff_ne, ne_eq]
    exact hne
  unfold backSolve
  simp only [h, ↓reduceIte]

variable [AllocModel] [XHostV] {S : Sem} (GR : GRep S)

/-- **What every point of the back-solve keeps**, the `Mem` at `mw`. -/
structure BK (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (mw : MemW) (st : MachineState) : Prop where
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (mw, s.g, s.adv) (trCounted s)
  kp : XK m s ca cb cc st
  r12 : reg st.data .r12 = BitVec.ofNat 64 cb
  r15 : low .W8 (reg st.data .r15) = low .W8 (BitVec.ofNat 64 1)
  w16 : word st.data.dmem (at' (Fr m) 16) = BitVec.ofNat 64 ca
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 cc

variable {GR}

theorem MAt.bk {k : Nat} {m : MachineData} {s : StW S.G} {ca cb cc o : Nat} {mw : MemW} {st : MachineState}
    (h : MAt GR k m s ca cb cc o mw st) : BK GR m s ca cb cc mw st :=
  ⟨h.bd, h.dec, h.kp, h.r12, h.r15, h.w16, h.w8⟩

theorem BK.mat {k : Nat} {m : MachineData} {s : StW S.G} {ca cb cc o : Nat} {mw : MemW} {st : MachineState}
    (h : BK GR m s ca cb cc mw st) (hpc : st.pc = Host.addrOf (k + o)) : MAt GR k m s ca cb cc o mw st :=
  ⟨hpc, h.bd, h.dec, h.kp, h.r12, h.r15, h.w16, h.w8⟩

/-- The kept frame words a walk's writes `lim` miss: 8, 16, 48, 60 (`u32`), 424, 504. -/
def offK (lim : List (Nat × Nat × Nat)) : Bool :=
  offL lim 8 8 && offL lim 16 8 && offL lim 48 8 && offL lim 60 4 && offL lim 424 8 && offL lim 504 8

omit [XHostV] in
/-- **`BK` through a walk and a callee**: the walk's writes `lim` scratch and missing the kept frame words, the
callee's writes `X` scratch and missing them, R12, R14, R15 kept, DF kept, RSP at the frame. -/
theorem bk_ret {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {mw : MemW} {st : MachineState}
    (hB : BK GR m s ca cb cc mw st) {lim : List (Nat × Nat × Nat)} (hl : inScr8 lim = true) (ho : offK lim = true)
    {d1 : DataMem}
    (hf1 : SameOutside st.data.dmem d1 fun q => ∃ p ∈ lim, (F8 m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F8 m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem d1) {st2 : MachineState} {X : BitVec 64 → Prop} (hf2 : SameOutside d1 st2.data.dmem X)
    (hk2 : Kept d1 st2.data.dmem) (hX : ∀ q, X q → Scr m q)
    (hXw : ∀ o n, o + n ≤ 1744 → offL [(0, 72, 96)] o n = true → ∀ i < n, ¬X (at' (Fr m) o + BitVec.ofNat 64 i))
    (hdf : st2.data.df = st.data.df) (hrsp : rspOf st2.data = Fr m)
    (hr : ∀ q ∈ [Reg64.r12, .r14, .r15], reg st2.data q = reg st.data q) : BK GR m s ca cb cc mw st2 := by
  have bd := hB.bd
  have hs := bd.stk
  have hscr : SameOutside st.data.dmem st2.data.dmem (Scr m) := fun q hq =>
    (hf2 q fun h => hq (hX q h)).trans (hf1 q fun h => hq (scr_of8 hs hl h))
  obtain ⟨b2, d2⟩ := keep_scr bd hB.dec hscr (hk1.trans hk2) hdf (hrsp.trans bd.rsp.symm)
  have wa : ∀ o n, o + n ≤ 1744 → offL lim o n = true → offL [(0, 72, 96)] o n = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o) n := fun o n h0 h1 h2 i hi =>
    (hf2 _ (hXw o n h0 h2 i hi)).trans (walk_agree hs hf1 h0 h1 i hi)
  simp only [offK, Bool.and_eq_true] at ho
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := ho
  have kp := hB.kp
  refine ⟨b2, d2, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, kp.ok, kp.a28, kp.b28, kp.c28, kp.pc1⟩, ?_, ?_, ?_, ?_⟩
  · rw [hr .r14 (by simp)]
    exact kp.r14
  · exact ((wa 48 8 (by decide) o3 (by decide)).wd (by decide)).trans kp.w48
  · unfold u32
    rw [(wa 60 4 (by decide) o4 (by decide)).wdN (by decide)]
    exact kp.w60
  · exact ((wa 424 8 (by decide) o5 (by decide)).wd (by decide)).trans kp.sv.1
  · exact ((wa 504 8 (by decide) o6 (by decide)).wd (by decide)).trans kp.sv.2
  · rw [hr .r12 (by simp)]
    exact hB.r12
  · rw [hr .r15 (by simp)]
    exact hB.r15
  · exact ((wa 16 8 (by decide) o2 (by decide)).wd (by decide)).trans hB.w16
  · exact ((wa 8 8 (by decide) o1 (by decide)).wd (by decide)).trans hB.w8

omit [XHostV] in
/-- `Mem::cell`'s output misses the frame bytes away from 64 to 88. -/
theorem out64 {m : MachineData} (hs : Stk (1736 + cStk) m) {o n : Nat} (h0 : o + n ≤ 1744)
    (h1 : offL [(0, 72, 96)] o n = true) {i : Nat} (hi : i < n) :
    ¬InRange (at' (Fr m) 64) 24 (at' (Fr m) o + BitVec.ofNat 64 i) := by
  have hF := fr_nw hs
  simp only [offL, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq] at h1
  unfold at'
  rw [inRange_add_iff (by omega_only [hF]), BitVec.add_assoc, ← BitVec.ofNat_add,
    X86.Sym.toNat_add_ofNat _ _ (by omega_only [hF, h0, hi])]
  omega_only [h1, hi]

omit [XHostV] in
/-- `Mem::cell`'s output is scratch. -/
theorem scr64 {m : MachineData} (hs : Stk (1736 + cStk) m) {q : BitVec 64} (h : InRange (at' (Fr m) 64) 24 q) :
    Scr m q := by
  have hF := fr_nw hs
  have e64 : (at' (Fr m) 64).toNat = (Fr m).toNat + 64 := X86.Sym.toNat_add_ofNat _ _ (by omega_only [hF])
  rw [X86.Sym.inRange_iff (by rw [e64]; omega_only [hF]), e64] at h
  refine .inl ⟨(48, 224), by simp [scrR], ?_⟩
  show InRange (Fr m + BitVec.ofNat 64 48) 224 q
  rw [inRange_add_iff (by omega_only [hF])]
  omega_only [h]

/-- **`BK` through a walk and `Mem::cell`**: its precondition at the call leaf `d1`, and after it `BK` with the cell
`c` at frame offset 64, the callee-saved registers kept. -/
theorem bk_cell {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {mw : MemW} {st : MachineState}
    (hB : BK GR m s ca cb cc mw st) (hj : JtOk m) {lim : List (Nat × Nat × Nat)} (hl : inScr8 lim = true)
    (ho : offK lim = true) {d1 : MachineData}
    (hf1 : SameOutside st.data.dmem d1.dmem fun q => ∃ p ∈ lim, (F8 m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F8 m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem d1.dmem) (hdf1 : d1.df = st.data.df) (hrsp : rspOf d1 = F8 m)
    (hdi : reg d1 .rdi = at' (Fr m) 64) (hsi : reg d1 .rsi = word st.data.dmem (at' (Fr m) 280))
    (hdx : reg d1 .rdx = word st.data.dmem (at' (Fr m) 288)) {c : Nat} (hc : c < 2 ^ 32)
    (hcx : reg d1 .rcx = BitVec.ofNat 64 c) (hr1 : ∀ q ∈ [Reg64.r12, .r14, .r15], reg d1 q = reg st.data q) :
    MemCell.Pre d1 ∧ ∀ st2 : MachineState, MemCell.Post d1 st2.data → rspOf st2.data = Fr m →
      BK GR m s ca cb cc mw st2 ∧ cellOf st2.data.dmem (at' (Fr m) 64) = mw.cell c ∧
      ∀ r, calleeSaved r = true → reg st2.data r = reg d1 r := by
  have hs := hB.bd.stk
  obtain ⟨hP, hQ⟩ := cell_call hB.bd hj (hf1.mono fun q hq => scr_of8 hs hl hq) hk1 hrsp hdi hsi hdx hc hcx
  refine ⟨hP, fun st2 hq hrsp2 => ⟨?_, ?_, hq.2.2.1⟩⟩
  · have hq' := hq
    obtain ⟨-, hf2, hcs, hk2, hdf2⟩ := hq'
    rw [show d1.regs.get64 .rdi = _ from hdi] at hf2
    exact bk_ret hB hl ho hf1 hk1 hf2 hk2 (fun q h => scr64 hs h) (fun o n h0 h1 i hi => out64 hs h0 h1 hi)
      (hdf2.trans hdf1) hrsp2 fun q hq => (hcs q (by simp at hq; rcases hq with rfl | rfl | rfl <;> rfl)).trans
        (hr1 q hq)
  · rw [(hQ st2.data hq).1, hB.dec.1]

end

end X86.Pilot.ExecScalarsBack
