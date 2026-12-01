module

public import X86.Pilot.MallocKit
public import X86.Pilot.GPowersTask
public import X86.Pilot.HashFromState
public import X86.Code.F.Statement_list_split_51ac7473
public meta import X86.Code.F.Statement_list_split_51ac7473
public meta import X86.Sym

/-!
# Pilot: `aggregation::statement::list_split`, a claim count's split

`list_split(n) = vec![count(n / 136), count(n % 136 / 17), count(n % 136 % 17)]`
(`crates/aggregation/src/statement.rs`, `CLAIM_BIG = 136`, `CLAIM_GROUP = 17`), `count(i) = F128::from(g_pow(i))` and
`g_pow` of `i as u32`: `malloc(48)` (nonnull), the three exponents (a magic-number division, a multiply-shift, a byte
subtraction), three calls of `g_pow`, the block filled and `out` set to `Vec { cap: 3, ptr, len: 3 }`. Five walks
joined by `malloc`'s and `g_pow`'s contracts.
-/

namespace X86.Pilot.ListSplit

open X86.Sym X86.Code.F.Statement_list_split_51ac7473 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

/-- The frame from the callees' return address up (region 0): that slot, the pushes, the return address. -/
def SA : SState := init [72] [(.rsp, .ptr 0 64)]
/-- Back from a callee. -/
def SB : SState := init [72] [(.rsp, .ptr 0 8)]
/-- Back from the last `g_pow`: the frame, the block (region 1), `out` (region 2). -/
def SE : SState := init [72, 48, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .ptr 2 0)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 12 SB
sym_walk wC := run code jumps [] 24 SB
sym_walk wD := run code jumps [] 30 SB
sym_walk wE := run code jumps [] 37 SE

/-- `n * M >> 64` with the magic number, from R15. -/
def hiS : Sym := .bin .mulhi .W64 (.lit 17361641481138401521) (.reg .r15)
/-- `n / 136` and `n % 136`, as the binary computes them. -/
def e1S : Sym := .bin .shr .W64 hiS (.lit 7)
def blkS : Sym := .bin .add .W64 (.bin .and .W64 hiS (.lit 18446744073709551488)) (.bin .mul .W64 e1S (.lit 8))
def restS : Sym := .bin .sub .W64 (.reg .r15) blkS
/-- `rest / 17`, from R15. -/
def e2S : Sym := .bin .shr .W32 (.un (.zext .W16) .W32 (.bin .mul .W32 (.reg .r15) (.lit 241))) (.lit 12)
/-- `rest % 17`, from R15 and R13. -/
def e3S : Sym := .un (.zext .W8) .W32 (.bin .merge .W8 (.reg .r15) (.bin .sub .W8 (.reg .r15)
  (.bin .or .W32 (.bin .shl .W32 (.un .trunc .W32 (.reg .r13)) (.lit 4)) (.reg .r13))))

theorem wA_ok : (wA.S0.reg .rdi == some (.lit 48) && wA.S0.reg .rsp == some (.ptr 0 0) &&
    wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .r15 == some (.reg .rsi) &&
    ([.rbp, .r12, .r13, .r14] : List Reg64).all (fun q => wA.S0.reg q == some (.reg q)) &&
    loadSym wA.S0.mem 0 16 8 == .reg .rbx && loadSym wA.S0.mem 0 24 8 == .reg .r12 &&
    loadSym wA.S0.mem 0 32 8 == .reg .r13 && loadSym wA.S0.mem 0 40 8 == .reg .r14 &&
    loadSym wA.S0.mem 0 48 8 == .reg .r15 && loadSym wA.S0.mem 0 56 8 == .reg .rbp &&
    loadSym wA.S0.mem 0 64 8 == .load 0 64 8 && writesWithin wA.S0 [(0, 0, 64)] && wA.S0.regions == [72]) = true := by
  decide +kernel

theorem wB_ok : (wB.S1.reg .rdi == some e1S && wB.S1.reg .r15 == some restS && wB.S1.reg .r14 == some (.reg .rax) &&
    wB.S1.reg .rsp == some (.ptr 0 0) &&
    ([.rbx, .rbp, .r12, .r13] : List Reg64).all (fun q => wB.S1.reg q == some (.reg q)) &&
    writesWithin wB.S1 [(0, 0, 8)] && wB.S1.regions == [72]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rdi == some e2S && wC.S0.reg .r13 == some e2S && wC.S0.reg .r12 == some (.reg .rax) &&
    wC.S0.reg .rsp == some (.ptr 0 0) &&
    ([.rbx, .rbp, .r14, .r15] : List Reg64).all (fun q => wC.S0.reg q == some (.reg q)) &&
    writesWithin wC.S0 [(0, 0, 8)] && wC.S0.regions == [72]) = true := by decide +kernel

theorem wD_ok : (wD.S0.reg .rdi == some e3S && wD.S0.reg .rbp == some (.reg .rax) &&
    wD.S0.reg .rsp == some (.ptr 0 0) &&
    ([.rbx, .r12, .r13, .r14] : List Reg64).all (fun q => wD.S0.reg q == some (.reg q)) &&
    writesWithin wD.S0 [(0, 0, 8)] && wD.S0.regions == [72]) = true := by decide +kernel

theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 0 72) &&
    popsOk wE.S0 0 [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)] &&
    loadSym wE.S0.mem 1 0 8 == .reg .r12 && loadSym wE.S0.mem 1 8 8 == .lit 0 &&
    loadSym wE.S0.mem 1 16 8 == .reg .rbp && loadSym wE.S0.mem 1 24 8 == .lit 0 &&
    loadSym wE.S0.mem 1 32 8 == .reg .rax && loadSym wE.S0.mem 1 40 8 == .lit 0 &&
    loadSym wE.S0.mem 2 0 8 == .lit 3 && loadSym wE.S0.mem 2 8 8 == .ptr 1 0 && loadSym wE.S0.mem 2 16 8 == .lit 3 &&
    writesWithin wE.S0 [(1, 0, 48), (2, 0, 24)] && wE.S0.regions == [72, 48, 24]) = true := by decide +kernel

/-- `rest / 17` and `rest % 17` as the binary computes them, for every `rest < 136`. -/
def e2F (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .shr .W32 (UnOp.apply (.zext .W16) .W32 (BinOp.apply .mul .W32 x (BitVec.ofNat 64 241)))
    (BitVec.ofNat 64 12)
def e3F (x y : BitVec 64) : BitVec 64 :=
  UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 x (BinOp.apply .sub .W8 x
    (BinOp.apply .or .W32 (BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 y) (BitVec.ofNat 64 4)) y)))

theorem e23_ok : ∀ r < 136, (e2F (BitVec.ofNat 64 r)).toNat % 2 ^ 32 = r / 17 ∧
    (e3F (BitVec.ofNat 64 r) (e2F (BitVec.ofNat 64 r))).toNat % 2 ^ 32 = r % 17 := by decide +kernel

theorem hiS_eval [Labels] (E : Env) :
    (hiS.eval E).toNat = (E.regs .r15).toNat * 17361641481138401521 / 2 ^ 64 := by
  simp only [hiS, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.unsigned, Width.bits, Int.shiftRight_eq_div_pow]
  have hx := (E.regs .r15).isLt
  rw [show (17361641481138401521#64).toNat = 17361641481138401521 from rfl, ← Int.natCast_mul,
    ← Int.natCast_ediv, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have hlt : 17361641481138401521 * (E.regs .r15).toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hlt, Nat.mul_comm]

theorem e1S_eval [Labels] (E : Env) : (e1S.eval E).toNat = (E.regs .r15).toNat / 136 := by
  have hx := (E.regs .r15).isLt
  have hh := hiS_eval E
  have hd := HashFromState.div136 _ hx
  show (BinOp.apply .shr .W64 (hiS.eval E) (BitVec.ofNat 64 7)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl]
  rw [show ∀ y : BitVec 64, y.ushiftRight 7 = y >>> 7 from fun _ => rfl, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, hh]
  omega

theorem restS_eval [Labels] (E : Env) : restS.eval E = BitVec.ofNat 64 ((E.regs .r15).toNat % 136) := by
  have hx := (E.regs .r15).isLt
  have hh := hiS_eval E
  have hd := HashFromState.div136 _ hx
  have hb : (blkS.eval E).toNat = 136 * ((E.regs .r15).toNat / 136) := by
    show (BinOp.apply .add .W64 (BinOp.apply .and .W64 (hiS.eval E) (BitVec.ofNat 64 18446744073709551488))
      (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (hiS.eval E) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 8))).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl]
    rw [BitVec.toNat_add, HashFromState.and_mask, BitVec.toNat_mul,
      show ∀ y : BitVec 64, y.ushiftRight 7 = y >>> 7 from fun _ => rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, hh]
    omega
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .sub .W64 (E.regs .r15) (blkS.eval E)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_sub, hb, BitVec.toNat_ofNat]
  omega

/-- The callee. -/
def gL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field5g_pow"

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r12), (32, reg m .r13), (40, reg m .r14), (48, reg m .r15), (56, reg m .rbp),
    (64, word m.dmem (rspOf m))]

section
variable [AllocModel]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def nOf (m : MachineData) : Nat := (reg m .rsi).toNat
/-- The vector's buffer, as `out` holds it after the call. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- What the callees may write: the block, the registry, the stack `malloc` and the frame use, `g_pow`'s frame. -/
def U (m : MachineData) (p q : BitVec 64) : Prop :=
  InRange p 48 q ∨ InRange base size q ∨ InRange (W 64 m) (stack + 64) q ∨ InRange (R 168 m) 104 q

section
variable [XHostV]

/-- The precondition: the stack `malloc` and the pushes use (`Stk 64`), aligned as at a call; `g_pow`'s frame (112
bytes from 168 below the return address); `out`'s 24 bytes; `g_pow`'s tables and matrix, as `GPow.Pre` asks; all data
memory, not wrapping, apart from what the callees write. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 64 m
  al : (rspOf m).toNat % 16 = 8
  sp : 168 ≤ (rspOf m).toNat
  gMap : Mapped m.dmem (R 168 m) 112
  gNw : NoWrap (R 168 m) 112
  gG : Apart (R 168 m) 104 base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 64 m) (stack + 72)
  oG : Apart (outOf m) 24 base size
  oK : Apart (outOf m) 24 (R 168 m) 112
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  mNw : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lW : Apart GPow.loT 524288 (W 64 m) (stack + 72)
  lG : Apart GPow.loT 524288 base size
  lK : Apart GPow.loT 524288 (R 168 m) 112
  hW : Apart GPow.hiT 524288 (W 64 m) (stack + 72)
  hG : Apart GPow.hiT 524288 base size
  hK : Apart GPow.hiT 524288 (R 168 m) 112
  mW : Apart GPow.mT 8 (W 64 m) (stack + 72)
  mG : Apart GPow.mT 8 base size
  mK : Apart GPow.mT 8 (R 168 m) 112

/-- The postcondition: `out` is `Vec { cap: 3, ptr, len: 3 }`, `ptr` a fresh 16-byte aligned block of 48 bytes in the
registry holding `count(n / 136)`, `count(n % 136 / 17)`, `count(n % 136 % 17)` (each `g_pow` of its `u32` and 0);
every byte outside `out` and what the callees write as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 3 ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 3 ∧
    blk m m' ≠ 0 ∧ (blk m m').toNat % 16 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') 48 ∧
    Adds m.dmem m'.dmem (blk m m') 48 ∧
    word m'.dmem (blk m m') = GPowersTask.gpowE m (nOf m / 136 % 2 ^ 32) ∧
    word m'.dmem (blk m m' + BitVec.ofNat 64 8) = 0 ∧
    word m'.dmem (blk m m' + BitVec.ofNat 64 16) = GPowersTask.gpowE m (nOf m % 136 / 17) ∧
    word m'.dmem (blk m m' + BitVec.ofNat 64 24) = 0 ∧
    word m'.dmem (blk m m' + BitVec.ofNat 64 32) = GPowersTask.gpowE m (nOf m % 136 % 17) ∧
    word m'.dmem (blk m m' + BitVec.ofNat 64 40) = 0 ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ U m (blk m m') q) ∧ Saved m m'

/-- Between the calls, the block at `p`: the frame's words, what the callees write, the block fresh and added. -/
structure G (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  cf : CallFrame m (R 64 m) (ws m) d
  fr : SameOutside m.dmem d.dmem (U m p)
  fresh : Fresh m.dmem d.dmem p 48
  adds : Adds m.dmem d.dmem p 48

theorem nats {m : MachineData} (hpre : Pre m) :
    (R 64 m).toNat = (rspOf m).toNat - 64 ∧ (W 64 m).toNat = (rspOf m).toNat - (stack + 64) ∧
      (R 168 m).toNat = (rspOf m).toNat - 168 ∧ (W 64 m).toNat + (stack + 72) ≤ 2 ^ 64 ∧
      stack + 64 ≤ (rspOf m).toNat := by
  have := hpre.stk.sp
  have := hpre.sp
  have w := hpre.stk.wNw
  unfold NoWrap at w
  exact ⟨toNat_below (by omega), toNat_below (by omega), toNat_below (by omega), w, by omega⟩

/-- Data apart from what the callees write. -/
theorem notU {m : MachineData} {d : DataMem} {p : BitVec 64} (hpre : Pre m) (hF : Fresh m.dmem d p 48)
    {a : BitVec 64} {n : Nat}
    (hm : Mapped m.dmem a n) (ha : NoWrap a n) (hG : Apart a n base size) (hW : Apart a n (W 64 m) (stack + 72))
    (hK : Apart a n (R 168 m) 112) : ∀ i < n, ¬U m p (a + BitVec.ofNat 64 i) := by
  intro i hi h
  rcases h with h | h | h | h
  · exact RustAlloc.not_fresh hF (hm i hi) h
  · exact not_inRange_of_apart hG ha base_nw hi h
  · exact not_inRange_of_apart (hW.mono (Nat.le_refl _) (by omega)) ha (hpre.stk.wNw.mono (by omega)) hi h
  · exact not_inRange_of_apart (hK.mono (Nat.le_refl _) (by omega)) ha (hpre.gNw.mono (by omega)) hi h

omit [XHostV] in
theorem G.step {m d d' : MachineData} {p : BitVec 64} (hG : G m p d) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → U m p q)
    (hXw : ∀ q ∈ ws m, ∀ j < 8, ¬X (R 64 m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 j)) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) (hXg : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) : G m p d' := by
  have hl := live_eq hf hXg
  exact ⟨hG.cf.keep hf hXw hdf hk, (hG.fr.trans hf).mono fun q h => h.elim id (hX q),
    ⟨hG.fresh.1, hG.fresh.2.1, hG.fresh.2.2.1.of_kept hk, hG.fresh.2.2.2⟩,
    ⟨by rw [hl]; exact hG.adds.1, fun q hq => (hl q).trans (hG.adds.2 q hq), hG.adds.3⟩⟩

/-- A walk's writes in the call's slot. -/
theorem G.slot {m d d' : MachineData} {p : BitVec 64} (hpre : Pre m) (hG : G m p d)
    (hf : SameOutside d.dmem d'.dmem (InRange (R 64 m) 8)) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) :
    G m p d' := by
  obtain ⟨hR, hW, hK, w, h0⟩ := nats hpre
  have g := hpre.stk.wG
  unfold Apart at g
  refine hG.step hf (fun q h => .inr (.inr (.inl ?_))) ?_ hk hdf fun i hi h => ?_
  · rw [inRange_iff (by omega)] at h ⊢
    omega
  · have h := words_off (ws := ws m) (lo := 0) (n := 8) (hpre.stk.frame.2) rfl (by decide)
    simpa only [BitVec.add_zero] using h
  · have b := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega

theorem fG {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = R 64 m) : GPow.F d = R 168 m := by
  obtain ⟨hR, hW, hK, w, h0⟩ := nats hpre
  have := hpre.sp
  unfold GPow.F
  rw [hsp]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_below (by omega), hR, hK]
  omega

/-- **A call of `g_pow`** from a point between the calls: `g_pow` of the point's `RDI`, as the tables at the entry
read it. -/
theorem gcall {k i : Nat} {env : Env} {st : MachineState} {m : MachineData} {p : BitVec 64} (hpre : Pre m)
    (hg : Spec (Labels.label gL) GPow.Pre GPow.Post) (hpc : Stop.Ok env k st (.call gL i)) (hG : G m p st.data)
    (hsp : rspOf st.data = R 64 m) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = R 64 m + BitVec.ofNat 64 8 →
      reg st'.data .rax = GPowersTask.gpowE m (GPow.eOf st.data) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → G m p st'.data →
      Eventually (stepX) Q st') : Eventually (stepX) Q st := by
  obtain ⟨hR, hW, hK, w, h0⟩ := nats hpre
  have := hpre.sp
  have hF := fG hpre hsp
  have tl : ∀ i < 65536, GPow.gLo st.data i = GPow.gLo m i := fun i hi => hG.fr.word fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact notU hpre hG.fresh hpre.lMap hpre.lNw hpre.lG hpre.lW hpre.lK _ (by omega)
  have th : ∀ i < 65536, GPow.gHi st.data i = GPow.gHi m i := fun i hi => hG.fr.word fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact notU hpre hG.fresh hpre.hMap hpre.hNw hpre.hG hpre.hW hpre.hK _ (by omega)
  have al := hpre.al
  have hP : GPow.Pre st.data := by
    refine ⟨by rw [hsp, hR]; omega, by rw [hsp, hR]; omega, by rw [hF]; exact hpre.gMap.of_kept hG.cf.kept,
      by rw [hF]; exact hpre.gNw, hpre.lMap.of_kept hG.cf.kept, hpre.lNw, hpre.hMap.of_kept hG.cf.kept, hpre.hNw,
      hpre.mAt.of_sameOutside hG.fr fun j hj =>
        notU hpre hG.fresh (Mapped.of_bytesAt hpre.mAt) hpre.mNw hpre.mG hpre.mW hpre.mK j hj,
      hpre.mNw, by rw [hF]; exact hpre.lK, by rw [hF]; exact hpre.hK, by rw [hF]; exact hpre.mK, hpre.lh⟩
  refine call_leaf hpc hg hP fun st' hpc' hsp' hq => cont st' hpc' (hsp'.trans (by rw [hsp])) ?_ hq.2.2.1 ?_
  · refine hq.1.trans ?_
    rw [GPowersTask.gpowM_eq]
    exact GPowersTask.gpowE_congr tl th (Nat.mod_lt _ (by decide))
  · have hf := hq.2.1
    rw [hF] at hf
    have g := hpre.stk.wG
    have gG := hpre.gG
    unfold Apart at g gG
    refine hG.step hf (fun q h => .inr (.inr (.inr h))) (fun q hq j hj h => ?_) hq.2.2.2.1 hq.2.2.2.2 fun i hi h => ?_
    · have ho : 16 ≤ q.1 ∧ q.1 ≤ 64 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by have := hpre.gNw; unfold NoWrap at this; omega),
        toNat_add_ofNat _ _ (by omega)] at h
      omega
    · have b := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b
      rw [inRange_iff (by have := hpre.gNw; unfold NoWrap at this; omega), toNat_add_ofNat _ _ (by omega)] at h
      omega

/-- **The contract**: placed anywhere, `list_split(n)` is the three counts in a fresh vector. -/
theorem spec {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    (hg : Spec (Labels.label gL) GPow.Pre GPow.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hs := hpre.stk
  obtain ⟨hR, hW, hK, w0, hs0⟩ := nats hpre
  obtain ⟨hRm, hRn⟩ := hs.frame
  have hRG := hs.frameG
  have b0 := hRn
  unfold NoWrap at b0
  let EA := Env.ofMachine m [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 12)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, trivial⟩
    ⟨((eval_ptr rfl 64).trans (r_add 64 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hdi0 hsp0 hbx0 h150 hk0 hw16 hw24 hw32 hw40 hw48 hw56 hw64 hww0 hr0
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 64 m) 64) := by
    have h := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 72) (lo := 0) (hi := 64) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 64 m := (hm1.regs .rsp _ hsp0).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 72 → word st1.data.dmem (R 64 m + BitVec.ofNat 64 o) =
      (loadSym wA.S0.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 72) (by rw [hr0]; rfl) rfl ho
  have hcf1 : CallFrame m (R 64 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW1 16 (by decide)).trans (by rw [hw16]; rfl)
    · exact (hW1 24 (by decide)).trans (by rw [hw24]; rfl)
    · exact (hW1 32 (by decide)).trans (by rw [hw32]; rfl)
    · exact (hW1 40 (by decide)).trans (by rw [hw40]; rfl)
    · exact (hW1 48 (by decide)).trans (by rw [hw48]; rfl)
    · exact (hW1 56 (by decide)).trans (by rw [hw56]; rfl)
    · refine (hW1 64 (by decide)).trans ?_
      rw [hw64]
      show EA.load 0 64 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hRm (by decide), r_add]
  refine call_leaf hpc1 hmal (mallocPre hs hsp1 hk1 hm1.df) fun st2 hpc2 hsp2 hq => ?_
  have hdi1 : (reg st1.data .rdi).toNat = 48 := by rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi0]; rfl
  obtain ⟨hp0, hF, h16, hadd, hfr, hfr1, hsv⟩ := afterMalloc hs hsp1 hk1 hf1 hq
  rw [hdi1] at hF hadd hfr hfr1
  have hcf2 : CallFrame m (R 64 m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 16 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      range_omega
  -- The block and `out`.
  let p := reg st2.data .rax
  have hG2 : G m p st2.data := ⟨hcf2, hfr.mono fun q h => by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h)), hF, hadd⟩
  have hbx2 : reg st2.data .rbx = outOf m := (hsv.1 .rbx rfl).trans (hm1.regs .rbx _ hbx0)
  have h152 : reg st2.data .r15 = reg m .rsi := (hsv.1 .r15 rfl).trans (hm1.regs .r15 _ h150)
  -- To the first `g_pow`.
  have hRm2 : Mapped st2.data.dmem (R 64 m) 72 := hRm.of_kept hcf2.kept
  let EB := Env.ofMachine st2.data [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 24)).toBitVec
  have hwfB : EB.WF := Env.wf_of ⟨⟨hRm2, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmB : Match EB SB st2.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨(hsp2.trans (by rw [hsp1])).trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with hdiB h15B h14B hspB hkB hwwB hrB
  refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB ⟨fun st3 ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 p p) (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hp0 h
  have hsp3 : rspOf st3.data = R 64 m := (hm3.regs .rsp _ hspB).trans (ptr0 rfl)
  have hG3 : G m p st3.data := hG2.slot hpre (by
    have h := hm3.sameOutside_range hwfB hwwB (r := 0) (sz := 72) (lo := 0) (hi := 8) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h) (hm3.kept hwfB) hm3.df
  have he1 : GPow.eOf st3.data = nOf m / 136 % 2 ^ 32 := by
    unfold GPow.eOf
    rw [show st3.data.regs.get64 .rdi = _ from hm3.regs .rdi _ hdiB, e1S_eval]
    show (reg st2.data .r15).toNat / 136 % 2 ^ 32 = _
    rw [h152]
    rfl
  have hkB' : ∀ q ∈ ([.rbx, .rbp, .r12, .r13] : List Reg64), reg st3.data q = reg st2.data q :=
    fun q hq => hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkB q hq))
  have hrest : reg st3.data .r15 = BitVec.ofNat 64 (nOf m % 136) := by
    rw [show reg st3.data .r15 = _ from hm3.regs .r15 _ h15B, restS_eval]
    show BitVec.ofNat 64 ((reg st2.data .r15).toNat % 136) = _
    rw [h152]
    rfl
  have hrl : nOf m % 136 < 136 := Nat.mod_lt _ (by decide)
  refine gcall hpre hg hpc3 hG3 hsp3 fun st4 hpc4 hsp4 hax4 hcs4 hG4 => ?_
  rw [he1] at hax4
  -- To the second.
  let EC := Env.ofMachine st4.data [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 30)).toBitVec
  have hwfC : EC.WF := Env.wf_of ⟨⟨hRm.of_kept hG4.cf.kept, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmC : Match EC SB st4.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hsp4.trans (eval_ptr rfl 8).symm, trivial⟩
    trivial trivial trivial
  ok_split wC_ok with hdiC h13C h12C hspC hkC hwwC hrC
  refine walk_then hp wC hwfC (by walk_ret) hpc4 hmC ⟨fun st5 ⟨hm5, _, hpc5⟩ => ?_, trivial⟩
  have hsp5 : rspOf st5.data = R 64 m := (hm5.regs .rsp _ hspC).trans (ptr0 rfl)
  have hG5 : G m p st5.data := hG4.slot hpre (by
    have h := hm5.sameOutside_range hwfC hwwC (r := 0) (sz := 72) (lo := 0) (hi := 8) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h) (hm5.kept hwfC) hm5.df
  have hkC' : ∀ q ∈ ([.rbx, .rbp, .r14, .r15] : List Reg64), reg st5.data q = reg st4.data q :=
    fun q hq => hm5.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkC q hq))
  have hr154 : reg st4.data .r15 = BitVec.ofNat 64 (nOf m % 136) := (hcs4 .r15 rfl).trans hrest
  have h135 : reg st5.data .r13 = e2F (BitVec.ofNat 64 (nOf m % 136)) := by
    rw [show reg st5.data .r13 = _ from hm5.regs .r13 _ h13C, ← hr154]
    rfl
  have he2 : GPow.eOf st5.data = nOf m % 136 / 17 := by
    unfold GPow.eOf
    rw [show st5.data.regs.get64 .rdi = _ from hm5.regs .rdi _ hdiC,
      show e2S.eval EC = e2F (reg st4.data .r15) from rfl, hr154]
    exact (e23_ok _ hrl).1
  have h125 : reg st5.data .r12 = reg st4.data .rax := hm5.regs .r12 _ h12C
  refine gcall hpre hg hpc5 hG5 hsp5 fun st6 hpc6 hsp6 hax6 hcs6 hG6 => ?_
  rw [he2] at hax6
  -- To the third.
  let ED := Env.ofMachine st6.data [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 37)).toBitVec
  have hwfD : ED.WF := Env.wf_of ⟨⟨hRm.of_kept hG6.cf.kept, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmD : Match ED SB st6.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hsp6.trans (eval_ptr rfl 8).symm, trivial⟩
    trivial trivial trivial
  ok_split wD_ok with hdiD hbpD hspD hkD hwwD hrD
  refine walk_then hp wD hwfD (by walk_ret) hpc6 hmD ⟨fun st7 ⟨hm7, _, hpc7⟩ => ?_, trivial⟩
  have hsp7 : rspOf st7.data = R 64 m := (hm7.regs .rsp _ hspD).trans (ptr0 rfl)
  have hG7 : G m p st7.data := hG6.slot hpre (by
    have h := hm7.sameOutside_range hwfD hwwD (r := 0) (sz := 72) (lo := 0) (hi := 8) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h) (hm7.kept hwfD) hm7.df
  have hkD' : ∀ q ∈ ([.rbx, .r12, .r13, .r14] : List Reg64), reg st7.data q = reg st6.data q :=
    fun q hq => hm7.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkD q hq))
  have he3 : GPow.eOf st7.data = nOf m % 136 % 17 := by
    unfold GPow.eOf
    rw [show st7.data.regs.get64 .rdi = _ from hm7.regs .rdi _ hdiD,
      show e3S.eval ED = e3F (reg st6.data .r15) (reg st6.data .r13) from rfl,
      hcs6 .r15 rfl, hkC' .r15 (by simp), hr154, hcs6 .r13 rfl, h135]
    exact (e23_ok _ hrl).2
  have hbp7 : reg st7.data .rbp = reg st6.data .rax := hm7.regs .rbp _ hbpD
  refine gcall hpre hg hpc7 hG7 hsp7 fun st8 hpc8 hsp8 hax8 hcs8 hG8 => ?_
  rw [he3] at hax8
  -- To the return.
  have hr14 : reg st8.data .r14 = p := by
    rw [hcs8 .r14 rfl, hkD' .r14 (by simp), hcs6 .r14 rfl, hkC' .r14 (by simp), hcs4 .r14 rfl,
      show reg st3.data .r14 = _ from hm3.regs .r14 _ h14B]
    rfl
  have hrbx : reg st8.data .rbx = outOf m := by
    rw [hcs8 .rbx rfl, hkD' .rbx (by simp), hcs6 .rbx rfl, hkC' .rbx (by simp), hcs4 .rbx rfl, hkB' .rbx (by simp),
      hbx2]
  have hr12 : reg st8.data .r12 = GPowersTask.gpowE m (nOf m / 136 % 2 ^ 32) := by
    rw [hcs8 .r12 rfl, hkD' .r12 (by simp), hcs6 .r12 rfl, h125, hax4]
  have hrbp : reg st8.data .rbp = GPowersTask.gpowE m (nOf m % 136 / 17) := by
    rw [hcs8 .rbp rfl, hbp7, hax6]
  have oW := hpre.oW
  have o0 := hpre.oNw
  unfold Apart at oW
  unfold NoWrap at o0
  have hF8 := hG8.fresh
  have hRm8 : Mapped st8.data.dmem (R 64 m) 72 := hRm.of_kept hG8.cf.kept
  have hom8 := hpre.oMap.of_kept hG8.cf.kept
  have aRp : Apart (R 64 m) 72 p 48 := (AllocZeroed.fresh_apart hF8 (by decide) hRm (by decide) hRn).symm
  have aop : Apart (outOf m) 24 p 48 :=
    (AllocZeroed.fresh_apart hF8 (by decide) hpre.oMap (by decide) hpre.oNw).symm
  have aRo : Apart (R 64 m) 72 (outOf m) 24 := by unfold Apart; omega
  unfold Apart at aRp aop aRo
  have p0 := hF8.1
  unfold NoWrap at p0
  let EE := Env.ofMachine st8.data [(R 64 m, 72), (p, 48), (outOf m, 24)] (fun _ => 0) 0
  have hwfE : EE.WF := Env.wf_of ⟨⟨hRm8, hRn⟩, ⟨hF8.2.2.1, hF8.1⟩, ⟨hom8, hpre.oNw⟩, trivial⟩
    (by
      show List.Pairwise _ [(R 64 m, 72), (p, 48), (outOf m, 24)]
      pairwise_apart)
  have hmE : Match EE SE st8.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hsp8.trans (eval_ptr rfl 8).symm, hr14.trans (ptr0 rfl).symm, hrbx.trans (ptr0 rfl).symm, trivial⟩
    trivial trivial trivial
  ok_split wE_ok with hspE hpopE hb0 hb8 hb16 hb24 hb32 hb40 ho0 ho8 ho16 hwwE hrE
  refine walk_then hp wE hwfE (by walk_ret) hpc8 hmE ⟨fun st9 ⟨hm9, _, hpc9⟩ => .done _ ?_, trivial⟩
  have hWp : ∀ o, o + 8 ≤ 48 → word st9.data.dmem (p + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 1 o 8).eval EE :=
    fun o ho => hm9.word hwfE (r := 1) (sz := 48) (by rw [hrE]; rfl) rfl ho
  have hWo : ∀ o, o + 8 ≤ 24 → word st9.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wE.S0.mem 2 o 8).eval EE := fun o ho => hm9.word hwfE (r := 2) (sz := 24) (by rw [hrE]; rfl) rfl ho
  have hblk : blk m st9.data = p := by
    unfold blk
    rw [hWo 8 (by decide), ho8]
    exact ptr0 rfl
  have hfE : SameOutside st8.data.dmem st9.data.dmem (fun q => InRange p 48 q ∨ InRange (outOf m) 24 q) :=
    (hm9.sameOutside_within hwfE hwwE).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inl ((inRange_iff hF8.1).mpr ⟨by omega, by omega⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inr ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
  have hlv : ∀ q, live st9.data.dmem q = live st8.data.dmem q := live_eq hfE fun i hi hx =>
    hx.elim (fun h => not_inRange_of_apart hF8.2.2.2.symm base_nw hF8.1 hi h)
      fun h => not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h
  refine ⟨exit_ret (r := 0) rfl hRm8 (o := 64) (by decide) (hG8.cf.word_at (by simp [ws])) hpc9,
    exit_rsp hm9 rfl hspE (k := 72) (by rw [← r_add 64 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
  unfold Post
  rw [hblk]
  refine ⟨?_, by rw [hWo 16 (by decide), ho16]; rfl, hp0, h16,
    ⟨hF8.1, hF8.2.1, hF8.2.2.1.of_kept (hm9.kept hwfE), hF8.2.2.2⟩,
    ⟨by rw [hlv]; exact hG8.adds.1, fun q hq => (hlv q).trans (hG8.adds.2 q hq), hG8.adds.3⟩, ?_,
    by rw [hWp 8 (by decide), hb8]; rfl, by rw [hWp 16 (by decide), hb16]; exact hrbp,
    by rw [hWp 24 (by decide), hb24]; rfl, by rw [hWp 32 (by decide), hb32]; exact hax8,
    by rw [hWp 40 (by decide), hb40]; rfl, (hG8.fr.trans hfE).mono fun q h => ?_,
    exit_saved hm9 rfl hRm8 hpopE (fun pr hpr => ?_) (fun q hq hn => ?_), hG8.cf.kept.trans (hm9.kept hwfE),
    hm9.df.trans hG8.cf.df⟩
  · have h := hWo 0 (by decide)
    rw [BitVec.add_zero, ho0] at h
    exact h
  · have h := hWp 0 (by decide)
    rw [BitVec.add_zero, hb0] at h
    exact h.trans hr12
  · rcases h with h | h | h
    · exact .inr h
    · exact .inr (.inl h)
    · exact .inl h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, hG8.cf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact absurd (by simp) hn

end

end

end

end X86.Pilot.ListSplit
