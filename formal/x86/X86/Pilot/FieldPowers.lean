module

public import X86.Pilot.FieldPowersWalks
public import X86.Pilot.FromElemUsize

/-!
# Pilot: `stable_primitives::field::powers`

`powers(x, n)` (`crates/stable_prover/primitives`): `[1, x, x^2, ..., x^(n-1)]` as a `Vec<F128>`. A trap when `16 n`
exceeds `isize::MAX - 7`; for `n = 0` the dangling `Vec { cap: 0, ptr: 8, len: 0 }`; else `malloc(16 n)`, a trap on
null, and a loop storing the running power `p` (held in RBP:R13) into each slot and multiplying it by `x` with
`field::mul`. The power is the model's `powF`, each step `field::mul`'s product (`FieldMul.prod`) over the table
`G_SPILL`, which no write reaches. Points: the loop's head `Head`, back from `field::mul` `After`.
-/

namespace X86.Pilot.FieldPowers

open X86.Sym X86.Model X86.Code.F.Field_powers_c14b1e57 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

/-- A value's low and high words. -/
def lo (v : V) : BitVec 64 := v.extractLsb' 0 64
def hi (v : V) : BitVec 64 := v.extractLsb' 64 64

theorem pair_split (v : V) : pair (hi v) (lo v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [pair, hi, lo, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [show 64 + (i - 64) = i by omega]
    simp only [Bool.and_eq_right_iff_imp, decide_eq_true_eq]
    intro
    omega

/-- `x^t` as `powers` computes it: `1`, then `field::mul(p, x)` with the table `g`. -/
def powF (g x : V) : Nat → V
  | 0 => pair 0 1
  | t + 1 => mulF128 g (powF g x t) x

theorem lo0 (g x : V) : lo (powF g x 0) = BitVec.ofNat 64 1 := by
  show lo (pair 0 1) = _
  decide

theorem hi0 (g x : V) : hi (powF g x 0) = BitVec.ofNat 64 0 := by
  show hi (pair 0 1) = _
  decide

/-- The size test passes for `16 n ≤ isize::MAX - 7`. -/
theorem ok16_true [Labels] {env : Env} (h : 16 * (env.regs .rcx).toNat ≤ 9223372036854775800) :
    ok16.eval env = true := by
  have hc : (BitVec.ofNat 64 9223372036854775801).toNat = 9223372036854775801 := rfl
  have hx : (BinOp.apply .shl .W64 (env.regs .rcx) (BitVec.ofNat 64 4)).toNat = 16 * (env.regs .rcx).toNat := by
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hu : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (env.regs .rcx) (BitVec.ofNat 64 60))
      (BitVec.ofNat 64 0) = true := by
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
    rw [show (env.regs .rcx).ushiftRight 60 = env.regs .rcx >>> 60 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  have hv : CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (env.regs .rcx) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 9223372036854775801) = true := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, hx, hc, decide_eq_true_eq]
    omega
  simp only [ok16, s16, SBool.eval, Sym.eval]
  rw [Bool.not_eq_true']
  refine (RustAlloc.flags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl

section
variable [AllocModel] [XHostV]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def nOf (m : MachineData) : Nat := (reg m .rcx).toNat
/-- `x`, RDX:RSI. -/
def xOf (m : MachineData) : V := pair (reg m .rdx) (reg m .rsi)
/-- The table `G_SPILL` at the entry. -/
def gOf (m : MachineData) : V := word128 m.dmem FieldMul.tableAddr
/-- The vector's pointer, as `out` holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The caller's words: `out`'s local, the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(40, outOf m), (48, reg m .rbx), (56, reg m .r12), (64, reg m .r13), (72, reg m .r14), (80, reg m .r15),
    (88, reg m .rbp), (96, word m.dmem (rspOf m))]

/-- The precondition: `16 n ≤ isize::MAX - 7` (the Rust panics otherwise); the stack `malloc` and the frame use
(`Stk 96`); `out`'s 24 bytes data memory, not wrapping, apart from the stack and the registry; the table `G_SPILL`
mapped, 16-byte aligned, apart from the stack, `out` and the registry. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 96 m
  n16 : 16 * nOf m ≤ 9223372036854775800
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 96 m) (stack + 104)
  oG : Apart (outOf m) 24 base size
  tMap : Mapped m.dmem FieldMul.tableAddr 16
  tNw : NoWrap FieldMul.tableAddr 16
  tAl : FieldMul.tableAddr.toNat % 2 ^ 4 = 0
  tW : Apart FieldMul.tableAddr 16 (W 96 m) (stack + 104)
  tO : Apart FieldMul.tableAddr 16 (outOf m) 24
  tG : Apart FieldMul.tableAddr 16 base size

/-- The postcondition: `out` is `Vec { cap: n, ptr, len: n }`, `ptr` dangling (8) for `n = 0`, else a fresh 16-byte
aligned block in the registry whose slot `t` holds `x^t`; every byte outside `out`, the block, the registry and the
stack below the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = reg m .rcx ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = reg m .rcx ∧
    (nOf m = 0 → blk m m' = BitVec.ofNat 64 8 ∧ Same m.dmem m'.dmem) ∧
    (nOf m ≠ 0 → blk m m' ≠ 0 ∧ (blk m m').toNat % 16 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') (16 * nOf m) ∧
      (∀ t < nOf m, word128 m'.dmem (blk m m' + BitVec.ofNat 64 (16 * t)) = powF (gOf m) (xOf m) t) ∧
      Adds m.dmem m'.dmem (blk m m') (16 * nOf m)) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (blk m m') (16 * nOf m) q ∨
      InRange base size q ∨ InRange (W 96 m) (stack + 96) q) ∧ Saved m m'

/-- The frame's place: mapped, not wrapping, apart from the registry, `out` and the table. -/
theorem Pre.geo {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (R 96 m) 104 ∧ NoWrap (R 96 m) 104 ∧ Apart (R 96 m) 104 base size ∧
      Apart (R 96 m) 104 (outOf m) 24 ∧ Apart FieldMul.tableAddr 16 (R 96 m) 104 := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn⟩ := hs.frame
  have hs0 := hs.sp
  have w0 := hs.wNw
  have oW := hpre.oW
  have tW := hpre.tW
  unfold NoWrap at w0
  unfold Apart at oW tW
  exact ⟨hRm, hRn, hs.frameG, by unfold Apart; omega, by unfold Apart; omega⟩

omit [AllocModel] in
/-- The table, kept by changes that miss it. -/
theorem tbl {m : MachineData} {d : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside m.dmem d X)
    (hX : ∀ j < 16, ¬X (FieldMul.tableAddr + BitVec.ofNat 64 j)) : word128 d FieldMul.tableAddr = gOf m := by
  unfold gOf word128
  rw [hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hX _ (by omega),
    hf.word fun j hj => hX j (by omega)]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- At the loop's head, slots `0..i` written, `p = x^i`. -/
structure Head (k : Nat) (m : MachineData) (q : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 48)
  lt : i < nOf m
  rbp : reg st.data .rbp = lo (powF (gOf m) (xOf m) i)
  r13 : reg st.data .r13 = hi (powF (gOf m) (xOf m) i)
  r14 : reg st.data .r14 = q + BitVec.ofNat 64 (16 * i + 8)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nOf m - i)
  r12 : reg st.data .r12 = reg m .rsi
  r15 : reg st.data .r15 = reg m .rdx
  rsp : rspOf st.data = R 96 m + BitVec.ofNat 64 8
  cf : CallFrame m (R 96 m) (ws m) st.data
  l16 : word st.data.dmem (R 96 m + BitVec.ofNat 64 16) = q
  l24 : word st.data.dmem (R 96 m + BitVec.ofNat 64 24) = reg m .rcx
  l32 : word st.data.dmem (R 96 m + BitVec.ofNat 64 32) = reg m .rcx
  q0 : q ≠ 0
  al : q.toNat % 16 = 0
  fresh : Fresh m.dmem st.data.dmem q (16 * nOf m)
  adds : Adds m.dmem st.data.dmem q (16 * nOf m)
  done : ∀ t < i, word128 st.data.dmem (q + BitVec.ofNat 64 (16 * t)) = powF (gOf m) (xOf m) t
  frame : SameOutside m.dmem st.data.dmem (fun a => InRange q (16 * nOf m) a ∨ InRange base size a ∨
    InRange (W 96 m) (stack + 96) a)

/-- Back from `field::mul`: the next power in RDX:RAX. -/
structure After (k : Nat) (m : MachineData) (q : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  head : Head 0 m q i ⟨st.data, Host.addrOf 48⟩
  pc : st.pc = Host.addrOf (k + 54)
  rax : reg st.data .rax = lo (powF (gOf m) (xOf m) (i + 1))
  rdx : reg st.data .rdx = hi (powF (gOf m) (xOf m) (i + 1))

/-- **The call**: from the head, `field::mul(p, x)`. -/
theorem callStep {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat} (st : MachineState) (hH : Head k m q i st) :
    Eventually (stepX) (After k m q i) st := by
  obtain ⟨hRm, hRn, hRG, aRo, aTR⟩ := hpre.geo
  have r0 := hRn
  unfold NoWrap at r0
  have hRm1 : Mapped st.data.dmem (R 96 m) 104 := hRm.of_kept hH.cf.kept
  let E := Env.ofMachine st.data [(R 96 m, 104)] (fun _ => 0) (Host.addrOf (k + 54)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hRm1, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wL_ok with hdi hsi hdx hcx hsp hcs hww hr
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hcf1 : CallFrame m (R 96 m) (ws m) st1.data :=
    hH.cf.walk hm1 hwf hww (r := 0) (sz := 104) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 96 m) 8) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 104) (lo := 0) (hi := 8) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hsp1 : rspOf st1.data = R 96 m := (hm1.regs .rsp _ hsp).trans (ptr0 rfl)
  have hk1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hT : ∀ j < 16, ¬(fun a => (InRange q (16 * nOf m) a ∨ InRange base size a ∨ InRange (W 96 m) (stack + 96) a)
      ∨ InRange (R 96 m) 8 a) (FieldMul.tableAddr + BitVec.ofNat 64 j) := by
    intro j hj hx
    rcases hx with (hx | hx | hx) | hx
    · exact RustAlloc.not_fresh hH.fresh (hpre.tMap _ hj) hx
    · exact not_inRange_of_apart hpre.tG hpre.tNw base_nw hj hx
    · exact not_inRange_of_apart (hpre.tW.mono (Nat.le_refl _) (by omega)) hpre.tNw
        (hpre.stk.wNw.mono (by omega)) hj hx
    · exact not_inRange_of_apart (aTR.mono (Nat.le_refl _) (by omega)) hpre.tNw (hRn.mono (by omega)) hj hx
  have hP : FieldMul.Pre st1.data := by
    refine ⟨hpre.tMap.of_kept hk1, hpre.tNw, hpre.tAl, ?_, ?_, ?_⟩
    · rw [hsp1]; exact (hRm.mono (by omega)).of_kept hk1
    · rw [hsp1]; exact hRn.mono (by omega)
    · rw [hsp1]; exact aTR.mono (Nat.le_refl _) (by omega)
  have hR8 : ∀ o, 8 ≤ o → o + 8 ≤ 104 → word st1.data.dmem (R 96 m + BitVec.ofNat 64 o) =
      word st.data.dmem (R 96 m + BitVec.ofNat 64 o) := fun o h1 h2 => hf1.word fun j hj hx => by
    revert hx
    range_omega
  refine CallFrame.step hcf1 hpc1 hmul hP (X := fun _ => False) (fun d' hq => ⟨SameOutside.of_eq hq.2.2.1 _, hq.2.2.2⟩)
    (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, -⟩ := hq
  have hreg : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr =>
    (hcs2 r hr).trans (hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hcs r (calleeSaved_mem hr))))
  have hprod : FieldMul.prod st1.data = powF (gOf m) (xOf m) (i + 1) := by
    unfold FieldMul.prod FieldMul.a FieldMul.b
    rw [tbl (hH.frame.trans hf1) hT, show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi,
      show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi, show reg st1.data .rcx = _ from hm1.regs .rcx _ hcx,
      show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]
    show mulF128 (gOf m) (pair (reg st.data .r13) (reg st.data .rbp)) (pair (reg st.data .r15) (reg st.data .r12)) = _
    rw [hH.r13, hH.rbp, hH.r15, hH.r12, pair_split]
    rfl
  have hw : ∀ a, word st2.data.dmem a = word st1.data.dmem a := fun a => by rw [hd2]
  refine ⟨⟨rfl, hH.lt, (hreg .rbp rfl).trans hH.rbp, (hreg .r13 rfl).trans hH.r13, (hreg .r14 rfl).trans hH.r14,
    (hreg .rbx rfl).trans hH.rbx, (hreg .r12 rfl).trans hH.r12, (hreg .r15 rfl).trans hH.r15,
    hsp2.trans (by rw [hsp1]), hcf2, by rw [hw, hR8 16 (by omega) (by omega)]; exact hH.l16,
    by rw [hw, hR8 24 (by omega) (by omega)]; exact hH.l24, by rw [hw, hR8 32 (by omega) (by omega)]; exact hH.l32,
    hH.q0, hH.al, ?_, ?_, fun t ht => ?_, ?_⟩, hpc2, by rw [hax, hprod]; rfl, by rw [hdx2, hprod]; rfl⟩
  · rw [hd2]
    exact ⟨hH.fresh.1, hH.fresh.2.1, hH.fresh.2.2.1.of_kept (hm1.kept hwf), hH.fresh.2.2.2⟩
  · have hlv : ∀ a, live st2.data.dmem a = live st.data.dmem a := by
      intro a
      rw [hd2]
      exact live_eq hf1 (fun j hj hx => not_inRange_of_apart (hRG.mono (by omega) (Nat.le_refl _)).symm base_nw
        (hRn.mono (by omega)) hj hx) a
    exact ⟨by rw [hlv]; exact hH.adds.1, fun a ha => (hlv a).trans (hH.adds.2 a ha), hH.adds.3⟩
  · have hF := hH.fresh
    have hFn := hF.1
    have aqR : Apart q (16 * nOf m) (R 96 m) 104 :=
      AllocZeroed.fresh_apart hF (by have := hH.lt; omega) hRm (by decide) hRn
    unfold NoWrap at hFn
    unfold Apart at aqR
    have hlt := hH.lt
    unfold word128
    rw [hw, hw, hf1.word fun j hj hx => ?_, hf1.word fun j hj hx => ?_]
    · exact hH.done t ht
    · simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      revert hx
      range_omega
    · simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      revert hx
      range_omega
  · rw [hd2]
    exact (hH.frame.trans hf1).mono fun a h => h.elim id fun h => .inr (.inr (by
      rw [r_eq] at h
      exact h.widen (by omega) (hpre.stk.wNw.mono (by omega)) (by decide)))

omit [AllocModel] [XHostV] in
/-- A slot's value, kept by changes that miss it. -/
theorem keep128 {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64}
    (hX : ∀ j < 16, ¬X (a + BitVec.ofNat 64 j)) : word128 d' a = word128 d a := by
  unfold word128
  rw [hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hX _ (by omega),
    hf.word fun j hj => hX j (by omega)]

/-- **The slot**: `p` into slot `i`, `p` the product; the head with `i + 1`, or `out` and the return. -/
theorem slotStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat}
    (st : MachineState) (hA : After k m q i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Head k m q (i + 1) st') st := by
  have hH := hA.head
  obtain ⟨hRm, hRn, hRG, aRo, aTR⟩ := hpre.geo
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  have hs0 := hs.sp
  have w0 := hs.wNw
  have o0 := hpre.oNw
  have r0 := hRn
  have hlt : i < nOf m := hH.lt
  have hn16 := hpre.n16
  have hF : Fresh m.dmem st.data.dmem q (16 * nOf m) := hH.fresh
  have hFn := hF.1
  unfold NoWrap at w0 o0 hFn r0
  have hrsp : rspOf st.data = R 96 m + BitVec.ofNat 64 8 := hH.rsp
  have hr14 : reg st.data .r14 = q + BitVec.ofNat 64 (16 * i + 8) := hH.r14
  have hrbx : reg st.data .rbx = BitVec.ofNat 64 (nOf m - i) := hH.rbx
  have hrbp : reg st.data .rbp = lo (powF (gOf m) (xOf m) i) := hH.rbp
  have hr13 : reg st.data .r13 = hi (powF (gOf m) (xOf m) i) := hH.r13
  have hcf : CallFrame m (R 96 m) (ws m) st.data := hH.cf
  have hn : 0 < 16 * nOf m := by omega
  have aRp : Apart q (16 * nOf m) (R 96 m) 104 := AllocZeroed.fresh_apart hF hn hRm (by decide) hRn
  have aop : Apart q (16 * nOf m) (outOf m) 24 := AllocZeroed.fresh_apart hF hn hpre.oMap (by decide) hpre.oNw
  have hk := hcf.kept
  have hsm : Mapped st.data.dmem (q + BitVec.ofNat 64 (16 * i)) 16 := hF.2.2.1.shift (by omega)
  have hsn : NoWrap (q + BitVec.ofNat 64 (16 * i)) 16 := hF.1.shift (by omega) (by decide)
  have hpe : (q + BitVec.ofNat 64 (16 * i)).toNat = q.toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  have aGe : Apart base size (q + BitVec.ofNat 64 (16 * i)) 16 := by
    have g := hF.2.2.2
    unfold Apart at g ⊢
    omega
  have hRm1 : Mapped st.data.dmem (R 96 m) 104 := hRm.of_kept hk
  let E := Env.ofMachine st.data [(R 96 m, 104), (outOf m, 24), (q + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0) 0
  have hwf : E.WF := by
    have a1 := aRo
    have a4 := aRp
    have a5 := aop
    unfold Apart at a1 a4 a5
    show (Env.ofMachine st.data [(R 96 m, 104), (outOf m, 24), (q + BitVec.ofNat 64 (16 * i), 16)]
      (fun _ => 0) 0).WF
    exact Env.wf_of ⟨⟨hRm1, hRn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, ⟨hsm, hsn⟩, trivial⟩ (by pairwise_apart)
  have hm : Match E SC st.data := by
    have h0 : Match E (init [104, 24, 16] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show E.load 0 40 8 = E.base 1 + BitVec.ofInt 64 0
      rw [load_eq (r := 0) rfl hRm1 (by decide), hcf.word_at (o := 40) (v := outOf m) (by simp [ws]),
        Env.base_eq (b := outOf m) (n := 24) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      exact (BitVec.add_zero _).symm
    · show reg st.data .r14 = E.base 2 + BitVec.ofInt 64 8
      rw [Env.base_eq (b := q + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, hr14,
        show (BitVec.ofInt 64 8 : BitVec 64) = BitVec.ofNat 64 8 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
  ok_split wC_ok with hsp0 hbx0 hbp0 h130 h140 h120 h150 hw0 hw8 hww0 hr0 hsp1 hpop1 hl0 hl8 hl16 hw10 hw18 hww1
    hr1
  have hc0 : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.lit 0))).eval E =
      b → (b = true ↔ i + 1 ≠ nOf m) := by
    intro b hb
    have e : (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.lit 0))).eval E =
        !(BitVec.ofNat 64 (nOf m - i) - BitVec.ofNat 64 1 == BitVec.ofNat 64 0) := by
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
      rw [show E.regs .rbx = reg st.data .rbx from rfl, hrbx]
    have h64 : nOf m < 2 ^ 64 := (reg m .rcx).isLt
    rw [← hb, e, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  -- Slot `i` after the turn.
  have elem : ∀ (S : SState) (st' : MachineState), Match E S st'.data → loadSym S.mem 2 0 8 = .reg .rbp →
      loadSym S.mem 2 8 8 = .reg .r13 → S.regions = [104, 24, 16] →
      word128 st'.data.dmem (q + BitVec.ofNat 64 (16 * i)) = powF (gOf m) (xOf m) i := by
    intro S st' hm' h0 h8 hr
    have e0 : word st'.data.dmem (q + BitVec.ofNat 64 (16 * i)) = reg st.data .rbp := by
      rw [show q + BitVec.ofNat 64 (16 * i) = q + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 0 from
        (BitVec.add_zero _).symm, hm'.word hwf (r := 2) (sz := 16) (by rw [hr]; rfl) rfl (by decide), h0]
      rfl
    have e8 : word st'.data.dmem (q + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) = reg st.data .r13 := by
      rw [hm'.word hwf (r := 2) (sz := 16) (by rw [hr]; rfl) rfl (by decide), h8]
      rfl
    unfold word128
    rw [e8, e0, hr13, hrbp]
    exact pair_split _
  have slots : ∀ (S : SState) (st' : MachineState) (X : BitVec 64 → Prop), Match E S st'.data →
      loadSym S.mem 2 0 8 = .reg .rbp → loadSym S.mem 2 8 8 = .reg .r13 → S.regions = [104, 24, 16] →
      SameOutside st.data.dmem st'.data.dmem (fun a => X a ∨ InRange (q + BitVec.ofNat 64 (16 * i)) 16 a) →
      (∀ t < nOf m, ∀ j < 16, ¬X (q + BitVec.ofNat 64 (16 * t + j))) →
      ∀ t < i + 1, word128 st'.data.dmem (q + BitVec.ofNat 64 (16 * t)) = powF (gOf m) (xOf m) t := by
    intro S st' X hm' h0 h8 hr hf hX t ht
    rcases Nat.lt_or_ge t i with h | h
    · rw [keep128 hf fun j hj hx => ?_]
      · exact hH.done t h
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        refine hx.elim (hX t (by omega) j hj) fun hx => ?_
        revert hx
        range_omega
    · obtain rfl : t = i := by omega
      exact elem S st' hm' h0 h8 hr
  refine walk_then hp wC hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- Back to the head.
    have hne := (hc0 _ hc.1).mp rfl
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (q + BitVec.ofNat 64 (16 * i)) 16) := by
      have h := hm'.sameOutside_range hwf hww0 (r := 2) (sz := 16) (lo := 0) (hi := 16) rfl hsn (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk' := hm'.kept hwf
    have hlv : ∀ a, live st'.data.dmem a = live st.data.dmem a := live_eq hf fun j hj h =>
      not_inRange_of_apart aGe base_nw hsn hj h
    have hRw : ∀ o, o + 8 ≤ 104 → word st'.data.dmem (R 96 m + BitVec.ofNat 64 o) =
        word st.data.dmem (R 96 m + BitVec.ofNat 64 o) := fun o ho => hf.word fun j hj hx => by
      unfold Apart at aRp
      revert hx
      range_omega
    have h64 : nOf m < 2 ^ 64 := (reg m .rcx).isLt
    refine ⟨hpc', by omega, (hm'.regs .rbp _ hbp0).trans hA.rax, (hm'.regs .r13 _ h130).trans hA.rdx, ?_, ?_,
      (hm'.regs .r12 _ h120).trans hH.r12, (hm'.regs .r15 _ h150).trans hH.r15,
      (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 8),
      hcf.walk hm' hwf hww0 (r := 0) (sz := 104) rfl rfl fun a ha hne b sz' hb => ?_,
      (hRw 16 (by decide)).trans hH.l16, (hRw 24 (by decide)).trans hH.l24, (hRw 32 (by decide)).trans hH.l32,
      hH.q0, hH.al, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
      ⟨by rw [hlv]; exact hH.adds.1, fun a ha => (hlv a).trans (hH.adds.2 a ha), hH.adds.3⟩,
      slots _ st' (fun _ => False) hm' hw0 hw8 hr0 (hf.mono fun a h => .inr h) (fun _ _ _ _ h => h),
      (hH.frame.trans hf).mono fun a h => h.elim id fun h => .inl (h.widen (by omega) hF.1 (by decide))⟩
    · rw [show reg st'.data .r14 = _ from hm'.regs .r14 _ h140]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r14) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hr14]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [show reg st'.data .rbx = _ from hm'.regs .rbx _ hbx0]
      show BinOp.apply .sub .W64 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hrbx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
      omega
    · simp only [List.mem_singleton] at ha
      subst ha
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      rw [← hb.1]
      have h : Apart (q + BitVec.ofNat 64 (16 * i)) 16 (R 96 m) 104 := by unfold Apart at aRp ⊢; omega
      exact h
  · -- The last slot: `out` and the return.
    have hlast : i + 1 = nOf m := by
      have := hc0 _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hf : SameOutside st.data.dmem st'.data.dmem (fun a => InRange (outOf m) 24 a ∨
        InRange (q + BitVec.ofNat 64 (16 * i)) 16 a) :=
      (hm'.sameOutside_within hwf hww1).mono fun a ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inr ((inRange_iff hsn).mpr ⟨by omega, by omega⟩)
    have hk' := hm'.kept hwf
    have hlv : ∀ a, live st'.data.dmem a = live st.data.dmem a := live_eq hf fun j hj h => by
      rcases h with h | h
      · exact not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hj h
      · exact not_inRange_of_apart aGe base_nw hsn hj h
    have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wC.S1.mem 1 o 8).eval E := fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [hr1]; rfl) rfl ho
    have hL : ∀ o, o + 8 ≤ 104 → (Sym.load 0 o 8).eval E = word st.data.dmem (R 96 m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl hRm1 ho
    have hb8 : blk m st'.data = q := by unfold blk; rw [hWo 8 (by decide), hl8, hL 16 (by decide)]; exact hH.l16
    refine ⟨exit_ret (r := 0) rfl hRm1 (o := 96) (by decide) (hcf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp1 (k := 104) (by rw [← r_add 96 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
    unfold Post
    rw [hb8]
    refine ⟨?_, by rw [hWo 16 (by decide), hl16, hL 32 (by decide)]; exact hH.l32, fun h => absurd h (by omega),
      fun _ => ⟨hH.q0, hH.al, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
        fun t ht => slots _ st' _ hm' hw10 hw18 hr1 hf (fun t' ht' j hj hx => ?_) t (by omega),
        ⟨by rw [hlv]; exact hH.adds.1, fun a ha => (hlv a).trans (hH.adds.2 a ha), hH.adds.3⟩⟩,
      (hH.frame.trans hf).mono fun a ha => ?_,
      exit_saved hm' rfl hRm1 hpop1 (fun p hp => ?_) (fun r hr hr' => ?_), hk.trans hk', hm'.df.trans hcf.df⟩
    · have h := hWo 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, hl0, hL 24 (by decide)]
      exact hH.l24
    · exact not_inRange_of_apart (i := 16 * t' + j) aop hF.1 hpre.oNw (by omega) hx
    · rcases ha with (ha | ha | ha) | (ha | ha)
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl ha))
      · exact .inr (.inr (.inr ha))
      · exact .inl ha
      · exact .inr (.inl (ha.widen (by omega) hF.1 (by decide)))
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hcf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hr'

/-- **The block**: `malloc(16 n)`, then the loop's head. -/
theorem mallocStep {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {m : MachineData} (hpre : Pre m)
    {st1 : MachineState} (hm1 : Match (Env.ofMachine m [(R 96 m, 104), (outOf m, 24)] (fun _ => 0)
      (Host.addrOf (k + 29)).toBitVec) wA.S2 st1.data)
    (hpc1 : st1.pc = Labels.label "malloc" ∧ retOf st1.data = Host.addrOf (k + 29)) (hn : nOf m ≠ 0) :
    Eventually (stepX) (fun st => ∃ q, Head k m q 0 st) st1 := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG, aRo, aTR⟩ := hpre.geo
  have hs0 := hs.sp
  have w0 := hs.wNw
  have o0 := hpre.oNw
  have hn16 := hpre.n16
  unfold NoWrap at w0 o0
  let EA := Env.ofMachine m [(R 96 m, 104), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 29)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  ok_split wA_ok with a0 a1 a2 a3 a4 a5 a6 hdi1 hsp1 hbx1 h121 h151 hbp1 h131 h141 hw40 hw48 hw56 hw64 hw72 hw80
    hw88 hw96 hww1 hr1
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 96 m) 96) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 104) (lo := 0) (hi := 96) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1' : rspOf st1.data = R 96 m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 104 → word st1.data.dmem (R 96 m + BitVec.ofNat 64 o) =
      (loadSym wA.S2.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 104) (by rw [hr1]; rfl) rfl ho
  have hcf1 : CallFrame m (R 96 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW1 40 (by decide)).trans (by rw [hw40]; exact ptr0 rfl)
    · exact (hW1 48 (by decide)).trans (by rw [hw48]; rfl)
    · exact (hW1 56 (by decide)).trans (by rw [hw56]; rfl)
    · exact (hW1 64 (by decide)).trans (by rw [hw64]; rfl)
    · exact (hW1 72 (by decide)).trans (by rw [hw72]; rfl)
    · exact (hW1 80 (by decide)).trans (by rw [hw80]; rfl)
    · exact (hW1 88 (by decide)).trans (by rw [hw88]; rfl)
    · refine (hW1 96 (by decide)).trans ?_
      rw [hw96]
      show EA.load 0 96 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hRm (by decide), r_add]
  have hdi : (reg st1.data .rdi).toNat = 16 * nOf m := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi1]
    show (BinOp.apply .shl .W64 (reg m .rcx) (BitVec.ofNat 64 4)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    unfold nOf at hn16 ⊢
    omega
  have hpre1 := mallocPre hs hsp1' hk1 hm1.df
  refine call_leaf (env := EA) (k := k) (i := 29) hpc1 hmal hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, h16, hadd, hfr, hfr1, hsv⟩ := afterMalloc hs hsp1' hk1 hf1 hq
  rw [hdi] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 96 m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 40 ≤ p.1 ∧ p.1 ≤ 96 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold NoWrap at hRn
      range_omega
  have hsp2' : rspOf st2.data = R 96 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  have hbx2 : reg st2.data .rbx = reg m .rcx := (hreg .rbx rfl).trans (hm1.regs .rbx _ hbx1)
  have hRm2 : Mapped st2.data.dmem (R 96 m) 104 := hRm.of_kept hk2
  let EC := Env.ofMachine st2.data [(R 96 m, 104), (outOf m, 24)] (fun _ => 0) 0
  have hwfC : EC.WF :=
    Env.wf_of ⟨⟨hRm2, hRn⟩, ⟨hpre.oMap.of_kept hk2, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  have hmC : Match EC SB st2.data := by
    have h0 : Match EC (init [104, 24] [(.rsp, .ptr 0 8)]) st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show EC.load 0 40 8 = EC.base 1 + BitVec.ofInt 64 0
    rw [load_eq (r := 0) rfl hRm2 (by decide), hcf2.word_at (o := 40) (v := outOf m) (by simp [ws]),
      Env.base_eq (b := outOf m) (n := 24) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split wB_ok with hspB hbpB h13B h14B hbxB h12B h15B hw16 hw24 hw32 hwwB hrB
  refine walk_then hp wB hwfC (by walk_ret) hpc2 hmC ⟨fun st3 ⟨_, hc, _⟩ => ?_, fun st3 ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ⟨reg st2.data .rax, ?_⟩, trivial⟩
  · exfalso
    exact hp0 ((zero_test .rax true hc.1).mp rfl)
  · exfalso
    have h := (zero_test .rbx true hc.1).mp rfl
    rw [show EC.regs .rbx = reg st2.data .rbx from rfl, hbx2] at h
    exact hn (by unfold nOf; rw [h]; rfl)
  have hfB : SameOutside st2.data.dmem st3.data.dmem (InRange (R 96 m + BitVec.ofNat 64 16) 24) :=
    hm3.sameOutside_range hwfC hwwB (r := 0) (sz := 104) (lo := 16) (hi := 40) rfl (hRn.mono (by omega))
      (by decide)
  have hW3 : ∀ o, o + 8 ≤ 104 → word st3.data.dmem (R 96 m + BitVec.ofNat 64 o) =
      (loadSym wB.S2.mem 0 o 8).eval EC := fun o ho => hm3.word hwfC (r := 0) (sz := 104) (by rw [hrB]; rfl) rfl ho
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwfC
  have hlv : ∀ a, live st3.data.dmem a = live st2.data.dmem a := live_eq hfB fun i hi h => by
    have r0 := hRn
    have g := hRG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at r0 b0
    unfold Apart at g
    revert h
    range_omega
  refine ⟨hpc3, by omega, (hm3.regs .rbp _ hbpB).trans (lo0 _ _).symm, (hm3.regs .r13 _ h13B).trans (hi0 _ _).symm,
    (hm3.regs .r14 _ h14B).trans rfl, (hm3.regs .rbx _ hbxB).trans (hbx2.trans ?_),
    (hm3.regs .r12 _ h12B).trans ((hreg .r12 rfl).trans (hm1.regs .r12 _ h121)),
    (hm3.regs .r15 _ h15B).trans ((hreg .r15 rfl).trans (hm1.regs .r15 _ h151)),
    (hm3.regs .rsp _ hspB).trans (eval_ptr rfl 8),
    hcf2.walk hm3 hwfC hwwB (r := 0) (sz := 104) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne,
    by rw [hW3 16 (by decide), hw16]; rfl, by rw [hW3 24 (by decide), hw24]; exact hbx2,
    by rw [hW3 32 (by decide), hw32]; exact hbx2, hp0, h16,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hadd.1, fun a ha => (hlv a).trans (hadd.2 a ha), hadd.3⟩, fun t ht => absurd ht (by omega),
    (hfr.trans hfB).mono fun a ha => ?_⟩
  · unfold nOf
    rw [Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rcases ha with (ha | ha | ha) | ha
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr ha)
    · rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add] at ha
      exact .inr (.inr (ha.widen (by omega) (hs.wNw.mono (by omega)) (by decide)))

omit [AllocModel] in
/-- `16 n`'s zero test. -/
theorem s16_zero {E : Env} {b : Bool} (h : (SBool.cmp .eq .W64 (.bin .and .W64 s16 s16) (.lit 0)).eval E = b) :
    b = true ↔ 16 * (E.regs .rcx).toNat % 2 ^ 64 = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, s16, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq, ← BitVec.toNat_inj]
  simp only [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, Width.bits]
  omega

/-- **The contract**: placed anywhere, `powers(x, n)` returns `[1, x, ..., x^(n-1)]`. -/
theorem spec {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG, aRo, aTR⟩ := hpre.geo
  have hs0 := hs.sp
  have hn16 := hpre.n16
  let EA := Env.ofMachine m [(R 96 m, 104), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 29)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 96).trans (r_add 96 m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hsp0 hcs0 hl0 hl8 hl16 hww0 hr0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
  have hz : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 s16 s16) (.lit 0)).eval EA = b → (b = true ↔ nOf m = 0) :=
    fun b hb => by
      rw [s16_zero hb, show (EA.regs .rcx) = reg m .rcx from rfl]
      unfold nOf at hn16 ⊢
      omega
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- `n = 0`: the dangling vector.
    have hcx : reg m .rcx = 0 := (zero_test .rcx true hc.1).mp rfl
    have hn : nOf m = 0 := by unfold nOf; rw [hcx]; rfl
    have hf : SameOutside m.dmem st'.data.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (R 96 m) 96 q) :=
      (hm'.sameOutside_within hwf hww0).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inr ((inRange_iff (hRn.mono (by omega))).mpr ⟨by omega, by omega⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
    have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wA.S0.mem 1 o 8).eval EA := fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [hr0]; rfl) rfl ho
    refine ⟨exit_ret (r := 0) rfl hRm (o := 96) (by decide) (by rw [r_add]) hpc',
      exit_rsp hm' rfl hsp0 (k := 104) (by rw [← r_add 96 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ?_, by rw [hWo 16 (by decide), hl16]; rfl,
      fun _ => ⟨by unfold blk; rw [hWo 8 (by decide), hl8]; rfl, live_eq hf fun i hi hx => ?_⟩,
      fun h => absurd hn h, hf.mono fun q hq => ?_, hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · have h := hWo 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, hl0, hcx]
      rfl
    · rcases hx with hx | hx
      · exact not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi hx
      · exact not_inRange_of_apart (hRG.mono (by omega) (Nat.le_refl _)).symm base_nw (hRn.mono (by omega)) hi hx
    · rcases hq with hq | hq
      · exact .inl hq
      · exact .inr (.inr (.inr (hs.inW hq)))
  · -- The loop's head with `n ≠ 0` but `16 n = 0`: excluded.
    exfalso
    have h1 := (zero_test .rcx false hc.1)
    have h2 := (hz _ hc.2.1).mp rfl
    simp only [Bool.false_eq_true, false_iff] at h1
    exact h1 (BitVec.eq_of_toNat_eq h2)
  · -- `n ≠ 0`: the block and the loop.
    have hn : nOf m ≠ 0 := fun h => absurd ((hz _ hc.1).mpr h) (by decide)
    exact Eventually.bind (mallocStep hp hmal hpre hm1 hpc1 hn) fun st2 ⟨q, hH⟩ =>
      Sym.loop (Q := Ret m) (fun n st => ∃ i, n = nOf m - i ∧ Head k m q i st)
        (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (Eventually.bind (callStep hp hmul hpre st hH)
          fun st2 hA => slotStep hp hpre st2 hA) fun st' h =>
            h.elim .inl fun hH' => .inr ⟨nOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
        ⟨0, rfl, hH⟩
  · -- `16 n > isize::MAX - 7`: excluded.
    exfalso
    have h : ok16.eval EA = false := hc.1
    rw [ok16_true (env := EA) (by unfold nOf at hn16; exact hn16)] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.FieldPowers
