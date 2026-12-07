module

public import NativeRustcX64.XmssVerify.Chains.Steps

/-!
# The chains' loop on x86-64: the blocks indexed by the chain

`b17` and `b16` index the frame by the chain `i`: their symbolic states have the indexed bytes as
regions of their own, region 0 a prefix of the frame. `b17` reads chain `i`'s digit and value
(`seg_b17`), `b18` spills `i` at `136` before the steps (`seg_b18`), `b16` stores the chain's end at
`1776 + 16 i` and goes on with chain `i + 1` or, after chain 63, to `b55` (`seg_b16`). What such a
block changes (`sameOutside_region`, `written_three`) and keeps (`reg_same`,
`KeepRest.of_change`); the frame's addresses (`off_add_ofInt`, `shl4`); the digit (`zext8`,
`digit_cond`).
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash

public section

theorem off_add_ofInt {r : Run} (a : Nat) {c : Int} {b : Nat} (h : (a : Int) + c = b) :
    r.off a + BitVec.ofInt 64 c = r.off b := by
  unfold Run.off
  have ha : BitVec.ofNat 64 a = BitVec.ofInt 64 (a : Int) := by simp
  have hb : BitVec.ofNat 64 b = BitVec.ofInt 64 (b : Int) := by simp
  rw [BitVec.add_assoc, ha, hb, ← BitVec.ofInt_add, h]

theorem off_zero' (r : Run) : r.off 0 = r.base := by simp [Run.off]

theorem shl4 {i : Nat} (hi : i < 2 ^ 59) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * i) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  congr 1
  omega

/-- A byte zero-extended. -/
theorem zext8 {n : Nat} (hn : n < 256) :
    UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have h8 : Width.W8.bits = 8 := rfl
  have h32 : Width.W32.bits = 32 := rfl
  simp only [UnOp.apply, ext, Sym.low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h8, h32]
  omega

theorem bytes_word_of {x : BitVec 64} {w : UInt64} (hv : x = w.toBitVec) :
    (List.range 8).map (byteOf x) = wordBytes w := by
  rw [hv, ← Hasher.wordBytes_ofBitVec]

theorem beq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he ↦ h (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
        at this)
    simp [h, this]

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem digit_cond (d : Nat) : (!decide (d < 2) && !decide (d = 2)) = decide (2 < d) := by
  by_cases h1 : d < 2
  · simp [h1, show ¬2 < d by omega]
  · by_cases h2 : d = 2
    · subst h2
      decide
    · simp [h1, h2, show 2 < d by omega]

theorem drop_take_one {x : List UInt8} {i : Nat} (hi : i < x.length) :
    (x.drop i).take 1 = [x.getD i 0] := by
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

/-- Chain value `i` of the signature. -/
theorem length_value (r : Run) {i : Nat} (hi : i < 64) : (r.sig.chainValues.getD i []).length = 16 := by
  show ((Signature.fromBytes r.sigB).chainValues.getD i []).length = 16
  rw [← SigMemBytes.sigMem_chain r.sigB r.hsig hi]
  simp [SigMemBytes.length_sigMem r.sigB r.hsig]
  omega

/-- Chain value `i` in the frame, at `2812 + 16 i`. -/
theorem value_at {r : Run} {m : MachineData} (h : r.Inputs m) {i : Nat} (hi : i < 64) :
    BytesAt m.dmem (r.off (2812 + 16 * i)) (r.sig.chainValues.getD i []) := by
  have := BytesAt.slice h.2 (16 * i) 16
  rwa [Run.off_add, show r.sig = Signature.fromBytes r.sigB from rfl,
    SigMemBytes.sigMem_chain r.sigB r.hsig hi] at this

theorem load_one [Labels] {env : Env} {r off : Nat} {b : UInt8}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) [b]) :
    env.load r off 1 = BitVec.ofNat 64 b.toNat := by
  rw [Env.load_of_bytesAt (n := 1) rfl h]
  show BitVec.ofInt 64 (0 * 256 + (b.toNat : Int)) = _
  simp

/-- A frame word loaded in an environment whose region 0 starts at the frame's base. -/
theorem load0_word [Labels] {r : Run} {m : MachineData} {rest : List (BitVec 64 × Nat)}
    {n : Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {o : Nat} {w : UInt64}
    (h : BytesAt m.dmem (r.off o) (wordBytes w)) :
    (Env.ofMachine m ((r.off 0, n) :: rest) vars ret).load 0 o 8 = w.toBitVec := by
  have h' : BytesAt (Env.ofMachine m ((r.off 0, n) :: rest) vars ret).mem0
      ((Env.ofMachine m ((r.off 0, n) :: rest) vars ret).base 0 + BitVec.ofNat 64 o) (wordBytes w) := by
    show BytesAt m.dmem (r.off 0 + BitVec.ofNat 64 o) _
    rw [Run.off_add, Nat.zero_add]
    exact h
  rw [Env.load_of_bytesAt (NativeRustc.length_wordBytes _) h', ofInt_ofBytes_wordBytes]

/-- The frame's bytes `a .. a + n` and `a' .. a' + n'`, apart, as regions. -/
theorem apart_regions [Labels] {r : Run} (hpre : r.Pre) {a n a' n' : Nat} (ha : a + n ≤ 4776)
    (ha' : a' + n' ≤ 4776) (h : a + n ≤ a' ∨ a' + n' ≤ a) :
    (fun e e' : BitVec 64 × Nat ↦ Apart e.1 e.2 e'.1 e'.2) (r.off a, n) (r.off a', n') :=
  r.apart_off hpre ha ha' h

section

variable [Labels] {r : Run}

/-- **A block writing only region `k`** changes only its bytes. -/
theorem sameOutside_region {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    (hwf : env.WF) {k : Nat} {a : BitVec 64} {n : Nat} (hk : env.regions[k]? = some (a, n))
    (hall : S.mem.all (fun w ↦ w.r == k && decide (w.off + w.n ≤ n)) = true) :
    SameOutside env.mem0 m'.dmem (InRange a n) := by
  refine SameOutside.mono (hm.sameOutside hwf) fun p ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  obtain ⟨hr, hn⟩ := hall w hw
  rw [hr, hk] at hb
  cases hb
  have := hwf.noWrap k a n hk
  rw [Sym.inRange_iff this]
  omega

/-- **A block writing region 0 (the frame from its base) at `a .. a + n`, `a' .. a' + n'` and
`a'' .. a'' + n''`** changes only those bytes. -/
theorem written_three {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    (hwf : env.WF) (hpre : r.Pre) {n0 : Nat} (h0 : env.regions[0]? = some (r.base, n0))
    {a n a' n' a'' n'' : Nat} (ha : a + n ≤ 4776) (ha' : a' + n' ≤ 4776)
    (ha'' : a'' + n'' ≤ 4776)
    (hall : S.mem.all (fun w ↦ w.r == 0 && ((decide (a ≤ w.off) && decide (w.off + w.n ≤ a + n)) ||
      (decide (a' ≤ w.off) && decide (w.off + w.n ≤ a' + n')) ||
      (decide (a'' ≤ w.off) && decide (w.off + w.n ≤ a'' + n'')))) = true) :
    SameOutside env.mem0 m'.dmem (fun p ↦ InRange (r.off a) n p ∨ InRange (r.off a') n' p ∨
      InRange (r.off a'') n'' p) := by
  have hb := r.base_toNat hpre
  refine SameOutside.mono (hm.sameOutside hwf) fun p ⟨w, hw, b, sz, hbw, h1, h2⟩ ↦ ?_
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hall
  obtain ⟨hr, hn⟩ := hall w hw
  rw [hr, h0] at hbw
  cases hbw
  have ho := r.off_toNat hpre (a := a) (by omega)
  have ho' := r.off_toNat hpre (a := a') (by omega)
  have ho'' := r.off_toNat hpre (a := a'') (by omega)
  rcases hn with (⟨g1, g2⟩ | ⟨g1, g2⟩) | ⟨g1, g2⟩
  · left
    rw [Sym.inRange_iff (by rw [ho]; omega), ho]
    omega
  · right; left
    rw [Sym.inRange_iff (by rw [ho']; omega), ho']
    omega
  · right; right
    rw [Sym.inRange_iff (by rw [ho'']; omega), ho'']
    omega

/-- A register a block keeps, in the environment of the state it starts from. -/
theorem reg_same {m m' : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine m regions vars ret) S m') {y : Reg64} (h : S.reg y = some (.reg y)) :
    m'.regs.get64 y = m.regs.get64 y :=
  hm.regs y _ h

omit [Labels] in
theorem regIs_same {m m' : MachineData} {y : Reg64} (he : m'.regs.get64 y = m.regs.get64 y)
    {v : BitVec 64} (h : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs reg at *
  rw [he]
  exact h

omit [Labels] in
/-- **A change of the frame's bytes** where `R` says keeps the kept bytes, where `R` misses them. -/
theorem KeepRest.of_change {x E : List UInt8} (hx : x.length = 64) {m m' : MachineData}
    (hK : KeepRest r x E m) {R : BitVec 64 → Prop} (hout : SameOutside m.dmem m'.dmem R)
    (hR : ∀ o, o < 4776 → ((80 ≤ o ∧ o < 112) ∨ (128 ≤ o ∧ o < 136) ∨ (1680 ≤ o ∧ o < 1744) ∨
      (1776 ≤ o ∧ o < 1776 + E.length) ∨ (2812 ≤ o ∧ o < 4368)) → ¬R (r.off o))
    (hE : E.length ≤ 1024) : KeepRest r x E m' := by
  obtain ⟨⟨i1, i2⟩, hxa, hEa, h128⟩ := hK
  have hkb : ∀ {o : Nat} {bs : List UInt8}, ((80 ≤ o ∧ o + bs.length ≤ 112) ∨
      (128 ≤ o ∧ o + bs.length ≤ 136) ∨ (1680 ≤ o ∧ o + bs.length ≤ 1744) ∨
      (1776 ≤ o ∧ o + bs.length ≤ 1776 + E.length) ∨ (2812 ≤ o ∧ o + bs.length ≤ 4368)) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs := fun {o} {bs} ho h ↦
    bytesAt_of_sameOutside h hout fun i hi hp ↦ by
      rw [Run.off_add] at hp
      exact hR (o + i) (by omega) (by omega) hp
  refine ⟨⟨hkb ?_ i1, hkb ?_ i2⟩, hkb ?_ hxa, hkb ?_ hEa, hkb ?_ h128⟩ <;>
    (try simp only [r.hpk, length_sigMemR, NativeRustc.length_wordBytes, hx]) <;> omega

end

variable [Host] {r : Run}

/-- **`b18`**: `i` spilled at `136`; then the steps at `b19`. -/
theorem seg_b18 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 64) (hE : E.length ≤ 1024) {i d : Nat} {v : List UInt8} (hv : v.length = 16)
    {R : MachineState → Prop} {m : MachineData} (hF : r.Frame m) (hK : KeepRest r x E m)
    (h120 : r.WordAt m 120 (16 * i).toUInt64) (hR : Regs r m i d)
    (hval : BytesAt m.dmem (r.off 64) v)
    (cont : ∀ m', Keep r x E i m' → Regs r m' i d → BytesAt m'.dmem (r.off 64) v →
      Eventually (step1 Host.exe) R ⟨m', r.pc b19Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b18Offset⟩ := by
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := match_frameS hpre hF (ret := 0) (k := []) trivial
  refine blk r hp b18_in_code (List.cons_ne_nil _ _) run_b18 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  have h136 := frame_write_word hm1 (o := 136) (v := .reg .rdx) (w := i.toUInt64) (by decide)
    (by decide +kernel) hR.2.1
  have hK1 : Keep r x E i st.data :=
    ⟨Run.Frame.of_match r hpre hF hm1 hwf rfl (by decide +kernel),
      hK.of_block hpre hx hE hm1 hwf (by decide +kernel),
      r.bytesAt_kept hpre hm1 hwf (by simp [NativeRustc.length_wordBytes]) h120
        (by rw [NativeRustc.length_wordBytes]; decide +kernel), h136⟩
  obtain ⟨⟨f1, f2, f3, f4, f5⟩, f6, f7⟩ := hR
  exact pc_at (a := r.pc b19Offset) (hpc.trans rfl) (cont _ hK1
    ⟨⟨regIs_reg hm1 rfl f1, regIs_reg hm1 rfl f2, regIs_reg hm1 rfl f3, regIs_reg hm1 rfl f4,
      regIs_reg hm1 rfl f5⟩, regIs_reg hm1 rfl f6, regIs_reg hm1 rfl f7⟩
    (r.bytesAt_kept hpre hm1 hwf (by omega) hval (by rw [hv]; decide +kernel)))

/-- **`b16`**: chain `i`'s end stored after the ends so far; on to chain `i + 1`, or `b55`
after chain 63. -/
theorem seg_b16 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 64) {i : Nat} (hi : i < 64) (hEl : E.length = 16 * i)
    {e : List UInt8} (he : e.length = 16) {R : MachineState → Prop} {m : MachineData}
    (hF : r.Frame m) (hK : KeepRest r x E m) (h120 : r.WordAt m 120 (16 * i).toUInt64)
    (hf : Fixed r m) (hdx : Run.RegIs m .rdx (BitVec.ofNat 64 i))
    (hval : BytesAt m.dmem (r.off 64) e)
    (cont : ∀ m', r.Frame m' → KeepRest r x (E ++ e) m' → Fixed r m' →
      Run.RegIs m' .rdx (BitVec.ofNat 64 (i + 1)) →
      Eventually (step1 Host.exe) R ⟨m', if i + 1 = 64 then r.pc b55Offset else r.pc b17Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b16Offset⟩ := by
  obtain ⟨m0, w0⟩ := r.frame_mapped hpre hF.2.2.2 (a := 0) (n := 1776) (by decide)
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF.2.2.2 (a := 1776 + 16 * i) (n := 16) (by omega)
  have hwf : (Env.ofMachine m [(r.off 0, 1776), (r.off (1776 + 16 * i), 16)]).WF :=
    Env.wf_of ⟨⟨m0, w0⟩, ⟨m1, w1⟩, trivial⟩
      (List.pairwise_pair.mpr (apart_regions hpre (by decide) (by omega) (by omega)))
  have hm : Match (Env.ofMachine m [(r.off 0, 1776), (r.off (1776 + 16 * i), 16)]) s16 m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show m.regs.get64 .rsp = r.off 0 + BitVec.ofInt 64 0
      rw [off_add_ofInt 0 (b := 0) (by simp), off_zero']
      exact hF.1
    · show BinOp.apply .add .W64 (r.off 0 + BitVec.ofInt 64 0)
        ((Env.ofMachine m [(r.off 0, 1776), (r.off (1776 + 16 * i), 16)]).load 0 120 8) =
          r.off (1776 + 16 * i) + BitVec.ofInt 64 (-1776)
      rw [load0_word h120, toBitVec_toUInt64, off_add_ofInt 0 (b := 0) (by simp),
        off_add_ofInt (1776 + 16 * i) (b := 16 * i) (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Run.off_add, Nat.zero_add]
  refine blk r hp b16_in_code (List.cons_ne_nil _ _) run_b16 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  have hslot := copy16 hm1 (k := 1) (b := r.off (1776 + 16 * i)) rfl (o := 0) (by decide)
    (k' := 0) (o' := 64) (by decide +kernel) (by decide +kernel) he (by
      show BytesAt m.dmem (r.off 0 + BitVec.ofNat 64 64) e
      rw [Run.off_add]
      exact hval)
  have hout := sameOutside_region hm1 hwf (k := 1) rfl (by decide +kernel)
  have hsp : rspOf st.data = r.base := by
    rw [rspOf, hm1.regs .rsp _ rfl]
    show r.off 0 + BitVec.ofInt 64 0 = r.base
    rw [off_add_ofInt 0 (b := 0) (by simp), off_zero']
  have hF1 : r.Frame st.data :=
    Run.Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2 hsp hout
      (fun _ hp ↦ r.inRange_off hpre (a := 1776 + 16 * i) (n := 16) (by omega) hp) (hm1.kept hwf)
  have hK1 := KeepRest.of_change hx hK hout
    (fun o ho hk ↦ r.not_inRange_off hpre (by omega) ho (by omega)) (by omega)
  have hE' : BytesAt st.data.dmem (r.off 1776) (E ++ e) :=
    BytesAt.cat hK1.2.2.1 (BytesAt.of_add_zero hslot) (by rw [hEl])
  have h0 : Run.RegIs st.data .rdx (BitVec.ofNat 64 (i + 1)) := by
    unfold Run.RegIs reg
    rw [hm1.regs .rdx _ rfl]
    show BinOp.apply .add .W64 (m.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
    rw [show m.regs.get64 .rdx = BitVec.ofNat 64 i from hdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add]
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  refine pc_at (a := if i + 1 = 64 then r.pc b55Offset else r.pc b17Offset) ?_
    (cont _ hF1 ⟨hK1.1, hK1.2.1, hE', hK1.2.2.2⟩
      ⟨regIs_same (reg_same hm1 rfl) f1, regIs_same (reg_same hm1 rfl) f2,
        regIs_same (reg_same hm1 rfl) f3, regIs_same (reg_same hm1 rfl) f4,
        regIs_same (reg_same hm1 rfl) f5⟩ h0)
  rw [pc_cond hpc, labelAt r hp b55_in_code rfl]
  have hl : (Env.ofMachine m [(r.off 0, 1776), (r.off (1776 + 16 * i), 16)]).regs .rdx =
      BitVec.ofNat 64 i := hdx
  sym_simp
  rw [hl, ← BitVec.ofNat_add, beq_ofNat (by omega) (by omega)]
  by_cases h : i + 1 = 64 <;> simp [h]
  rfl

/-- **`b17`**: chain `i`'s digit `d` to R14, its value to `64`, `16 i` to `120`; then, through
`b18`, its steps and `b16`, or straight to `b16`. -/
theorem seg_b17 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 64) {i : Nat} (hi : i < 64) (hEl : E.length = 16 * i)
    {R : MachineState → Prop} {m : MachineData} (hF : r.Frame m) (hK : KeepRest r x E m)
    (hf : Fixed r m) (hdx : Run.RegIs m .rdx (BitVec.ofNat 64 i))
    (cont : ∀ m', r.Frame m' → KeepRest r x E m' → r.WordAt m' 120 (16 * i).toUInt64 →
      Regs r m' i (x.getD i 0).toNat → BytesAt m'.dmem (r.off 64) (r.sig.chainValues.getD i []) →
      Eventually (step1 Host.exe) R
        ⟨m', if 2 < (x.getD i 0).toNat then r.pc b16Offset else r.pc b18Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b17Offset⟩ := by
  have hv := length_value r hi
  have hval := value_at hK.1 hi
  have hdig : BytesAt m.dmem (r.off 0 + BitVec.ofNat 64 (1680 + i)) [x.getD i 0] := by
    have := BytesAt.slice hK.2.1 i 1
    rwa [drop_take_one (by omega), Run.off_add, ← Nat.zero_add (1680 + i), ← Run.off_add] at this
  have hti : (m.regs.get64 .rdx).toNat = i := by
    rw [show m.regs.get64 .rdx = BitVec.ofNat 64 i from hdx]
    show (BitVec.ofNat 64 i).toNat = i
    rw [BitVec.toNat_ofNat]
    omega
  obtain ⟨m0, w0⟩ := r.frame_mapped hpre hF.2.2.2 (a := 0) (n := 2812) (by decide)
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF.2.2.2 (a := 2812 + 16 * i) (n := 16) (by omega)
  have hwf : (Env.ofMachine m [(r.off 0, 2812), (r.off (2812 + 16 * i), 16)]).WF :=
    Env.wf_of ⟨⟨m0, w0⟩, ⟨m1, w1⟩, trivial⟩
      (List.pairwise_pair.mpr (apart_regions hpre (by decide) (by omega) (by omega)))
  have hm : Match (Env.ofMachine m [(r.off 0, 2812), (r.off (2812 + 16 * i), 16)]) s17 m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial ⟨?_, trivial⟩ ⟨?_, trivial⟩
    · show m.regs.get64 .rsp = r.off 0 + BitVec.ofInt 64 0
      rw [off_add_ofInt 0 (b := 0) (by simp), off_zero']
      exact hF.1
    · show (m.regs.get64 .rdx).toNat < 64
      rw [hti]
      exact hi
    · show BinOp.apply .add .W64 (r.off 0 + BitVec.ofInt 64 0)
        (BinOp.apply .shl .W64 (m.regs.get64 .rdx) (BitVec.ofNat 64 4)) =
          r.off (2812 + 16 * i) + BitVec.ofInt 64 (-2812)
      rw [show m.regs.get64 .rdx = BitVec.ofNat 64 i from hdx, shl4 (by omega),
        off_add_ofInt 0 (b := 0) (by simp), off_add_ofInt (2812 + 16 * i) (b := 16 * i) (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Run.off_add, Nat.zero_add]
  refine blk r hp b17_in_code (List.cons_ne_nil _ _) run_b17 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  have hD : (Sym.un (.zext .W8) .W32 (.loadx 0 1680 (.reg .rdx) 1)).eval
      (Env.ofMachine m [(r.off 0, 2812), (r.off (2812 + 16 * i), 16)]) =
        BitVec.ofNat 64 (x.getD i 0).toNat := by
    show UnOp.apply (.zext .W8) .W32 (Env.load _ 0 (1680 + (m.regs.get64 .rdx).toNat) 1) = _
    rw [hti, load_one hdig, zext8 (x.getD i 0).toNat_lt]
  have h14 : Run.RegIs st.data .r14 (BitVec.ofNat 64 (x.getD i 0).toNat) := by
    unfold Run.RegIs reg
    rw [hm1.regs .r14 _ rfl]
    exact hD
  have hsp : rspOf st.data = r.base := by
    rw [rspOf, hm1.regs .rsp _ rfl]
    show r.off 0 + BitVec.ofInt 64 0 = r.base
    rw [off_add_ofInt 0 (b := 0) (by simp), off_zero']
  have hout := written_three hm1 hwf hpre (n0 := 2812) (by rw [← off_zero']; rfl) (a := 64)
    (n := 8) (a' := 72) (n' := 8) (a'' := 120) (n'' := 8) (by decide) (by decide) (by decide)
    (by decide +kernel)
  have hF1 : r.Frame st.data :=
    Run.Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2 hsp hout
      (fun _ hp ↦ hp.elim (r.inRange_off hpre (by decide))
        (fun hp ↦ hp.elim (r.inRange_off hpre (by decide)) (r.inRange_off hpre (by decide))))
      (hm1.kept hwf)
  have hK1 := KeepRest.of_change hx hK hout
    (fun o ho hk hp ↦ hp.elim (r.not_inRange_off hpre (by decide) ho (by omega))
      (fun hp ↦ hp.elim (r.not_inRange_off hpre (by decide) ho (by omega))
        (r.not_inRange_off hpre (by decide) ho (by omega)))) (by omega)
  have h120 : r.WordAt st.data 120 (16 * i).toUInt64 := by
    have := bytesAt_write_val hm1 (r := 0) (b := r.off 0) (sz := 2812) rfl (o := 120) (n := 8)
      (v := .bin .shl .W64 (.reg .rdx) (.lit 4)) (by decide) (by decide +kernel)
    rw [Run.off_add, bytes_word_of (x := Sym.eval (Env.ofMachine m [(r.off 0, 2812),
      (r.off (2812 + 16 * i), 16)]) (.bin .shl .W64 (.reg .rdx) (.lit 4)))
      (w := (16 * i).toUInt64) (by
      show BinOp.apply .shl .W64 (m.regs.get64 .rdx) (BitVec.ofNat 64 4) = _
      rw [show m.regs.get64 .rdx = BitVec.ofNat 64 i from hdx, shl4 (by omega)]
      rfl)] at this
    exact this
  have hcell : BytesAt st.data.dmem (r.off 64) (r.sig.chainValues.getD i []) := by
    have := copy16 hm1 (k := 0) (b := r.off 0) rfl (o := 64) (by decide) (k' := 1) (o' := 0)
      (by decide +kernel) (by decide +kernel) hv (bytesAt_add_zero hval)
    rwa [Run.off_add] at this
  have hcond : (SBool.and
      (.not (.cmp .ult .W64 (.un (.zext .W8) .W32 (.loadx 0 1680 (.reg .rdx) 1)) (.lit 2)))
      (.not (.cmp .eq .W64 (.un (.zext .W8) .W32 (.loadx 0 1680 (.reg .rdx) 1)) (.lit 2)))).eval
        (Env.ofMachine m [(r.off 0, 2812), (r.off (2812 + 16 * i), 16)]) =
      decide (2 < (x.getD i 0).toNat) := by
    show (!(CmpOp.apply .ult .W64 (Sym.eval _ (.un (.zext .W8) .W32 (.loadx 0 1680 (.reg .rdx) 1)))
      (BitVec.ofNat 64 2)) && !(CmpOp.apply .eq .W64 (Sym.eval _ (.un (.zext .W8) .W32
        (.loadx 0 1680 (.reg .rdx) 1))) (BitVec.ofNat 64 2))) = _
    have hlt := (x.getD i 0).toNat_lt
    rw [hD]
    simp only [CmpOp.apply, low_W64]
    rw [ult_ofNat (by omega) (by decide), beq_ofNat (by omega) (by decide)]
    exact digit_cond _
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  refine pc_at ?_ (cont _ hF1 hK1 h120
    ⟨⟨regIs_same (reg_same hm1 rfl) f1, regIs_same (reg_same hm1 rfl) f2,
      regIs_same (reg_same hm1 rfl) f3, regIs_same (reg_same hm1 rfl) f4,
      regIs_same (reg_same hm1 rfl) f5⟩, regIs_same (reg_same hm1 rfl) hdx, h14⟩ hcell)
  rw [pc_cond hpc, hcond, labelAt r hp b16_in_code rfl]
  by_cases h : 2 < (x.getD i 0).toNat
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

end

end NativeRustcX64.XmssVerifyProof.Chains
