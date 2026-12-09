module

public import NativeRustcX64.XmssVerify.Chains.Steps

/-!
# The chains' loop on x86-64: the blocks indexed by the chain

`b12` reads chain `i`'s digit at `2032 + i` and value at `3976 + 18 i` by index (the executor's
bounds on `i` and `9 i`), spills `i` at `176` and `9 i` at `216`, and goes to `b11` for a digit
above 2, else through `b13` (`be32 i` at `172`) to the steps (`seg_b12`). `b11` stores the chain's
end at `2104 + 18 i` (its own region, the frame's first 2104 bytes region 0) and goes on with chain
`i + 1` or, after chain 71, to `b48` (`seg_b11`). What such a block changes (`written_two`) and
keeps (`KeepRest.of_change`); the frame's addresses (`off_add_ofInt`); the indexed reads
(`nine_eval`, `bytes_loadx`, `split18`); the digit (`load_one`, `zext8`, `digit_cond`).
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

/-- A byte zero-extended. -/
theorem zext8 {n : Nat} (hn : n < 256) :
    UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have h8 : Width.W8.bits = 8 := rfl
  have h32 : Width.W32.bits = 32 := rfl
  simp only [UnOp.apply, ext, Sym.low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h8, h32]
  omega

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

/-- An 18-byte value as `b12` copies it: two words and two bytes. -/
theorem split18 (v : List UInt8) (h : v.length = 18) :
    v = v.take 8 ++ ((v.drop 8).take 8 ++ (v.drop 16).take 2) := by
  conv_lhs => rw [← List.take_of_length_le (show v.length ≤ 8 + (8 + 2) by omega)]
  rw [List.take_add, List.take_add, List.drop_drop]

theorem load_one [Labels] {env : Env} {r off : Nat} {b : UInt8}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) [b]) :
    env.load r off 1 = BitVec.ofNat 64 b.toNat := by
  rw [Env.load_of_bytesAt (n := 1) rfl h]
  show BitVec.ofInt 64 (0 * 256 + (b.toNat : Int)) = _
  simp

/-- `9 i`, from RAX the chain `i`. -/
theorem nine_eval [Labels] {env : Env} {i : Nat}
    (h : env.regs .rax = BitVec.ofNat 64 i) : nine.eval env = BitVec.ofNat 64 (9 * i) := by
  show BinOp.apply .add .W64 (env.regs .rax) (BinOp.apply .mul .W64 (env.regs .rax)
    (BitVec.ofNat 64 8)) = _
  rw [h]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show Width.W64.bits = 64 from rfl]
  omega

/-- A frame word loaded in an environment whose region 0 starts at the frame's base. -/
theorem load0_word [Labels] {r : Run} {m : MachineData} {rest : List (BitVec 64 × Nat)}
    {n : Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {o : Nat} {w : UInt64}
    (h : BytesAt m.dmem (r.off o) (wordBytes w)) :
    (Env.ofMachine m ((r.off 0, n) :: rest) vars ret).load 0 o 8 = w.toBitVec := by
  have h' : BytesAt (Env.ofMachine m ((r.off 0, n) :: rest) vars ret).mem0
      ((Env.ofMachine m ((r.off 0, n) :: rest) vars ret).base 0 + BitVec.ofNat 64 o)
      (wordBytes w) := by
    show BytesAt m.dmem (r.off 0 + BitVec.ofNat 64 o) _
    rw [Run.off_add, Nat.zero_add]
    exact h
  rw [Env.load_of_bytesAt (NativeRustc.length_wordBytes _) h', ofInt_ofBytes_wordBytes]

section

variable [Labels] {r : Run}

/-- **An indexed load's bytes**: the frame's at the index's offset. -/
theorem bytes_loadx {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {o k n : Nat}
    {bs : List UInt8} (hl : bs.length = n) (hn : n ≤ 8) {idx : Sym}
    (hidx : (idx.eval (r.env m vars ret)).toNat = k) (h : BytesAt m.dmem (r.off (o + k)) bs) :
    (List.range n).map (byteOf ((Sym.loadx 0 o idx n).eval (r.env m vars ret))) = bs := by
  show (List.range n).map (byteOf ((r.env m vars ret).load 0 (o + (idx.eval _).toNat) n)) = bs
  rw [hidx]
  exact bytes_load hl hn h

/-- **A block writing region 0 (the frame from its base) at `a .. a + n` and region 1 (the
frame's `a₁ .. a₁ + n₁`)** changes only those bytes. -/
theorem written_two {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    (hwf : env.WF) (hpre : r.Pre) {n0 a1 n1 : Nat} (h0 : env.regions[0]? = some (r.base, n0))
    (h1 : env.regions[1]? = some (r.off a1, n1)) {a n : Nat} (ha : a + n ≤ 5688)
    (ha1 : a1 + n1 ≤ 5688)
    (hall : S.mem.all (fun w ↦ (w.r == 0 && decide (a ≤ w.off) && decide (w.off + w.n ≤ a + n)) ||
      (w.r == 1 && decide (w.off + w.n ≤ n1))) = true) :
    SameOutside env.mem0 m'.dmem (fun p ↦ InRange (r.off a) n p ∨ InRange (r.off a1) n1 p) := by
  have hb := r.base_toNat hpre
  refine SameOutside.mono (hm.sameOutside hwf) fun p ⟨w, hw, b, sz, hbw, g1, g2⟩ ↦ ?_
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hall
  have ho := r.off_toNat hpre (a := a) (by omega)
  have ho1 := r.off_toNat hpre (a := a1) (by omega)
  rcases hall w hw with ⟨⟨hr, k1⟩, k2⟩ | ⟨hr, k⟩
  · rw [hr, h0] at hbw
    cases hbw
    left
    rw [Sym.inRange_iff (by rw [ho]; omega), ho]
    omega
  · rw [hr, h1] at hbw
    cases hbw
    right
    rw [Sym.inRange_iff (by rw [ho1]; omega), ho1]
    rw [ho1] at g1 g2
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
theorem KeepRest.of_change {x E : List UInt8} (hx : x.length = 72) {m m' : MachineData}
    (hK : KeepRest r x E m) {R : BitVec 64 → Prop} (hout : SameOutside m.dmem m'.dmem R)
    (hR : ∀ o, o < 5688 → ((68 ≤ o ∧ o < 108) ∨ (168 ≤ o ∧ o < 172) ∨ (208 ≤ o ∧ o < 216) ∨
      (2032 ≤ o ∧ o < 2104) ∨ (2104 ≤ o ∧ o < 2104 + E.length) ∨ (3400 ≤ o ∧ o < 5294)) →
      ¬R (r.off o))
    (hE : E.length ≤ 1296) : KeepRest r x E m' := by
  obtain ⟨⟨i1, i2⟩, h168, h208, h68, hxa, hEa⟩ := hK
  have hkb : ∀ {o : Nat} {bs : List UInt8}, ((68 ≤ o ∧ o + bs.length ≤ 108) ∨
      (168 ≤ o ∧ o + bs.length ≤ 172) ∨ (208 ≤ o ∧ o + bs.length ≤ 216) ∨
      (2032 ≤ o ∧ o + bs.length ≤ 2104) ∨ (2104 ≤ o ∧ o + bs.length ≤ 2104 + E.length) ∨
      (3400 ≤ o ∧ o + bs.length ≤ 5294)) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs := fun {o} {bs} ho h ↦
    bytesAt_of_sameOutside h hout fun i hi hp ↦ by
      rw [Run.off_add] at hp
      exact hR (o + i) (by omega) (by omega) hp
  refine ⟨⟨hkb ?_ i1, hkb ?_ i2⟩, hkb ?_ h168, hkb ?_ h208, hkb ?_ h68, hkb ?_ hxa, hkb ?_ hEa⟩ <;>
    (try simp only [r.hpk, length_sigMemR, NativeRustc.length_wordBytes, length_u32Bytes,
      length_be32, hx]) <;> omega

end

variable [Host] {r : Run}

/-- **`b11`**: chain `i`'s end stored after the ends so far; on to chain `i + 1`, or `b48` after
chain 71. -/
theorem seg_b11 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 72) {i : Nat} (hi : i < 72) (hEl : E.length = 18 * i)
    {e : List UInt8} (he : e.length = 18) {R : MachineState → Prop} {m : MachineData}
    (hF : r.Frame m) (hK : KeepRest r x E m) (hC : ChainSp r i m) (hf : Fixed r m)
    (hval : BytesAt m.dmem (r.off 112) e)
    (cont : ∀ m', r.Frame m' → KeepRest r x (E ++ e) m' → Fixed r m' →
      Run.RegIs m' .rax (BitVec.ofNat 64 (i + 1)) →
      Eventually (step1 Host.exe) R ⟨m', if i + 1 = 72 then r.pc b48Offset else r.pc b12Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b11Offset⟩ := by
  obtain ⟨m0, w0⟩ := r.frame_mapped hpre hF.2.2.2 (a := 0) (n := 2104) (by decide)
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF.2.2.2 (a := 2104 + 18 * i) (n := 18) (by omega)
  have hwf : (Env.ofMachine m [(r.off 0, 2104), (r.off (2104 + 18 * i), 18)]).WF :=
    Env.wf_of ⟨⟨m0, w0⟩, ⟨m1, w1⟩, trivial⟩
      (List.pairwise_pair.mpr (r.apart_off hpre (a := 0) (n := 2104) (by decide) (by omega)
        (by omega)))
  have hm : Match (Env.ofMachine m [(r.off 0, 2104), (r.off (2104 + 18 * i), 18)]) s11 m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show m.regs.get64 .rsp = r.off 0 + BitVec.ofInt 64 0
      rw [off_add_ofInt 0 (b := 0) (by simp), off_zero']
      exact hF.1
    · show BinOp.apply .add .W64 (r.off 0 + BitVec.ofInt 64 0)
        (BinOp.apply .mul .W64
          ((Env.ofMachine m [(r.off 0, 2104), (r.off (2104 + 18 * i), 18)]).load 0 216 8)
          (BitVec.ofNat 64 2)) = r.off (2104 + 18 * i) + BitVec.ofInt 64 (-2104)
      rw [load0_word hC.2, toBitVec_toUInt64, off_add_ofInt 0 (b := 0) (by simp),
        off_add_ofInt (2104 + 18 * i) (b := 18 * i) (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Run.off_add, Nat.zero_add, show 9 * i * 2 = 18 * i by omega]
  refine blk r hp b11_in_code (List.cons_ne_nil _ _) run_b11 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  have hslot := bytesAt_copiesLoads hm1 (r := 1) (B := r.off (2104 + 18 * i)) (sz := 18) rfl
    (o := 0) (by decide) (r' := 0) (o' := 112) (n := 18) (by decide +kernel) he (by
      show BytesAt m.dmem (r.off 0 + BitVec.ofNat 64 112) e
      rw [Run.off_add]
      exact hval)
  have hout := written_two hm1 hwf hpre (n0 := 2104) (by rw [← off_zero']; rfl) rfl (a := 712)
    (n := 10) (by decide) (by omega) (by decide +kernel)
  have hsp : rspOf st.data = r.base := by
    rw [rspOf, hm1.regs .rsp _ rfl]
    show r.off 0 + BitVec.ofInt 64 0 = r.base
    rw [off_add_ofInt 0 (b := 0) (by simp), off_zero']
  have hF1 : r.Frame st.data :=
    Run.Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2 hsp hout
      (fun _ hp ↦ hp.elim (r.inRange_off hpre (by decide)) (r.inRange_off hpre (by omega)))
      (hm1.kept hwf)
  have hK1 := KeepRest.of_change hx hK hout
    (fun o ho hk hp ↦ hp.elim (r.not_inRange_off hpre (by decide) ho (by omega))
      (r.not_inRange_off hpre (by omega) ho (by omega))) (by omega)
  have hE' : BytesAt st.data.dmem (r.off 2104) (E ++ e) :=
    BytesAt.cat hK1.2.2.2.2.2 (BytesAt.of_add_zero hslot) (by rw [hEl])
  have hl : (Env.ofMachine m [(r.off 0, 2104), (r.off (2104 + 18 * i), 18)]).load 0 176 8 =
      BitVec.ofNat 64 i := load0_word hC.1
  have h0 : Run.RegIs st.data .rax (BitVec.ofNat 64 (i + 1)) := by
    unfold Run.RegIs reg
    rw [hm1.regs .rax _ rfl]
    show BinOp.apply .add .W64 ((Env.ofMachine m [(r.off 0, 2104),
      (r.off (2104 + 18 * i), 18)]).load 0 176 8) (BitVec.ofNat 64 1) = _
    rw [hl]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add]
  obtain ⟨f1, f2, f3, f4⟩ := hf
  refine pc_at (a := if i + 1 = 72 then r.pc b48Offset else r.pc b12Offset) ?_
    (cont _ hF1 ⟨hK1.1, hK1.2.1, hK1.2.2.1, hK1.2.2.2.1, hK1.2.2.2.2.1, hE'⟩
      ⟨regIs_same (reg_same hm1 rfl) f1, regIs_same (reg_same hm1 rfl) f2,
        regIs_same (reg_same hm1 rfl) f3, regIs_same (reg_same hm1 rfl) f4⟩ h0)
  rw [pc_cond hpc, labelAt r hp b48_in_code rfl]
  sym_simp
  rw [hl, ← BitVec.ofNat_add, beq_ofNat (by omega) (by omega)]
  by_cases h : i + 1 = 72 <;> simp [h]
  rfl

/-- **`b12`** (and `b13`): chain `i`'s digit `d` to RBX, its value to `112`, `i` to `176`, `9 i`
to `216`; for `d > 2` on to `b11`, else `be32 i` to `172` and on to the steps at `b14`. -/
theorem seg_b12 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 72) {i : Nat} (hi : i < 72) (hE : E.length ≤ 1296)
    {R : MachineState → Prop} {m : MachineData} (hF : r.Frame m) (hK : KeepRest r x E m)
    (hf : Fixed r m) (hax : Run.RegIs m .rax (BitVec.ofNat 64 i))
    (c11 : 2 < (x.getD i 0).toNat → ∀ m', r.Frame m' → KeepRest r x E m' → ChainSp r i m' →
      Fixed r m' → BytesAt m'.dmem (r.off 112) (r.sig.chainValues.getD i []) →
      Eventually (step1 Host.exe) R ⟨m', r.pc b11Offset⟩)
    (c14 : (x.getD i 0).toNat ≤ 2 → ∀ m', Keep r x E i m' → Regs r m' (x.getD i 0).toNat →
      BytesAt m'.dmem (r.off 112) (r.sig.chainValues.getD i []) →
      Eventually (step1 Host.exe) R ⟨m', r.pc b14Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b12Offset⟩ := by
  have hv := length_value r hi
  have hval := value_at hK.1 hi
  generalize r.sig.chainValues.getD i [] = v at hv hval c11 c14
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hrax : (r.env m).regs .rax = BitVec.ofNat 64 i := hax
  have hnine := nine_eval hrax
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (aliases := []) (bounds := [(.reg .rax, 72), (nine, 640)]) trivial trivial
    ⟨by show ((r.env m).regs .rax).toNat < 72; rw [hrax, BitVec.toNat_ofNat]; omega,
      by show (nine.eval (r.env m)).toNat < 640; rw [hnine, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
      trivial⟩ trivial
  refine blk r hp b12_in_code (List.cons_ne_nil _ _) run_b12 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  -- the value
  have hidx : ((Sym.bin .mul .W64 nine (.lit 2)).eval (r.env m)).toNat = 18 * i := by
    show (BinOp.apply .mul .W64 (nine.eval (r.env m)) (BitVec.ofNat 64 2)).toNat = _
    rw [hnine]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have s2 : BytesAt m.dmem (r.off (3984 + 18 * i)) ((v.drop 8).take 8) := by
    have := BytesAt.slice hval 8 8
    rwa [Run.off_add, show 3976 + 18 * i + 8 = 3984 + 18 * i by omega] at this
  have s3 : BytesAt m.dmem (r.off (3992 + 18 * i)) ((v.drop 16).take 2) := by
    have := BytesAt.slice hval 16 2
    rwa [Run.off_add, show 3976 + 18 * i + 16 = 3992 + 18 * i by omega] at this
  have q1 := frame_write_val hm1 (o := 112) (n := 8)
    (v := .loadx 0 3976 (.bin .mul .W64 nine (.lit 2)) 8) (by decide) (by decide +kernel)
  rw [bytes_loadx (by simp [hv]) (by decide) hidx (take_of_bytesAt hval 8)] at q1
  have q2 := frame_write_val hm1 (o := 120) (n := 8)
    (v := .loadx 0 3984 (.bin .mul .W64 nine (.lit 2)) 8) (by decide) (by decide +kernel)
  rw [bytes_loadx (by simp [hv]) (by decide) hidx s2] at q2
  have q3 := frame_write_val hm1 (o := 128) (n := 2)
    (v := .un .trunc .W16 (.un (.zext .W16) .W32 (.loadx 0 3992 (.bin .mul .W64 nine (.lit 2)) 2)))
    (by decide) (by decide +kernel)
  have e3 : (List.range 2).map (byteOf ((Sym.un .trunc .W16 (.un (.zext .W16) .W32
      (.loadx 0 3992 (.bin .mul .W64 nine (.lit 2)) 2))).eval (r.env m))) =
      (List.range 2).map (byteOf ((Sym.loadx 0 3992 (.bin .mul .W64 nine (.lit 2)) 2).eval
        (r.env m))) :=
    List.map_congr_left fun u hu ↦ byteOf_movw _ (List.mem_range.mp hu)
  rw [e3, bytes_loadx (by simp [hv]) (by decide) hidx s3] at q3
  have hcell : BytesAt st.data.dmem (r.off 112) v := by
    rw [split18 _ hv]
    exact BytesAt.cat q1 (BytesAt.cat q2 q3 (by simp [hv])) (by simp [hv])
  -- the spills
  have h176 := frame_write_word hm1 (o := 176) (v := .reg .rax) (w := i.toUInt64) (by decide)
    (by decide +kernel) hrax
  have h216 := frame_write_word hm1 (o := 216) (v := nine) (w := (9 * i).toUInt64) (by decide)
    (by decide +kernel) hnine
  have hF1 := Run.Frame.of_match r hpre hF hm1 hwf rfl (by decide +kernel)
  have hK1 := hK.of_block hpre hx hE hm1 hwf (by decide +kernel)
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have hf1 : Fixed r st.data :=
    ⟨regIs_reg hm1 rfl f1, regIs_reg hm1 rfl f2, regIs_reg hm1 rfl f3, regIs_reg hm1 rfl f4⟩
  -- the digit
  have hdig : BytesAt m.dmem (r.off (2032 + i)) [x.getD i 0] := by
    have := BytesAt.slice hK.2.2.2.2.1 i 1
    rwa [drop_take_one (by omega), Run.off_add] at this
  have hD : (Sym.un (.zext .W8) .W32 (.loadx 0 2032 (.reg .rax) 1)).eval (r.env m) =
      BitVec.ofNat 64 (x.getD i 0).toNat := by
    show UnOp.apply (.zext .W8) .W32 (Env.load _ 0 (2032 + ((r.env m).regs .rax).toNat) 1) = _
    rw [hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), load_one (env := r.env m) (r := 0) (off := 2032 + i) hdig,
      zext8 (x.getD i 0).toNat_lt]
  have hbx : Run.RegIs st.data .rbx (BitVec.ofNat 64 (x.getD i 0).toNat) := by
    unfold Run.RegIs reg
    rw [hm1.regs .rbx _ rfl]
    exact hD
  have hcond : (SBool.and
      (.not (.cmp .ult .W64 (.un (.zext .W8) .W32 (.loadx 0 2032 (.reg .rax) 1)) (.lit 2)))
      (.not (.cmp .eq .W64 (.un (.zext .W8) .W32 (.loadx 0 2032 (.reg .rax) 1)) (.lit 2)))).eval
        (r.env m) = decide (2 < (x.getD i 0).toNat) := by
    show (!(CmpOp.apply .ult .W64 (Sym.eval _ (.un (.zext .W8) .W32 (.loadx 0 2032 (.reg .rax) 1)))
      (BitVec.ofNat 64 2)) && !(CmpOp.apply .eq .W64 (Sym.eval _ (.un (.zext .W8) .W32
        (.loadx 0 2032 (.reg .rax) 1))) (BitVec.ofNat 64 2))) = _
    have hlt := (x.getD i 0).toNat_lt
    rw [hD]
    simp only [CmpOp.apply, low_W64]
    rw [ult_ofNat (by omega) (by decide), beq_ofNat (by omega) (by decide)]
    exact digit_cond _
  have hpc' := pc_cond hpc
  rw [hcond, labelAt r hp b11_in_code rfl] at hpc'
  by_cases hd : 2 < (x.getD i 0).toNat
  · simp only [hd, decide_true, ↓reduceIte] at hpc'
    exact pc_at hpc' (c11 hd _ hF1 hK1 ⟨h176, h216⟩ hf1 hcell)
  · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc'
    refine pc_at (a := r.pc b13Offset) (hpc'.trans rfl) ?_
    -- `b13`: `be32 i` at `172`
    have hwf2 := r.frame_wf hpre hF1.2.2.2 (fun _ ↦ 0) 0
    have hm2 := match_frameS hpre hF1 (ret := 0) (k := []) trivial
    refine blk r hp b13_in_code (List.cons_ne_nil _ _) run_b13 hwf2 (fun _ h ↦ nomatch h) hm2
      fun st2 hm3 hpc2 ↦ ?_
    have h172 := frame_write_val hm3 (o := 172) (n := 4)
      (v := .un .trunc .W32 (.un .bswap .W32 (.load 0 176 8))) (by decide) (by decide +kernel)
    have e172 : (List.range 4).map (byteOf ((Sym.un .trunc .W32 (.un .bswap .W32
        (.load 0 176 8))).eval (r.env st.data))) = be32 i.toUInt32 := by
      show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32
        ((Sym.load 0 176 8).eval (r.env st.data))))) = _
      rw [load_word h176, toBitVec_toUInt64,
        bytes_bswap32 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    rw [e172] at h172
    have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
        (h : BytesAt st.data.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
      r.bytesAt_kept hpre hm3 hwf2 ho h hn
    have hK2 : Keep r x E i st2.data :=
      ⟨Run.Frame.of_match r hpre hF1 hm3 hwf2 rfl (by decide +kernel),
        hK1.of_block hpre hx hE hm3 hwf2 (by decide +kernel),
        ⟨kept (by simp [NativeRustc.length_wordBytes]) h176
          (by rw [NativeRustc.length_wordBytes]; decide +kernel),
        kept (by simp [NativeRustc.length_wordBytes]) h216
          (by rw [NativeRustc.length_wordBytes]; decide +kernel)⟩, h172⟩
    refine pc_at (a := r.pc b14Offset) (hpc2.trans rfl) (c14 (by omega) _ hK2
      ⟨regIs_reg hm3 rfl hbx, regIs_reg hm3 rfl hf1.1, regIs_reg hm3 rfl hf1.2.1,
        regIs_reg hm3 rfl hf1.2.2.1, regIs_reg hm3 rfl hf1.2.2.2⟩
      (kept (by omega) hcell (by rw [hv]; decide +kernel)))

end

end NativeRustcX64.XmssVerifyProof.Chains
