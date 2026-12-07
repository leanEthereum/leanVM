module

public import NativeRustcArm.XmssVerify.Chains.Steps

/-!
# A chain: its head, its steps, its end

`b16` reads chain `i`'s digit `d` (the digits' byte `2640 + i`) and value (the chain values'
bytes `60 + 16 i`) into `3752`; a digit above 2 goes straight to `b15`, otherwise the `3 - d`
steps and `b43` to `b15` (`seg_b16`). `b15` stores the chain's end at `2704 + 16 i` and goes on
with chain `i + 1` or, after chain 63, to `b48` (`seg_b15`). Both blocks index the frame by the
chain: their symbolic states have the indexed bytes as regions of their own; what such a block
changes (`sameOutside_region`) and keeps (`reg_same`, `Keep.of_change`), copies (`copy16_gen`).
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- Chain `i`'s end for the codeword `x`, as `chain_ends` computes it. -/
def chainEnd (r : Run) (x : List UInt8) (i : Nat) : List UInt8 :=
  chain r.pp r.e i (x.getD i 0).toNat (3 - (x.getD i 0).toNat) (r.sig.chainValues.getD i [])

theorem chainEnds_eq (r : Run) (x : List UInt8) :
    chainEnds r.pp r.e x r.sig.chainValues = (List.range 64).map (chainEnd r x) := rfl

theorem length_value (r : Run) {i : Nat} (hi : i < 64) : (r.sig.chainValues.getD i []).length = 16 := by
  have h := SigMemBytes.sigMem_chain r.sigB r.hsig hi
  change ((sigMem r.sig).drop (16 * i)).take 16 = r.sig.chainValues.getD i [] at h
  rw [← h]
  simp only [List.length_take, List.length_drop, length_sigMem']
  omega

theorem length_chainEnd (r : Run) (x : List UInt8) {i : Nat} (hi : i < 64) :
    (chainEnd r x i).length = 16 :=
  length_chain _ _ _ _ _ (length_value r hi)

/-! ## Arithmetic -/

theorem memExt0 (y : BitVec 64) : UnOp.apply (.memExtend ⟨.UXTX, .E0⟩) .W64 y = y := by
  simp [UnOp.apply, BitVec.apply_mem_extend, BitVec.unsigned]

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

theorem shl4 {i : Nat} (hi : i < 2 ^ 59) :
    BitVec.ofNat 64 i <<< 4 = BitVec.ofNat 64 (16 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  congr 1
  omega

theorem drop_take_one {x : List UInt8} {i : Nat} (hi : i < x.length) :
    (x.drop i).take 1 = [x.getD i 0] := by
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem bytesAt_add_zero {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    BytesAt d (a + BitVec.ofNat 64 0) bs := by
  simpa using h

/-- The frame's byte `a` moved by `c`. -/
theorem off_add_ofInt {r : Run} (a : Nat) {c : Int} {b : Nat} (h : (a : Int) + c = b) :
    r.off a + BitVec.ofInt 64 c = r.off b := by
  unfold Run.off
  have ha : BitVec.ofNat 64 a = BitVec.ofInt 64 (a : Int) := by simp
  have hb : BitVec.ofNat 64 b = BitVec.ofInt 64 (b : Int) := by simp
  rw [BitVec.add_assoc, ha, hb, ← BitVec.ofInt_add, h]

/-! ## Blocks off the frame's region -/

section
variable [Labels] {r : Run}

omit [Labels] in
theorem load_one {env : Env} {k off : Nat} {b : UInt8}
    (h : BytesAt env.mem0 (env.base k + BitVec.ofNat 64 off) [b]) :
    env.load k off 1 = BitVec.ofNat 64 b.toNat := by
  rw [Env.load_of_bytesAt (n := 1) rfl h]
  show BitVec.ofInt 64 (0 * 256 + (b.toNat : Int)) = _
  simp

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

/-- A register a block keeps, in the environment of the state it starts from. -/
theorem reg_same {m m' : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {S : SState} (hm : Match (Env.ofMachine m regions vars) S m')
    {y : XReg} (h : S.reg y = some (.reg y)) : m'.regs.getXReg y = m.regs.getXReg y :=
  UInt64.toBitVec_inj.mp (hm.regs y _ h)

theorem regIs_same {m m' : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {S : SState} (hm : Match (Env.ofMachine m regions vars) S m')
    {y : XReg} (h : S.reg y = some (.reg y)) {v : BitVec 64} (hv : Run.RegIs m y v) :
    Run.RegIs m' y v := by
  unfold Run.RegIs at *
  rw [reg_same hm h]
  exact hv

/-- **16 bytes copied** between two regions by two 8-byte loads and stores. -/
theorem copy16_gen {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {k : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[k]? = some (b, sz)) {o : Nat}
    (ho : o + 16 ≤ sz) {k' o' : Nat} (hw1 : covers S.mem k o 8 (.load k' o' 8) = true)
    (hw2 : covers S.mem k (o + 8) 8 (.load k' (o' + 8) 8) = true) {bs : List UInt8}
    (hlen : bs.length = 16) (h : BytesAt env.mem0 (env.base k' + BitVec.ofNat 64 o') bs) :
    BytesAt m'.dmem (b + BitVec.ofNat 64 o) bs := by
  rw [← List.take_append_drop 8 bs]
  have h1 := bytesAt_write_load hm hb (by omega) hw1 (bs := bs.take 8) (by simp [hlen])
    (by decide) (by simpa using BytesAt.slice h 0 8)
  have h2 := bytesAt_write_load hm hb (by omega) hw2 (bs := bs.drop 8) (by simp [hlen])
    (by decide) (by
      have := BytesAt.slice h 8 8
      rwa [addr_add_add, List.take_of_length_le (by simp [hlen])] at this)
  refine BytesAt.append h1 ?_
  rw [List.length_take, Nat.min_eq_left (by omega), addr_add_add]
  exact h2

/-- **A change of the frame's bytes `a .. a + n`** keeps what the chains keep, where they miss
the kept bytes (scratch, or past the ends so far). -/
theorem Keep.of_change (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 64)
    (hE : E.length ≤ 1024) {m m' : MachineData} (hK : Keep r x E m) {a n : Nat}
    (ha : a + n ≤ 4688) (hd : Scratch a n ∨ 2704 + E.length ≤ a)
    (hsp : m'.regs.SP.toBitVec = r.base) (h29 : Run.RegIs m' .X29 (r.off 4688))
    (h19 : m'.regs.getXReg .X19 = m.regs.getXReg .X19)
    (h23 : m'.regs.getXReg .X23 = m.regs.getXReg .X23)
    (h25 : m'.regs.getXReg .X25 = m.regs.getXReg .X25)
    (h28 : m'.regs.getXReg .X28 = m.regs.getXReg .X28)
    (hout : SameOutside m.dmem m'.dmem (InRange (r.off a) n)) (hk : Kept m.dmem m'.dmem) :
    Keep r x E m' := by
  obtain ⟨hF, ⟨i1, i2⟩, w0, w8, hxa, hEa, g19, g23, g25, g28⟩ := hK
  unfold Scratch at hd
  have hkb : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 1616 ∨
      (2640 ≤ o ∧ o + bs.length ≤ 2704 + E.length) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs := fun ho h ↦
    bytesAt_of_sameOutside h hout fun i hi hp ↦ by
      rw [r.off_add] at hp
      exact r.not_inRange_off hpre (by omega) (by omega) (by omega) hp
  have hreg : ∀ {y : XReg} {v : BitVec 64}, m'.regs.getXReg y = m.regs.getXReg y →
      Run.RegIs m y v → Run.RegIs m' y v := fun he h ↦ by
    unfold Run.RegIs at *
    rw [he]
    exact h
  refine ⟨hF.of_block hsp h29 hout (fun _ hp ↦ r.inRange_off hpre ha hp) hk,
    ⟨hkb ?_ i1, hkb ?_ i2⟩, hkb ?_ w0, hkb ?_ w8, hkb ?_ hxa, hkb ?_ hEa, hreg h19 g19,
    hreg h23 g23, hreg h25 g25, hreg h28 g28⟩ <;>
    (try simp only [length_pkB, length_sigMem', NativeRustc.length_wordBytes, hx]) <;> omega

omit [Labels] in
/-- The ends so far, appended to. -/
theorem Keep.extend {x E e : List UInt8} {m : MachineData} (hK : Keep r x E m)
    (h : BytesAt m.dmem (r.off 2704) (E ++ e)) : Keep r x (E ++ e) m :=
  ⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.1, h, hK.2.2.2.2.2.2⟩

/-- The frame's bytes `a .. a + n` and `a' .. a' + n'`, apart, as regions. -/
theorem apart_regions (hpre : r.Pre) {a n a' n' : Nat} (ha : a + n ≤ 4784)
    (ha' : a' + n' ≤ 4784) (h : a + n ≤ a' ∨ a' + n' ≤ a) :
    (fun e e' : BitVec 64 × Nat ↦ Apart e.1 e.2 e'.1 e'.2) (r.off a, n) (r.off a', n') :=
  r.apart_off hpre ha ha' h

end

variable [NativeRustcArm.Host] {r : Run}

/-- **`b43`**: back to `b15`. -/
theorem seg_b43 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 64) (hE : E.length ≤ 1024) {i : Nat} {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (h27 : Run.RegIs m .X27 (BitVec.ofNat 64 i))
    (h26 : Run.RegIs m .X26 (r.off 16)) {e : List UInt8} (he : e.length = 16)
    (hcell : BytesAt m.dmem (r.off 3752) e)
    (cont : ∀ m', Keep r x E m' → Run.RegIs m' .X27 (BitVec.ofNat 64 i) →
      Run.RegIs m' .X26 (r.off 16) → BytesAt m'.dmem (r.off 3752) e →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m', r.pc b15Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b43Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := []) trivial
  refine blk r hp b43_in_code (List.cons_ne_nil _ _) run_b43 hwf hm fun st hm1 hpc ↦ ?_
  exact pc_at (hpc.trans (labelAt r hp b15_in_code rfl))
    (cont _ (Keep.of_block hpre hx hE hK hm1 hwf (by decide +kernel)) (regIs_reg hm1 rfl h27)
      (regIs_reg hm1 rfl h26) (r.bytesAt_kept hpre hm1 hwf (by omega) hcell
        (by rw [he]; decide +kernel)))

/-- **`b15`**: chain `i`'s end stored after the ends so far; on to chain `i + 1`, or `b48`
after chain 63. -/
theorem seg_b15 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 64) {i : Nat} (hi : i < 64) (hEl : E.length = 16 * i) {e : List UInt8}
    (he : e.length = 16) {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m)
    (h27 : Run.RegIs m .X27 (BitVec.ofNat 64 i)) (h26 : Run.RegIs m .X26 (r.off 16))
    (hcell : BytesAt m.dmem (r.off 3752) e)
    (cont : ∀ m', Keep r x (E ++ e) m' → Run.RegIs m' .X27 (BitVec.ofNat 64 (i + 1)) →
      Run.RegIs m' .X10 (r.off 2640) → Run.RegIs m' .X26 (r.off 16) →
      Eventually (step1 NativeRustcArm.Host.exe) R
        ⟨m', if i + 1 = 64 then r.pc b48Offset else r.pc b16Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b15Offset⟩ := by
  have hF := hK.1
  let regs : List (BitVec 64 × Nat) := [(r.off 3744, 32), (r.off (2704 + 16 * i), 16)]
  obtain ⟨m0, w0⟩ := r.frame_mapped hpre hF (a := 3744) (n := 32) (by decide)
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF (a := 2704 + 16 * i) (n := 16) (by omega)
  have hwf : (Env.ofMachine m regs).WF :=
    Env.wf_of ⟨⟨m0, w0⟩, ⟨m1, w1⟩, trivial⟩
      (List.Pairwise.cons (fun e he ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          subst he
          exact apart_regions hpre (by decide) (by omega) (by omega))
        (List.Pairwise.cons (fun _ h ↦ nomatch h) List.Pairwise.nil))
  have hm : Match (Env.ofMachine m regs) s15 m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, rfl, fun h ↦ Bool.noConfusion h, trivial⟩ ?_
      trivial trivial trivial ⟨?_, trivial⟩
    · rw [r.off_toNat hpre (by decide)]
      have := r.base_aligned hpre
      omega
    · show m.regs.SP.toBitVec = r.off 3744 + BitVec.ofInt 64 (-3744)
      rw [off_add_ofInt 3744 (b := 0) (by omega), Run.off_zero]
      exact hF.1
    · show BinOp.apply .add .W64 (r.off 3744 + BitVec.ofInt 64 (-1040))
        (UnOp.apply (.shift .LSL 4) .W64 (m.regs.getXReg .X27).toBitVec) =
          r.off (2704 + 16 * i) + BitVec.ofInt 64 0
      rw [h27]
      sym_simp
      rw [shl4 (by omega), off_add_ofInt 3744 (b := 2704) (by omega), r.off_add,
        off_add_ofInt _ (b := 2704 + 16 * i) (by simp)]
  refine blk r hp b15_in_code (List.cons_ne_nil _ _) run_b15 hwf hm fun st hm1 hpc ↦ ?_
  have hslot := copy16_gen hm1 (k := 1) (b := r.off (2704 + 16 * i)) rfl (o := 0) (by decide)
    (k' := 0) (o' := 8) (by decide +kernel) (by decide +kernel) he
    (show BytesAt m.dmem (r.off 3744 + BitVec.ofNat 64 8) e by rw [r.off_add]; exact hcell)
  have hsp : st.data.regs.SP.toBitVec = r.base := by
    rw [hm1.sp]
    show r.off 3744 + BitVec.ofInt 64 (-3744) = r.base
    rw [off_add_ofInt 3744 (b := 0) (by omega), Run.off_zero]
  have h29 : Run.RegIs st.data .X29 (r.off 4688) := regIs_same hm1 rfl hF.2.1
  have hK1 := Keep.of_change hpre hx (by omega) hK (a := 2704 + 16 * i) (n := 16) (by omega)
    (Or.inr (by omega)) hsp h29 (reg_same hm1 rfl) (reg_same hm1 rfl) (reg_same hm1 rfl)
    (reg_same hm1 rfl) (sameOutside_region hm1 hwf (k := 1) rfl (by decide +kernel))
    (hm1.kept hwf)
  have hE' : BytesAt st.data.dmem (r.off 2704) (E ++ e) :=
    BytesAt.cat hK1.2.2.2.2.2.1 (by simpa using hslot) (by rw [hEl])
  have h27' : Run.RegIs st.data .X27 (BitVec.ofNat 64 (i + 1)) := by
    unfold Run.RegIs
    rw [hm1.regs .X27 _ rfl]
    show BinOp.apply .add .W64 (m.regs.getXReg .X27).toBitVec (BitVec.ofNat 64 1) = _
    rw [h27]
    sym_simp
    rw [BitVec.ofNat_add]
  have h10 : Run.RegIs st.data .X10 (r.off 2640) := by
    unfold Run.RegIs
    rw [hm1.regs .X10 _ rfl]
    exact off_add_ofInt 3744 (by omega)
  refine pc_at ?_ (cont _ (hK1.extend hE') h27' h10 (regIs_same hm1 rfl h26))
  rw [pc_cond hpc, labelAt r hp b48_in_code rfl]
  have h27e : (Env.ofMachine m regs).regs .X27 = BitVec.ofNat 64 i := h27
  sym_simp
  rw [h27e]
  rw [← BitVec.ofNat_add, beq_ofNat (by omega) (by omega)]
  by_cases h : i + 1 = 64 <;> simp [h]
  rfl

/-- **`b16`**: chain `i`'s digit and value; then its steps and `b15`. -/
theorem seg_b16 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) {i : Nat} (hi : i < 64) (hEl : E.length = 16 * i)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m)
    (h27 : Run.RegIs m .X27 (BitVec.ofNat 64 i)) (h10 : Run.RegIs m .X10 (r.off 2640))
    (h26 : Run.RegIs m .X26 (r.off 16))
    (cont : ∀ m', Keep r x E m' → Run.RegIs m' .X27 (BitVec.ofNat 64 i) →
      Run.RegIs m' .X26 (r.off 16) → BytesAt m'.dmem (r.off 3752) (chainEnd r x i) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m', r.pc b15Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b16Offset⟩ := by
  have hF := hK.1
  have hE : E.length ≤ 1024 := by omega
  have hv := length_value r hi
  have hval : BytesAt m.dmem (r.off (60 + 16 * i)) (r.sig.chainValues.getD i []) := by
    have := BytesAt.slice hK.2.1.2 (16 * i) 16
    have h := SigMemBytes.sigMem_chain r.sigB r.hsig hi
    change ((sigMem r.sig).drop (16 * i)).take 16 = r.sig.chainValues.getD i [] at h
    rwa [r.off_add, h] at this
  have hdig : BytesAt m.dmem (r.off 2640 + BitVec.ofNat 64 i) [x.getD i 0] := by
    have := BytesAt.slice hK.2.2.2.2.1 i 1
    rwa [drop_take_one (by omega)] at this
  let regs : List (BitVec 64 × Nat) :=
    [(r.off 2640, 64), (r.off (60 + 16 * i), 16), (r.off 3752, 16)]
  obtain ⟨m0, w0⟩ := r.frame_mapped hpre hF (a := 2640) (n := 64) (by decide)
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF (a := 60 + 16 * i) (n := 16) (by omega)
  obtain ⟨m2, w2⟩ := r.frame_mapped hpre hF (a := 3752) (n := 16) (by decide)
  have hwf : (Env.ofMachine m regs).WF :=
    Env.wf_of ⟨⟨m0, w0⟩, ⟨m1, w1⟩, ⟨m2, w2⟩, trivial⟩
      (List.Pairwise.cons (fun e he ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact apart_regions hpre (by decide) (by omega) (by omega)
          · exact apart_regions hpre (by decide) (by decide) (by omega))
        (List.Pairwise.cons (fun e he ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            subst he
            exact apart_regions hpre (by omega) (by decide) (by omega))
          (List.Pairwise.cons (fun _ h ↦ nomatch h) List.Pairwise.nil)))
  have hm : Match (Env.ofMachine m regs) s16 m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, rfl, fun h ↦ Bool.noConfusion h, rfl,
      fun h ↦ Bool.noConfusion h, trivial⟩ ?_ ⟨?_, trivial⟩ trivial ⟨?_, trivial⟩
      ⟨?_, ?_, ?_, trivial⟩
    · rw [r.off_toNat hpre (by decide)]
      have := r.base_aligned hpre
      omega
    · show m.regs.SP.toBitVec = r.off 2640 + BitVec.ofInt 64 (-2640)
      rw [off_add_ofInt 2640 (b := 0) (by omega), Run.off_zero]
      exact hF.1
    · show (m.regs.getXReg .X10).toBitVec = r.off 2640 + BitVec.ofInt 64 0
      rw [off_add_ofInt 2640 (b := 2640) (by omega)]
      exact h10
    · show (m.regs.getXReg .X27).toBitVec.toNat < 64
      rw [h27, BitVec.toNat_ofNat]
      omega
    · show BinOp.apply .add .W64 (r.off 2640 + BitVec.ofInt 64 (-2580))
        (UnOp.apply (.shift .LSL 4) .W64 (m.regs.getXReg .X27).toBitVec) =
          r.off (60 + 16 * i) + BitVec.ofInt 64 0
      rw [h27]
      sym_simp
      rw [shl4 (by omega), off_add_ofInt 2640 (b := 60) (by omega), r.off_add,
        off_add_ofInt _ (b := 60 + 16 * i) (by simp)]
    · show r.off 2640 + BitVec.ofInt 64 1112 = r.off 3752 + BitVec.ofInt 64 0
      rw [off_add_ofInt 2640 (b := 3752) (by omega), off_add_ofInt 3752 (b := 3752) (by omega)]
    · show r.off 2640 + BitVec.ofInt 64 1120 = r.off 3752 + BitVec.ofInt 64 8
      rw [off_add_ofInt 2640 (b := 3760) (by omega), off_add_ofInt 3752 (b := 3760) (by omega)]
  refine blk r hp b16_in_code (List.cons_ne_nil _ _) run_b16 hwf hm fun st hm1 hpc ↦ ?_
  have hD : (Sym.loadx 0 0 (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X27)) 1).eval
      (Env.ofMachine m regs) = BitVec.ofNat 64 (x.getD i 0).toNat := by
    show Env.load _ 0 (0 + (UnOp.apply (.memExtend ⟨.UXTX, .E0⟩) .W64
      (m.regs.getXReg .X27).toBitVec).toNat) 1 = _
    rw [memExt0, h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
    exact load_one hdig
  have h24 : Run.RegIs st.data .X24 (BitVec.ofNat 64 (x.getD i 0).toNat) := by
    unfold Run.RegIs
    rw [hm1.regs .X24 _ rfl]
    exact hD
  have hsp : st.data.regs.SP.toBitVec = r.base := by
    rw [hm1.sp]
    show r.off 2640 + BitVec.ofInt 64 (-2640) = r.base
    rw [off_add_ofInt 2640 (b := 0) (by omega), Run.off_zero]
  have h29 : Run.RegIs st.data .X29 (r.off 4688) := regIs_same hm1 rfl hF.2.1
  have hK1 := Keep.of_change hpre hx hE hK (a := 3752) (n := 16) (by decide)
    (Or.inl (by unfold Scratch; omega)) hsp h29 (reg_same hm1 rfl) (reg_same hm1 rfl)
    (reg_same hm1 rfl) (reg_same hm1 rfl)
    (sameOutside_region hm1 hwf (k := 2) rfl (by decide +kernel)) (hm1.kept hwf)
  have hcell : BytesAt st.data.dmem (r.off 3752) (r.sig.chainValues.getD i []) := by
    have := copy16_gen hm1 (k := 2) (b := r.off 3752) rfl (o := 0) (by decide) (k' := 1)
      (o' := 0) (by decide +kernel) (by decide +kernel) hv (bytesAt_add_zero hval)
    simpa using this
  have h27' := regIs_same hm1 rfl h27
  have h26' := regIs_same hm1 rfl h26
  have hcond : (SBool.and
      (.not (.cmp .ult .W64 (.loadx 0 0 (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X27)) 1)
        (.lit 2)))
      (.not (.cmp .eq .W64 (.loadx 0 0 (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X27)) 1)
        (.lit 2)))).eval (Env.ofMachine m regs) =
      decide (2 < (x.getD i 0).toNat) := by
    show (!(CmpOp.apply .ult .W64 (Sym.eval _ (.loadx 0 0 (.un (.memExtend ⟨.UXTX, .E0⟩) .W64
      (.reg .X27)) 1)) (BitVec.ofNat 64 2)) && !(CmpOp.apply .eq .W64 (Sym.eval _ (.loadx 0 0
      (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X27)) 1)) (BitVec.ofNat 64 2))) = _
    have hlt := (x.getD i 0).toNat_lt
    rw [hD]
    simp only [CmpOp.apply, low_W64]
    rw [ult_ofNat (by omega) (by decide), beq_ofNat (by omega) (by decide)]
    exact digit_cond _
  have hpc' : st.pc = if decide (2 < (x.getD i 0).toNat) = true then Labels.label label_6
      else r.pc (b16Offset + b16.length) := by
    rw [← hcond]
    exact pc_cond hpc
  by_cases hd : (x.getD i 0).toNat ≤ 2
  · have hp' : st.pc = r.pc b17Offset := by
      rw [hpc']
      split
      next h =>
        simp only [decide_eq_true_eq] at h
        omega
      next => rfl
    refine pc_at hp' (steps hp hc hpre hx hE (2 - (x.getD i 0).toNat) (x.getD i 0).toNat
      (by omega) hv hK1 ⟨h24, h27'⟩ h26' hcell fun m' g1 g2 g3 g4 ↦ ?_)
    refine seg_b43 hp hpre hx hE g1 g2.2 g3 (length_chain _ _ _ _ _ hv) g4
      fun m'' f1 f2 f3 f4 ↦ cont m'' f1 f2 f3 ?_
    unfold chainEnd
    rw [show 3 - (x.getD i 0).toNat = 2 - (x.getD i 0).toNat + 1 by omega]
    exact f4
  · have hp' : st.pc = r.pc b15Offset := by
      rw [hpc']
      split
      next => exact labelAt r hp b15_in_code rfl
      next h =>
        simp only [decide_eq_true_eq] at h
        omega
    refine pc_at hp' (cont _ hK1 h27' h26' ?_)
    unfold chainEnd
    rw [show 3 - (x.getD i 0).toNat = 0 by omega]
    exact hcell

end

end NativeRustcArm.XmssVerifyProof.Chains
