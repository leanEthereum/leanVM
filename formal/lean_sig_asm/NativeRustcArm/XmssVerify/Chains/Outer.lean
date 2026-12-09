module

public import NativeRustcArm.XmssVerify.Chains.Steps

/-!
# A chain: its head, its steps, its end

`b10` reads chain `i`'s digit `d` (the digits' byte `3256 + i`) and value (the chain values'
bytes `640 + 18 i`) into `5000`; a digit above 2 goes straight to `b9`, otherwise `b11` stores
the chain's index big-endian at `16` and the `3 - d` steps and `b38` follow (`seg_b10`, `seg_b11`).
`b9` stores the chain's end at `3328 + 18 i` and goes on with chain `i + 1` or, after chain 71, to
`b41` (`seg_b9`). Both blocks index the frame by the chain: their symbolic states have the indexed
bytes as regions of their own (`Exec`), their pointers `X27 * 18` plus a base (`madd_off`).
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- Chain `i`'s end for the codeword `x`, as `chainEnds` computes it. -/
def chainEnd (r : Run) (x : List UInt8) (i : Nat) : List UInt8 :=
  chain r.pp r.e i (x.getD i 0).toNat (3 - (x.getD i 0).toNat) (r.sig.chainValues.getD i [])

theorem chainEnds_eq (r : Run) (x : List UInt8) :
    chainEnds r.pp r.e x r.sig.chainValues = (List.range 72).map (chainEnd r x) := rfl

/-- Chain value `i` of the parsed signature: the bytes `576 + 18 i` of `sigMem`. -/
theorem sigMem_value (r : Run) {i : Nat} (hi : i < 72) :
    ((sigMem r.sig).drop (576 + 18 * i)).take 18 = r.sig.chainValues.getD i [] :=
  SigMemBytes.sigMem_chain r.sigB r.hsig hi

theorem length_value (r : Run) {i : Nat} (hi : i < 72) :
    (r.sig.chainValues.getD i []).length = 18 := by
  rw [← sigMem_value r hi]
  simp only [List.length_take, List.length_drop, length_sigMem']
  omega

theorem length_chainEnd (r : Run) (x : List UInt8) {i : Nat} (hi : i < 72) :
    (chainEnd r x i).length = 18 :=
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

/-- **Chain `i`'s 18 bytes from the frame's byte `a`**: `i * 18 + (base + a)`. -/
theorem madd_off (r : Run) (a i : Nat) :
    BitVec.ofNat 64 i * BitVec.ofNat 64 18 + r.off a = r.off (a + 18 * i) + BitVec.ofInt 64 0 := by
  unfold Run.off
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.ofInt_ofNat,
    Nat.add_mod_mod, Nat.mod_add_mod]
  omega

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

/-- The frame's bytes `a .. a + n` and `a' .. a' + n'`, apart, as regions. -/
theorem apart_regions (hpre : r.Pre) {a n a' n' : Nat} (ha : a + n ≤ 5664)
    (ha' : a' + n' ≤ 5664) (h : a + n ≤ a' ∨ a' + n' ≤ a) :
    (fun e e' : BitVec 64 × Nat ↦ Apart e.1 e.2 e'.1 e'.2) (r.off a, n) (r.off a', n') :=
  r.apart_off hpre ha ha' h

/-- The frame's byte `4992` is 16-byte aligned. -/
theorem aligned_4992 (hpre : r.Pre) : (r.off 4992).toNat % 16 = 0 := by
  rw [r.off_toNat hpre (by decide)]
  have := r.base_aligned hpre
  omega

omit [Labels] in
theorem sp_4992 {m : MachineData} (hF : r.Frame m) :
    m.regs.SP.toBitVec = r.off 4992 + BitVec.ofInt 64 (-4992) := by
  rw [off_add_ofInt 4992 (b := 0) (by omega), Run.off_zero]
  exact hF.1

end

variable [NativeRustcArm.Host] {r : Run}

/-- **`b9`**: chain `i`'s end stored after the ends so far; on to chain `i + 1`, or `b41` after
chain 71. -/
theorem seg_b9 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 72) {i : Nat} (hi : i < 72) (hEl : E.length = 18 * i) {e : List UInt8}
    (he : e.length = 18) {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m)
    (h27 : Run.RegIs m .X27 (BitVec.ofNat 64 i)) (h28 : Run.RegIs m .X28 (r.off 3256))
    (hcell : BytesAt m.dmem (r.off 5000) e)
    (cont : ∀ m', Keep r x (E ++ e) m' → Run.RegIs m' .X27 (BitVec.ofNat 64 (i + 1)) →
      Run.RegIs m' .X10 (r.off 3256) → Run.RegIs m' .X12 (BitVec.ofNat 64 18) →
      Run.RegIs m' .X28 (r.off 3256) →
      Eventually (step1 NativeRustcArm.Host.exe) R
        ⟨m', if i + 1 = 72 then r.pc b41Offset else r.pc b10Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b9Offset⟩ := by
  have hF := hK.frame
  let regs : List (BitVec 64 × Nat) :=
    [(r.off 4992, 32), (r.off 1960, 18), (r.off (3328 + 18 * i), 18)]
  obtain ⟨m0, w0⟩ := r.frame_mapped hpre hF (a := 4992) (n := 32) (by decide)
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF (a := 1960) (n := 18) (by decide)
  obtain ⟨m2, w2⟩ := r.frame_mapped hpre hF (a := 3328 + 18 * i) (n := 18) (by omega)
  have hwf : (Env.ofMachine m regs).WF :=
    Env.wf_of ⟨⟨m0, w0⟩, ⟨m1, w1⟩, ⟨m2, w2⟩, trivial⟩
      (List.Pairwise.cons (fun e he ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact apart_regions hpre (by decide) (by decide) (by omega)
          · exact apart_regions hpre (by decide) (by omega) (by omega))
        (List.Pairwise.cons (fun e he ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            subst he
            exact apart_regions hpre (by decide) (by omega) (by omega))
          (List.Pairwise.cons (fun _ h ↦ nomatch h) List.Pairwise.nil)))
  have hm : Match (Env.ofMachine m regs) s9 m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ aligned_4992 hpre, rfl, fun h ↦ Bool.noConfusion h,
      rfl, fun h ↦ Bool.noConfusion h, trivial⟩ (sp_4992 hF) trivial trivial trivial
      ⟨?_, ?_, ?_, ?_, trivial⟩
    · show r.off 4992 + BitVec.ofInt 64 (-3032) = r.off 1960 + BitVec.ofInt 64 0
      rw [off_add_ofInt 4992 (b := 1960) (by omega), off_add_ofInt 1960 (b := 1960) (by omega)]
    · show r.off 4992 + BitVec.ofInt 64 (-3024) = r.off 1960 + BitVec.ofInt 64 8
      rw [off_add_ofInt 4992 (b := 1968) (by omega), off_add_ofInt 1960 (b := 1968) (by omega)]
    · show r.off 4992 + BitVec.ofInt 64 (-3016) = r.off 1960 + BitVec.ofInt 64 16
      rw [off_add_ofInt 4992 (b := 1976) (by omega), off_add_ofInt 1960 (b := 1976) (by omega)]
    · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (m.regs.getXReg .X27).toBitVec
        (BitVec.ofNat 64 18)) (r.off 4992 + BitVec.ofInt 64 (-1664)) =
          r.off (3328 + 18 * i) + BitVec.ofInt 64 0
      rw [h27, off_add_ofInt 4992 (b := 3328) (by omega)]
      sym_simp
      exact madd_off r 3328 i
  refine blk r hp b9_in_code (List.cons_ne_nil _ _) run_b9 hwf hm fun st hm1 hpc ↦ ?_
  have hslot := copy18 hm1 (k := 2) (b := r.off (3328 + 18 * i)) rfl (o := 0) (by decide)
    (k' := 0) (o' := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) he
    (show BytesAt m.dmem (r.off 4992 + BitVec.ofNat 64 8) e by rw [r.off_add]; exact hcell)
  have hsp : st.data.regs.SP.toBitVec = r.base := by
    rw [hm1.sp]
    show r.off 4992 + BitVec.ofInt 64 (-4992) = r.base
    rw [off_add_ofInt 4992 (b := 0) (by omega), Run.off_zero]
  have hK1 := Keep.of_writes hpre hx (by omega) hK (a := 1960) (n := 18) (a' := 3328 + 18 * i)
    (n' := 18) (Or.inl (by unfold Scratch; omega)) (Or.inr ⟨by omega, by omega⟩) hsp
    (regIs_same hm1 rfl hF.2.1) (reg_same hm1 rfl) (reg_same hm1 rfl) (reg_same hm1 rfl)
    (reg_same hm1 rfl) (sameOutside_regions hm1 hwf (k := 1) (k' := 2) rfl rfl (by decide +kernel))
    (hm1.kept hwf)
  have hE' : BytesAt st.data.dmem (r.off 3328) (E ++ e) :=
    BytesAt.cat hK1.ends (by simpa using hslot) (by rw [hEl])
  have h27' : Run.RegIs st.data .X27 (BitVec.ofNat 64 (i + 1)) := by
    unfold Run.RegIs
    rw [hm1.regs .X27 _ rfl]
    show BinOp.apply .add .W64 (m.regs.getXReg .X27).toBitVec (BitVec.ofNat 64 1) = _
    rw [h27]
    sym_simp
    rw [BitVec.ofNat_add]
  have h10 : Run.RegIs st.data .X10 (r.off 3256) := by
    unfold Run.RegIs
    rw [hm1.regs .X10 _ rfl]
    exact off_add_ofInt 4992 (by omega)
  refine pc_at ?_ (cont _ (hK1.extend hE') h27' h10 (regIs_lit hm1 rfl) (regIs_same hm1 rfl h28))
  rw [pc_cond hpc, labelAt r hp b41_in_code rfl]
  have h27e : (Env.ofMachine m regs).regs .X27 = BitVec.ofNat 64 i := h27
  sym_simp
  rw [h27e, ← BitVec.ofNat_add, beq_ofNat (by omega) (by omega)]
  by_cases h : i + 1 = 72 <;> simp [h]
  rfl

/-- **`b11`**: the chain's index big-endian at `16`; then the steps at `b12`. -/
theorem seg_b11 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 72) (hE : E.length ≤ 1296) {d i : Nat} (hi : i < 72) {v : List UInt8}
    (hv : v.length = 18) {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 d)) (h27 : Run.RegIs m .X27 (BitVec.ofNat 64 i))
    (h28 : Run.RegIs m .X28 (r.off 3256)) (hval : BytesAt m.dmem (r.off 5000) v)
    (cont : ∀ m', Keep r x E m' → Pos r m' d i → Run.RegIs m' .X28 (r.off 3256) →
      BytesAt m'.dmem (r.off 5000) v →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m', r.pc b12Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b11Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := []) trivial
  refine blk r hp b11_in_code (List.cons_ne_nil _ _) run_b11 hwf hm fun st hm' hpc ↦ ?_
  have hidx := frame_write_val hm' (o := 16) (n := 4) (v := .un .rev .W32 (.reg .X27)) (by decide)
    (by decide +kernel)
  have h27e : (r.env m).regs .X27 = BitVec.ofNat 64 i := h27
  rw [show Sym.eval (r.env m) (.un .rev .W32 (.reg .X27)) =
      UnOp.apply .rev .W32 ((r.env m).regs .X27) from rfl, h27e, rev_bytes, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at hidx
  exact pc_at (a := r.pc b12Offset) hpc
    (cont _ (Keep.of_block hpre hx hE hK hm' hwf (by decide +kernel))
      ⟨regIs_reg hm' rfl h25, regIs_reg hm' rfl h27, hidx⟩ (regIs_reg hm' rfl h28)
      (r.bytesAt_kept hpre hm' hwf (by omega) hval (by rw [hv]; decide +kernel)))

/-- **`b10`**: chain `i`'s digit and value; then its steps and `b9`. -/
theorem seg_b10 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) {i : Nat} (hi : i < 72) (hEl : E.length = 18 * i)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m)
    (h27 : Run.RegIs m .X27 (BitVec.ofNat 64 i)) (h10 : Run.RegIs m .X10 (r.off 3256))
    (h12 : Run.RegIs m .X12 (BitVec.ofNat 64 18)) (h28 : Run.RegIs m .X28 (r.off 3256))
    (cont : ∀ m', Keep r x E m' → Run.RegIs m' .X27 (BitVec.ofNat 64 i) →
      Run.RegIs m' .X28 (r.off 3256) → BytesAt m'.dmem (r.off 5000) (chainEnd r x i) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m', r.pc b9Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b10Offset⟩ := by
  have hF := hK.frame
  have hE : E.length ≤ 1296 := by omega
  have hv := length_value r hi
  have hval : BytesAt m.dmem (r.off (640 + 18 * i)) (r.sig.chainValues.getD i []) := by
    have := BytesAt.slice hK.inputs.2 (576 + 18 * i) 18
    rwa [r.off_add, show 64 + (576 + 18 * i) = 640 + 18 * i by omega, sigMem_value r hi] at this
  have hdig : BytesAt m.dmem (r.off 3256 + BitVec.ofNat 64 i) [x.getD i 0] := by
    have := BytesAt.slice hK.digits i 1
    rwa [drop_take_one (by omega)] at this
  let regs : List (BitVec 64 × Nat) :=
    [(r.off 4992, 32), (r.off 8, 8), (r.off 3256, 72), (r.off (640 + 18 * i), 18)]
  obtain ⟨m0, w0⟩ := r.frame_mapped hpre hF (a := 4992) (n := 32) (by decide)
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF (a := 8) (n := 8) (by decide)
  obtain ⟨m2, w2⟩ := r.frame_mapped hpre hF (a := 3256) (n := 72) (by decide)
  obtain ⟨m3, w3⟩ := r.frame_mapped hpre hF (a := 640 + 18 * i) (n := 18) (by omega)
  have hwf : (Env.ofMachine m regs).WF :=
    Env.wf_of ⟨⟨m0, w0⟩, ⟨m1, w1⟩, ⟨m2, w2⟩, ⟨m3, w3⟩, trivial⟩
      (List.Pairwise.cons (fun e he ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact apart_regions hpre (by decide) (by decide) (by omega)
          · exact apart_regions hpre (by decide) (by decide) (by omega)
          · exact apart_regions hpre (by decide) (by omega) (by omega))
        (List.Pairwise.cons (fun e he ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact apart_regions hpre (by decide) (by decide) (by omega)
            · exact apart_regions hpre (by decide) (by omega) (by omega))
          (List.Pairwise.cons (fun e he ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              subst he
              exact apart_regions hpre (by decide) (by omega) (by omega))
            (List.Pairwise.cons (fun _ h ↦ nomatch h) List.Pairwise.nil))))
  have hload : (Env.ofMachine m regs).load 1 0 8 = r.off 640 := by
    rw [Env.load_of_bytesAt (length_wordBytes _) (show BytesAt (Env.ofMachine m regs).mem0
        ((Env.ofMachine m regs).base 1 + BitVec.ofNat 64 0) (wordBytes (r.addr 640)) from
        bytesAt_add_zero hK.w8),
      ofInt_ofBytes_wordBytes]
    rfl
  have hm : Match (Env.ofMachine m regs) s10 m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ aligned_4992 hpre, rfl, fun h ↦ Bool.noConfusion h,
      rfl, fun h ↦ Bool.noConfusion h, rfl, fun h ↦ Bool.noConfusion h, trivial⟩ (sp_4992 hF)
      ⟨?_, h12, trivial⟩ trivial ⟨?_, trivial⟩ ⟨?_, ?_, trivial⟩
    · show (m.regs.getXReg .X10).toBitVec = r.off 3256 + BitVec.ofInt 64 0
      rw [off_add_ofInt 3256 (b := 3256) (by omega)]
      exact h10
    · show (m.regs.getXReg .X27).toBitVec.toNat < 72
      rw [h27, BitVec.toNat_ofNat]
      omega
    · show r.off 4992 + BitVec.ofInt 64 (-4984) = r.off 8 + BitVec.ofInt 64 0
      rw [off_add_ofInt 4992 (b := 8) (by omega), off_add_ofInt 8 (b := 8) (by omega)]
    · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (m.regs.getXReg .X27).toBitVec
        (BitVec.ofNat 64 18)) ((Env.ofMachine m regs).load 1 0 8) =
          r.off (640 + 18 * i) + BitVec.ofInt 64 0
      rw [h27, hload]
      sym_simp
      exact madd_off r 640 i
  refine blk r hp b10_in_code (List.cons_ne_nil _ _) run_b10 hwf hm fun st hm1 hpc ↦ ?_
  have hD : (Sym.loadx 2 0 (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X27)) 1).eval
      (Env.ofMachine m regs) = BitVec.ofNat 64 (x.getD i 0).toNat := by
    show Env.load _ 2 (0 + (UnOp.apply (.memExtend ⟨.UXTX, .E0⟩) .W64
      (m.regs.getXReg .X27).toBitVec).toNat) 1 = _
    rw [memExt0, h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
    exact load_one hdig
  have h25 : Run.RegIs st.data .X25 (BitVec.ofNat 64 (x.getD i 0).toNat) := by
    unfold Run.RegIs
    rw [hm1.regs .X25 _ rfl]
    exact hD
  have hsp : st.data.regs.SP.toBitVec = r.base := by
    rw [hm1.sp]
    show r.off 4992 + BitVec.ofInt 64 (-4992) = r.base
    rw [off_add_ofInt 4992 (b := 0) (by omega), Run.off_zero]
  have hK1 := Keep.of_writes hpre hx hE hK (a := 4992) (n := 32) (a' := 4992) (n' := 32)
    (Or.inl (by unfold Scratch; omega)) (Or.inl (by unfold Scratch; omega)) hsp
    (regIs_same hm1 rfl hF.2.1) (reg_same hm1 rfl) (reg_same hm1 rfl) (reg_same hm1 rfl)
    (reg_same hm1 rfl) (sameOutside_regions hm1 hwf (k := 0) (k' := 0) rfl rfl (by decide +kernel))
    (hm1.kept hwf)
  have hcell : BytesAt st.data.dmem (r.off 5000) (r.sig.chainValues.getD i []) := by
    have := copy18 hm1 (k := 0) (b := r.off 4992) rfl (o := 8) (by decide) (k' := 3) (o' := 0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hv (bytesAt_add_zero hval)
    rwa [r.off_add] at this
  have h27' := regIs_same hm1 rfl h27
  have h28' := regIs_same hm1 rfl h28
  have hcond : (SBool.and
      (.not (.cmp .ult .W64 (.loadx 2 0 (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X27)) 1)
        (.lit 2)))
      (.not (.cmp .eq .W64 (.loadx 2 0 (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X27)) 1)
        (.lit 2)))).eval (Env.ofMachine m regs) =
      decide (2 < (x.getD i 0).toNat) := by
    show (!(CmpOp.apply .ult .W64 (Sym.eval _ (.loadx 2 0 (.un (.memExtend ⟨.UXTX, .E0⟩) .W64
      (.reg .X27)) 1)) (BitVec.ofNat 64 2)) && !(CmpOp.apply .eq .W64 (Sym.eval _ (.loadx 2 0
      (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X27)) 1)) (BitVec.ofNat 64 2))) = _
    have hlt := (x.getD i 0).toNat_lt
    rw [hD]
    simp only [CmpOp.apply, low_W64]
    rw [ult_ofNat (by omega) (by decide), beq_ofNat (by omega) (by decide)]
    exact digit_cond _
  have hpc' : st.pc = if decide (2 < (x.getD i 0).toNat) = true then Labels.label label_6
      else r.pc (b10Offset + b10.length) := by
    rw [← hcond]
    exact pc_cond hpc
  by_cases hd : (x.getD i 0).toNat ≤ 2
  · have hp' : st.pc = r.pc b11Offset := by
      rw [hpc']
      split
      next h =>
        simp only [decide_eq_true_eq] at h
        omega
      next => rfl
    refine pc_at hp' (seg_b11 hp hpre hx hE hi hv hK1 h25 h27' h28' hcell
      fun m1 k1 p1 g28 gv ↦ ?_)
    refine steps hp hc hpre hx hE (2 - (x.getD i 0).toNat) (x.getD i 0).toNat (by omega) hv k1
      p1 g28 gv fun m2 k2 p2 f28 fv ↦ ?_
    refine seg_b38 hp hpre hx hE (length_chain _ _ _ _ _ hv) k2 p2 f28 fv
      fun m3 k3 p3 e28 ev ↦ cont m3 k3 p3.x27 e28 ?_
    unfold chainEnd
    rw [show 3 - (x.getD i 0).toNat = 2 - (x.getD i 0).toNat + 1 by omega]
    exact ev
  · have hp' : st.pc = r.pc b9Offset := by
      rw [hpc']
      split
      next => exact labelAt r hp b9_in_code rfl
      next h =>
        simp only [decide_eq_true_eq] at h
        omega
    refine pc_at hp' (cont _ hK1 h27' h28' ?_)
    unfold chainEnd
    rw [show 3 - (x.getD i 0).toNat = 0 by omega]
    exact hcell

end

end NativeRustcArm.XmssVerifyProof.Chains
