module

public import ProverAsm.Commit.X64.StandardTablesHead
public import ProverAsm.Commit.X64.StandardTablesPart0

/-!
# `standard`'s tables' loop: part 0's set-up

`b60` computes, from the counts `b58` kept (`AtB60`), the frame words and registers of the three parts: part 0's
(`p0Offs`), part 1's (`s1Offs`) when the row has at least 9 entries past its first, part 2's (`s2Offs`) when it has
at least 17, then goes to part 0's head at sum `0` (`H0`).

Its values are of `L = tL dim i < 63` only, or a pointer into the row plus such a value. Each `e60_*` takes the
frame words and registers `b60` reads to `BitVec` literals of `L` and closes the rest over `L < 63`; `bzhi` reads
only the low byte of its count, which `b60` sets to `61` (`bz61`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

/-- Part 0's entries less one, as `b60` computes them: `bzhi` of `16(%rsp) - 1` at bit `61`. -/
def bzS : Sym :=
  .bin .bzhi .W64 (.bin .add .W64 (.load 0 24 8) (.lit 18446744073709551615)) (.bin .merge .W8 (.load 0 152 8) (.lit 61))

end

public section

/-- **`bzhi` at a count whose low byte is `61`** keeps a value below `2 ^ 61`. -/
theorem bz61 (x y : BitVec 64) (hx : x.toNat < 2 ^ 61) :
    BinOp.apply .bzhi .W64 x (BinOp.apply .merge .W8 y (BitVec.ofNat 64 61)) = x := by
  have hlow : ∀ z : BitVec 8, low .W8 (y.replaceLow z) = z := fun z => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi8 : i < 8 := hi
    simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
    change (decide (i < 8) && (decide (i < 64) && ((y.drop 8) ++ z).getLsbD i)) = _
    rw [BitVec.getLsbD_append]
    simp [hi8, show i < 64 by omega]
  show ext .W64 (((low .W64 x).setWidth (low .W8 (y.replaceLow (low .W8 (BitVec.ofNat 64 61)))).toNat).setWidth 64) = x
  rw [hlow, show (low .W8 (BitVec.ofNat 64 61)).toNat = 61 from rfl, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]

theorem c0_pos {L : Nat} (h : 1 ≤ L) : 1 ≤ c0 L := by unfold c0; omega

section
variable [Kraken.Labels] {env : Env} {L : Nat} {R : BitVec 64}

/-- `bzS`: part 0's entries less one. -/
theorem e60_bz (h1 : 1 ≤ L) (h24 : env.load 0 24 8 = BitVec.ofNat 64 (c0 L)) :
    bzS.eval env = BitVec.ofNat 64 (c0 L - 1) := by
  have := c0_le L
  have := c0_pos h1
  simp only [bzS, Sym.eval, h24]
  rw [ap_add, add_neg_ofNat (c := 1) (by norm_num) (by omega) (by omega), bz61 _ _ (by
    rw [BitVec.toNat_ofNat]; omega)]

theorem e60_c0 (h1 : 1 ≤ L) (h24 : env.load 0 24 8 = BitVec.ofNat 64 (c0 L)) :
    (Sym.bin .add .W64 bzS (.lit 1)).eval env = BitVec.ofNat 64 (c0 L) := by
  have := c0_pos h1
  show BinOp.apply .add .W64 (bzS.eval env) (BitVec.ofNat 64 1) = _
  rw [e60_bz h1 h24, ap_add, add_ofNat]
  exact congrArg _ (by omega)

theorem e60_q0 (hL : L < 63) (h1 : 1 ≤ L) (h24 : env.load 0 24 8 = BitVec.ofNat 64 (c0 L)) :
    (Sym.bin .and .W64 (.bin .add .W64 bzS (.lit 1)) (.lit 4611686018427387900)).eval env =
      BitVec.ofNat 64 (q4 (c0 L)) := by
  show BinOp.apply .and .W64 ((Sym.bin .add .W64 bzS (.lit 1)).eval env) (BitVec.ofNat 64 4611686018427387900) = _
  rw [e60_c0 h1 h24]
  clear h24
  revert L
  decide +kernel

theorem e60_p0 (hL : L < 63) (h1 : 1 ≤ L) (h24 : env.load 0 24 8 = BitVec.ofNat 64 (c0 L))
    (h15 : env.regs .r15 = R) :
    (Sym.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.bin .and .W64
      (.bin .add .W64 bzS (.lit 1)) (.lit 4611686018427387900)) (.lit 8))).eval env =
      R + BitVec.ofNat 64 (8 + 8 * q4 (c0 L)) := by
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.regs .r15) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64
    ((Sym.bin .and .W64 (.bin .add .W64 bzS (.lit 1)) (.lit 4611686018427387900)).eval env) (BitVec.ofNat 64 8)) = _
  rw [e60_q0 hL h1 h24, h15, ap_add, ap_add, ap_mul, mul8_ofNat, BitVec.add_assoc, add_ofNat]

theorem e60_c1 (hL : L < 63) (h9 : 9 ≤ L) (h24 : env.load 0 24 8 = BitVec.ofNat 64 (c0 L))
    (h40 : env.load 0 40 8 = BitVec.ofNat 64 (min 16 L)) :
    (Sym.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64
      (.bin .shl .W32 (.load 0 40 8) (.lit 3)) (.bin .shl .W32 (.load 0 24 8) (.lit 3)))) (.lit 3)) (.lit 1)).eval env =
      BitVec.ofNat 64 (c1 L) := by
  simp only [Sym.eval, h24, h40]
  clear h24 h40
  revert L
  decide +kernel

theorem e60_b1 (hL : L < 63) (h9 : 9 ≤ L) (h24 : env.load 0 24 8 = BitVec.ofNat 64 (c0 L))
    (h40 : env.load 0 40 8 = BitVec.ofNat 64 (min 16 L)) :
    (Sym.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64 (.bin .shl .W32 (.load 0 40 8) (.lit 3))
      (.bin .shl .W32 (.load 0 24 8) (.lit 3)))).eval env = BitVec.ofNat 64 (8 * c1 L - 8) := by
  simp only [Sym.eval, h24, h40]
  clear h24 h40
  revert L
  decide +kernel

theorem e60_c2 (hL : L < 63) (h17 : 17 ≤ L) (h40 : env.load 0 40 8 = BitVec.ofNat 64 (min 16 L))
    (h12 : env.regs .r12 = BitVec.ofNat 64 (min 24 L)) :
    (Sym.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64
      (.bin .shl .W64 (.un .trunc .W32 (.reg .r12)) (.lit 3)) (.bin .shl .W32 (.load 0 40 8) (.lit 3)))) (.lit 3))
      (.lit 1)).eval env = BitVec.ofNat 64 (c2 L) := by
  simp only [Sym.eval, h12, h40]
  clear h12 h40
  revert L
  decide +kernel

theorem e60_b2 (hL : L < 63) (h17 : 17 ≤ L) (h40 : env.load 0 40 8 = BitVec.ofNat 64 (min 16 L))
    (h12 : env.regs .r12 = BitVec.ofNat 64 (min 24 L)) :
    (Sym.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64 (.bin .shl .W64 (.un .trunc .W32 (.reg .r12))
      (.lit 3)) (.bin .shl .W32 (.load 0 40 8) (.lit 3)))).eval env = BitVec.ofNat 64 (8 * c2 L - 8) := by
  simp only [Sym.eval, h12, h40]
  clear h12 h40
  revert L
  decide +kernel

theorem e60_q2 (hL : L < 63) (h17 : 17 ≤ L) (h64 : env.load 0 64 8 = BitVec.ofNat 64 (min 16 L))
    (hbp : env.regs .rbp = BitVec.ofNat 64 (min 24 L)) :
    (Sym.bin .and .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64
      (.bin .shl .W64 (.un .trunc .W32 (.reg .rbp)) (.lit 3)) (.bin .shl .W32 (.load 0 64 8) (.lit 3)))) (.lit 3))
      (.lit 1)) (.lit 18446744073709551612)).eval env = BitVec.ofNat 64 (q4 (c2 L)) := by
  simp only [Sym.eval, hbp, h64]
  clear hbp h64
  revert L
  decide +kernel

theorem e60_p2 (hL : L < 63) (h64 : env.load 0 64 8 = BitVec.ofNat 64 (min 16 L))
    (h152 : env.load 0 152 8 = R + BitVec.ofNat 64 8) :
    (Sym.bin .add .W64 (.load 0 152 8) (.bin .shl .W32 (.load 0 64 8) (.lit 3))).eval env =
      R + BitVec.ofNat 64 (8 + 8 * min 16 L) := by
  have hs : ∀ L < 63, BinOp.apply .shl .W32 (BitVec.ofNat 64 (min 16 L)) (BitVec.ofNat 64 3) =
      BitVec.ofNat 64 (8 * min 16 L) := by decide +kernel
  show BinOp.apply .add .W64 (env.load 0 152 8) (BinOp.apply .shl .W32 (env.load 0 64 8) (BitVec.ofNat 64 3)) = _
  rw [h152, h64, hs L hL, ap_add, BitVec.add_assoc, add_ofNat]

theorem e60_rbx (hL : L < 63) (h1 : 1 ≤ L) (hbx : env.regs .rbx = BitVec.ofNat 64 (c0 L)) :
    (Sym.bin .and .W64 (.bin .add .W64 (.bin .bzhi .W64 (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.bin .merge .W8
      (.load 0 152 8) (.lit 61))) (.lit 1)) (.lit 18446744073709551612)).eval env = BitVec.ofNat 64 (q4 (c0 L)) := by
  have := c0_le L
  have := c0_pos h1
  simp only [Sym.eval, hbx]
  rw [ap_sub (BitVec.ofNat 64 (c0 L)), sub_ofNat (by omega) (by omega), bz61 _ _ (by rw [BitVec.toNat_ofNat]; omega)]
  clear hbx
  revert L
  decide +kernel

theorem e60_rsi (hL : L < 63) (hbx : env.regs .rbx = BitVec.ofNat 64 (c0 L))
    (h152 : env.load 0 152 8 = R + BitVec.ofNat 64 8) :
    (Sym.bin .add .W64 (.load 0 152 8) (.un .trunc .W32 (.bin .mul .W64 (.reg .rbx) (.lit 8)))).eval env =
      R + BitVec.ofNat 64 (8 + 8 * c0 L) := by
  have hs : ∀ L < 63, UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (c0 L)) (BitVec.ofNat 64 8)) =
      BitVec.ofNat 64 (8 * c0 L) := by decide +kernel
  show BinOp.apply .add .W64 (env.load 0 152 8) (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (env.regs .rbx)
    (BitVec.ofNat 64 8))) = _
  rw [h152, hbx, hs L hL, ap_add, BitVec.add_assoc, add_ofNat]

theorem e60_rbp (hL : L < 63) (h9 : 9 ≤ L) (hbx : env.regs .rbx = BitVec.ofNat 64 (c0 L))
    (h64 : env.load 0 64 8 = BitVec.ofNat 64 (min 16 L)) :
    (Sym.bin .and .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .sub .W64
      (.bin .shl .W32 (.load 0 64 8) (.lit 3)) (.un .trunc .W32 (.bin .mul .W64 (.reg .rbx) (.lit 8))))) (.lit 3))
      (.lit 1)) (.lit 18446744073709551612)).eval env = BitVec.ofNat 64 (q4 (c1 L)) := by
  simp only [Sym.eval, hbx, h64]
  clear hbx h64
  revert L
  decide +kernel

theorem e60_r8 (hL : L < 63) (h8 : env.regs .r8 = BitVec.ofNat 64 (c0 L)) (h15 : env.regs .r15 = R) :
    (Sym.bin .add .W64 (.lit 8) (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.un .trunc .W32 (.reg .r8))
      (.lit 8)))).eval env = R + BitVec.ofNat 64 (8 + 8 * c0 L) := by
  have hs : ∀ L < 63, BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 (c0 L))) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (8 * c0 L) := by decide +kernel
  show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (env.regs .r15)
    (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (env.regs .r8)) (BitVec.ofNat 64 8))) = _
  rw [h8, h15, hs L hL, ap_add, ap_add, ← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 8) R,
    BitVec.add_assoc, add_ofNat]

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B P T : BitVec 64} {i : Nat}

/-- **`b60`**: the parts' frame words and registers, then part 0's head at sum `0`. -/
theorem b60_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {st : MachineState}
    (h : AtB60 k rt S σ0 dim m0 σ B P T i st) :
    Eventually (step1 Host.exe) (H0 k rt S σ0 dim m0 σ B P T i 0) st := by
  have hl := c.dim_le
  have hlt := h.lt
  have hL1 := h.hL
  have hL : tL dim i < 63 := by unfold tL; omega
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  set L := tL dim i with hLdef
  set R := rowP P dim i
  set env := frameEnv m0 st.data
  have hwf := frame_wf c h.traj
  have h24 : env.load 0 24 8 = BitVec.ofNat 64 (c0 L) := load_frame (o := 16) rfl h.ln.head
  have h40 : env.load 0 40 8 = BitVec.ofNat 64 (min 16 L) := load_frame (o := 32) rfl h.ln.tail.head
  have h64 : env.load 0 64 8 = BitVec.ofNat 64 (min 16 L) := load_frame (o := 56) rfl h.ln.tail.tail.head
  have h152 : env.load 0 152 8 = R + BitVec.ofNat 64 8 :=
    load_frame (o := 144) rfl (h.sl.get (x := R + BitVec.ofNat 64 8) (by simp [trOffs, trVals, R]))
  have hbx : env.regs .rbx = BitVec.ofNat 64 (c0 L) := h.rbx
  have h8 : env.regs .r8 = BitVec.ofNat 64 (c0 L) := h.r8
  have h12 : env.regs .r12 = BitVec.ofNat 64 (min 24 L) := h.r12
  have hbp : env.regs .rbp = BitVec.ofNat 64 (min 24 L) := h.rbp
  have h15 : env.regs .r15 = R := h.r15
  refine exec_at (b60_in_code.trans hp.1 (by simp [b60])) u60.run hwf (fun _ h => by rw [u60_exit] at h; cases h)
    h.pc (frame_match h.rsp) fun s hm hpc => ?_
  have hm' : Match env u60.out s.data := hm
  have hrsp : rspOf s.data = fbase m0 := (hm.regs .rsp _ u60_regs.2.2.2.2.2.2.1).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  obtain ⟨hT, -⟩ := h.toTRow.frame c hm' hwf.toWFRo rfl rfl hrsp hm.df (by rw [u60_mem]; decide)
    (by rw [u60_mem]; decide)
  have kw : ∀ {o v x}, o + 8 ≤ 440 → (∀ j < 8, findWrite 0 (8 + o + j) u60.out.mem = some (v, j)) →
      v.eval env = x → W s.data.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun ho hw hv => W_write0 hm' rfl (by omega) hw hv
  obtain ⟨hax, hbxr, hcx, hdx, hsi, hdi, hsp, hbpr, h8r, h9r, h10r, h11r, hk⟩ := u60_regs
  have hreg : reg s.data .r15 = R := (hm.regs .r15 _ (hk .r15 (by simp))).trans h15
  rw [u60_exit] at hpc
  exact .done _ { hT with
    pc := hpc.trans (hp.label label_52_at)
    rdx := (hm.regs .rdx _ hdx).trans (e60_bz hL1 h24)
    buf := fun v hv => absurd hv (by omega)
    rs := Slots.keep_block hm' hwf.toWFRo rfl hnw h.rs (by rw [u60_mem]; decide)
    ps := fun p hp' => by
      simp only [p0Offs, p0Vals, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact kw (o := 32) (by omega) (by rw [u60_mem]; decide) (e60_bz hL1 h24)
      · exact kw (o := 24) (by omega) (by rw [u60_mem]; decide) (e60_c0 hL1 h24)
      · exact kw (o := 80) (by omega) (by rw [u60_mem]; decide) (e60_q0 hL hL1 h24)
      · exact kw (o := 72) (by omega) (by rw [u60_mem]; decide) (e60_p0 hL hL1 h24 h15)
      · exact kw (o := 208) (v := .reg .r8) (by omega) (by rw [u60_mem]; decide) h8
      · exact kw (o := 136) (v := .lit 4611686018427387900) (by omega) (by rw [u60_mem]; decide) rfl
    s1 := fun h9 p hp' => by
      simp only [s1Offs, s1Vals, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp'
      rcases hp' with rfl | rfl
      · exact kw (o := 16) (by omega) (by rw [u60_mem]; decide) (e60_c1 hL h9 h24 h40)
      · exact kw (o := 176) (by omega) (by rw [u60_mem]; decide) (e60_b1 hL h9 h24 h40)
    s2 := fun h17 p hp' => by
      simp only [s2Offs, s2Vals, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact kw (o := 48) (by omega) (by rw [u60_mem]; decide) (e60_c2 hL h17 h40 h12)
      · exact kw (o := 112) (by omega) (by rw [u60_mem]; decide) (e60_b2 hL h17 h40 h12)
      · exact kw (o := 96) (by omega) (by rw [u60_mem]; decide) (e60_p2 hL h64 h152)
      · exact kw (o := 264) (by omega) (by rw [u60_mem]; decide) (e60_q2 hL h17 h64 hbp)
    hL := hL1
    xlt := by omega
    rcx := hm.regs .rcx _ hcx
    r9 := hm.regs .r9 _ h9r
    rbx := (hm.regs .rbx _ hbxr).trans (e60_rbx hL hL1 hbx)
    r8 := (hm.regs .r8 _ h8r).trans (e60_r8 hL h8 h15)
    r15 := hreg
    rsi := (hm.regs .rsi _ hsi).trans (e60_rsi hL hbx h152)
    rbp := fun h9 => (hm.regs .rbp _ hbpr).trans (e60_rbp hL h9 hbx h64)
    mm11 := fun j hj => by
      rw [lane_lit hm u60_vregs.1 (by omega)]
      match j, hj with
      | 0, _ => exact load_frame (o := 400) rfl (h.sl.get (by simp [trOffs, trVals]))
      | 1, _ => exact load_frame (o := 408) rfl (h.sl.get (by simp [trOffs, trVals]))
      | 2, _ => exact load_frame (o := 416) rfl (h.sl.get (by simp [trOffs, trVals]))
      | 3, _ => exact load_frame (o := 424) rfl (h.sl.get (by simp [trOffs, trVals]))
    mm12 := fun j hj => by
      rw [lane_lit hm u60_vregs.2 (by omega)]
      match j, hj with
      | 0, _ => exact load_frame (o := 368) rfl (h.sl.get (by simp [trOffs, trVals]))
      | 1, _ => exact load_frame (o := 376) rfl (h.sl.get (by simp [trOffs, trVals]))
      | 2, _ => exact load_frame (o := 384) rfl (h.sl.get (by simp [trOffs, trVals]))
      | 3, _ => exact load_frame (o := 392) rfl (h.sl.get (by simp [trOffs, trVals])) }

end

end

end ProverAsm.Commit.X64.Standard
