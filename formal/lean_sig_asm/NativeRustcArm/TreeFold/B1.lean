module

public import NativeRustcArm.TreeFold.Level

/-!
# `tree_fold`: `b1`

`b1` copies the value, builds the children and the address and sets the arguments of `memset`
(the hasher, zero, 344 bytes).
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher
  NativeRustcArm.Sphincs.TreeFold

set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Host]

theorem hb1 {k : Nat} (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (by simp [b1])

theorem eval_cnd {env : Env} {z L : Nat} (hz : z < 64) (hL : L < 2 ^ 64)
    (h23 : env.regs .X23 = BitVec.ofNat 64 z) (h24 : env.regs .X24 = BitVec.ofNat 64 L) :
    cnd.eval env = decide (L >>> z &&& 1 = 0) := by
  simp only [cnd, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, h23, h24]
  have : (BitVec.ofNat 64 z).toNat % 64 = z := by
    rw [BitVec.toNat_ofNat]; omega
  rw [this]
  have := bit_test (BitVec.ofNat 64 L) hz
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL] at this
  exact this

theorem eval_ite (env : Env) (a b : Sym) :
    (Sym.ite cnd a b).eval env = if cnd.eval env = true then a.eval env else b.eval env := rfl

/-- `b1` from the loop head. -/
theorem b1_stage {m0 : MachineData} {k z : Nat} {cur : List UInt8}
    (hp : Placed code k)
    (hmemset : Spec (Labels.label NativeRustcArm.Common.Memset.entryLabel) MemsetPre MemsetPost)
    (hg : Geo m0) (hpre : TreeFoldPre m0) (hz : z < m0.regs.X5.toNat) (hcl : cur.length = 18)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset))
    (hc : Ctx m0 st.data (m0.regs.X4.toBitVec + BitVec.ofNat 64 (18 * z)) (BitVec.ofNat 64 z))
    (hcur : BytesAt st.data.dmem (fAt m0 + BitVec.ofNat 64 16) cur) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + b1Offset + b1.length) ∧
      Mid m0 (kidsOf cur (sibOf m0 z) (keyOf m0).leaf.toNat z) (adrsOf (keyOf m0) z)
        (m0.regs.X4.toBitVec + BitVec.ofNat 64 (18 * z)) (BitVec.ofNat 64 (z + 1)) [] st'.data) st := by
  obtain ⟨-, -, hst, hrc, -, -, -, -, -, -, -, -, hmp, -⟩ := hpre
  obtain ⟨st0, pc0⟩ := st
  simp only at hpc hc hcur ⊢
  set x21 := m0.regs.X4.toBitVec + BitVec.ofNat 64 (18 * z) with hx21
  have hf := fAt_toNat hg
  have hs0 := hg.s
  have hlt := sp0_lt m0
  have hn := hg.nLe
  have hpw := hg.pw
  have hpo := hg.po
  unfold OutStack at hpo
  have hx21n : x21.toNat = m0.regs.X4.toBitVec.toNat + 18 * z := toNat_add_ofNat' (by omega)
  have hsibM : Mapped st0.dmem x21 18 := fun i hi =>
    hc.fr.kept _ (Mapped.sub hmp (i := 18 * z) (k := 18) (by omega) i hi)
  have hso : OutStack m0 x21 18 := by unfold OutStack; rw [hx21n]; omega
  have hbF := env1_base0 m0 st0 x21
  have hbS := env1_base1 m0 st0 x21
  have hmapF : Mapped st0.dmem (fAt m0) 624 :=
    hc.fr.mapped hst (by rw [hf]; omega) (by rw [hf]; omega)
  have hwf : (env1 m0 st0 x21).WF :=
    Env.wf_of ⟨⟨hmapF, by show _ + 624 ≤ _; rw [hf]; omega⟩,
      ⟨hsibM, by show _ + 18 ≤ _; rw [hx21n]; omega⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show (fAt m0).toNat + 624 ≤ x21.toNat ∨ x21.toNat + 18 ≤ (fAt m0).toNat
        unfold OutStack at hso; rw [hf]; omega))
  have hal := hg.al
  have hm : Match (env1 m0 st0 x21) loopS st0 :=
    match_ofMachine ⟨rfl, fun _ => by rw [hf]; omega, rfl, by simp, trivial⟩
      (by rw [hc.sp]; simp only [Sym.eval, hbF]; simp)
      ⟨by
        show (st0.regs.getXReg .X19).toBitVec = _
        rw [hc.x19]; simp only [Sym.eval, hbF]; rfl,
       by
        show (st0.regs.getXReg .X25).toBitVec = _
        rw [hc.x25]; simp only [Sym.eval, hbF]; rfl,
       by
        show (st0.regs.getXReg .X21).toBitVec = _
        rw [hc.x21]; simp only [Sym.eval, hbS]; simp,
       by
        show (st0.regs.getXReg .X29).toBitVec = _
        rw [hc.x29]; simp only [Sym.eval, hbF]; rfl,
       by
        show (st0.regs.getXReg .X28).toBitVec = _
        rw [hc.x28]; rfl, trivial⟩
      trivial trivial trivial
  refine exec_at (hb1 hp) run_b1 hwf hpc hm fun st1 hm1 hpc1 => ?_
  have hS := b1_mem
  rw [after_eq run_b1] at hS
  have hb0r : (env1 m0 st0 x21).regions[0]? = some (fAt m0, 624) := rfl
  have hx23' : (st1.data.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 (z + 1) := by
    rw [hm1.regs .X23 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show (st0.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 z from hc.x23, BitVec.ofNat_add]
  have hc1 : Ctx m0 st1.data x21 (BitVec.ofNat 64 (z + 1)) :=
    Ctx.blk hg hc (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Match.reg_eq hm hm1 rfl rfl)
      (by rw [show st1.data.regs.getXReg .X21 = st0.regs.getXReg .X21 from Match.reg_eq hm hm1 rfl rfl]
          exact hc.x21)
      hx23' (Match.sp_eq hm hm1 rfl)
      (R := fun p => (fAt m0).toNat + 40 ≤ p.toNat ∧ p.toNat < (fAt m0).toNat + 142)
      (fun p hp => hm1.get?_mem0 hwf fun hw => hp (written_frame hS hw))
      (fun p hp => by
        unfold Chg Prot
        rw [hf] at hp
        omega)
      (hm1.kept hwf)
  have hL : (keyOf m0).leaf.toNat < 2 ^ 64 := by
    have : (keyOf m0).leaf.toNat < 2 ^ 32 := (keyOf m0).leaf.toBitVec.isLt
    omega
  have hcnd : cnd.eval (env1 m0 st0 x21) = decide ((keyOf m0).leaf.toNat >>> z &&& 1 = 0) :=
    eval_cnd (by omega) hL hc.x23 hc.x24
  -- the loads
  obtain ⟨hc0, hc8, hc16⟩ := bytesAt_parts hcl hcur
  have hsl : (sibOf m0 z).length = 18 := length_bytesOf ..
  have hsb : BytesAt st0.dmem x21 (sibOf m0 z) :=
    hc.fr.bytesAt (bytesAt_bytesOf (Mapped.sub hmp (i := 18 * z) (k := 18) (by omega)))
      (by rw [hsl]; exact hso) (by rw [hsl]; omega)
  obtain ⟨hs0, hs8, hs16⟩ := bytesAt_parts hsl hsb
  have hL0 : (List.range 8).map (byteOf ((env1 m0 st0 x21).load 0 16 8)) = cur.take 8 :=
    bytes_load (by omega) (by simp [hcl]) (by rw [hbF]; exact hc0)
  have hL8 : (List.range 8).map (byteOf ((env1 m0 st0 x21).load 0 24 8)) = (cur.drop 8).take 8 :=
    bytes_load (by omega) (by simp [hcl]) (by rw [hbF]; have := hc8; rw [addr_add_addr] at this; exact this)
  have hL16 : (List.range 2).map (byteOf ((env1 m0 st0 x21).load 0 32 2)) = cur.drop 16 :=
    bytes_load (by omega) (by simp [hcl]) (by rw [hbF]; have := hc16; rw [addr_add_addr] at this; exact this)
  have hS0 : (List.range 8).map (byteOf ((env1 m0 st0 x21).load 1 0 8)) = (sibOf m0 z).take 8 :=
    bytes_load (by omega) (by simp [hsl]) (by rw [hbS]; simpa using hs0)
  have hS8 : (List.range 8).map (byteOf ((env1 m0 st0 x21).load 1 8 8)) = ((sibOf m0 z).drop 8).take 8 :=
    bytes_load (by omega) (by simp [hsl]) (by rw [hbS]; exact hs8)
  have hS16 : (List.range 2).map (byteOf ((env1 m0 st0 x21).load 1 16 2)) = (sibOf m0 z).drop 16 :=
    bytes_load (by omega) (by simp [hsl]) (by rw [hbS]; exact hs16)
  have hB2 : (List.range 2).map (byteOf (Sym.bytesOf ((env1 m0 st0 x21).load 0 32 2) 0 2)) =
      cur.drop 16 := by
    rw [← hL16]
    exact List.map_congr_left fun t ht => byteOf_bytes2 _ (List.mem_range.mp ht)
  -- the children
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := b1_kids
  rw [after_eq run_b1] at f1 f2 f3 f4 f5 f6
  have p1 := hm1.bytesAt_write hb0r (by omega) f1
  have p2 := hm1.bytesAt_write hb0r (by omega) f2
  have p3 := hm1.bytesAt_write hb0r (by omega) f3
  have p4 := hm1.bytesAt_write hb0r (by omega) f4
  have p5 := hm1.bytesAt_write hb0r (by omega) f5
  have p6 := hm1.bytesAt_write hb0r (by omega) f6
  have hkids : BytesAt st1.data.dmem (fAt m0 + BitVec.ofNat 64 80)
      (kidsOf cur (sibOf m0 z) (keyOf m0).leaf.toNat z) := by
    unfold kidsOf
    by_cases hbit : (keyOf m0).leaf.toNat >>> z &&& 1 = 0
    · have hct : cnd.eval (env1 m0 st0 x21) = true := by rw [hcnd]; exact decide_eq_true hbit
      simp only [vK1a, vK1b, vK1c, vK2a, vK2b, vK2c, eval_ite, hct, ↓reduceIte, Sym.eval, UnOp.apply] at p1 p2 p3 p4 p5 p6
      rw [hL0] at p1
      rw [hL8] at p2
      rw [hB2] at p3
      rw [hS0] at p4
      rw [hS8] at p5
      rw [hS16] at p6
      rw [ite_pos' hbit]
      exact bytesAt_kids hcl hsl p1 p2 p3 p4 p5 p6
    · have hct : cnd.eval (env1 m0 st0 x21) = false := by rw [hcnd]; exact decide_eq_false hbit
      simp only [vK1a, vK1b, vK1c, vK2a, vK2b, vK2c, eval_ite, hct, Bool.false_eq_true, ↓reduceIte,
        Sym.eval, UnOp.apply] at p1 p2 p3 p4 p5 p6
      rw [hS0] at p1
      rw [hS8] at p2
      rw [hS16] at p3
      rw [hL0] at p4
      rw [hL8] at p5
      rw [hB2] at p6
      rw [ite_neg' hbit]
      exact bytesAt_kids hsl hcl p1 p2 p3 p4 p5 p6
  -- the address
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := b1_adrs
  rw [after_eq run_b1] at g1 g2 g3 g4 g5 g6
  have q1 := hm1.bytesAt_write hb0r (by omega) g1
  have q2 := hm1.bytesAt_write hb0r (by omega) g2
  have q3 := hm1.bytesAt_write hb0r (by omega) g3
  have q4 := hm1.bytesAt_write hb0r (by omega) g4
  have q5 := hm1.bytesAt_write hb0r (by omega) g5
  have q6 := hm1.bytesAt_write hb0r (by omega) g6
  have hx23e : (BitVec.ofNat 64 z + BitVec.ofNat 64 1).toNat = z + 1 := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]; omega
  have e1 : (List.range 1).map (byteOf ((Sym.reg .X26).eval (env1 m0 st0 x21))) =
      [(keyOf m0).layer.toUInt8] := by
    simp only [List.range_one, List.map_cons, List.map_nil, Sym.eval, Env.ofMachine_regs]
    rw [hc.x26, byteOf_ofNat0]
  have e2 : (List.range 8).map (byteOf ((Sym.reg .X27).eval (env1 m0 st0 x21))) =
      Sphincs.be64 (keyOf m0).tree := by
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [hc.x27, bytes_rev64]
  have e3 : (List.range 1).map (byteOf ((Sym.lit 2).eval (env1 m0 st0 x21))) = [2] := by simp only [Sym.eval]; decide
  have e4 : (List.range 4).map (byteOf ((Sym.lit 0).eval (env1 m0 st0 x21))) = Sphincs.be32 0 := by
    simp only [Sym.eval]; decide
  have e5 : (List.range 4).map (byteOf (vA5.eval (env1 m0 st0 x21))) =
      Sphincs.be32 (z + 1).toUInt32 := by
    simp only [vA5, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show (st0.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 z from hc.x23, bytes_rev32, hx23e]
  have e6 : (List.range 4).map (byteOf (vA6.eval (env1 m0 st0 x21))) =
      Sphincs.be32 ((keyOf m0).leaf.toNat >>> (z + 1)).toUInt32 := by
    simp only [vA6, Sym.eval, Env.ofMachine_regs]
    rw [bytes_rev32, toNat_lsr1, toNat_lsrv, show (st0.regs.getXReg .X24).toBitVec =
      BitVec.ofNat 64 (keyOf m0).leaf.toNat from hc.x24,
      show (st0.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 z from hc.x23]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt (show z < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show z < 64 by omega), Nat.shiftRight_succ]
  have hadrs : BytesAt st1.data.dmem (fAt m0 + BitVec.ofNat 64 120) (adrsOf (keyOf m0) z) := by
    rw [e1] at q1
    rw [e2] at q2
    rw [e3] at q3
    rw [e4] at q4
    rw [e5] at q5
    rw [e6] at q6
    exact bytesAt_adrs (l := (keyOf m0).layer.toUInt8) (bt := Sphincs.be64 (keyOf m0).tree) q1 q2 q3 q4 q5 q6
      (by simp [Sphincs.be64]) (by simp [Sphincs.be32]) (by simp [Sphincs.be32])
  have hklen : (kidsOf cur (sibOf m0 z) (keyOf m0).leaf.toNat z).length = 36 := by
    unfold kidsOf; split <;> simp [hcl, hsl]
  have halen : (adrsOf (keyOf m0) z).length = 22 := by
    simp [adrsOf, Sphincs.adrs, Sphincs.be32, Sphincs.be64]
  -- `memset` of the hasher
  have hX0 : st1.data.regs.X0.toBitVec = fAt m0 + BitVec.ofNat 64 176 := by
    show (st1.data.regs.getXReg .X0).toBitVec = _
    rw [hm1.regs .X0 _ rfl]; simp only [Sym.eval, hbF]; rfl
  have hX1 : st1.data.regs.X1.toUInt8 = 0 := by
    have := hm1.regs .X1 _ rfl
    simp only [Sym.eval] at this
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8]
    show (st1.data.regs.getXReg .X1).toBitVec.toNat % 256 = 0
    rw [this]; rfl
  have hX2 : st1.data.regs.X2.toNat = 344 := by
    show (st1.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm1.regs .X2 _ rfl]; rfl
  have hH : (fAt m0 + BitVec.ofNat 64 176).toNat = sp0 m0 - 448 := by
    rw [fAt_add hg (by omega)]; omega
  refine call_then hpc1 hmemset ⟨?_, ?_⟩ fun st2 hpc2 hpost2 => ?_
  · show Mapped st1.data.dmem st1.data.regs.X0.toBitVec st1.data.regs.X2.toNat
    rw [hX0, hX2]
    exact hc1.fr.mapped hst (by rw [hH]; omega) (by rw [hH]; omega)
  · show st1.data.regs.X0.toBitVec.toNat + st1.data.regs.X2.toNat ≤ _
    rw [hX0, hX2, hH]; omega
  obtain ⟨-, hbytes, hsame, hsaved⟩ := hpost2
  rw [hX0, hX2] at hbytes hsame
  rw [hX1] at hbytes
  have hR : ∀ p, InRange (fAt m0 + BitVec.ofNat 64 176) 344 p → CallChg m0 p := fun p hp =>
    callChg_hasher hg hc1.sp (K := 0) (by omega) (a := 176) (n := 344) (by omega) (by omega) (Or.inl hp)
  refine Eventually.done _ ⟨hpc2, hc1.call hg hsaved hsame hR, ?_, hklen, ?_, halen, ?_⟩
  · exact keep_frame hg hkids (by omega) hsame hR
  · exact keep_frame hg hadrs (by omega) hsame hR
  · have := bytesOf_of_bytesAt hbytes
    rw [List.length_replicate] at this
    rw [this]
    exact holds_new

end

end

end NativeRustcArm.TreeFold
