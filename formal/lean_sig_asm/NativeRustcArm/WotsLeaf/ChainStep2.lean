module

public import NativeRustcArm.WotsLeaf.ChainStepMatch
public import NativeRustcArm.WotsLeaf.ChainStepExec2
public import NativeRustcArm.WotsLeaf.ChainStepCall

/-!
# The hash step: the seed and the address into the buffer (AArch64)

`b9` copies the seed to the hasher's buffer and sets its length cell to 18; `b12` to `b16` set up
and call `memcpy` of the address (`seg2`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The hasher inside the step: zeros at `F + 504` (the state), the value at `F + 3152`, `buf` at
`F + 704`, the length cell `nlen`. -/
structure HS (m0 mc m : MachineData) (j : Nat) (v : List UInt8) (nlen : Nat) (buf : List UInt8) :
    Prop where
  g : SG m0 mc m j
  z : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 504) (List.replicate 200 0)
  vc : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3152) v
  buf : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 704) buf
  len : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 840) (lenBytes nlen)

/-- Before the final block: the buffer and the zeroed copy of the state at `F + 3208`. -/
structure HK (m0 mc m : MachineData) (j : Nat) (buf : List UInt8) : Prop where
  g : SG m0 mc m j
  buf : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 704) buf
  st : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3208) (List.replicate 200 0)

end

public section

variable [Labels]

/-- The step's state with the length cell holding `n` describes the machine that holds it. -/
theorem matchL {m0 mc m : MachineData} {j : Nat} (hpre : WotsLeafPre m0) (hG : SG m0 mc m j)
    {extra : List (XReg × Sym)}
    (hx : AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (Env.ofMachine m (regsStep m0))) extra)
    {n : Nat} (hl : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 840) (lenBytes n)) :
    Match (Env.ofMachine m (regsStep m0)) (stL extra n) m := by
  refine Match.withWrite (matchS hpre hG hx) rfl (r := 0) (b := frA m0) (sz := 3648) rfl ?_
  intro i hi
  have := hl i (by simp [lenBytes]; omega)
  rw [addr_add_add] at this
  rw [this]
  simp [lenBytes, Sym.eval]

end

public section

variable [Host] {k : Nat}

theorem seg2 (hp : Placed code k) (hc : Callees) {m0 mc m : MachineData} {i j : Nat} {v : List UInt8}
    (hpre : WotsLeafPre m0) (hs0 : SameOutside m0.dmem mc.dmem (ChgW m0))
    (hG : SG m0 mc m j) (hz : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 504) (List.replicate 344 0))
    (hvl : v.length = 18) (hvc : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3152) v)
    (had : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3184) (adrsOf m0 i j)) {R : MachineState → Prop}
    (cont : ∀ m', HS m0 mc m' (j + 1) v 18 (seedL m0 ++ adrsOf m0 i j) →
      (m'.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 22 →
      (m'.regs.getXReg .X23).toBitVec = frA m0 + BitVec.ofNat 64 3184 →
      (m'.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 22 →
      (m'.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 18 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b17Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b9Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 3648 ≤ 2 ^ 64 := by omega
  have hwf := wfStep hpre hG.kept
  have hseed := hG.seed hpre hs0
  have hvlen : v.length = 18 := hvl
  have hAl : (adrsOf m0 i j).length = 22 := length_adrsOf' _ _ _
  have hl0 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 840) (lenBytes 0) := by
    have := BytesAt.sliceF hz 336 8
    have e8 : ((List.replicate 344 (0 : UInt8)).drop 336).take 8 = lenBytes 0 := by decide
    rwa [e8] at this
  have hm : Match (Env.ofMachine m (regsStep m0)) s9 m := matchL hpre hG (extra := []) trivial hl0
  have hb : (Env.ofMachine m (regsStep m0)).regions[0]? = some (frA m0, 3648) := rfl
  refine exec_then (hb9 hp) run_b9 hwf hm fun st1 hm1 hpc1 ↦ ?_
  have hm1' : Match (Env.ofMachine m (regsStep m0)) (after b9 s9) st1.data := by
    rw [after_eq run_b9]; exact hm1
  have hpc1' : st1.pc = Host.addrOf (k + b12Offset) := by
    simp only [PcOk, SBool.eval] at hpc1
    rw [hpc1, ← b9_label]; exact hp.label label_9_at
  refine exec_at (hb12 hp) run_b12 hwf hpc1' hm1' fun st2 hm2 hpc2 ↦ ?_
  have hm2' : Match (Env.ofMachine m (regsStep m0)) (after b12 (after b9 s9)) st2.data := by
    rw [after_eq run_b12]; exact hm2
  have hpc2' : st2.pc = Host.addrOf (k + b14Offset) := by
    simp only [PcOk] at hpc2
    rw [hpc2, ← b12_label]; exact hp.label label_11_at
  refine exec_at (hb14 hp) run_b14 hwf hpc2' hm2' fun st3 hm3 hpc3 ↦ ?_
  have hm3' : Match (Env.ofMachine m (regsStep m0)) (after b14 (after b12 (after b9 s9))) st3.data := by
    rw [after_eq run_b14]; exact hm3
  have hpc3' : st3.pc = Host.addrOf (k + b15Offset) := by
    simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc3
    rw [hpc3, Nat.add_assoc, b14_next]
  refine exec_at (hb15 hp) run_b15 hwf hpc3' hm3' fun st4 hm4 hpc4 ↦ ?_
  have hm4' : Match (Env.ofMachine m (regsStep m0)) (after b15 (after b14 (after b12 (after b9 s9)))) st4.data := by
    rw [after_eq run_b15]; exact hm4
  have hpc4' : st4.pc = Host.addrOf (k + b16Offset) := by
    simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc4
    rw [hpc4, Nat.add_assoc, b15_next]
  refine exec_at (hb16 hp) run_b16 hwf hpc4' hm4' fun st5 hm5 hpc5 ↦ ?_
  have hm5' : Match (Env.ofMachine m (regsStep m0)) s16 st5.data := by
    show Match _ (after b16 _) _
    rw [after_eq run_b16]; exact hm5
  obtain ⟨r0, r1, r2, r21, r23, r24, r25, r28, -⟩ := b16_regs
  obtain ⟨c0, c1, c2, c3⟩ := b9_cov
  have hf' : ∀ n : Nat, (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 (n : Int) =
      frA m0 + BitVec.ofNat 64 n := fun n ↦ by rw [baseStep0, BitVec.ofInt_natCast]
  have hx0 : st5.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 722 := by
    show (st5.data.regs.getXReg .X0).toBitVec = _
    rw [hm5'.regs .X0 _ r0]; exact hf' 722
  have hx1 : st5.data.regs.X1.toBitVec = frA m0 + BitVec.ofNat 64 3184 := by
    show (st5.data.regs.getXReg .X1).toBitVec = _
    rw [hm5'.regs .X1 _ r1]; exact hf' 3184
  have hx2 : st5.data.regs.X2.toNat = 22 := by
    have := congrArg BitVec.toNat (hm5'.regs .X2 _ r2)
    exact this
  have hr21 : (st5.data.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 22 := by
    rw [hm5'.regs .X21 _ r21]; rfl
  have hr23 : (st5.data.regs.getXReg .X23).toBitVec = frA m0 + BitVec.ofNat 64 3184 := by
    rw [hm5'.regs .X23 _ r23]; exact hf' 3184
  have hr24 : (st5.data.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 22 := by
    rw [hm5'.regs .X24 _ r24]; rfl
  have hr25 : (st5.data.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 18 := by
    rw [hm5'.regs .X25 _ r25]; rfl
  have hx28 : (st5.data.regs.getXReg .X28).toBitVec = BitVec.ofNat 64 (j + 1) := by
    rw [hm5'.regs .X28 _ r28]
    show BinOp.apply .add .W64 (m.regs.getXReg .X28).toBitVec (BitVec.ofNat 64 1) = _
    rw [hG.x28]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.ofNat_add j 1).symm
  have hkst : Kept m0.dmem st5.data.dmem := fun p hp ↦ hm5.kept hwf p (hG.kept p hp)
  have hsm : SameOutside m.dmem st5.data.dmem (ChgS m0) := same_mono (hm5'.sameOutside hwf)
    (fun p hp hw ↦ hp (writtenS hpre (fun w hw ↦ by
      have := b16_mem w hw
      omega) hw))
  have hsm' : SameOutside m.dmem st5.data.dmem (InRange (frA m0 + BitVec.ofNat 64 704) 144) :=
    hm5'.sameOutside hwf |> fun h ↦ same_mono h (fun p hp hw ↦ hp (writtenR hpre (o := 704) (n := 144)
      (by omega) (fun w hw ↦ by
        have := b16_mem w hw
        omega) hw))
  have hSG5 : SG m0 mc st5.data (j + 1) :=
    sg_of_match hm5' b16_keeps hx28 hG.x19 (same_trans hG.same hsm fun _ h ↦ h) hkst
      (fun p hp ↦ hm5'.kept hwf p (hG.keptc p hp))
  -- the buffer and the length cell
  have hbuf0 : BytesAt st5.data.dmem (frA m0 + BitVec.ofNat 64 704) (seedL m0) := by
    have s0 := bytesAt_write_load hm5' hb (by decide) c0 (bs := ((seedL m0).drop 0).take 8)
      (by simp [seedL, length_bytesOf]) (by decide) (by rw [baseStep1]; exact BytesAt.slice hseed 0 8)
    have s1 := bytesAt_write_load hm5' hb (by decide) c1 (bs := ((seedL m0).drop 8).take 8)
      (by simp [seedL, length_bytesOf]) (by decide) (by rw [baseStep1]; exact BytesAt.slice hseed 8 8)
    have s2 := bytesAt_write_load hm5' hb (by decide) c2 (bs := ((seedL m0).drop 16).take 2)
      (by simp [seedL, length_bytesOf]) (by decide) (by rw [baseStep1]; exact BytesAt.slice hseed 16 2)
    have := BytesAt.cat' s0 (BytesAt.cat' s1 s2 (by simp [seedL, length_bytesOf]))
      (by simp [seedL, length_bytesOf])
    rwa [show ((seedL m0).drop 8).take 8 ++ ((seedL m0).drop 16).take 2 =
        ((seedL m0).drop 8).take 8 ++ ((seedL m0).drop (8 + 8)).take 2 from rfl,
      split3 (seedL m0) (a := 8) (b := 8) (c := 2) (by simp [seedL, length_bytesOf])] at this
  have hlen18 : BytesAt st5.data.dmem (frA m0 + BitVec.ofNat 64 840) (lenBytes 18) :=
    bytesAt_write_lit hm5' hb (by decide) c3
  have hz5 : BytesAt st5.data.dmem (frA m0 + BitVec.ofNat 64 504) (List.replicate 200 0) := by
    have := BytesAt.sliceF hz 0 200
    rw [show ((List.replicate 344 (0 : UInt8)).drop 0).take 200 = List.replicate 200 0 by decide] at this
    exact keepF hFn (by omega) (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hsm' this
  have hvc5 : BytesAt st5.data.dmem (frA m0 + BitVec.ofNat 64 3152) v :=
    keepF hFn (by omega) (by simp [hvlen]) (by simp [hvlen]) hsm' hvc
  have had5 : BytesAt st5.data.dmem (frA m0 + BitVec.ofNat 64 3184) (adrsOf m0 i j) :=
    keepF hFn (by omega) (by omega) (by omega) hsm' had
  have hpre5 := memcpyPre_frame hpre hkst hx0 hx1 hx2 (d := 722) (s := 3184) (n := 22) (by omega) (by omega)
    (by omega)
  refine call_then hpc5 hc.1 hpre5 fun st6 hpc6 hpost ↦ ?_
  obtain ⟨hcp, hsame6, hsaved⟩ := memcpy_post_frame hx0 hx1 hx2 hpost
  obtain ⟨d6, pc6⟩ := st6
  have hpc6' : pc6 = Host.addrOf (k + b17Offset) := by
    have h : pc6 = Host.addrOf (k + b16Offset + b16.length) := hpc6
    rw [h, Nat.add_assoc, b16_next]
  subst hpc6'
  have hAb : bytesOf st5.data.dmem (frA m0 + BitVec.ofNat 64 3184) 22 = adrsOf m0 i j := by
    have := bytesOf_of_bytesAt had5
    rwa [hAl] at this
  rw [hAb] at hcp
  have hbuf : BytesAt d6.dmem (frA m0 + BitVec.ofNat 64 704) (seedL m0 ++ adrsOf m0 i j) := by
    refine BytesAt.cat' (keepF hFn (by omega) (by simp [seedL, length_bytesOf]) (by simp [seedL, length_bytesOf]) hsame6 hbuf0)
      hcp (by simp [seedL, length_bytesOf])
  have hcall : SG m0 mc d6 (j + 1) := hSG5.call hsame6 (fun p hr ↦ Or.inl
    (inRange_sub hFn (o := 504) (n := 344) (by omega) ⟨by omega, by omega⟩ hr)) hsaved
  refine cont d6 ⟨hcall, ?_, ?_, hbuf, ?_⟩ ?_ ?_ ?_ ?_
  · exact keepF hFn (by omega) (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hsame6 hz5
  · exact keepF hFn (by omega) (by simp [hvlen]) (by simp [hvlen]) hsame6 hvc5
  · exact keepF hFn (by omega) (by simp [lenBytes]) (by simp [lenBytes]) hsame6 hlen18
  · rw [hsaved.1 .X21 rfl]; exact hr21
  · rw [hsaved.1 .X23 rfl]; exact hr23
  · rw [hsaved.1 .X24 rfl]; exact hr24
  · rw [hsaved.1 .X25 rfl]; exact hr25

end

end NativeRustcArm.WotsLeaf
