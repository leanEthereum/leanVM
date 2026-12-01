module

public import X86.Auto.FRecS1
public import X86.Auto.ViewBytes
public import X86.Auto.PfxMem
public import X86.Auto.PfFZ
public meta import X86.Auto.FRecCuts
public meta import X86.Sym

/-!
# `fors_recover`: the leaf's `th` call, its address

The address bytes the head's walk wrote at the call leaf: `fors_node_adrs(idx, c, 0, s)`, the index word `s + 1024 c`
read from the leaves' element and `R14`.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfF (adrsF be32_congr be32_shl24' ap_add32)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)
open X86.Code.F.Fors_fors_recover_532f93ae

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- The leaf's index at the call: the leaves' word `c`. -/
theorem evS1 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cC (IC hs m) g st) :
    (cC.envAt k g st.data).load 2 0 8 = word m.dmem (lvF m + BitVec.ofNat 64 (8 * (g 18).toNat)) := by
  obtain ⟨⟨hz, hV, hM, hr, h14, hK⟩, h19⟩ := id hA.p
  have hS := hV.sep
  have hcn := hS.nw (lvF m, 192) (by simp [own])
  have hlv := hK.1 4 (lvF m, 192) rfl (by omega)
  have hmem := hS.map (lvF m, 192) (by simp [own])
  have hb : (cC.regions g)[2]? = some (g 19, 8) := by rw [Cut.regions_get]; rfl
  have hmap8 : Mapped st.data.dmem (g 19) 8 := by
    rw [h19]
    refine mapped_sub hmem hcn (by unfold NoWrap at hcn; bv_omega) (by unfold NoWrap at hcn; bv_omega)
  have := ev_load (k := k) (c := cC.toCut) (g := g) (d := st.data) hb hmap8 (o := 0) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine this.trans ?_
  rw [h19]
  exact hlv.word hcn (o := 8 * (g 18).toNat) (by dsimp only; omega)

/-- **`th`'s address at the leaf's call**: tree `c`'s `fors_node_adrs(idx, c, 0, s)`. -/
theorem thAdr1 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cC (IC hs m) g st)
    (hm : Match (cC.envAt k g st.data) vC.S0 st1.data) :
    bytesOf st1.data.dmem (g 17 + BitVec.ofNat 64 32) 32 =
      adrsF (idxF m) (g 18).toNat 0 (sF m (g 18).toNat) := by
  obtain ⟨⟨hz, hV, hM, hr, h14, hK⟩, h19⟩ := id hA.p
  have h3 : g 3 = m.regs.get64 .rdx := Fixed.rdx (m0 := E0 hs m) hA.fixed
  have h2 : g 2 = lvF m := Fixed.rcx (m0 := E0 hs m) hA.fixed
  have hS := hV.sep
  have hcn := hS.nw (lvF m, 192) (by simp [own])
  have hlv := hK.1 4 (lvF m, 192) rfl (by omega)
  have hmap := hS.map (lvF m, 192) (by simp [own])
  have hX := evS1 hA
  leaf_bytes hA hm [f1 := (0, 32, 8), f2 := (0, 40, 8), f3 := (0, 48, 4, .lit 50331648), f4 := (0, 52, 4),
    f5 := (0, 56, 4), f6 := (0, 60, 4)]
  rw [show (32 : Nat) = 8 + (8 + (4 + (4 + (4 + 4)))) from rfl, X86.Auto.Pfx.bytesOf_add, X86.Auto.Pfx.bytesOf_add,
    X86.Auto.Pfx.bytesOf_add, X86.Auto.Pfx.bytesOf_add, X86.Auto.Pfx.bytesOf_add]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, f1, f2, f3, f4, f5, f6]
  have e : ∀ n v, leBytesOf n v = (List.range n).map (byteOf v) := fun _ _ => rfl
  simp only [Sym.eval, hX, e]
  have p1 : (List.range 8).map (byteOf 0#64) = NewCall0SModel.be32 0 ++ [0, 0, 0, 0] := by decide
  have p2 := NewCall0SKit14.be64_bswap_shl (g 3)
  unfold NewCall0XModel.lo8 at p2
  have p3 : (List.range 4).map (byteOf 50331648#64) = NewCall0SModel.be32 3 := by decide
  have p4 := be32_shl24' (g 3)
  have p5 : (List.range 4).map (byteOf 0#64) = NewCall0SModel.be32 0 := by decide
  have hr14 : (cC.envAt k g st.data).regs .r14 = BitVec.ofNat 64 (1024 * (g 18).toNat) := h14
  have p6 := NewCall0SBytes.be32_swap (UnOp.apply .trunc .W32
    (BinOp.apply .add .W64 (word m.dmem (lvF m + BitVec.ofNat 64 (8 * (g 18).toNat)))
      (BitVec.ofNat 64 (1024 * (g 18).toNat))))
  have p6' : NewCall0SModel.be32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64
      (word m.dmem (lvF m + BitVec.ofNat 64 (8 * (g 18).toNat))) (BitVec.ofNat 64 (1024 * (g 18).toNat)))).toNat =
      NewCall0SModel.be32 ((g 18).toNat * 2 ^ 10 + sF m (g 18).toNat) := by
    apply be32_congr
    rw [apTrunc32, ap_add]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, sF]
    have := (word m.dmem (lvF m + BitVec.ofNat 64 (8 * (g 18).toNat))).isLt
    omega
  simp only [ap_add, vars_envAt, hr14] at p6 p6' ⊢
  have h3' : (g 3).toNat = idxF m := by rw [h3]; rfl
  rw [p1, p2, p3, p4, p5, p6, p6']
  unfold adrsF NewCall0SModel.adrs
  simp only [List.append_assoc, h3']

end

end

end X86.Auto.FRec
