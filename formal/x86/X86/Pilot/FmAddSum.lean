module

public import X86.Pilot.FmAddPushN
public import X86.Pilot.FmAddTermOk

/-!
# `leaf::Formula::add`: `Sum`'s entry

`sumStep`: `SumOk`. `wE6` returns on an empty sum (the constant and the terms unchanged) or reaches the loop's head
with the first element at RDI and `32 len` in RBP.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem shl5 {n : Nat} (h : n < 2 ^ 59) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (BitVec.toNat (low Width.W8 (BitVec.ofNat 64 5)) &&& shiftMask Width.W64) = 5 from by decide]
  simp only [Width.bits, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n * 2 ^ 5 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 32 * n < 2 ^ 64 by omega)]
  omega

/-- **`Sum`'s entry**: an empty sum returns, else the loop's head before the first element. -/
theorem sumStep {k : Nat} : SumOk k := by
  intro hp hc m hpre cs hcs
  have hd := hpre.dec
  have hfit := hpre.fit
  rw [hcs] at hd hfit
  cases hd with
  | sum htag hmap hq hl hlt hnw hY hels =>
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hwf : (EE m 0).WF := ee_wf hpre
  have hm : Match (EE m 0) (SE 6) m := ee_match hpre (by decide) htag
  have hl24 : (EE m 0).load 1 24 8 = BitVec.ofNat 64 cs.length := by
    rw [load_eq (r := 1) rfl hmap (by decide)]; exact hl
  have hl16 : (EE m 0).load 1 16 8 = word m.dmem (cP m + BitVec.ofNat 64 16) := load_eq (r := 1) rfl hmap (by decide)
  have hcnt : cnt (.sum cs) = cntL cs := rfl
  ok_split wE6_ok with ssp scs sww sr bp di ax cx r9 r15 bx sp1 spu sww1 sr1
  walk_leaves hp wE6 hwf rfl hm [] as st1 hm1 hc1 hpc1
  · have hz : cs.length = 0 := by leaf_nat hc1 [hl24]
    have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero hz
    subst hcs0
    have hkm := bMap hpre (Kept.refl _)
    have hfr1 := fr_entry hpre hwf hm1 sww
    have hwin : SameOutside m.dmem st1.data.dmem (InRange (W (nK m) m) (stack + nK m)) :=
      hfr1.mono fun q h => frame_in hpre h
    have hmid := mid_keep hpre (hwin.mono fun q h => .inl h) (hm1.kept hwf) (n := 0) (by have := hpre.fit; omega)
    rw [kAt_keep hpre hwin] at hmid
    have hres : res m = (ts0 m, kv0 m) := by rw [res, hcs]; rfl
    refine .done _ (.inl ⟨rfl, ?_⟩)
    rw [hres]
    refine ⟨exit_ret (r := 0) rfl hkm (o := 216) (by decide) (by rw [bk]) hpc1,
      exit_rsp hm1 rfl ssp (k := 224) (by rw [← bk m, BitVec.add_assoc]; congr 1), hmid,
      fun q hq => reg_cs hm1 scs hq, hmid.ko, hm1.df⟩
  · have hne : cs.length ≠ 0 := by leaf_nat hc1 [hl24]
    have hcf := cf_entry hpre hm1 spu sr1
    have hfr1 := fr_entry hpre hwf hm1 sww1
    have hwin : SameOutside m.dmem st1.data.dmem (InRange (W (nK m) m) (stack + nK m)) :=
      hfr1.mono fun q h => frame_in hpre h
    have hmid := mid_keep hpre (hwin.mono fun q h => .inl h) (hm1.kept hwf) (n := cntL cs) (by omega)
    rw [kAt_keep hpre hwin] at hmid
    refine .done _ (.inr ⟨_, ⟨hcs, hq, hlt, hnw, hY, hels⟩, ⟨hpc1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      (reg_of hm1 sp1).trans (eval_ptr rfl 16), hcf.words, hcf.df, hmid⟩⟩)
    · rw [show reg st1.data .rdi = _ from reg_of hm1 di]
      show (EE m 0).load 1 16 8 = _
      rw [hl16, hq, Nat.mul_zero, add_ofNat_zero]
    · rw [show reg st1.data .rbp = _ from reg_of hm1 bp]
      show BinOp.apply .shl .W64 ((EE m 0).load 1 24 8) (BitVec.ofNat 64 5) = _
      rw [hl24, shl5 hlt]; rfl
    · exact reg_of hm1 ax
    · exact reg_of hm1 cx
    · exact reg_of hm1 r9
    · exact reg_of hm1 r15
    · exact reg_of hm1 bx

end

end X86.Pilot.FmAdd
