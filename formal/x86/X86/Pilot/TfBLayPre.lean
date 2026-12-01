module

public import X86.Pilot.TfBSlice
public import X86.Pilot.LayDefs

/-!
# `transform_block`: `layers`' precondition

At the call to `layers` (RSP 32 above `Bm`, the `Vec` of the `2^g` chunks at RSI): `Lay.Pre` (`layPre`), the chunks
`sub` words each, apart from each other, the `Vec`, the stack and the registry.

`layers`' contract is taken with its registry fact (`LayPost`): the entries at data memory kept (its own block is
fresh, so never one of them). `Lay.Post` alone states entries kept or gone, and `free` needs the `Vec`'s.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Transform_block_d4d1c2fa
open X86.Cfg

@[expose] public section

/-- Parts of apart ranges are apart. -/
theorem apart_sub {a b a' b' : BitVec 64} {n k n' k' : Nat} (h : Apart a n b k) (h1 : a.toNat ≤ a'.toNat)
    (h2 : a'.toNat + n' ≤ a.toNat + n) (h3 : b.toNat ≤ b'.toNat) (h4 : b'.toNat + k' ≤ b.toNat + k) :
    Apart a' n' b' k' := by
  unfold Apart at *
  omega

section
variable [AllocModel] [XHostV]

/-- `layers`' contract with the registry's entries at data memory kept. -/
def LayPost (m m' : MachineData) : Prop :=
  Lay.Post m m' ∧ ∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q

omit [XHostV] in
/-- A memory that agrees with the entry's outside `FrS` and a fresh block agrees outside `Fr`. -/
theorem fr_of_frS {m : MachineData} {v : BitVec 64} {n : Nat}
    (hF : ∀ i < n, m.dmem.get? (v + BitVec.ofNat 64 i) = none) {d : DataMem}
    (h : SameOutside m.dmem d (fun q => FrS m q ∨ InRange v n q)) : SameOutside m.dmem d (Fr m) :=
  h.mono fun q hq => hq.elim frS_fr fun hq => by
    refine .inr (.inr (.inr (.inr ?_)))
    have e : v + BitVec.ofNat 64 (q - v).toNat = q := by
      rw [ofNat_toNat64, BitVec.add_comm]; exact BitVec.sub_add_cancel q v
    have := hF _ hq
    rwa [e] at this

/-- **`layers`' precondition** at the call. -/
theorem layPre {m d : MachineData} (hpre : Pre m) {v : BitVec 64} (hsp : rspOf d = Bm m + BitVec.ofNat 64 32)
    (hdi : d.regs.get64 .rdi = selfOf m) (hsi : d.regs.get64 .rsi = v)
    (hdx : d.regs.get64 .rdx = BitVec.ofNat 64 (cnt m)) (hcx : d.regs.get64 .rcx = BitVec.ofNat 64 (layOf m))
    (hvec : VecAt m v (cnt m) d) (hkd : Kept m.dmem d.dmem)
    (hfs : SameOutside m.dmem d.dmem (fun q => FrS m q ∨ InRange v (16 * cnt m) q)) (hdf : d.df = m.df) :
    Lay.Pre d := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  have hsub := hpre.sub
  have hlen := hpre.lenLt
  have hc8 := cnt8 m
  have hg3 := gle3 m
  have hc1 : 1 ≤ cnt m := Nat.two_pow_pos _
  have hsl := hpre.slot (j := 0) hc1
  have hF := hvec.fresh
  have hfr := fr_of_frS hF.2.1 hfs
  have hsp' : (rspOf d).toNat = (rspOf m).toNat - 144 := by rw [hsp, bm_sub m 32 (by omega) (by omega),
    toNat_below (by omega)]
  have hWR : (Lay.W d).toNat = (rspOf m).toNat - 144 - (stack + 192) := by
    unfold Lay.W WR; rw [toNat_below (by rw [hsp']; omega), hsp']
  obtain ⟨kM, kN, kG, -, -⟩ := hpre.win (b := Lay.W d) (k := stack + 200) (by omega) (by unfold wN; omega)
  have hWv : Apart (Lay.W d) (stack + 200) v (16 * cnt m) := apart_of_fresh hF.2.1 hF.1 kM (by omega) (by omega)
  have hnW : ∀ {a a' : BitVec 64} {n n' : Nat}, Apart a n (W m) (wN m) → a.toNat ≤ a'.toNat →
      a'.toNat + n' ≤ a.toNat + n → Apart a' n' (Lay.W d) (stack + 200) := fun h h1 h2 =>
    apart_sub h h1 h2 (by omega) (by unfold wN; omega)
  have hn : Lay.nOf d = cnt m := by
    show (d.regs.get64 .rdx).toNat = _; rw [hdx]; exact toN (by omega)
  have hgd : Lay.gOf d = gOf m := by unfold Lay.gOf; rw [hn]; exact Nat.log2_two_pow
  have hrs : Lay.rsOf d = v := hsi
  have hrl : ∀ k < cnt m, Lay.rl d k = BitVec.ofNat 64 (subOf m) := fun k hk => by
    unfold Lay.rl; rw [hrs]; exact (hvec.sl k hk).2
  have hrp : ∀ k < cnt m, Lay.rp d k = blkAt m (subOf m * k) := fun k hk => by
    unfold Lay.rp; rw [hrs]; exact (hvec.sl k hk).1
  have hL : Lay.LOf d = subOf m := by unfold Lay.LOf; rw [hrl 0 hc1]; exact toN (by omega)
  have hbN := hpre.bNw
  unfold NoWrap at hbN
  have hblk : ∀ k < cnt m, (blkAt m (subOf m * k)).toNat = (blkOf m).toNat + 8 * (subOf m * k) := fun k hk => by
    have := hpre.slot hk
    have := Nat.mul_le_mul_left (subOf m) (Nat.le_of_lt hk)
    unfold blkAt; rw [toNat_add_ofNat _ _ (by omega)]
  have hslot : ∀ k < cnt m, 8 * (subOf m * k) + 8 * subOf m ≤ 8 * lenOf m := fun k hk => by
    have := hpre.slot hk; omega
  have hBv : Apart (blkOf m) (8 * lenOf m) v (16 * cnt m) :=
    apart_of_fresh hF.2.1 hF.1 hpre.bMap (by omega) (by omega)
  have hly : Lay.layOf d = layOf m := by
    show (d.regs.get64 .rcx).toNat = _; rw [hcx]; exact toN (BitVec.isLt _)
  have hs : Lay.selfOf d = selfOf m := hdi
  have hst := self_words hpre hfr
  refine ⟨⟨by rw [hsp']; omega, kM.of_kept hkd, kN, kG, hdf.trans hpre.df⟩, by rw [hn, hgd]; rfl, by omega,
    ?_, ?_, ?_, ?_,
    fun k hk => by rw [hrl k (by rwa [hn] at hk), hrl 0 hc1], by rw [hL]; omega, fun k hk => ?_,
    fun k hk k' hk' hne => ?_, by rw [hs]; exact hpre.self.map.of_kept hkd, by rw [hs]; exact hpre.self.nw, ?_,
    by rw [hs]; exact hpre.self.g, fun i hi => ?_,
    hpre.tb.map.of_kept hkd, hpre.tb.nw, by rw [hpre.tb.word0 hpre hfr (by omega)]; exact hpre.g0,
    by rw [hpre.tb.word hpre hfr (o := 8) (by omega)]; exact hpre.g1, ?_, hpre.tb.g⟩
  · rw [hrs, hn]; exact hF.2.2.1
  · rw [hrs, hn]; exact hF.1
  · rw [hrs, hn]; exact hWv.symm
  · rw [hrs, hn]; exact hF.2.2.2
  · rw [hn] at hk
    have h1 := hblk k hk
    have h2 := hslot k hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hrp k hk, hL, hrs, hn]
    · exact (hpre.bMap.of_kept hkd).shift (by omega)
    · exact hpre.bNw.shift (by omega) (by have := hsub.2.2.2.2; omega)
    · exact hnW hpre.bW (by omega) (by omega)
    · exact apart_sub hpre.bG (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    · exact apart_sub hBv (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    · exact (apart_sub hpre.tb.b (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)).symm
  · rw [hn] at hk hk'
    rw [hrp k hk, hrp k' hk', hL]
    have h1 := hblk k hk
    have h2 := hblk k' hk'
    unfold Apart
    rw [h1, h2]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := Nat.mul_le_mul_left (subOf m) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
    · have := Nat.mul_le_mul_left (subOf m) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
  · rw [hs]; exact hnW hpre.self.w (Nat.le_refl _) (Nat.le_refl _)
  · rw [hgd] at hi
    have hir : i < rOf m := by have := Nat.min_le_left (rOf m) 3; unfold gOf at hi; omega
    obtain ⟨e1, e2, e3⟩ := hst (layOf m + i)
    have hR := hpre.rows i hir
    rw [hly, hs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (TransformCache.startAt d.dmem (selfOf m) (layOf m + i)).toNat ≤
        (X86.word d.dmem (selfOf m + BitVec.ofNat 64 16)).toNat
      rw [e1, e3]; exact hpre.rowSt i hir
    · show layOf m + i ≤ (X86.word d.dmem (selfOf m + BitVec.ofNat 64 16) -
        TransformCache.startAt d.dmem (selfOf m) (layOf m + i)).toNat
      rw [e1, e3]; exact hpre.rowLy i hir
    · show Mapped d.dmem (TransformCache.rowAt d.dmem (selfOf m) (layOf m + i)) (8 * (layOf m + i))
      rw [e2]; exact hR.map.of_kept hkd
    · show NoWrap (TransformCache.rowAt d.dmem (selfOf m) (layOf m + i)) (8 * (layOf m + i))
      rw [e2]; exact hR.nw
    · show Apart (TransformCache.rowAt d.dmem (selfOf m) (layOf m + i)) (8 * (layOf m + i)) (Lay.W d) (stack + 200)
      rw [e2]; exact hnW hR.w (Nat.le_refl _) (Nat.le_refl _)
    · show Apart (TransformCache.rowAt d.dmem (selfOf m) (layOf m + i)) (8 * (layOf m + i)) base size
      rw [e2]; exact hR.g
  · exact hnW hpre.tb.w (Nat.le_refl _) (Nat.le_refl _)

end

end

end X86.Pilot.TfB
