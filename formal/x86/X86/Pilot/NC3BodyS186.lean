module

public import X86.Pilot.NC3BodyIface
public import X86.Pilot.NC3BodyKit2
public import X86.Pilot.NC3BodyS186Walks

/-!
# `product::polynomial`'s pool task (`New_call_3`): a run's head

Run `x`'s head (186) to pack 0's head (218) (`s186`): `js[x] / 8 < 200` (the `ud2` leaf refuted by the positions),
`bits[js[x] / 8]` (`rcx_val`, `js_div`), the three rows' pointers. `kz_same`: `Kz` through a walk writing nothing.
-/

namespace X86.Pilot.NC3BodyS186

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit
open X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface X86.Pilot.NC3BodyS186Walks

@[expose] public section

/-- `js[x] / 8`, by the shift. -/
theorem js_shr {r z x : Nat} (hr : r < 5) (hz : z < 8) (hx : x < 5) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 (jsN r z x)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (40 * r + z + 8 * x) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [show (BitVec.ofNat 64 (jsN r z x)).ushiftRight 3 = BitVec.ofNat 64 (jsN r z x) >>> 3 from rfl,
    BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.shiftRight_eq_div_pow]
  unfold jsN
  rw [Nat.mod_eq_of_lt (show 320 * r + 8 * z + 64 * x < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show 40 * r + z + 8 * x < 18446744073709551616 by omega)]
  omega

/-- The chunk's address: `bits + 1536 a`. -/
theorem rcx_val (b : BitVec 64) {a : Nat} (_ha : a < 200) :
    BinOp.apply .add .W64 b (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 a)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 9)) =
      b + BitVec.ofNat 64 (1536 * a) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 9) = 9 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Width.bits, Nat.reducePow]
  omega

theorem js_div {r z x : Nat} (hz : z < 8) (hx : x < 5) : 40 * r + z + 8 * x = chunkOf (40 * r + 5 * z + x) := by
  unfold chunkOf
  omega

variable [AllocModel] [XHostV]

/-- **`Kz` through a walk writing nothing**, RSP, RBP, RBX, R13, R14 and DF kept. -/
theorem kz_same {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} {r z : Nat}
    {st st' : MachineState} (hK : Kz c m i j d0 sp bp r z st)
    (hf : SameOutside st.data.dmem st'.data.dmem (limF m []))
    (hrsp : rspOf st'.data = F m + BitVec.ofNat 64 32)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hrbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hr13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hr14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Kz c m i j d0 sp bp r z st' := by
  have hno : ∀ p, ¬limF m [] p := fun p ⟨q, hq, _⟩ => by simp at hq
  have hw : ∀ o, fw m st'.data.dmem o = fw m st.data.dmem o := fun o => hf.word fun _ _ h => hno _ h
  have hbk := bk_keep hpre hK.kr.kt.bk hf (fun p h => absurd h (hno p)) (fun p h => absurd h (hno p)) hrsp hrbp hrbx
    hr13 hr14 hdf hk
  exact ⟨kr_of hK.kr hbk (fun o _ => hw o) fun w hw' => (hf.word fun _ _ h => hno _ h).trans (hK.kr.acc w hw'),
    hK.lr, hK.lz, (hw 192).trans hK.w192, (hw 200).trans hK.w200, (hw 208).trans hK.w208,
    fun c hc => (hw _).trans (hK.pos c hc)⟩

end

end X86.Pilot.NC3BodyS186
