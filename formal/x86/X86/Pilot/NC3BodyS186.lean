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

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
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

variable [AllocModel] [XHost]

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

/-- **Run `x`'s head**: the bounds check, the chunk and the rows, to pack 0's head. -/
theorem s186 {k : Nat} (hp : Placed code k) {BP : MachineData → Prop} : S186 k BP := by
  intro m hpre _ i j d0 sp bp r z x st hH
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hH.kz
  have hI := hK.kr.kt.bk.it
  have hk := hI.fx.cf.kept
  have hx := hH.lx
  have hr := hK.lr
  have hz := hK.lz
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  obtain ⟨lv, hw, hall⟩ := wX_some hx
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SXr x) st.data := by match_auto using [SXr, fr] [hI.rsp, hI.fx.rbp, hH.rdx]
  have hjs : E.load 0 (256 + 8 * x) 8 = BitVec.ofNat 64 (jsN r z x) := by
    rw [load_eq rfl hmF (by omega)]
    exact hK.pos x hx
  have h56 : E.load 0 56 8 = bp := by
    rw [load_eq rfl hmF (by decide)]
    exact hK.kr.kt.bk.w56
  have h216 : E.load 0 216 8 = 200 := by
    rw [load_eq rfl hmF (by decide)]
    exact hK.kr.kt.w216
  have hjv : (jsS x).eval E = BitVec.ofNat 64 (40 * r + z + 8 * x) := by
    show BinOp.apply .shr .W64 (E.load 0 (256 + 8 * x) 8) (BitVec.ofNat 64 3) = _
    rw [hjs, js_shr hr hz hx]
  refine walk_cases hp hw hwf (fun lf hl => ?_) hH.pc hm fun lf hl st' ⟨hm', hc, hpc'⟩ => ?_
  · have h := hall lf hl
    unfold xLeaf at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1]; trivial
    · unfold okC at h
      ok_split h with hst a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
      rw [hst]; trivial
  have h := hall lf hl
  unfold xLeaf at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2] at hc
    have h1 := hc.1
    change (!(CmpOp.apply .ult .W64 ((jsS x).eval E) (E.load 0 216 8))) = true at h1
    rw [hjv, h216] at h1
    have hlt : (BitVec.ofNat 64 (40 * r + z + 8 * x)).ult (BitVec.ofNat 64 200) = true := by
      rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [CmpOp.apply, low_W64] at h1
    rw [show (200 : BitVec 64) = BitVec.ofNat 64 200 from rfl, hlt] at h1
    exact absurd h1 (by decide)
  unfold okC at h
  ok_split h with hst hcd hf0 hax hcx hsi hdi hdx h8 h9 hkp hv hww hrg
  unfold frOk at hf0
  ok_split hf0 with hsp hbp
  unfold kp at hkp
  rw [hst] at hpc'
  have hf1 := frW hm' hwf hww (m := m) (sz := 35584) rfl (by decide)
  have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hno : ∀ p, ¬limF m [] p := fun p ⟨q, hq, _⟩ => by simp at hq
  have hwd : ∀ a, word st'.data.dmem a = word st.data.dmem a := fun a => hf1.word fun _ _ h => hno _ h
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm' hkp hq
  have hvr : ∀ q ∈ [RegMm.mm8, .mm9, .mm10, .mm11, .mm12], st'.data.zmms.get512 q = st.data.zmms.get512 q :=
    fun q hq => hm'.vregs q _ (beq_iff_eq.mp (List.all_eq_true.mp hv q hq))
  have hKz := kz_same hpre hK hf1 ((reg_of hm' hsp).trans (eval_ptr rfl 32))
    ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)) (hkp' .rbx (by simp)) (hkp' .r13 (by simp))
    (hkp' .r14 (by simp)) hm'.df hk1
  have hrow : ∀ y, (rowP y).eval E = F m + BitVec.ofNat 64 (736 + 2048 * y) := fun y => eval_ptr rfl _
  refine .done _ ⟨hpc', hKz, hx, by decide, reg_of hm' h8, reg_of hm' h9, ?_, (reg_of hm' hsi).trans (hrow x),
    (reg_of hm' hdi).trans (hrow _), (reg_of hm' hdx).trans (hrow _), reg_of hm' hax,
    ⟨(hvr .mm8 (by simp)).trans hH.vr.y8, (hvr .mm9 (by simp)).trans hH.vr.y9, (hvr .mm10 (by simp)).trans hH.vr.y10,
      (hvr .mm11 (by simp)).trans hH.vr.y11, (hvr .mm12 (by simp)).trans hH.vr.y12⟩,
    (hwd _).trans hH.w104, fun c hc n hn l hl => (hwd _).trans (hH.ext c hc n hn l hl),
    fun t w a b c => (hwd _).trans (hH.bits t w a b c)⟩
  rw [reg_of hm' hcx]
  show BinOp.apply .add .W64 (E.load 0 56 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 ((jsS x).eval E)
    (BinOp.apply .mul .W64 ((jsS x).eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 9)) = _
  rw [h56, hjv, rcx_val bp (by omega), js_div hz hx]

end

end X86.Pilot.NC3BodyS186
