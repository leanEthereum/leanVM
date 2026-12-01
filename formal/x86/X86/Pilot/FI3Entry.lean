module

public import X86.Pilot.FI3Loop
public import X86.Pilot.AllocZeroed

/-!
# `Vec<Coord>::from_iter` over `&[C]` by `coord`, the entry's facts

The entry's environment (`EE`: the frame, the iterator, `out`), the binary's count `n` (`mulhi` by the inverse of 3,
then a shift: `nS_eval`), its tests (`ovf_true`, `zC_iff`, `eC_iff`), the frame words after the pushes (`cf_entry`)
and the empty `Vec`'s return (`exit0`).
-/

namespace X86.Pilot.FI3

open X86.Sym X86.Code.F.From_iter_1798d114 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

theorem mulhi_nat (x y : BitVec 64) : (BinOp.apply .mulhi .W64 x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64, Width.bits, BitVec.unsigned]
  rw [BitVec.toNat_ofInt]
  have hx := x.isLt
  have hy := y.isLt
  have h1 : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hx hy
  rw [Int.shiftRight_eq_div_pow]
  have h2 : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul h1
  omega

theorem div24 {L n : Nat} (h : L = 24 * n) (hl : L < 2 ^ 64) : 12297829382473034411 * L / 2 ^ 64 = 16 * n := by
  omega

section
variable [Labels]

/-- The binary's count. -/
theorem nS_eval {E : Env} {n : Nat} (hx : (lenS.eval E).toNat = 24 * n) : nS.eval E = BitVec.ofNat 64 n := by
  have hl := (lenS.eval E).isLt
  have h1 : (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 12297829382473034411) (lenS.eval E)).toNat = 16 * n := by
    rw [mulhi_nat, hx, show (BitVec.ofNat 64 12297829382473034411).toNat = 12297829382473034411 from rfl]
    exact div24 rfl (by omega)
  show BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 12297829382473034411) (lenS.eval E))
    (BitVec.ofNat 64 4) = _
  generalize BinOp.apply .mulhi .W64 (BitVec.ofNat 64 12297829382473034411) (lenS.eval E) = y at h1
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  rw [show y.ushiftRight 4 = y >>> 4 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h1,
    BitVec.toNat_ofNat]
  omega

theorem s32_eval {E : Env} {n : Nat} (hx : (lenS.eval E).toNat = 24 * n) :
    s32.eval E = BitVec.ofNat 64 (32 * n) := by
  show BinOp.apply .shl .W64 (nS.eval E) (BitVec.ofNat 64 5) = _
  rw [nS_eval hx, Coord.shl5]

/-- The overflow test passes for `32 n ≤ isize::MAX - 7`. -/
theorem ovf_true {E : Env} {n : Nat} (hx : (lenS.eval E).toNat = 24 * n) (hn : 32 * n ≤ 9223372036854775800) :
    ovfC.eval E = true := by
  have hc : (BitVec.ofNat 64 9223372036854775800).toNat = 9223372036854775800 := rfl
  have hc2 : (BitVec.ofNat 64 13835058055282163688).toNat = 13835058055282163688 := rfl
  have h32 : (BitVec.ofNat 64 (32 * n)).toNat = 32 * n := by rw [BitVec.toNat_ofNat]; omega
  have hu : (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 (32 * n)) (BitVec.ofNat 64 9223372036854775800) &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 (32 * n)) (BitVec.ofNat 64 9223372036854775800)) = false := by
    rcases Nat.lt_or_eq_of_le hn with hlt | heq
    · have e : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (32 * n)) (BitVec.ofNat 64 9223372036854775800) = true := by
        simp only [CmpOp.apply, low_W64, BitVec.ult, h32, hc, decide_eq_true_eq]
        exact hlt
      rw [e]
      rfl
    · have e : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (32 * n)) (BitVec.ofNat 64 9223372036854775800) = true := by
        simp only [CmpOp.apply, low_W64, beq_iff_eq]
        exact BitVec.eq_of_toNat_eq (by rw [h32, hc]; exact heq)
      rw [e, Bool.not_true, Bool.and_false]
  have hv : (!CmpOp.apply .ult .W64 (lenS.eval E) (BitVec.ofNat 64 13835058055282163688) &&
      !CmpOp.apply .eq .W64 (lenS.eval E) (BitVec.ofNat 64 13835058055282163688)) = false := by
    have e : CmpOp.apply .ult .W64 (lenS.eval E) (BitVec.ofNat 64 13835058055282163688) = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, hx, hc2, decide_eq_true_eq]
      omega
    rw [e]
    rfl
  simp only [ovfC, SBool.eval, Sym.eval]
  refine (AllocZeroed.orflags _ _ _ _).trans ?_
  rw [s32_eval hx, hu, hv]
  rfl

theorem zC_iff {E : Env} {n : Nat} (hx : (lenS.eval E).toNat = 24 * n) (hn : 32 * n ≤ 9223372036854775800)
    {b : Bool} (h : zC.eval E = b) : b = true ↔ n = 0 := by
  simp only [zC, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [s32_eval hx] at h
  rw [← h, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem eC_iff {E : Env} {n : Nat} (hx : (lenS.eval E).toNat = 24 * n) {b : Bool} (h : eC.eval E = b) :
    b = true ↔ n = 0 := by
  have hs : (lenS.eval E) = E.load 1 8 8 - E.load 1 0 8 := by
    simp only [lenS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  simp only [eC, SBool.eval, CmpOp.apply, low_W64, Sym.eval] at h
  rw [← h, beq_iff_eq]
  rw [hs] at hx
  constructor
  · intro he
    rw [he, BitVec.sub_self] at hx
    simp at hx
    omega
  · intro hn
    rw [hn, BitVec.toNat_sub] at hx
    have ha := (E.load 1 8 8).isLt
    have hb := (E.load 1 0 8).isLt
    exact BitVec.eq_of_toNat_eq (by omega)

end

variable [XHostV] [AllocModel]

/-- The entry's environment. -/
noncomputable abbrev EE (m : MachineData) (r : BitVec 64) : Env :=
  Env.ofMachine m [(B m, 136), (itOf m, 24), (outOf m, 24)] (fun _ => 0) r

theorem ee_wf {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (r : BitVec 64) :
    (Env.ofMachine d [(B m, 136), (itOf m, 24), (outOf m, 24)] (fun _ => 0) r).WF := by
  obtain ⟨g1, g2, g3⟩ := geo hpre
  have hkm := kmap hpre hk
  have him := hpre.iMap.of_kept hk
  have hom := hpre.oMap.of_kept hk
  pre_facts hpre
  have hnF : nF m = 112 * dM m + stack + 272 := rfl
  have g4 := hpre.iF
  have g5 := hpre.oF
  have g6 := hpre.io
  unfold Apart at g4 g5 g6
  have hb : (B m).toNat + 136 ≤ 2 ^ 64 := by omega
  have hbi : (itOf m).toNat + 24 ≤ (B m).toNat ∨ (B m).toNat + 136 ≤ (itOf m).toNat := by omega
  have hbo : (outOf m).toNat + 24 ≤ (B m).toNat ∨ (B m).toNat + 136 ≤ (outOf m).toNat := by omega
  clear g4 g5
  env_auto

omit [AllocModel] in
theorem ee_match {m : MachineData} (r : BitVec 64) : Match (EE m r) SE m :=
  match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 128).trans (bk m)).symm,
    ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
    trivial trivial trivial

theorem ld1 {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {r : BitVec 64} {o : Nat}
    (ho : o + 8 ≤ 24) :
    (Env.ofMachine d [(B m, 136), (itOf m, 24), (outOf m, 24)] (fun _ => 0) r).load 1 o 8 =
      word d.dmem (itOf m + BitVec.ofNat 64 o) :=
  load_eq (r := 1) rfl (hpre.iMap.of_kept hk) ho

theorem lenS_ee {m : MachineData} (hpre : Pre m) (r : BitVec 64) : (lenS.eval (EE m r)).toNat = 24 * nOf m := by
  have hs : lenS.eval (EE m r) = (EE m r).load 1 8 8 - (EE m r).load 1 0 8 := by
    simp only [lenS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hs, ld1 hpre (Kept.refl _) (by decide), ld1 hpre (Kept.refl _) (by decide), add_ofNat_zero]
  exact len24 hpre.d24

/-- A frame word after an entry walk that pushed. -/
theorem cf_entry {m : MachineData} (hpre : Pre m) {r : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (EE m r) S st.data) (hp : pushOk S = true) (hr : S.regions = [136, 24, 24]) :
    CallFrame m (B m) (ws m) st.data := by
  have hwf := ee_wf hpre (Kept.refl _) r
  have hkm := kmap hpre (Kept.refl _)
  have hW : ∀ o, o + 8 ≤ 136 →
      word st.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (EE m r) :=
    fun o ho => hm.word hwf (r := 0) (sz := 136) (by rw [hr]; rfl) rfl ho
  simp only [pushOk, pushes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨h80, h88, h96, h104, h112, h120⟩, h128⟩ := hp
  refine ⟨fun p hp => ?_, hm.df, hm.kept hwf⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hW 80 (by decide), h80]; rfl
  · rw [hW 88 (by decide), h88]; rfl
  · rw [hW 96 (by decide), h96]; rfl
  · rw [hW 104 (by decide), h104]; rfl
  · rw [hW 112 (by decide), h112]; rfl
  · rw [hW 120 (by decide), h120]; rfl
  · rw [hW 128 (by decide), h128]
    show (EE m r).load 0 128 8 = _
    rw [load_eq (r := 0) rfl hkm (by decide), bk]

end

end X86.Pilot.FI3
