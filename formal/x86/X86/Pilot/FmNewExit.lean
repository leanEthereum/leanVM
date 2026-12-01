module

public import X86.Pilot.FmNewKit

/-!
# `leaf::Formula::new`: the exit (70)

`exitStep`: `ExitOk`. `wX` reads `kappa` and `rows` from the `Block`, writes the `Formula` at `out` (the vector's header
from the frame, `offset`, `1 << kappa`, `rows`, the constant) and returns.
-/

namespace X86.Pilot.FmNew

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm Blk Fm)
open X86.Pilot.StackOpenDefs (at')
open X86.Code.F.New_180f7a81 (code)

@[expose] public section

theorem wordN1_small {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 256)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 1 = BitVec.ofNat 64 v := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
  have hl := loadInt_of_get? d a 1 (fun _ => y) (fun i hi => by (obtain rfl : i = 0 := by omega); exact hy)
  have e := byteOf_word hm h (i := 0) (by decide)
  rw [hy, Option.getD_some] at e
  unfold wordN
  rw [hl, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast]
  simp only [Nat.ofBytes, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, e, BitVec.toNat_ofNat]
  have hy8 : (UInt8.ofNat (v % 2 ^ 64 / 256 ^ 0)).toNat = v := by
    rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]; exact Nat.mod_eq_of_lt hv
  congr 1
  omega

theorem size_eval [Labels] (E : Env) {k : Nat} (hk : k < 64) (h : E.load 1 64 1 = BitVec.ofNat 64 k) :
    sizeS.eval E = BitVec.ofNat 64 (2 ^ k) := by
  simp only [sizeS, Sym.eval, BinOp.apply, UnOp.apply, shiftCount, Gf2.low8_replaceLow, low_W64, ext_W64, h]
  have e : (low .W8 (ext .W8 (low .W8 (BitVec.ofNat 64 k)))).toNat &&& shiftMask .W64 = k := by
    simp only [low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, shiftMask, Width.bits]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mod_eq_one.mpr
    (by decide), Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)]

variable [XHostV] [AllocModel] {K : Nat} {b : Blk}

omit [AllocModel] in
theorem accN_n (m : MachineData) : accN b m (nOf b m) =
    foldN (FmAdd.gpw m) (pubOf m) b.coords (alOf m) (betaOf m) := by
  unfold accN foldN nOf
  rw [List.take_of_length_le (by simp [alOf, StackOpenDefs.esAt])]

/-- **The exit**. -/
theorem exitStep {k : Nat} : ExitOk K b k := by
  intro hp m hpre st hX
  have hI := hX.inv
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hbm := frameN hpre hI.kept
  have hblm : Mapped st.data.dmem (blkP m) 80 := fun i hi => hI.kept _ (hpre.blk i hi).1
  have hom : Mapped st.data.dmem (outOf m) 64 := hpre.oM.of_kept hI.kept
  have hfn := fNw hpre
  have hbn := hpre.blkNw
  have hon := hpre.oN
  have hbw : Apart (W K m) (stack + K + 8) (blkP m) 80 :=
    apart_of_out hpre.stk.wNw (by omega) (by decide) fun i hi => (hpre.blk i hi).2.1
  have hoa : Apart (outOf m) 64 (rspOf m + 8#64) 16 :=
    apart_of_out hon (by decide) (by decide) fun i hi => (hpre.args i hi).2.2.2
  have hob : Apart (outOf m) 64 (blkP m) 80 :=
    apart_of_out hon (by decide) (by decide) fun i hi => (hpre.blk i hi).2.2.2
  have hba := hpre.bArgs
  have how := hpre.oW
  unfold NoWrap at hfn hbn hon
  unfold Apart at hbw hoa hob hba how
  rw [g5] at hoa hba
  let E := Env.ofMachine st.data [(F m, 152), (blkP m, 80), (outOf m, 64)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SX st.data := by
    have h0 : Match E (init [152, 80, 64] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := blkP m) (n := 80) rfl, ofInt_natLit, add_ofNat_zero]; exact hX.rsi
    · rw [Env.base_eq (b := outOf m) (n := 64) rfl, ofInt_natLit, add_ofNat_zero]; exact hX.r15
  ok_split wX_ok with xsp xpo x0 x8 x16 x24 x32 x40 x48 x56 xww xr
  walk_leaves hp wX hwf hX.pc hm [] as st1 hm1 hc1 hpc1
  refine .done _ ?_
  obtain ⟨e1, e2, e3⟩ := exitN hX.words hbm hm1 xsp xpo hpc1
  have hO : ∀ o, o + 8 ≤ 64 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym wX.S0.mem 2 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 2) (sz := 64) (by rw [xr]; rfl) rfl ho
  have hL0 : ∀ o, o + 8 ≤ 152 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hbm ho
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m) 64) :=
    (frR hm1 hwf xww (r := 2) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_singleton] at hp
      subst hp
      simp only at h1 h2
      rw [inRange_iff (by omega)]
      omega
  have hO0 := hO 0 (by decide)
  have hO8 := hO 8 (by decide)
  have hO16 := hO 16 (by decide)
  rw [x0, add_ofNat_zero] at hO0
  rw [x8] at hO8
  rw [x16] at hO16
  have hd1 := hI.vec
  have hgr := hI.grown
  have hnot : ∀ q, InRange (ptrAt st.data.dmem (F m + BitVec.ofNat 64 48))
      (blkAt st.data.dmem (F m + BitVec.ofNat 64 48) 40) q → ¬InRange (outOf m) 64 q := fun q hq hq' => by
    have := hgr.1 _ hq (fun h => Nat.not_lt_zero _ h)
    rw [FmAdd.self_add_sub] at this
    have h2 := hpre.oM _ hq'
    rw [FmAdd.self_add_sub, this] at h2
    exact absurd h2 (by decide)
  have hcp : word st1.data.dmem (outOf m) = word st.data.dmem (F m + BitVec.ofNat 64 48) := by
    rw [hO0]; show E.load 0 48 8 = _; exact hL0 48 (by decide)
  have hpp : ptrAt st1.data.dmem (outOf m) = ptrAt st.data.dmem (F m + BitVec.ofNat 64 48) := by
    unfold ptrAt; rw [hO8, ← add_ofNat_add]; show E.load 0 56 8 = _; exact hL0 56 (by decide)
  have hll : lenAt st1.data.dmem (outOf m) = lenAt st.data.dmem (F m + BitVec.ofNat 64 48) := by
    unfold lenAt; rw [hO16, ← add_ofNat_add]; show (E.load 0 64 8).toNat = _; rw [hL0 64 (by decide)]
  have hcc : capAt st1.data.dmem (outOf m) = capAt st.data.dmem (F m + BitVec.ofNat 64 48) := by
    unfold capAt; rw [hcp]
  have hbk : blkAt st1.data.dmem (outOf m) 40 = blkAt st.data.dmem (F m + BitVec.ofNat 64 48) 40 := by
    unfold blkAt; rw [hcc]
  have hlive : ∀ q, live st1.data.dmem q = live st.data.dmem q := fun q => by
    rw [live_congr fun i hi => hf1 _ fun h => ?_]
    have hG := hpre.oG
    have hbN := base_nw (self := ‹AllocModel›)
    unfold Apart at hG
    unfold NoWrap at hbN
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hle := hd1.le
  have hwords : ∀ t < lenAt st.data.dmem (F m + BitVec.ofNat 64 48), ∀ o, o + 8 ≤ 40 →
      word st1.data.dmem (FmAdd.eA (ptrAt st.data.dmem (F m + BitVec.ofNat 64 48)) t + BitVec.ofNat 64 o) =
      word st.data.dmem (FmAdd.eA (ptrAt st.data.dmem (F m + BitVec.ofNat 64 48)) t + BitVec.ofNat 64 o) := by
    intro t ht o ho
    have hc0 : capAt st.data.dmem (F m + BitVec.ofNat 64 48) ≠ 0 := by omega
    have o4 := (hd1.own hc0).2.2.2.1
    unfold NoWrap at o4
    refine hf1.word fun i hi h => hnot _ ?_ h
    unfold blkAt
    simp only [hc0, ↓reduceIte]
    rw [FmAdd.eA_add, ← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have hvec : VecAt st1.data.dmem (outOf m) 40 := by
    refine ⟨by rw [hll, hcc]; exact hle, by rw [hcc]; exact hd1.capOk, fun h0 => ?_⟩
    rw [hcc] at h0 ⊢
    rw [hpp]
    obtain ⟨o1, o2, o3, o4, o5, -⟩ := hd1.own h0
    refine ⟨o1, by rw [hlive]; exact o2, o3.of_kept (hm1.kept hwf), o4, o5, ?_⟩
    refine apart_of_out o4 (by omega) (by decide) fun i hi hin => hnot _ ?_ (inRange_add (i := i) hpre.oN (by omega))
    unfold blkAt; simp only [h0, ↓reduceIte]; exact hin
  have hka := hpre.coords.kappa
  have hra := hpre.coords.rows
  have hkb : (Sym.load 1 64 1).eval E = BitVec.ofNat 64 b.kappa := by
    show E.load 1 64 1 = _
    rw [load_eqN (r := 1) rfl hblm (by decide), wordN_congr fun i hi => roN_keep hI.fr (by
      rw [← add_ofNat_add]; exact hpre.blk _ (by omega))]
    refine wordN1_small (fun i hi => by rw [← add_ofNat_add]; exact (hpre.blk _ (by omega)).1)
      (by have := hpre.kappa; omega) ?_
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← hka, Nat.mod_eq_of_lt (word _ _).isLt]
  have hres : res b m = ⟨(accN b m (nOf b m)).1, offOf m, 2 ^ b.kappa, b.rows, (accN b m (nOf b m)).2⟩ := by
    rw [accN_n]; rfl
  refine ⟨e1, e2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, e3, hI.kept.trans (hm1.kept hwf), hm1.df.trans hX.df⟩
  · exact hvec
  · rw [hpp, hll]; exact FmAdd.kinds_congr2 hI.kinds hwords
  · rw [hpp, hll, FmAdd.ents_congr2 hwords, hI.ents, hres]
  · rw [hO 24 (by decide), x24, hres]; show (reg st.data .rdx).toNat = _; rw [hX.rdx]; rfl
  · rw [hO 32 (by decide), x32, size_eval E hpre.kappa hkb, hres, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hpre.kappa)]
  · rw [hO 40 (by decide), x40, hres]
    show (E.load 1 72 8).toNat = _
    rw [load_eq (r := 1) rfl hblm (by decide), roN_word hI.fr fun i hi => by
      rw [← add_ofNat_add]; exact hpre.blk _ (by omega)]
    exact hra
  · rw [hO 48 (by decide), hO 56 (by decide), x48, x56, hres]
    show pair (reg st.data .rbx) (reg st.data .rbp) = _
    rw [hX.rbx, hX.rbp, FieldPowers.pair_split]
  · rw [hpp, hbk]; exact hgr.keep hlive
  · exact (hI.fr.trans hf1).mono fun q h => by
      rcases h with (h | h | h) | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr h))
      · exact .inl h

end

end X86.Pilot.FmNew
