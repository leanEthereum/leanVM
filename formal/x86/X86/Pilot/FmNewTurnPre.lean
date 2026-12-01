module

public import X86.Pilot.FmNewInv
public import X86.Spec.Image

/-!
# `leaf::Formula::new`: `add`'s precondition at the loop's turn

`preAdd`: at the call on coordinate `i` (RDI the coordinate in the block's buffer, the vector and the constant in the
frame, `public` the stack argument, the return address at `F`), `add`'s `Pre`: the coordinate decoded in the bytes
`add` only reads (`roN_ro`), its stack inside `new`'s (`kNeed` covers the deepest coordinate), the jump table and
`g_pow`'s constant from the loaded image (`add_jt`, `m_at`). Also `g_pow`'s tables kept (`gpw_keep`) and the loop's
fold one coordinate on (`accN_succ`).
-/

namespace X86.Pilot.FmNew

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg X86.Code
open X86.Pilot.LeafBalanceModel (Tm Blk Fm)

@[expose] public section

/-- A word over known bytes: their first eight, little-endian. -/
theorem word_of_bytesAt8 {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (hl : 8 ≤ bs.length) :
    word d a = BitVec.ofNat 64 (Nat.ofBytes (bs.take 8)) := by
  rw [word_eq fun i hi => by rw [h i (by omega)]; rfl]
  congr 2
  refine List.ext_getElem (by simp; omega) fun i h1 _ => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  rw [h i (by omega)]
  rfl

theorem ofBytes_le8 (v : BitVec 64) : Nat.ofBytes (leBytesOf 8 v) = v.toNat := by
  have hv := v.isLt
  have hu : ∀ x, (UInt8.ofNat x).toNat = x % 256 := fun _ => UInt8.toNat_ofNat
  simp only [leBytesOf, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, Nat.ofBytes, List.foldr_cons, List.foldr_nil, hu]
  omega

/-- A table of 8-byte label words: word `t` is label `t`'s address. -/
theorem jtWords [Labels] {d : DataMem} : ∀ {ls : List Label} {a : Int64},
    DirsAt d a (ls.map fun l => .word 8 (.label l)) → ∀ t (ht : t < ls.length),
      word d (a.toBitVec + BitVec.ofNat 64 (8 * t)) = (Labels.label ls[t]).toBitVec
  | [], _, _, t, ht => absurd ht (Nat.not_lt_zero _)
  | l :: ls, a, ⟨h1, h2⟩, t, ht => by
    cases t with
    | zero =>
      have hw := word_of_bytesAt8 h1 (by simp [leBytesOf])
      rw [List.take_of_length_le (by simp [leBytesOf]), ofBytes_le8, BitVec.ofNat_toNat,
        BitVec.setWidth_eq] at hw
      simpa [ConstExpr.interp] using hw
    | succ t =>
      have := jtWords h2 t (by simpa using ht)
      rw [toBitVec_add_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add] at this
      rw [show 8 * (t + 1) = 8 + 8 * t by omega]
      simpa using this

theorem depth_le {cs : List Coord} {i : Nat} (h : i < cs.length) : cs[i].depth ≤ Coord.depthL cs := by
  have := Coord.depth_lt cs i h
  simp only [Coord.depth] at this
  omega

section

variable [XHostV] {m : MachineData}

/-- **`add`'s jump table**, from the loaded image. -/
theorem add_jt (h : ImageLoaded m) :
    ∀ t < 7, word m.dmem (FmAdd.jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (FmAdd.jtLab t)).toBitVec := by
  intro t ht
  have hd := Loaded.dirsAt h (l := FmAdd.jtL)
    (ds := .label FmAdd.jtL :: (List.range 7).map fun t => .word 8 (.label (FmAdd.jtLab t))) (by decide +kernel)
  have := jtWords (ls := (List.range 7).map FmAdd.jtLab) (by rw [List.map_map]; exact hd) t (by simpa using ht)
  simpa [FmAdd.jtT] using this

/-- **`g_pow`'s bit masks**, from the loaded image. -/
theorem m_at (h : ImageLoaded m) : BytesAt m.dmem GPow.mT GPow.mBytes := by
  simpa [GPow.mT] using Loaded.bytesAt h (l := GPow.mL) (bs := GPow.mBytes ++ []) rfl

end

variable [XHostV] [AllocModel] {K : Nat} {b : Blk}

/-- **`g_pow`'s tables**, kept by a change off the bytes the call only reads. -/
theorem gpw_keep {m : MachineData} (hpre : Pre K b m) {d : MachineData} {X : BitVec 64 → Prop}
    (hf : SameOutside m.dmem d.dmem X) (hX : ∀ q, RoN K m q → ¬X q) (e : Nat) : FmAdd.gpw d e = FmAdd.gpw m e := by
  have hlN := hpre.lNw
  have hhN := hpre.hNw
  unfold NoWrap at hlN hhN
  have hlo : ∀ i < 65536, GPow.gLo d i = GPow.gLo m i := fun i hi =>
    hf.word fun j hj => by
      rw [← add_ofNat_add]
      exact hX _ (hpre.lR _ (by omega))
  have hhi : ∀ i < 65536, GPow.gHi d i = GPow.gHi m i := fun i hi =>
    hf.word fun j hj => by
      rw [← add_ofNat_add]
      exact hX _ (hpre.hR _ (by omega))
  have he : e % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  unfold FmAdd.gpw FmAdd.gpw0
  split
  · exact hlo _ (by omega)
  · rw [hlo _ (Nat.mod_lt _ (by decide)), hhi _ (by omega)]

omit [XHostV] [AllocModel] in
theorem alOf_length (m : MachineData) : (alOf m).length = alN m := by simp [alOf, StackOpenDefs.esAt]

omit [AllocModel] in
/-- **The loop's fold** one coordinate on. -/
theorem accN_succ (m : MachineData) {i : Nat} (h1 : i < b.coords.length) (h2 : i < (alOf m).length) :
    accN b m (i + 1) = FmAdd.fA (FmAdd.gpw m) (pubOf m) (alOf m)[i] b.coords[i] (accN b m i) := by
  have hl : i < (b.coords.zip (alOf m)).length := by rw [List.length_zip]; omega
  unfold accN
  rw [List.take_add_one, List.getElem?_eq_getElem hl, List.getElem_zip]
  simp only [Option.toList, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **`add`'s precondition** at the loop's turn `i`. -/
theorem preAdd {m m1 : MachineData} (hpre : Pre K b m) {i : Nat} (hi : i < b.coords.length)
    (hI : Inv K b m i m1.dmem) (hdi : FmAdd.cP m1 = cptr m + BitVec.ofNat 64 (32 * i))
    (hpub : FmAdd.pubOf m1 = word m.dmem (rspOf m + 16#64)) (hv : FmAdd.vOf m1 = F m + BitVec.ofNat 64 48)
    (hk : FmAdd.kP m1 = F m + BitVec.ofNat 64 32) (hsp : rspOf m1 = F m) (hdf : m1.df = false) :
    FmAdd.Pre m1 ∧ FmAdd.cOf m1 = b.coords[i] ∧ AtAdd K m m1 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hfn := fNw hpre
  have hwn := hpre.stk.wNw
  have hwG := hpre.stk.wG
  have hbN := base_nw (self := ‹AllocModel›)
  have hal := hpre.al
  unfold NoWrap at hfn hwn hbN
  unfold Apart at hwG
  have hbc := hpre.coords
  have hcs := hbc.csY
  have hcN : (cptr m).toNat + 32 * b.coords.length ≤ 2 ^ 64 := hcs.1
  have htop : ∀ j < 32, RoN K m (cptr m + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) ∧
      ¬InRange FmAdd.jtT 56 (cptr m + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [← add_ofNat_add]; exact hcs.2 _ (by omega)
  have h1 : CoordAt m1.dmem (fun q => RoN K m q ∧ ¬InRange FmAdd.jtT 56 q) (FmAdd.cP m1) b.coords[i] := by
    rw [hdi]
    exact (hbc.cs i hi).congr hI.fr (fun a ha _ => roN_out ha.1) fun j hj => roN_out (htop j hj).1
  have hc := FmAdd.cOf_of h1
  have hdep : FmAdd.dOf m1 ≤ Coord.depthL b.coords := by
    unfold FmAdd.dOf; rw [hc]; exact depth_le hi
  have hko := hpre.kOk
  unfold kNeed at hko
  have ha : AtAdd K m m1 := ⟨hsp, hv, hk, by unfold FmAdd.nK; omega⟩
  obtain ⟨a1, a2⟩ := addGeo hpre ha
  have hro : ∀ q, RoN K m q → FmAdd.Ro m1 q := fun q h => roN_ro hpre hI ha h
  have hfm := frameN hpre hI.kept
  have hfm0 := frameN hpre (Kept.refl _)
  have hnk := ha.nk
  have hwm := part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (b := W (FmAdd.nK m1) m1)
    (n := stack + FmAdd.nK m1 + 8) (by omega) (by omega)
  have hdn := FmAdd.cntL_drop b.coords i hi
  have hfit := hI.fit
  have hci : (cptr m + BitVec.ofNat 64 (32 * i)).toNat = (cptr m).toNat + 32 * i := toNat_add_ofNat _ _ (by omega)
  have h48 : (F m + BitVec.ofNat 64 48).toNat = (F m).toNat + 48 := toNat_add_ofNat _ _ (by omega)
  have h32 : (F m + BitVec.ofNat 64 32).toNat = (F m).toNat + 32 := toNat_add_ofNat _ _ (by omega)
  have hm8 : GPow.mBytes.length = 8 := rfl
  refine ⟨{ stk := ⟨by rw [hsp]; omega, (part_ok hpre.stk.wMap hpre.stk.wNw hI.kept (by omega) (by omega)).1, hwm.2,
              by unfold Apart; omega, hdf⟩
            al := by rw [hsp]; omega
            dec := by rw [hc]; exact h1.mono fun a ha => ⟨hro a ha.1, ha.2⟩
            top := fun j hj => by rw [hdi]; exact ⟨hro _ (htop j hj).1, (htop j hj).2⟩
            pNw := by rw [hdi]; unfold NoWrap; rw [hci]; omega
            pub := by rw [hc, hpub]; exact hpre.pub i hi
            vM := by rw [hv]; exact fun j hj => by rw [← add_ofNat_add]; exact hfm _ (by omega)
            vN := by rw [hv]; unfold NoWrap; rw [h48]; omega
            vG := by rw [hv]; unfold Apart; rw [h48]; omega
            vW := by rw [hv]; unfold Apart; rw [h48]; omega
            kM := by rw [hk]; exact fun j hj => by rw [← add_ofNat_add]; exact hfm _ (by omega)
            kN := by rw [hk]; unfold NoWrap; rw [h32]; omega
            kG := by rw [hk]; unfold Apart; rw [h32]; omega
            kW := by rw [hk]; unfold Apart; rw [h32]; omega
            vk := by rw [hv, hk]; unfold Apart; rw [h48, h32]; omega
            vec := by rw [hv]; exact hI.vec
            kinds := by unfold FmAdd.ptrM FmAdd.lenM; rw [hv]; exact hI.kinds
            bW := fun h0 => by
              unfold FmAdd.capM at h0
              unfold FmAdd.ptrM FmAdd.capM
              rw [hv] at h0 ⊢
              exact hI.apart h0 (by omega) hwm.1
            bk := fun h0 => by
              unfold FmAdd.capM at h0
              unfold FmAdd.ptrM FmAdd.capM
              rw [hv] at h0 ⊢
              rw [hk]
              exact hI.apart h0 (by decide) fun j hj => by rw [← add_ofNat_add]; exact hfm0 _ (by omega)
            fit := by unfold FmAdd.lenM; rw [hv, hc]; omega
            jR := fun j hj => hro _ (hpre.jR j hj)
            jNw := hpre.jNw
            jw := fun t ht => by
              rw [roN_word hI.fr fun j hj => by rw [← add_ofNat_add]; exact hpre.jR _ (by omega)]
              exact add_jt hpre.img t ht
            lR := fun j hj => hro _ (hpre.lR j hj)
            lNw := hpre.lNw
            hR := fun j hj => hro _ (hpre.hR j hj)
            hNw := hpre.hNw
            mR := fun j hj => hro _ (hpre.mR j hj)
            mAt := (m_at hpre.img).of_sameOutside hI.fr fun j hj => roN_out (hpre.mR j (by omega))
            mNw := hpre.mNw
            lh := hpre.lh }, hc, ha⟩

end

end X86.Pilot.FmNew
