module

public import X86.Pilot.EqTableSerialOuter
public import X86.Pilot.EqTableSerialLanes
public import X86.Pilot.ADCallees
public import X86.Cfg.Rec

/-!
# `eq_table_serial`'s contract as `aggregate_deferred_claims` assumes it (`ADCallees.EqTS`)

`EqTableSerial.Post` gives `EqTS.Post 48`: the table `eqT r n` read as `F128` values is `ADModel.eqT g` of `r`'s
(`eqT_list`, each product `lanes::mul` by `mulF128_toV`), `g` the `G_SPILL` table at `FieldMul.tableAddr`.
`EqTS.Pre 48` gives `EqTableSerial.Pre` with the facts it does not state (`TSExtra`): `r` apart from the registry,
`eq_table_serial`'s own reduction table `.LCPI.Leaves_4f5325c5.5` (mapped, aligned, `G_SPILL`, apart from the stack, the registry and
the output), and `FieldMul.tableAddr`'s bytes `G_SPILL` (`ImageFacts.fieldMul_table`).
-/

namespace X86.Pilot.EqTableSerial

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit
open X86.Model (V mulF128 pair)
open X86.Pilot.LayerMulAdd (pxor)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

theorem adEqT_snoc (g : V) (l : List V) (x : V) :
    ADModel.eqT g (l ++ [x]) =
      (ADModel.eqT g l).map (fun a => a ^^^ mulF128 g a x) ++ (ADModel.eqT g l).map (fun a => mulF128 g a x) := by
  unfold ADModel.eqT
  rw [List.foldl_append]
  rfl

/-- **The table as `F128` values** is `ADModel.eqT` of `r`'s values. -/
theorem eqT_list (g : V) (hg : GSpill g) (rv : Nat → El) :
    ∀ n, (List.range (2 ^ n)).map (fun t => toV (eqT rv n t)) = ADModel.eqT g ((List.range n).map (fun t => toV (rv t)))
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, adEqT_snoc, ← eqT_list g hg rv n,
      show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [Nat.pow_succ]; omega, List.range_add, List.map_append, List.map_map,
      List.map_map, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      simp only [Function.comp, eqT, hj, ↓reduceIte]
      rw [toV_xor, mulF128_toV g hg]
    · apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      simp only [Function.comp, eqT, show ¬2 ^ n + j < 2 ^ n by omega, show 2 ^ n + j < 2 ^ (n + 1) by omega,
        ↓reduceIte, Nat.add_sub_cancel_left]
      rw [mulF128_toV g hg]

section
variable [XHostV] [AllocModel]

/-- What `EqTS.Pre` leaves out of `EqTableSerial.Pre`, and `G_SPILL` at `FieldMul.tableAddr`. -/
structure TSExtra (m : MachineData) : Prop where
  rG : Apart (rP m) (16 * nOf m) base size
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  tAl : T.toNat % 16 = 0
  t0 : word m.dmem T = BitVec.ofNat 64 G0
  t1 : word m.dmem (T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  tW : Apart T 16 (W 48 m) (stack + 56)
  tG : Apart T 16 base size
  tO : Apart T 16 (outOf m) 24
  g : word128 m.dmem FieldMul.tableAddr = gSpill

theorem pre_ts {m : MachineData} (hp : ADCallees.EqTS.Pre 48 m) (hx : TSExtra m) : Pre m :=
  ⟨hp.stk, hp.k58, hp.oMap, hp.oNw, hp.oW, hp.oG, hp.rMap, hp.rNw, hp.rW, hx.rG, hp.rO, hx.tMap, hx.tNw, hx.tAl, hx.t0,
    hx.t1, hx.tW, hx.tG, hx.tO⟩

theorem post_ts {m m' : MachineData} (hpre : Pre m) (hg : word128 m.dmem FieldMul.tableAddr = gSpill)
    (h : Post m m') : ADCallees.EqTS.Post 48 m m' := by
  obtain ⟨h0, h16, hb0, hal, hF, hadd, htbl, hfr, hsv⟩ := h
  unfold ADCallees.EqTS.Post
  rw [show ADCallees.EqTS.outOf m = outOf m from rfl, show ADCallees.EqTS.rOf m = rP m from rfl,
    show ADCallees.EqTS.kOf m = nOf m from rfl]
  have h58 := hpre.n58
  have hl62 : 16 * lenOf m ≤ 2 ^ 62 := pow_lt h58
  have hcap : capAt m'.dmem (outOf m) = lenOf m := by
    unfold capAt
    rw [h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen : lenAt m'.dmem (outOf m) = lenOf m := by
    unfold lenAt
    rw [h16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hblk : blkAt m'.dmem (outOf m) 16 = szOf m := by
    unfold blkAt
    rw [hcap, ite_eq_right (by have := len_pos m; omega)]
    unfold szOf
    omega
  have hptr : ptrAt m'.dmem (outOf m) = blk m m' := rfl
  have aOq : Apart (blk m m') (szOf m) (outOf m) 24 :=
    AllocZeroed.fresh_apart hF (by have := len_pos m; unfold szOf; omega) hpre.oMap (by decide) hpre.oNw
  refine ⟨⟨by rw [hcap, hlen]; exact Nat.le_refl _, by rw [hcap]; unfold lenOf at hl62 ⊢; omega, fun _ => ?_⟩, hlen,
    ?_, ?_, ?_, ?_, hsv⟩
  · rw [hptr, hcap, show lenOf m * 16 = szOf m by unfold szOf; omega]
    exact ⟨hb0, hadd.1, hF.2.2.1, hF.1, hF.2.2.2, aOq⟩
  · unfold ADCallees.vecV ADCallees.elV ADCallees.gOf
    rw [hlen, hptr, hg]
    have e1 : (List.range (lenOf m)).map (fun t => word128 m'.dmem (blk m m' + BitVec.ofNat 64 (16 * t))) =
        (List.range (2 ^ nOf m)).map (fun t => toV (eqT (rV m) (nOf m) t)) := by
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      obtain ⟨w0, w8⟩ := htbl j hj
      rw [word128, w0, w8]
      rfl
    rw [e1, eqT_list gSpill gSpill_ok (rV m) (nOf m)]
    rfl
  · rw [hptr, hblk]
    exact hF
  · rw [hptr, hblk]
    exact hadd
  · rw [hptr, hblk]
    exact hfr

/-- **`ADCallees.EqTS`** from `eq_table_serial`'s contract, given `TSExtra`. -/
theorem eqTS {a : Int64} (h : Spec a Pre Post) :
    Spec a (fun m => ADCallees.EqTS.Pre 48 m ∧ TSExtra m) (ADCallees.EqTS.Post 48) :=
  Spec.post (Spec.pre h fun _ hm => pre_ts hm.1 hm.2) fun _ _ hm hq => post_ts (pre_ts hm.1 hm.2) hm.2.g hq

end

end

end X86.Pilot.EqTableSerial
