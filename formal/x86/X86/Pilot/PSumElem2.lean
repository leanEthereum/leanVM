module

public import X86.Pilot.PSumElem
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: an element turn (64 to 64, 62 or 142)

`EL`: the stack and the four elements `a[i]`, `b[i]`, `a[i + width]`, `b[i + width]` (`i = 2 width c + j`), each in
its vector's block (`el_wf`); the cursors locate them (`el_match`). Every leaf adds the turn's term to the sums
(`el_acc`); `elemOk` follows the leaf to the next element, the next chunk or the sums' end.
-/

namespace X86.Pilot.PSumElem

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumFreeKit X86.Pilot.PSumNewKit X86.Pilot.PSumFoldKit X86.Pilot.PSumWalks
  X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.ADCallees (blkR)
open X86.Pilot.LayerMulAdd (pxor mulP mulE tVal tV_val)
open X86.Pilot.PSumMul (RZ RI rvZ_lane rvI_lane)

@[expose] public section

/-- The term's low index. -/
def ix (w c j : Nat) : Nat := 2 * w * c + j

theorem cur_eq (w c j : Nat) : 32 * w * c + 8 + 16 * j = 16 * ix w c j + 8 := by
  unfold ix; rw [Nat.mul_assoc 32, Nat.mul_assoc 2]; omega

theorem cur_eq' (w c j : Nat) : 32 * w * c + 16 * w + 8 + 16 * j = 16 * (ix w c j + w) + 8 := by
  unfold ix; rw [Nat.mul_assoc 32, Nat.mul_assoc 2]; omega

theorem ix_lt {w c j n : Nat} (hc : c < n / (2 * w)) (hj : j < w) : ix w c j + w < n := by
  have h3 : 2 * w * (c + 1) ≤ 2 * w * (n / (2 * w)) := Nat.mul_le_mul_left _ hc
  have h4 : 2 * w * (n / (2 * w)) ≤ n := Nat.mul_div_le n (2 * w)
  rw [Nat.mul_add, Nat.mul_one] at h3
  unfold ix
  generalize 2 * w * c = X at h3 ⊢
  generalize 2 * w * (n / (2 * w)) = Y at h3 h4
  omega

/-- The term's value from the elements' words. -/
theorem term_eq {a b : List P} {w i : Nat} {s : P × P} {x0 x1 y0 y1 u0 u1 v0 v1 : BitVec 64}
    (ha0 : a.getD i z0 = (x0, x1)) (ha1 : a.getD (i + w) z0 = (y0, y1)) (hb0 : b.getD i z0 = (u0, u1))
    (hb1 : b.getD (i + w) z0 = (v0, v1)) :
    term a b w s i = ((s.1.1 ^^^ mulE x0 x1 u0 u1 0, s.1.2 ^^^ mulE x0 x1 u0 u1 1),
      (s.2.1 ^^^ mulE (x0 ^^^ y0) (x1 ^^^ y1) (u0 ^^^ v0) (u1 ^^^ v1) 0,
        s.2.2 ^^^ mulE (x0 ^^^ y0) (x1 ^^^ y1) (u0 ^^^ v0) (u1 ^^^ v1) 1)) := by
  simp only [term, ha0, ha1, hb0, hb1]
  rfl

section
variable [AllocModel] [XHost]

/-- The element turn's environment. -/
abbrev EL (m : MachineData) (st : MachineState) (i : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine st.data [(r0 m, 232), (ptrAt st.data.dmem (aV m) + BitVec.ofNat 64 (16 * i), 16),
    (ptrAt st.data.dmem (bV m) + BitVec.ofNat 64 (16 * i), 16),
    (ptrAt st.data.dmem (aV m) + BitVec.ofNat 64 (16 * (i + wOf m)), 16),
    (ptrAt st.data.dmem (bV m) + BitVec.ofNat 64 (16 * (i + wOf m)), 16)] (fun _ => 0) ret

/-- What the element regions rest on: `a`'s and `b`'s blocks, holding element `i + width`, apart from each other and
the stack. -/
structure ElF (m : MachineData) (d : DataMem) (i : Nat) : Prop where
  ca : capAt d (aV m) ≠ 0
  cb : capAt d (bV m) ≠ 0
  ma : Mapped d (ptrAt d (aV m)) (capAt d (aV m) * 16)
  mb : Mapped d (ptrAt d (bV m)) (capAt d (bV m) * 16)
  na : (ptrAt d (aV m)).toNat + capAt d (aV m) * 16 ≤ 2 ^ 64
  nb : (ptrAt d (bV m)).toNat + capAt d (bV m) * 16 ≤ 2 ^ 64
  ia : 16 * (i + wOf m) + 16 ≤ capAt d (aV m) * 16
  ib : 16 * (i + wOf m) + 16 ≤ capAt d (bV m) * 16
  la : i + wOf m < lenAt d (aV m)
  lb : i + wOf m < lenAt d (bV m)
  sa : (ptrAt d (aV m)).toNat + capAt d (aV m) * 16 ≤ (Stack m).1.toNat ∨
    (Stack m).1.toNat + (Stack m).2 ≤ (ptrAt d (aV m)).toNat
  sb : (ptrAt d (bV m)).toNat + capAt d (bV m) * 16 ≤ (Stack m).1.toNat ∨
    (Stack m).1.toNat + (Stack m).2 ≤ (ptrAt d (bV m)).toNat
  ab : (ptrAt d (aV m)).toNat + capAt d (aV m) * 16 ≤ (ptrAt d (bV m)).toNat ∨
    (ptrAt d (bV m)).toNat + capAt d (bV m) * 16 ≤ (ptrAt d (aV m)).toNat

theorem elF {k : Nat} {m : MachineData} {g : G} {c j : Nat} {st : MachineState}
    (hA : At64 k m g c j st) : ElF m st.data.dmem (ix (wOf m) c j) := by
  have hmem := hA.rd.mem
  have hVa := hmem.vec (aV m) (by simp [vs0])
  have hVb := hmem.vec (bV m) (by simp [vs0])
  have hla : lenAt st.data.dmem (aV m) = g.a.length := by rw [← PSumNewKit.vecP_len, hA.rd.ea]
  have hlb : lenAt st.data.dmem (bV m) = g.b.length := by rw [← PSumNewKit.vecP_len, hA.rd.eb]
  have hc := hA.lt
  unfold nch at hc
  have h1 := ix_lt (Nat.lt_of_lt_of_le hc (Nat.min_le_left _ _)) hA.jlt
  have h2 := ix_lt (Nat.lt_of_lt_of_le hc (Nat.min_le_right _ _)) hA.jlt
  have e1 := hVa.le
  have e2 := hVb.le
  have ca : capAt st.data.dmem (aV m) ≠ 0 := by omega
  have cb : capAt st.data.dmem (bV m) ≠ 0 := by omega
  obtain ⟨-, -, ma, na, -, -⟩ := hVa.own ca
  obtain ⟨-, -, mb, nb, -, -⟩ := hVb.own cb
  unfold NoWrap at na nb
  have hRa : blkR st.data.dmem (aV m) 16 = (ptrAt st.data.dmem (aV m), capAt st.data.dmem (aV m) * 16) := by
    simp only [blkR, blkAt, ca, ↓reduceIte]
  have hRb : blkR st.data.dmem (bV m) 16 = (ptrAt st.data.dmem (bV m), capAt st.data.dmem (bV m) * 16) := by
    simp only [blkR, blkAt, cb, ↓reduceIte]
  have sep := hmem.sep
  have sa := (List.pairwise_append.mp sep).2.2 (Stack m) (by simp [wrL]) _
    (List.mem_map_of_mem (show aV m ∈ vs0 m by simp [vs0]))
  have sb := (List.pairwise_append.mp sep).2.2 (Stack m) (by simp [wrL]) _
    (List.mem_map_of_mem (show bV m ∈ vs0 m by simp [vs0]))
  have ab := PSumHead.sep_at (List.pairwise_append.mp sep).2.1 (i := 0) (j := 1) (by decide)
    (a := blkR st.data.dmem (aV m) 16) (b := blkR st.data.dmem (bV m) 16) rfl rfl
  rw [hRa] at sa ab
  rw [hRb] at sb ab
  have sa' := sa (by simp [Stack]) (by have := hVa.capOk; omega)
  have sb' := sb (by simp [Stack]) (by have := hVb.capOk; omega)
  have ab' := ab (by simp only; omega) (by simp only; omega)
  unfold Apart at sa' sb' ab'
  simp only at sa' sb' ab'
  exact ⟨ca, cb, ma, mb, na, nb, by omega, by omega, by omega, by omega, sa'.symm, sb'.symm, ab'⟩

omit [AllocModel] [XHost] in
theorem el_nat {p : BitVec 64} {n x : Nat} (hn : p.toNat + n ≤ 2 ^ 64) (hx : 16 * x + 16 ≤ n) :
    (p + BitVec.ofNat 64 (16 * x)).toNat = p.toNat + 16 * x := toNat_add_ofNat _ _ (by omega)

theorem el_wf {k : Nat} {m : MachineData} (hpre : Pre m) {g : G} {c j : Nat} {st : MachineState}
    (hA : At64 k m g c j st) (ret : BitVec 64) : (EL m st (ix (wOf m) c j) ret).WF := by
  have f := elF hA
  have hw1 := hpre.w1
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, -⟩ := geo hpre
  have hK : KS = 856 := rfl
  have sa := f.sa
  have sb := f.sb
  rw [hs0, hsz0] at sa sb
  have ab := f.ab
  have ia := f.ia
  have ib := f.ib
  have a1 := el_nat f.na (x := ix (wOf m) c j) (by omega)
  have a2 := el_nat f.na (x := ix (wOf m) c j + wOf m) (by omega)
  have b1 := el_nat f.nb (x := ix (wOf m) c j) (by omega)
  have b2 := el_nat f.nb (x := ix (wOf m) c j + wOf m) (by omega)
  have na := f.na
  have nb := f.nb
  refine Env.wf_of ⟨r0_ok hpre hA.rd.bd, ⟨f.ma.shift (by omega), by unfold NoWrap; rw [a1]; omega⟩,
    ⟨f.mb.shift (by omega), by unfold NoWrap; rw [b1]; omega⟩,
    ⟨f.ma.shift (by omega), by unfold NoWrap; rw [a2]; omega⟩,
    ⟨f.mb.shift (by omega), by unfold NoWrap; rw [b2]; omega⟩, trivial⟩ ?_
  refine List.Pairwise.cons (fun e he => ?_) (List.Pairwise.cons (fun e he => ?_)
    (List.Pairwise.cons (fun e he => ?_) (List.Pairwise.cons (fun e he => ?_) (List.Pairwise.cons (fun _ h => by
      cases h) .nil))))
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  · rcases he with rfl | rfl | rfl | rfl <;> unfold Apart <;> simp only <;> rw [hr0] <;>
      (first | rw [a1] | rw [b1] | rw [a2] | rw [b2]) <;> omega
  · rcases he with rfl | rfl | rfl <;> unfold Apart <;> simp only <;> rw [a1] <;>
      (first | rw [b1] | rw [a2] | rw [b2]) <;> omega
  · rcases he with rfl | rfl <;> unfold Apart <;> simp only <;> rw [b1] <;> (first | rw [a2] | rw [b2]) <;> omega
  · subst he; unfold Apart; simp only; rw [a2, b2]; omega

theorem el_match {k : Nat} {m : MachineData} (hpre : Pre m) {g : G} {c j : Nat} {st : MachineState}
    (hA : At64 k m g c j st) (ret : BitVec 64) : Match (EL m st (ix (wOf m) c j) ret) S64 st.data := by
  have hsp : rspOf st.data = r0 m + BitVec.ofNat 64 16 := hA.rd.bd.rsp.trans (b_r0 m)
  have h0 : Match (EL m st (ix (wOf m) c j) ret) (init [232, 16, 16, 16, 16] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
      trivial
  obtain ⟨c1, c2, c3, c4⟩ := hA.curs
  have al : ∀ (p : BitVec 64) (x y : Nat), x = 16 * y + 8 →
      p + BitVec.ofNat 64 x = p + BitVec.ofNat 64 (16 * y) + BitVec.ofInt 64 (8 : Int) := fun p x y h => by
    rw [h, BitVec.add_assoc, show BitVec.ofInt 64 (8 : Int) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have e1 := cur_eq (wOf m) c j
  have e2 := cur_eq' (wOf m) c j
  refine (((((h0.withAlign (r := 0) (k := 4) (r0_al hpre)).withAlias (x := .bin .add .W64 (.reg .rdi) (.reg .r11))
    (r := 1) (o := 8) ?_).withAlias (x := .bin .add .W64 (.reg .r8) (.reg .r11)) (r := 2) (o := 8) ?_).withAlias
    (x := .bin .add .W64 (.reg .r9) (.reg .r11)) (r := 3) (o := 8) ?_).withAlias
    (x := .bin .add .W64 (.reg .rsi) (.reg .r11)) (r := 4) (o := 8) ?_).withVReg .mm7
    (hA.v7.trans (tV_val _).symm)
  · rw [Env.base_eq (r := 1) rfl]
    show BinOp.apply .add .W64 (reg st.data .rdi) (reg st.data .r11) = _
    rw [PSumHead.add_ev, c1, hA.r11, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact al _ _ _ e1
  · rw [Env.base_eq (r := 2) rfl]
    show BinOp.apply .add .W64 (reg st.data .r8) (reg st.data .r11) = _
    rw [PSumHead.add_ev, c2, hA.r11, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact al _ _ _ e1
  · rw [Env.base_eq (r := 3) rfl]
    show BinOp.apply .add .W64 (reg st.data .r9) (reg st.data .r11) = _
    rw [PSumHead.add_ev, c3, hA.r11, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact al _ _ _ e2
  · rw [Env.base_eq (r := 4) rfl]
    show BinOp.apply .add .W64 (reg st.data .rsi) (reg st.data .r11) = _
    rw [PSumHead.add_ev, c4, hA.r11, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact al _ _ _ e2

end

end

end X86.Pilot.PSumElem
