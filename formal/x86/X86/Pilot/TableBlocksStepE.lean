module

public import X86.Pilot.TableBlocksStepEK
public import X86.Pilot.TableBlocksStepCP
public meta import X86.Code.F.Layout_table_blocks_c7ee1e7c
public meta import X86.Sym

/-!
# `cpu::layout::table_blocks`: back from `coord_at`

`w59`: the value stored at the padding's slot `j`, then the next coordinate (`CI`) or the padding done (`CM`, the
padding named `ps i`).
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg
  X86.Pilot.TableBlocksWalks X86.Code.F.Layout_table_blocks_c7ee1e7c

@[expose] public section

variable [AllocModel] [XHostV]

/-- **Through writes in the window and the padding's slot `j`**, the heap and the block hold. -/
theorem keepWS {D : Nat} {m : MachineData} {d d' : DataMem} {ps : Nat → BitVec 64} {i j : Nat} {p : BitVec 64}
    (hpre : Pre D m) (h : HeapP D m d ps i (InRange p (8 * hlen m i))) (hb : Blk D m ps i d p) (hj : j < hlen m i)
    (hf : SameOutside d d' (fun q => InRange (X D m) (xlo D) q ∨ InRange (p + BitVec.ofNat 64 (8 * j)) 8 q))
    (hk : Kept d d') : HeapP D m d' ps i (InRange p (8 * hlen m i)) ∧ Blk D m ps i d' p := by
  have pN := hb.pF.1
  have pN' := pN
  unfold NoWrap at pN'
  have hin : ∀ q, InRange (p + BitVec.ofNat 64 (8 * j)) 8 q → InRange p (8 * hlen m i) q := fun q hq =>
    inRange_part pN (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hq
  have hZ := fresh_old hb.pF
  have h1 : ∀ q, (InRange (X D m) (xlo D) q ∨ InRange (p + BitVec.ofNat 64 (8 * j)) 8 q) →
      ¬InRange (outOf m) 24 q := by
    rintro q (hq | hq) ho
    · exact (winF hpre (hq.mono (by omega))).2.1 ho
    · obtain ⟨hl, he⟩ := off_of_in ho
      rw [← he] at hq
      exact oldOut hpre hpre.oNw (fun hc => (hpre.vec.own hc).2.2.2.2.2) _ hl (hZ _ (hin _ hq) (hpre.oMap _ hl))
  have h2 : ∀ q, (InRange (X D m) (xlo D) q ∨ InRange (p + BitVec.ofNat 64 (8 * j)) 8 q) →
      ¬InRange base size q := by
    rintro q (hq | hq) ho
    · exact (winF hpre (hq.mono (by omega))).2.2.2 ho
    · obtain ⟨hl, he⟩ := off_of_in (hin _ hq)
      rw [← he] at ho
      exact not_inRange_of_apart hb.pF.2.2.2 pN base_nw hl ho
  refine ⟨h.keepG hpre hf hk h1 h2 (fun b hb' hq => ?_) (fun k hk' hz b hb' hq => ?_) fun q hq => ?_,
    hb.keepG hpre hf hk h1 h2⟩
  · rcases hq with hq | hq
    · exact notX (cur_notW hpre h hb') hq
    · have hc : capAt d (outOf m) ≠ 0 := by intro h0; rw [h0] at hb'; omega
      exact not_inRange_of_apart (hb.pB hc).symm (h.vec.own hc).2.2.2.1 pN hb' (hin _ hq)
  · obtain ⟨-, hF, -, -⟩ := (h.pads.1 k hk').2 hz
    rcases hq with hq | hq
    · exact notX (fresh_notW hpre hF hb') hq
    · exact not_inRange_of_apart (hb.pA k hk' hz).symm hF.1 pN hb' (hin _ hq)
  · rcases hq with hq | hq
    · exact .inl (.inr (.inr (.inr (.inr (.inr hq)))))
    · exact .inr (hin _ hq)

/-- **The values with slot `j` written.** -/
theorem done_slot {D : Nat} {m : MachineData} {d d' : DataMem} {i j : Nat} {p : BitVec 64} (hpre : Pre D m)
    (hF : FreshOut m d p (8 * hlen m i)) (hj : j < hlen m i) (hd : Done m d i p j)
    (hf : SameOutside d d' (fun q => InRange (X D m) (xlo D) q ∨ InRange (p + BitVec.ofNat 64 (8 * j)) 8 q))
    (hv : word d' (p + BitVec.ofNat 64 (8 * j)) = val m i j) : Done m d' i p (j + 1) := fun j' hj' => by
  have pN := hF.1
  unfold NoWrap at pN
  rcases Nat.lt_or_ge j' j with hl | hl
  · rw [hf.word fun b hb hx => ?_]
    · exact hd j' hl
    rw [← add_ofNat_add] at hx
    rcases hx with hx | hx
    · exact notX (fresh_notW hpre hF (b := 8 * j' + b) (by omega)) hx
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
  · rw [show j' = j by omega]
    exact hv

/-- **Back from `coord_at`**: the next coordinate, or the padding done. -/
theorem stepE {D k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) {ps : Nat → BitVec 64} {i : Nat}
    {p : BitVec 64} {j : Nat} (st : MachineState) (hE : CE D k m ps i p j st) :
    Eventually (stepX) (fun st' => CI D k m ps i p (j + 1) st' ∨
      CM D k m (fun k' => if k' = i then p else ps k') i st') st := by
  obtain ⟨gx, gg, glo, gtop, -, -, gal⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  obtain ⟨hGm, hGn⟩ := frameM hpre hE.fr
  have hGn' := hGn
  unfold NoWrap at hGn'
  have hn := hpre.lenOk i hE.lt
  have hjl := hE.jlt
  have pN := hE.blk.pF.1
  have pX := hE.blk.pX
  unfold NoWrap at pN
  unfold Apart at pX
  have eP : (p + BitVec.ofNat 64 (8 * j)).toNat = p.toNat + 8 * j := toNat_add_ofNat _ _ (by omega)
  have sA := part_ok hE.blk.pF.2.2.1 hE.blk.pF.1 (Kept.refl _) (b := p + BitVec.ofNat 64 (8 * j)) (n := 8)
    (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 232), (p + BitVec.ofNat 64 (8 * j), 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hGm, hGn⟩, sA] [hGn', eP, gx, gg, glo, gtop, h216, pX, pN, hn, hjl]
  have hL : ∀ o, o + 8 ≤ 232 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hGm ho
  have h40 : E.load 0 40 8 = p := (hL 40 (by decide)).trans (hE.fw (40, p) (by simp [fillW]))
  have h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 j := hE.r15
  have h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (hlen m i) :=
    hE.r14.trans (by unfold hlen; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hm : Match E S59 st.data := by
    match_with using [S59] [hE.rsp] [gg, gal, glo]
    refine alias_nat (env := E) (r := 1) (o := 0) rfl ?_
    show (BinOp.apply .add .W64 (E.load 0 40 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .r15)
      (BitVec.ofNat 64 8))).toNat = _
    rw [h40, h15]
    simp only [BinOp.apply, low_W64, ext_W64, Nat.add_zero]
    rw [eP, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hapG : Apart (p + BitVec.ofNat 64 (8 * j)) 8 (G m) 232 := by unfold Apart; omega
  have hap : ∀ lim : List (Nat × Nat × Nat), (∀ q ∈ lim, q.1 = 0 ∨ q = (1, 0, 8)) → ∀ q ∈ lim, q.1 ≠ 0 →
      ∀ b sz', [(G m, 232), (p + BitVec.ofNat 64 (8 * j), 8)][q.1]? = some (b, sz') → Apart b q.2.2 (G m) 232 := by
    intro lim hl q hq hne b sz' hb
    rcases hl q hq with h | rfl
    · exact absurd h hne
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact hapG
  have hfr : ∀ (S : SState) (lim : List (Nat × Nat × Nat)) (st1 : MachineState), Match E S st1.data →
      writesWithin S lim = true → (∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 216) ∨ q = (1, 0, 8)) →
      SameOutside st.data.dmem st1.data.dmem
        (fun q => InRange (X D m) (xlo D) q ∨ InRange (p + BitVec.ofNat 64 (8 * j)) 8 q) :=
    fun S lim st1 hm1 hww hl => (hm1.sameOutside_within hwf hww).mono fun q ⟨r, hr, b, sz', hb, h1, h2⟩ => by
      rcases hl r hr with ⟨h0, hle⟩ | rfl
      · rw [h0] at hb
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
        exact .inl (inXG hpre (by omega) (by omega))
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
        refine .inr ((inRange_iff (by omega)).mpr ⟨?_, ?_⟩) <;> dsimp only at h1 h2 <;> omega
  ok_split w59_ok with hkA hbxA h15A hspA hsA hwwA hrgA hkB haxB h12B h15B hspB hsB h144B hwwB hrgB
  walk_open hp w59 hwf hE.pc hm [h14, h15] [hn, hjl] as st1 hm1 hc1 hpc1
  · have hj1 : j + 1 < hlen m i := by leaf_only hc1 [h14, h15] [hn, hjl]
    have hf := hfr _ _ st1 hm1 hwwA (by simp)
    have hk := hm1.kept hwf
    obtain ⟨hh, hb⟩ := keepWS hpre hE.heap hE.blk hjl hf hk
    have hv : word st1.data.dmem (p + BitVec.ofNat 64 (8 * j)) = val m i j := by
      have := hm1.word hwf (r := 1) (sz := 8) (o := 0) (by rw [hrgA]; rfl) rfl (by decide)
      rw [add_ofNat_zero, hsA] at this
      exact this.trans hE.rax
    refine .done _ (.inl ⟨hpc1, hE.lt, hj1, (reg_of hm1 hbxA).trans ?_, (reg_all hm1 hkA (by simp)).trans hE.rbp,
      (reg_all hm1 hkA (by simp)).trans hE.r12, (reg_all hm1 hkA (by simp)).trans hE.r13,
      (reg_all hm1 hkA (by simp)).trans hE.r14, (reg_of hm1 h15A).trans ?_, (reg_of hm1 hspA).trans (eval_ptr rfl 16),
      frame_of hE.fr (CallFrame.walk (frame_cf hE.fr) hm1 hwf hwwA (r := 0) rfl (by simp [wordsAvoid, ws])
        (hap _ (by simp))),
      WordsAt.walk hE.fw hm1 hwf hwwA (r := 0) rfl (by simp [wordsAvoid, fillW, flushW]) (hap _ (by simp)),
      hh, hb, done_slot hpre hE.blk.pF hjl hE.done hf hv⟩)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .rbx) = _
      rw [show st.data.regs.get64 .rbx = cp m i j from hE.rbx]
      unfold cp
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
      omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [h15]
      exact addN j 1
  · have hj1 : j + 1 = hlen m i := by leaf_only hc1 [h14, h15] [hn, hjl]
    have hf := hfr _ _ st1 hm1 hwwB (by simp)
    have hk := hm1.kept hwf
    obtain ⟨hh, hb⟩ := keepWS hpre hE.heap hE.blk hjl hf hk
    have hv : word st1.data.dmem (p + BitVec.ofNat 64 (8 * j)) = val m i j := by
      have := hm1.word hwf (r := 1) (sz := 8) (o := 0) (by rw [hrgB]; rfl) rfl (by decide)
      rw [add_ofNat_zero, hsB] at this
      exact this.trans hE.rax
    have hpi : (if i = i then p else ps i) = p := by simp
    have he : ∀ k' < i, (fun k' => if k' = i then p else ps k') k' = ps k' := fun k' hk' => by
      simp [Nat.ne_of_lt hk']
    have hd := done_slot hpre hE.blk.pF hjl hE.done hf hv
    rw [hj1] at hd
    refine .done _ (.inr ⟨hpc1, hE.lt, ?_, (reg_of hm1 h12B).trans hE.r14, (reg_of hm1 h15B).trans ?_,
      (reg_all hm1 hkB (by simp)).trans hE.rbp, (reg_of hm1 hspB).trans (eval_ptr rfl 16),
      frame_of hE.fr (CallFrame.walk (frame_cf hE.fr) hm1 hwf hwwB (r := 0) rfl (by simp [wordsAvoid, ws])
        (hap _ (by simp))), ?_, by rw [hpi]; exact hh.ps_congr he, fun h0 => absurd h0 (by omega),
      fun _ => by rw [hpi]; exact hb.ps_congr he, by rw [hpi]; exact hd⟩)
    · rw [hpi]
      exact (reg_of hm1 haxB).trans ((hL 56 (by decide)).trans (hE.fw (56, p) (by simp [fillW])))
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [h15, addN, hj1]
      unfold hlen
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · refine wordsAt_cons ?_ (WordsAt.walk (WordsAt.sub hE.fw fun q hq => List.mem_append_right _ hq) hm1 hwf hwwB
        (r := 0) rfl (by simp [wordsAvoid, flushW]) (hap _ (by simp)))
      rw [hm1.word hwf (r := 0) (sz := 232) (o := 144) (by rw [hrgB]; rfl) rfl (by decide), h144B]
      exact (hL 48 (by decide)).trans (hE.fw (48, hlenW m i) (by simp [fillW]))

end

end X86.Pilot.TableBlocks
