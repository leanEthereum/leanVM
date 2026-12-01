module

public import X86.Pilot.WitPHBlk
public import X86.Pilot.WitPHWalks96
public import X86.Code.F.Prove_a5ef7a26
public import X86.Sym
public import X86.Pilot.FieldPowers

/-!
# `Witness::prove`'s head: the weights' loop, the store (walk `w175s`, 175 to 177)

Walk `w175s` stores RDX:RAX, weight `j`, at the weights' block's element `j` (`BW`): `A177`, the loop's state with
`j + 1` weights written, before R15's increment and the loop's test.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove_a5ef7a26
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2)

@[expose] public section

/-- A value from its two words. -/
theorem pair_ex (v : V) : pair (v.extractLsb' 64 64) (v.extractLsb' 0 64) = v := FieldPowers.pair_split v

section
variable [XHostV] [AllocModel]

variable (C : Callees) (R : Rep C) in
/-- **At 177, turn `j`**: weight `j` stored, R15 not yet advanced. -/
structure A177 (K k : Nat) (m : MachineData) (seg rl : List V) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 177)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  wl : WL m seg rl j st
  wj : eAt st.data.dmem (fw m st.data.dmem 24) j = wgt rl j
  rbx : reg st.data .rbx = BitVec.ofNat 64 (j + 1)

omit [XHostV] [AllocModel] in
/-- Two elements of a block, distinct, are apart. -/
theorem el_apart {p : BitVec 64} (hn : NoWrap p 25600) {i j : Nat} (hi : i < 1600) (hj : j < 1600) (hij : i ≠ j) :
    Apart (p + BitVec.ofNat 64 (16 * i)) 16 (p + BitVec.ofNat 64 (16 * j)) 16 := by
  unfold NoWrap at hn
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- **`A177` from cut 175 and the store.** -/
theorem toA177 {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {j : Nat} {st st1 : MachineState} (a : H175 C R K k m seg rl j st)
    (h : BW m (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j)) 16 st st1) (hpc : st1.pc = Host.addrOf (k + 177))
    (hr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r)
    (sw0 : word st1.data.dmem (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j)) = reg st.data .rax)
    (sw8 : word st1.data.dmem (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j + 8)) = reg st.data .rdx) :
    A177 C R K k m seg rl j st1 := by
  have wl := a.wl
  have hj := wl.lt
  have blk := wl.blk
  have bN := blk.nw
  have kf : ∀ x, x + 40 ≤ 87936 → fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx => bwFw hK hpre h (by omega)
  have b24 := kf 24 (by decide)
  obtain ⟨obS, obO, obP⟩ := wl.ob
  -- the element apart from the cut's other blocks
  have hEl : ∀ r ∈ [vb st.data.dmem (ab m 59456), vb st.data.dmem (ab m 3040)] ++ old m st.data.dmem, r.2 ≠ 0 →
      Apart r.1 r.2 (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j)) 16 := by
    intro r hr hr0
    have hA : Apart (fw m st.data.dmem 24) 25600 r.1 r.2 := by
      rcases List.mem_append.mp hr with hr | hr
      · exact (List.pairwise_cons.mp obS).1 r hr (by simp) hr0
      · exact obO _ (List.mem_cons_self) r hr (by simp) hr0
    unfold NoWrap at bN
    unfold Apart at hA ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have own : ∀ v xs, 64 ≤ v → v + 24 ≤ 87936 →
      vb st.data.dmem (G m + BitVec.ofNat 64 v) ∈ [vb st.data.dmem (ab m 59456), vb st.data.dmem (ab m 3040)] ++
        old m st.data.dmem →
      OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs → OwnV m st1.data.dmem (G m + BitVec.ofNat 64 v) xs :=
    fun v xs _ h2 hv hO => bwOwn hK hpre h h2 hO fun hc _ => hEl _ hv (by simp only [vb]; omega)
  have hsg := a.hk.seg
  have lnv : OwnV m st.data.dmem (at' (B m) 3040) (eqL rl) := wl.kp.lanes
  have ptv : OwnV m st.data.dmem (at' (B m) 59456) ((instOf m).drop 4 ++ seg) := wl.kp.point
  rw [aG] at lnv ptv
  have mem3040 : vb st.data.dmem (G m + BitVec.ofNat 64 (32 + 3040)) ∈ [vb st.data.dmem (ab m 59456),
      vb st.data.dmem (ab m 3040)] ++ old m st.data.dmem := by simp [aG]
  have mem59456 : vb st.data.dmem (G m + BitVec.ofNat 64 (32 + 59456)) ∈ [vb st.data.dmem (ab m 59456),
      vb st.data.dmem (ab m 3040)] ++ old m st.data.dmem := by simp [aG]
  have hpj : (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j)).toNat = (fw m st.data.dmem 24).toNat + 16 * j := by
    unfold NoWrap at bN; exact toNat_add_ofNat _ _ (by omega)
  refine ⟨hpc, bwHK hK hpre a.hk h (fun o ho _ ho0 => hEl o (List.mem_append_right _ ho) ho0)
    ((hr .rbp (by simp)).trans rfl), bwTr h a.tr, ⟨⟨(kf 544 (by decide)).trans wl.kp.o544,
    (kf 536 (by decide)).trans wl.kp.t536, ?_, ?_, ?_⟩, hj, ?_, fun i hi => ?_, (hr .r14 (by simp)).trans wl.r14,
    (hr .r12 (by simp)).trans (wl.r12.trans (kf 3048 (by decide)).symm),
    (hr .r13 (by simp)).trans (wl.r13.trans (kf 3056 (by decide)).symm),
    (hr .r15 (by simp)).trans (wl.r15.trans (by rw [b24])), ?_⟩, ?_, (hr .rbx (by simp)).trans a.rbx⟩
  · show OwnV m st1.data.dmem (at' (B m) 3040) _
    rw [aG]; exact own _ _ (by decide) (by decide) mem3040 lnv
  · rw [← wl.kp.mu]
    show esAt st1.data.dmem (at' (B m) 33856) 16 = esAt st.data.dmem (at' (B m) 33856) 16
    rw [aG]
    refine StackOpenHead.esAt_congr fun o ho => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bwWord hK hpre h (by omega)
  · show OwnV m st1.data.dmem (at' (B m) 59456) _
    rw [aG]; exact own _ _ (by decide) (by decide) mem59456 ptv
  · rw [b24]
    refine ⟨blk.ne, ?_, blk.map.of_kept h.k1, blk.nw, blk.g, blk.fr⟩
    rw [bwLive h]; exact blk.lv
  · rw [b24, ← wl.wr i hi]
    unfold eAt
    have hA := el_apart bN (i := i) (j := j) (by omega) hj (by omega)
    have hw : ∀ o, o ≤ 8 → word st1.data.dmem (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * i + o)) =
        word st.data.dmem (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * i + o)) := fun o ho =>
      word_congr fun t ht => bwOut h fun hx => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        have := not_inRange_of_apart (i := o + t) hA (blk.nw.shift (by omega) (by decide)) (h.nw) (by omega)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc] at this
        exact this hx
    have h0 := hw 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [hw 8 (by decide), h0]
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 3040 (by decide)) (kf 3048 (by decide)), vb_fw (kf 59456 (by decide)) (kf 59464 (by decide)), b24]
    exact OwnB.keep ⟨obS, obO, obP⟩ (bwPs h)
  · rw [b24]
    unfold eAt
    rw [sw8, sw0, a.rax, a.rdx]
    exact pair_ex _

end

end

end X86.Pilot.WitPHead
