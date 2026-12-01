module

public import X86.Auto.LinkS0g
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 0: the new edge
The edges' slot after the last edge (`edS`) becomes a heap range and is carved; the walk writes the edge
`(y, NO_EDGE)` and the edges' length, checks the chain index against the chains' length, and loads the chains' block.
The slot stays a heap range until the chain's tail is written; `Ef.vec` updates the `Mem` at once.
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem mC_ned (m : MachineData) (t : Nat) : (mC m t).ned = (mOf m t).ned := by
  unfold mC
  rw [lkC_ned]
  exact mA_ned m t

/-- **Header words outside the writes of a leaf** that writes the window, the `Mem`'s blocks and header bytes
`[a, a + n)` are kept. -/
theorem Ef.hdrKept {m : MachineData} {M : BitVec 64} (hM : MemAt lStk m M) {d d' : MachineData} {mw : MemW}
    (he : Ef m M d mw) {Y : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem Y) {w a n : Nat}
    (hY : ∀ q, Y q → Link.Win m q ∨ (∃ b ∈ memBlocks d.dmem M, InRange b.1 b.2 q) ∨ InRange (at' M a) n q)
    (hw : w + 8 ≤ 144) (ha : a + n ≤ 144) (hd : w + 8 ≤ a ∨ a + n ≤ w) :
    word d'.dmem (at' M w) = word d.dmem (at' M w) := by
  have hNw := hM.hNw
  have hN : M.toNat + 144 ≤ 2 ^ 64 := hNw
  refine Agree.wd (d := d.dmem) (d' := d'.dmem) (a := at' M w) (n := 8) (fun j hj => ?_) (Nat.le_refl 8)
  have hqe : at' M w + BitVec.ofNat 64 j = M + BitVec.ofNat 64 (w + j) := by
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hqn : (at' M w + BitVec.ofNat 64 j).toNat = M.toNat + (w + j) := by
    rw [hqe]
    exact X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hq : InRange M 144 (at' M w + BitVec.ofNat 64 j) := by
    rw [X86.Sym.inRange_iff hNw, hqn]
    omega
  refine hf _ fun h => ?_
  rcases hY _ h with h | ⟨b, hb, h⟩ | h
  · exact X86.Cfg.not_in_apart hNw hM.stk.wNw hM.hW hq h
  · exact (Ef.blkOut hM he hb h).2 hq
  · rw [show at' M a = M + BitVec.ofNat 64 a from rfl, inRange_add_iff (by omega), hqn] at h
    omega

omit [AllocModel] in
theorem inRange_within {x b : BitVec 64} {l n : Nat} (hx : NoWrap x l) (hb : NoWrap b n) (hw : Within x l b n)
    {q : BitVec 64} (h : InRange x l q) : InRange b n q := by
  rw [X86.Sym.inRange_iff hx] at h
  rw [X86.Sym.inRange_iff hb]
  unfold Within at hw
  omega

/-- The edge's slot carved (28). -/
def IV (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IE t m g d ∧ g (gv t 28) = ptrAt d.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m t).ned)

/-- The edge pushed, the chains' block loaded (34): the edges' and the chains' blocks as they are. -/
def II (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ef m (MOf m) d (mD m t) ∧ (g (gv t 23)).toNat = iOf m t ∧ (g (gv t 27)).toNat = (mC m t).ned ∧
    g (gv t 32) = ptrAt d.dmem (at' (MOf m) 80) ∧ g (gv t 34) = ptrAt d.dmem (at' (MOf m) 56)

omit [AllocModel] in
theorem uEq0 : cU0 = { cE0 with heap := cE0.heap ++ [(edS 0, .lit 8)], hregs := [] } := rfl

variable [XHost] {k : Nat} {m : MachineData}

/-- **The new edge**: from the edges' block loaded to the chains' block loaded, the slot a heap range. -/
theorem stepE0 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cE0 (IE 0 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cI0 (II 0 m) g st) st := by
  have hM := hpre.1.memAt
  obtain ⟨⟨he, h23, h27, hroom⟩, h32⟩ := id hA.p
  replace h27 : (g 27).toNat = (mC m 0).ned := h27
  have hed32 := ok_ned (okT hpre (t := 0) (by decide))
  have hned := mC_ned m 0
  have hlen : lenAt st.data.dmem (at' (MOf m) 80) = (mC m 0).ned := by rw [← he.dec]; rfl
  have hic : (mC m 0).ned < capAt st.data.dmem (at' (MOf m) 80) := by rw [← hlen]; exact hroom
  obtain ⟨b, hb, hw⟩ := slotIn he.inv (o := 80) (.inr rfl) hic
  have hg27 : g 27 = BitVec.ofNat 64 (mC m 0).ned :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hxe : ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned) = g 32 + g 27 * 8 := by
    rw [hg27, show g 32 = ptrAt st.data.dmem (at' (MOf m) 80) from h32]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
    omega
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he hb hw (by decide)
  have hO := At2H.outToHeap hA rfl hJ.2 (e := (edS 0, .lit 8))
    (x := ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned)) (l := 8)
    (by rw [hxe]; rfl) cn cm (fun _ o ho => cO o ho) (fun y hy => by cases hy)
    (fun r b n hb => by
      have hb' : [(g 17, 104), (g 5, 144)][r]? = some (b, n) := hb
      rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
      · rw [hA.fixed.base_eq]; exact .inr (.inr (apart_symm cF))
      · rw [show g 5 = MOf m from hA.fixed.regs .rdi]; exact .inr (.inr (apart_symm cH))) hA.p
  rw [← uEq0] at hO
  have hC := At2H.carveH hO 28 8 0 (edS 0) (B := cV0) (P' := IV 0 m) edOk0
    (y := (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned), 8)) (by rw [hxe]; rfl) (by
      auto_ghosts
      rw [hxe]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts
        exact hxe.symm)
  obtain ⟨⟨⟨he1, h231, h271, hroom1⟩, h321⟩, h281⟩ := id hC.p
  replace h231 : (carveG cU0 cV0 28 (edS 0) (cU0.envAt k g st.data) 23).toNat = iOf m 0 := h231
  replace h271 : (carveG cU0 cV0 28 (edS 0) (cU0.envAt k g st.data) 27).toNat = (mC m 0).ned := h271
  replace h281 : carveG cU0 cV0 28 (edS 0) (cU0.envAt k g st.data) 28 =
      ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned) := h281
  have hMn : (MOf m).toNat + 144 ≤ 2 ^ 64 := hM.hNw
  have e96 : (at' (MOf m) 96).toNat = (MOf m).toNat + 96 := by
    unfold at'
    exact X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hb1 : (cV0.regions (carveG cU0 cV0 28 (edS 0) (cU0.envAt k g st.data)))[1]? = some (MOf m, 144) := by
    rw [Cut.regions_get]
    show some (_, 144) = _
    rw [show carveG cU0 cV0 28 (edS 0) (cU0.envAt k g st.data) 5 = MOf m from hC.fixed.regs .rdi]
  have hb2 : (cV0.regions (carveG cU0 cV0 28 (edS 0) (cU0.envAt k g st.data)))[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned), 8) := by
    rw [Cut.regions_get]
    show some (_, 8) = _
    rw [h281]
  have hb1e : (cV0.envAt k (carveG cU0 cV0 28 (edS 0) (cU0.envAt k g st.data)) st.data).regions[1]? =
      some (MOf m, 144) := hb1
  have hb2e : (cV0.envAt k (carveG cU0 cV0 28 (edS 0) (cU0.envAt k g st.data)) st.data).regions[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned), 8) := hb2
  refine hC.walk hp wV0 (by walk_ret) ?_
  auto_leaves ret (fail "no return")
    cut (refine leafToH hC viOk0 fun st' hm hcd => ⟨fun q hq => ?_, ?_, fun hB => ⟨_, hJ.filter _, _, hB⟩⟩
         · rw [show cI0.hregs = [] from rfl] at hq; cases hq
         · have hsame := hm.sameOutside_within hC.wf (writesWithin_limOf _)
           have hnwS : NoWrap (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned)) 8 := cn
           have hb0 : b.2 ≠ 0 := by unfold Within at hw; omega
           have hY : ∀ q, (Link.Win m q ∨
               InRange (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned)) 8 q ∨
               InRange (at' (MOf m) 96) 8 q) → Link.Win m q ∨ (∃ b' ∈ memBlocks st.data.dmem (MOf m),
               InRange b'.1 b'.2 q) ∨ InRange (at' (MOf m) 96) 8 q := fun q h => by
             rcases h with h | h | h
             · exact .inl h
             · exact .inr (.inl ⟨b, hb, inRange_within hnwS (he.inv.own b hb hb0).2 hw h⟩)
             · exact .inr (.inr h)
           have hf : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
               InRange (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned)) 8 q ∨
               InRange (at' (MOf m) 96) 8 q := fun q hq => hsame q fun h => hq (by
             rw [show limOf wV0.S1 = [(1, 96, 104), (2, 4, 8), (2, 0, 4)] by decide +kernel] at h
             obtain ⟨q', hq', b', sz', hb', e1, e2⟩ := h
             simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
             rcases hq' with rfl | rfl | rfl
             · dsimp only at hb'
               rw [hb1e, Option.some.injEq, Prod.mk.injEq] at hb'
               obtain ⟨rfl, rfl⟩ := hb'
               dsimp only at e1 e2
               exact .inr (.inr ((X86.Sym.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))
             · dsimp only at hb'
               rw [hb2e, Option.some.injEq, Prod.mk.injEq] at hb'
               obtain ⟨rfl, rfl⟩ := hb'
               dsimp only at e1 e2
               exact .inr (.inl ((X86.Sym.inRange_iff hnwS).mpr ⟨by omega, by omega⟩))
             · dsimp only at hb'
               rw [hb2e, Option.some.injEq, Prod.mk.injEq] at hb'
               obtain ⟨rfl, rfl⟩ := hb'
               dsimp only at e1 e2
               exact .inr (.inl ((X86.Sym.inRange_iff hnwS).mpr ⟨by omega, by omega⟩)))
           have hk := hm.kept hC.wf
           have hw96 := wordN_leaf hm hC.wf hb1 (o := 96) (n := 8) (by decide) (by decide)
           rw [show loadSym wV0.S1.mem 1 96 8 = .bin .add .W64 (.var 27) (.lit 1) by decide +kernel] at hw96
           have hln : lenAt st'.data.dmem (at' (MOf m) 80) = (mC m 0).ned + 1 := by
             rw [len_w]
             show (word st'.data.dmem (at' (MOf m) 96)).toNat = _
             rw [show word st'.data.dmem (at' (MOf m) 96) = wordN st'.data.dmem (MOf m + BitVec.ofNat 64 96) 8
               from rfl, hw96]
             simp only [ev_bin, ev_var, ev_lit, vars_envAt, BinOp.apply, low_W64, ext_W64]
             auto_ghosts
             have e1 : (1#64).toNat = 1 := rfl
             simp only [BitVec.toNat_add]
             omega
           have hv := Ef.vec hM he (o := 80) (i := (mC m 0).ned) (.inr rfl) (Nat.le_of_eq hlen.symm) hic hf hk
             (by show lenAt st'.data.dmem (at' (MOf m) 80) = max (lenAt st.data.dmem (at' (MOf m) 80)) _
                 rw [hln, hlen]; omega)
           have hu0 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * (mC m 0).ned)) =
               yOf m 0 := by
             unfold u32
             have h := wordN_leaf hm hC.wf hb2 (o := 0) (n := 4) (by decide) (by decide)
             rw [show loadSym wV0.S1.mem 2 0 4 = .un .trunc .W32 (.var 3) by decide +kernel] at h
             rw [show at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * (mC m 0).ned) =
               ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned) + BitVec.ofNat 64 0 from by
               rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl, h]
             simp only [ev_un, ev_var, vars_envAt, trunc_toNat]
             auto_ghosts
             rw [show g 3 = reg m .rdx from hA.fixed.regs .rdx]
             simp [yOf, bOf]
           have hu1 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * (mC m 0).ned + 4)) =
               noEdge := by
             unfold u32
             have h := wordN_leaf hm hC.wf hb2 (o := 4) (n := 4) (by decide) (by decide)
             rw [show loadSym wV0.S1.mem 2 4 4 = .lit 4294967295 by decide +kernel] at h
             rw [show at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * (mC m 0).ned + 4) =
               ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned) + BitVec.ofNat 64 4 from by
               unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add], h]
             simp only [ev_lit, BitVec.toNat_ofNat, noEdge]
           rw [hu0, hu1, hln] at hv
           have hk88 : word st'.data.dmem (at' (MOf m) 88) = word st.data.dmem (at' (MOf m) 88) :=
             Ef.hdrKept hM he hf hY (w := 88) (a := 96) (n := 8) (by decide) (by decide) (by decide)
           have hk64 : word st'.data.dmem (at' (MOf m) 64) = word st.data.dmem (at' (MOf m) 64) :=
             Ef.hdrKept hM he hf hY (w := 64) (a := 96) (n := 8) (by decide) (by decide) (by decide)
           have hl64 := hdrW hpre hC rfl he (o := 64) (by decide)
           have hmd : mD m 0 = setV 80 (mC m 0) (upd (vecOf 80 (mC m 0)) (mC m 0).ned (yOf m 0, noEdge))
               ((mC m 0).ned + 1) := by
             unfold mD lkD setV vecOf
             rfl
           refine ⟨?_, ?_, ?_, ?_, ?_⟩
           · rw [hmd]
             exact hv
           · show (edgeG [] cV0 cI0 wV0.S1 _ 23).toNat = _
             auto_ghosts
             exact h23
           · show (edgeG [] cV0 cI0 wV0.S1 _ 27).toNat = _
             auto_ghosts
             exact h27
           · show edgeG [] cV0 cI0 wV0.S1 _ 32 = _
             auto_ghosts
             rw [show ptrAt st'.data.dmem (at' (MOf m) 80) = ptrAt st.data.dmem (at' (MOf m) 80) by
               rw [ptr_w, ptr_w]; exact hk88]
             exact h32
           · show edgeG [] cV0 cI0 wV0.S1 _ 34 = _
             auto_ghosts
             rw [hl64, ptr_w, show (at' (MOf m) (56 + 8)) = at' (MOf m) 64 from rfl, hk64])
    call (fail "no call")
    trap (have hl72 := hdrW hpre hC rfl he1 (o := 72) (by decide)
          have hnch : (word st.data.dmem (at' (MOf m) 72)).toNat = (mC m 0).nch := by
            rw [← he1.dec]
            exact len_w.symm
          have hiC : iOf m 0 < (mC m 0).nch := by
            have h := ok_iC (okT hpre (t := 0) (by decide))
            rw [← lkI_A] at h
            exact h
          have hok := okT hpre (t := 0) (by decide)
          have hile := iOf_le hok
          have hn32 := ok_nch hok
          auto_no [hl72]
          have h23' : (carveG cU0 cV0 28 (edS 0) (cU0.envAt k g st.data) 23).toNat = iOf m 0 := h23
          rw [hl72, trunc_toNat] at hc
          rcases hc with hc | hc
          · omega
          · rw [beq_iff_eq] at hc
            have := congrArg BitVec.toNat hc
            rw [trunc_toNat] at this
            omega)

end

end X86.Auto.Link
