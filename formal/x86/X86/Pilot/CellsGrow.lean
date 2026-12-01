module

public import X86.Pilot.CellsClone
public import X86.Code.F.Grow_one_24935e26
public meta import X86.Code.F.Cells_19d5c705
public meta import X86.Sym

/-!
# `cells`: the capacity test and `grow_one`

The clone is full: the test's store leaf is refuted, `grow_one`'s precondition at the call (`gPre`), the store's point
it returns to (`afterGrow`).
-/

namespace X86.Pilot.Cells

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushSiteKit
  X86.Pilot.CellsWalks X86.Code.F.Cells_19d5c705

@[expose] public section

def growL : Label := X86.Code.F.Grow_one_24935e26.sym

theorem blk_eq (d : DataMem) (v : BitVec 64) (e : Nat) : blkAt d v e = capAt d v * e := by
  unfold blkAt
  split
  · next h => rw [h, Nat.zero_mul]
  · rfl

variable [AllocModel] [XHostV]

omit [XHostV] in
/-- `grow_one`'s window is the stack window's start. -/
theorem gw {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) :
    (GrowOne.W d).toNat = (rspOf m).toNat - (stack + 296) := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  unfold GrowOne.W
  rw [hsp, toNat_below (by omega_only [hB, h0]), hB]
  omega_only [h0]

omit [AllocModel] [XHostV] in
/-- The block (bytes not data memory at the entry) misses data memory of the entry. -/
theorem fresh_out {m : MachineData} {p : BitVec 64} {n : Nat}
    (hf : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none) {q : BitVec 64} (hq : (m.dmem.get? q).isSome) :
    ¬InRange p n q := fun h => by
  obtain ⟨j, hj, e⟩ := of_inRange h
  rw [e, hf j hj] at hq
  exact absurd hq (by decide)

omit [XHostV] in
/-- **`grow_one`'s precondition** at the call. -/
theorem gPre {m d : MachineData} (hpre : Pre m) (hrdi : reg d .rdi = L m) (hsp : rspOf d = B m)
    (hV : VecAt d.dmem (L m) 16) (hcap : capAt d.dmem (L m) = nC m) (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df)
    (hf : ∀ i < capAt d.dmem (L m) * 16, m.dmem.get? (ptrAt d.dmem (L m) + BitVec.ofNat 64 i) = none) :
    GrowOne.PreNN 8 16 d := by
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -, -, -, -, hL⟩ := geo hpre
  have hg := gw hpre hsp
  have al := hpre.al
  obtain ⟨vM, vN⟩ := part_ok hpre.stk.wMap hpre.stk.wNw hk (b := L m) (n := 24)
    (by omega_only [hL, hW, h0]) (by omega_only [hL, hW, h0])
  refine growPre hrdi hV (by rw [hcap]; exact hpre.fit) (by rw [hsp, hB]; omega_only [h0])
    (by rw [hsp, hB]; omega_only [h0, al]) ?_ ?_ ?_ vM vN ?_ ?_ (fun hc => ?_) (hdf.trans hpre.stk.df)
  · exact (part_ok hpre.stk.wMap hpre.stk.wNw hk (b := GrowOne.W d) (n := stack + 224)
      (by omega_only [hg, hW, h0]) (by omega_only [hg, hW, h0])).1
  · unfold NoWrap; omega_only [hg, hW, h0, w0]
  · unfold Apart; omega_only [hg, hW, h0, w0, wG]
  · unfold Apart; omega_only [hL, hW, h0, w0, wG]
  · unfold Apart; omega_only [hg, hL, h0]
  · obtain ⟨-, -, -, o4, -, -⟩ := hV.own hc
    have hA := apart_fresh hf o4 (hpre.stk.wMap.mono (n' := stack + 304) (Nat.le_refl _))
      (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) (by omega_only [])
    unfold Apart at hA ⊢
    omega_only [hA, hg, hW, h0]

omit [XHostV] in
theorem inW {m : MachineData} (hpre : Pre m) {a q : BitVec 64} {n o : Nat} (ha : a.toNat = (rspOf m).toNat - o)
    (ho : o ≤ stack + 296) (hn : n + (stack + 296) ≤ o + stack + 296) (h : InRange a n q) :
    InRange (W 296 m) (stack + 296) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [ha, hW, h0, w0, h, this, ho, hn]

omit [XHostV] in
/-- **Back from `grow_one`**: the store's point. -/
theorem afterGrow {m d1 : MachineData} (hpre : Pre m) (hrdi : reg d1 .rdi = L m) (hsp1 : rspOf d1 = B m)
    (hV1 : VecAt d1.dmem (L m) 16) (hcap1 : capAt d1.dmem (L m) = nC m) (hlen1 : lenAt d1.dmem (L m) = nC m)
    (hxs1 : elems d1.dmem (ptrAt d1.dmem (L m)) 2 (nC m) = xsOf m)
    (hf1 : ∀ i < capAt d1.dmem (L m) * 16, m.dmem.get? (ptrAt d1.dmem (L m) + BitVec.ofNat 64 i) = none)
    (hreg1 : ∀ q, (nC m ≠ 0 → q ≠ ptrAt d1.dmem (L m)) → live d1.dmem q = live m.dmem q)
    (hfr1 : SameOutside m.dmem d1.dmem (fun q => InRange (ptrAt d1.dmem (L m)) (capAt d1.dmem (L m) * 16) q ∨
      InRange base size q ∨ InRange (W 296 m) (stack + 296) q))
    (hk1 : Kept m.dmem d1.dmem) (hws1 : WordsAt d1.dmem (B m) (ws m)) (hdf1 : d1.df = m.df)
    (hbx : reg d1 .rbx = outOf m) (h12 : reg d1 .r12 = x0 m) (h13 : reg d1 .r13 = x1 m)
    (h14 : reg d1 .r14 = BitVec.ofNat 64 (nC m)) (hbp : reg d1 .rbp = reg m .rbp)
    {st2 : MachineState} (hsp2 : rspOf st2.data = rspOf d1 + 8#64) (hq : GrowOne.Post 8 16 d1 st2.data) :
    St m st2 := by
  obtain ⟨hB, hW, h0, w0, wG, b0, s0, sW, sG, o0, oW, oG, hL⟩ := geo hpre
  have hg := gw hpre hsp1
  obtain ⟨vM, vN⟩ := part_ok hpre.stk.wMap hpre.stk.wNw hk1 (b := L m) (n := 24)
    (by omega_only [hL, hW, h0]) (by omega_only [hL, hW, h0])
  have hvG : Apart (L m) 24 base size := by unfold Apart; omega_only [hL, hW, h0, w0, wG]
  have hvW : Apart (L m) 24 (GrowOne.W d1) (stack + 224) := by unfold Apart; omega_only [hg, hL, h0]
  have hwN : NoWrap (GrowOne.W d1) (stack + 224) := by unfold NoWrap; omega_only [hg, hW, h0, w0]
  obtain ⟨hV2, hcap2, hlen2, hel2, hM, hF, hS⟩ := growPost (w := 2) hrdi hV1 (by rw [hlen1, hcap1])
    (by rw [hcap1]; exact hpre.fit) (by decide) rfl (by decide) vM vN hvG hvW hwN hq
  rw [hcap1] at hcap2 hf1 hfr1
  rw [hlen1] at hel2
  rw [blk_eq, hcap1] at hM hF hS
  have hpos : 0 < ncap 16 (nC m) * 16 := Nat.mul_pos (by unfold ncap; omega_only []) (by decide)
  have hWm : Mapped m.dmem (W 296 m) (stack + 304) := hpre.stk.wMap
  have hBm : Mapped m.dmem (B m) 88 := (frame_ok hpre).1
  have hR := Realloc.of_moved hM
  have hL16 : ∀ {q : BitVec 64}, InRange (L m) 16 q → InRange (W 296 m) (stack + 296) q :=
    fun h => inW hpre hL (by omega_only []) (by omega_only []) h
  have hgW : ∀ {q : BitVec 64}, InRange (GrowOne.W d1) (stack + 216) q → InRange (W 296 m) (stack + 296) q :=
    fun h => inW hpre hg (by omega_only []) (by omega_only []) h
  refine ⟨(hS.1 _ rfl).trans hbx, (hS.1 _ rfl).trans h12, (hS.1 _ rfl).trans h13, (hS.1 _ rfl).trans h14,
    (hS.1 _ rfl).trans hbp, by rw [hsp2, hsp1], ?_, hS.2.2.trans hdf1, hV2, hlen2.trans hlen1,
    by rw [hcap2]; unfold ncap; omega_only [], by rw [hel2]; exact hxs1, ?_, ?_, ?_, ?_,
    fun q h => hS.2.1 q (fresh_out hf1 h) (hk1 q h), ?_⟩
  · refine hws1.keep hF fun p hp i hi => ?_
    have ho : 40 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (B m).toNat + (p.1 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho, hi])]
    have hmB : (m.dmem.get? (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)).isSome := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hBm _ (by omega)
    refine out_grow hM (fun h => ?_) (fresh_out hf1 hmB) (hk1 _ hmB) (fun h => ?_) (fun h => ?_)
    · rw [inRange_iff (by omega_only [hL, hW, h0, w0]), e, hL] at h
      omega_only [h, hB, h0, ho, hi]
    · rw [inRange_iff (by omega_only [b0]), e] at h
      omega_only [h, hB, hW, h0, w0, wG, ho, hi]
    · rw [inRange_iff (by omega_only [hg, hW, h0, w0]), e, hg] at h
      omega_only [h, hB, h0, ho, hi]
  · intro i hi
    rw [hcap2] at hi
    by_cases hin : InRange (ptrAt d1.dmem (L m)) (nC m * 16) (ptrAt st2.data.dmem (L m) + BitVec.ofNat 64 i)
    · obtain ⟨j, hj, e⟩ := of_inRange hin
      rw [e]; exact hf1 j hj
    · have h1 := hR.1 i hi hin
      rcases hm : m.dmem.get? (ptrAt st2.data.dmem (L m) + BitVec.ofNat 64 i) with _ | x
      · rfl
      · have := hk1 _ (by rw [hm]; rfl)
        rw [h1] at this
        exact absurd this (by decide)
  · intro q hq
    by_cases hc : nC m * 16 ≠ 0 ∧ q = ptrAt d1.dmem (L m)
    · right
      rw [hc.2]
      exact hR.2.1 hc.1 (fun e => hq (hc.2.trans e))
    · left
      refine (hR.2.2 q (fun h e => hc ⟨h, e⟩) hq).trans (hreg1 q fun hn e => hc ⟨?_, e⟩)
      exact Nat.mul_ne_zero hn (by decide)
  · rw [hcap2]
    exact moved_apart hM (hWm.of_kept hk1) hpos (by omega_only []) fun i hi => fresh_out hf1 (hWm i hi)
  · rw [hcap2]
    exact moved_apart hM (hpre.oM.of_kept hk1) hpos (by decide) fun i hi => fresh_out hf1 (hpre.oM i hi)
  · rw [hcap2]
    intro q hq
    by_cases hin : InRange (ptrAt d1.dmem (L m)) (nC m * 16) q
    · obtain ⟨j, hj, e⟩ := of_inRange hin
      subst e
      rw [hf1 j hj]
      exact hM.2.2.2.2.2.2.2.1 j hj fun h => hq (.inl h)
    · rw [hF q ?_, hfr1 q ?_]
      · rintro (h | h | h)
        · exact hin h
        · exact hq (.inr (.inl h))
        · exact hq (.inr (.inr h))
      · rintro (h | h | h | h | h)
        · exact hq (.inr (.inr (hL16 h)))
        · exact hin h
        · exact hq (.inl h)
        · exact hq (.inr (.inl h))
        · exact hq (.inr (.inr (hgW h)))

/-- **The capacity test and `grow_one`**: the clone is full; the store's point. -/
theorem grow {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16))
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 14)) (hH : Hc m st) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 21) ∧ St m st') st := by
  obtain ⟨hB, hW, h0, w0, wG, b0, s0, sW, sG, o0, oW, oG, hL⟩ := geo hpre
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre
  have hk := hH.cf.kept
  have hBm : Mapped st.data.dmem (B m) 88 := hBm0.of_kept hk
  have hsM : Mapped st.data.dmem (srcOf m) 40 := hpre.sM.of_kept hk
  have hrsp := hH.rsp
  have hr15 : reg st.data .r15 = B m + BitVec.ofNat 64 16 := hH.r15
  have sB : (B m).toNat + 88 ≤ (srcOf m).toNat ∨ (srcOf m).toNat + 40 ≤ (B m).toNat := by
    omega_only [hB, hW, h0, w0, s0, sW]
  have hBn' := hBn
  have hsN' := hpre.sN
  unfold NoWrap at hBn' hsN'
  let E := Env.ofMachine st.data [(B m, 88), (srcOf m, 40)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨hsM, hpre.sN⟩] [sB, hBn', hsN']
  have hm : Match E SB st.data := by
    match_with using [SB] [hrsp, hr15] []
    exact hH.r14.trans (ptr0 rfl).symm
  ok_split wB_ok with hk1 hdi1 hsp1 h121 h131 h141 hw1 hww1 hr1
  have hLw : ∀ o, o + 8 ≤ 24 → E.load 0 (16 + o) 8 = word st.data.dmem (L m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 0) rfl hBm (by omega)]
    unfold L
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcl : E.load 0 32 8 = E.load 0 16 8 := by
    rw [(hLw 16 (by decide) : E.load 0 32 8 = _), (hLw 0 (by decide) : E.load 0 16 8 = _), BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    have h1 := hH.len
    have h2 := hH.cap
    unfold lenAt at h1
    unfold capAt at h2
    rw [h1, h2]
  refine walk_then hp wB hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    trivial⟩
  · exfalso
    have h := hc.1
    dsimp only at h
    change (!(CmpOp.apply .eq .W64 (E.load 0 32 8) (E.load 0 16 8))) = true at h
    rw [hcl, eqN] at h
    simp at h
  · have hf : SameOutside st.data.dmem st'.data.dmem (InRange (B m) 8) := by
      have h := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 88) (lo := 0) (hi := 8) rfl (hBn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hB8 : ∀ {q : BitVec 64}, InRange (B m) 8 q → InRange (W 296 m) (stack + 296) q :=
      fun h => B_in hpre (by decide) h
    have hWm : Mapped m.dmem (W 296 m) (stack + 304) := hpre.stk.wMap
    have hHd : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (L m + BitVec.ofNat 64 o) =
        word st.data.dmem (L m + BitVec.ofNat 64 o) := fun o ho => hf.word fun i hi h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [hB, hW, h0, w0]),
        toNat_add_ofNat _ _ (by omega_only [hL, hW, h0, w0, ho, hi]), hL] at h
      omega_only [h, hB, h0, ho, hi]
    have hv0 : word st'.data.dmem (L m) = word st.data.dmem (L m) := by
      have := hHd 0 (by decide); rwa [BitVec.add_zero] at this
    have hcap' : capAt st'.data.dmem (L m) = capAt st.data.dmem (L m) := by unfold capAt; rw [hv0]
    have hptr' : ptrAt st'.data.dmem (L m) = ptrAt st.data.dmem (L m) := hHd 8 (by decide)
    have hlen' : lenAt st'.data.dmem (L m) = lenAt st.data.dmem (L m) := by unfold lenAt; rw [hHd 16 (by decide)]
    have hlive : ∀ q, live st'.data.dmem q = live st.data.dmem q := GrowKit.live_of_same hf fun i hi h => by
      have := hB8 h
      rw [inRange_iff (by omega_only [hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at this
      omega_only [this, wG, hi]
    have hblk : ∀ i < capAt st.data.dmem (L m) * 16, ¬InRange (B m) 8 (ptrAt st.data.dmem (L m) + BitVec.ofNat 64 i) :=
      fun i hi h => by
        have := hH.fresh i hi
        have hs := hBm0 (((ptrAt st.data.dmem (L m) + BitVec.ofNat 64 i) - B m).toNat) (by unfold InRange at h; omega)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel, this] at hs
        exact absurd hs (by decide)
    have hk1' : Kept m.dmem st'.data.dmem := hk.trans (hm'.kept hwf)
    have hsp1' : rspOf st'.data = B m := (reg_of hm' hsp1).trans (ptr0 rfl)
    have hdi : reg st'.data .rdi = L m := (reg_of hm' hdi1).trans (eval_ptr rfl 16)
    have hV1 : VecAt st'.data.dmem (L m) 16 := by
      refine ⟨by rw [hlen', hcap']; exact hH.vec.le, by rw [hcap']; exact hH.vec.capOk, fun hc => ?_⟩
      rw [hcap'] at hc ⊢
      rw [hptr']
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hH.vec.own hc
      exact ⟨p1, by rw [hlive]; exact p2, p3.of_kept (hm'.kept hwf), p4, p5, p6⟩
    have hcap1 : capAt st'.data.dmem (L m) = nC m := hcap'.trans hH.cap
    have hf1 : ∀ i < capAt st'.data.dmem (L m) * 16,
        m.dmem.get? (ptrAt st'.data.dmem (L m) + BitVec.ofNat 64 i) = none := by
      rw [hcap', hptr']; exact hH.fresh
    have hsw : ∀ o, o + 8 ≤ 40 → word st.data.dmem (srcOf m + BitVec.ofNat 64 o) =
        word m.dmem (srcOf m + BitVec.ofNat 64 o) := fun o ho => hH.fr.word fun i hi => by
      have hmS : (m.dmem.get? (srcOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpre.sM _ (by omega)
      have e : (srcOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (srcOf m).toNat + (o + i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [s0, ho, hi])]
      rintro (h | h | h)
      · exact fresh_out hH.fresh hmS h
      · rw [inRange_iff (by omega_only [b0]), e] at h
        omega_only [h, sG, ho, hi]
      · rw [inRange_iff (by omega_only [hW, h0, w0]), e] at h
        omega_only [h, sW, ho, hi]
    have hld1 : ∀ o, o + 8 ≤ 40 → E.load 1 o 8 = word m.dmem (srcOf m + BitVec.ofNat 64 o) := fun o ho => by
      rw [load_eq (r := 1) rfl hsM ho, hsw o ho]
    have hr14 : reg st'.data .r14 = BitVec.ofNat 64 (nC m) := by
      refine (reg_of hm' h141).trans ?_
      show E.load 0 32 8 = _
      rw [(hLw 16 (by decide) : E.load 0 32 8 = _)]
      have h1 := hH.len
      unfold lenAt at h1
      rw [← h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine call_leaf hpc' hg (gPre hpre hdi hsp1' hV1 hcap1 hk1' (hm'.df.trans hH.cf.df) hf1)
      fun st2 hpc2 hsp2 hq => .done _ ⟨hpc2, afterGrow hpre hdi hsp1' hV1 hcap1 (hlen'.trans hH.len)
        (by rw [hptr']; rw [← hH.xs]; exact elems_keep hf fun i hi => hblk i (by rw [hH.cap]; omega)) hf1
        (fun q hq => (hlive q).trans (hH.reg q (by rw [← hptr']; exact hq)))
        (by rw [hcap', hptr']; exact (hH.fr.trans hf).mono fun q h => h.elim id fun h => .inr (.inr (hB8 h)))
        hk1' (hH.cf.words.keep hf fun p hp i hi h => ?_) (hm'.df.trans hH.cf.df)
        ((keep_of hm' hk1 (by simp)).trans hH.rbx) ((reg_of hm' h121).trans (hld1 24 (by decide)))
        ((reg_of hm' h131).trans (hld1 32 (by decide))) hr14 ((keep_of hm' hk1 (by simp)).trans hH.rbp) hsp2 hq⟩
    have ho : 40 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [hB, hW, h0, w0]),
      toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho, hi])] at h
    omega_only [h, ho, hi]

end

end X86.Pilot.Cells
