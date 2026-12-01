module

public import X86.Pilot.CellsDefs
public meta import X86.Code.F.Cells_19d5c705
public meta import X86.Sym

/-!
# `cells`: the entry and `clone`

The pushes and the call `clone(&local, ptr, len)` (`wA`, `clonePre` its precondition), and the local vector it
returns (`afterClone`, `Hc`).
-/

namespace X86.Pilot.Cells

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushSiteKit
  X86.Pilot.CellsWalks X86.Code.F.Cells_19d5c705

@[expose] public section

def cloneL : Label := X86.Code.F.Clone_07e8bec9.sym

theorem keep_of [Labels] {E : Env} {S : SState} {d : MachineData} {qs : List Reg64} (hm : Match E S d)
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

variable [AllocModel] [XHostV]

omit [XHostV] in
/-- `clone`'s precondition at the call, after writes to the frame only. -/
theorem clonePre {m d : MachineData} (hpre : Pre m) (hrdi : reg d .rdi = L m) (hrsi : reg d .rsi = eP m)
    (hrdx : reg d .rdx = word m.dmem (srcOf m + BitVec.ofNat 64 16)) (hsp : rspOf d = B m) (hk : Kept m.dmem d.dmem)
    (hdf : d.df = m.df) : VecClone.Pre d := by
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -, -, -, -, hL⟩ := geo hpre
  have al := hpre.al
  have hn : VecClone.nOf d = nC m := by unfold VecClone.nOf nC; rw [hrdx]
  have ho : VecClone.outOf d = L m := hrdi
  have hs : VecClone.srcOf d = eP m := hrsi
  have hWR : (RustAllocKit.WR 48 d).toNat = (rspOf m).toNat - (stack + 160) := by
    unfold RustAllocKit.WR
    rw [hsp, toNat_below (by omega_only [hB, h0]), hB]
    omega_only [h0]
  have hZ : (VecClone.Zc d).toNat = (rspOf m).toNat - 168 := by
    unfold VecClone.Zc
    rw [hsp, toNat_below (by omega_only [hB, h0]), hB]
    omega_only [h0]
  have eW := hpre.eW
  have eN := hpre.eN
  have eG := hpre.eG
  unfold Apart at eW eG
  unfold NoWrap at eN
  have hn16 := hpre.n16
  obtain ⟨wM, wN⟩ := part_ok hpre.stk.wMap hpre.stk.wNw hk (b := RustAllocKit.WR 48 d) (n := stack + 88)
    (by omega_only [hWR, hW, h0]) (by omega_only [hWR, hW, h0])
  obtain ⟨zM, zN⟩ := part_ok hpre.stk.wMap hpre.stk.wNw hk (b := VecClone.Zc d) (n := 48)
    (by omega_only [hZ, hW, h0]) (by omega_only [hZ, hW, h0])
  obtain ⟨oM, oN⟩ := part_ok hpre.stk.wMap hpre.stk.wNw hk (b := L m) (n := 24)
    (by omega_only [hL, hW, h0]) (by omega_only [hL, hW, h0])
  refine ⟨⟨by rw [hsp, hB]; omega_only [h0], wM, wN, by unfold Apart; omega_only [hWR, hW, h0, w0, wG],
    hpre.stk.df ▸ hdf⟩, by rw [hsp, hB]; omega_only [h0, al], by rw [hsp, hB]; omega_only [h0], zM, zN,
    by unfold Apart; omega_only [hZ, hW, h0, w0, wG], by rw [hn]; exact hn16, by rw [ho]; exact oM,
    by rw [ho]; exact oN, by rw [ho]; unfold Apart; omega_only [hL, hWR, h0],
    by rw [ho]; unfold Apart; omega_only [hL, hZ, h0], by rw [ho]; unfold Apart; omega_only [hL, hW, h0, w0, wG],
    by rw [hs, hn]; exact hpre.eM.of_kept hk, by rw [hs, hn]; exact hpre.eN, fun _ => ?_, fun _ => ?_,
    fun _ => by rw [hs, hn]; exact hpre.eG, fun _ => ?_⟩
  · rw [hs, hn]; unfold Apart; omega_only [eW, hWR, hW, h0]
  · rw [hs, hn]; unfold Apart; omega_only [eW, hZ, hW, h0]
  · rw [hs, hn, ho]; unfold Apart; omega_only [eW, hL, hW, h0]

omit [XHostV] in
/-- **Back from `clone`**: the local vector the source's elements, full. -/
theorem afterClone {m d1 d2 : MachineData} (hpre : Pre m) (hrdi : reg d1 .rdi = L m) (hrsi : reg d1 .rsi = eP m)
    (hrdx : reg d1 .rdx = word m.dmem (srcOf m + BitVec.ofNat 64 16)) (hsp : rspOf d1 = B m)
    (hf1 : SameOutside m.dmem d1.dmem (InRange (B m) 80)) (hk : Kept m.dmem d1.dmem)
    (hq : VecClone.Post d1 d2) :
    VecAt d2.dmem (L m) 16 ∧ capAt d2.dmem (L m) = nC m ∧ lenAt d2.dmem (L m) = nC m ∧
      elems d2.dmem (ptrAt d2.dmem (L m)) 2 (nC m) = xsOf m ∧
      (∀ i < capAt d2.dmem (L m) * 16, m.dmem.get? (ptrAt d2.dmem (L m) + BitVec.ofNat 64 i) = none) ∧
      (∀ q, (nC m ≠ 0 → q ≠ ptrAt d2.dmem (L m)) → live d2.dmem q = live m.dmem q) ∧
      SameOutside m.dmem d2.dmem (fun q => InRange (ptrAt d2.dmem (L m)) (capAt d2.dmem (L m) * 16) q ∨
        InRange base size q ∨ InRange (W 296 m) (stack + 296) q) := by
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -, -, -, -, hL⟩ := geo hpre
  have hn : VecClone.nOf d1 = nC m := by unfold VecClone.nOf nC; rw [hrdx]
  have ho : VecClone.outOf d1 = L m := hrdi
  have hs : VecClone.srcOf d1 = eP m := hrsi
  obtain ⟨hcw, hlw, hz, hnz, hfr, hsv⟩ := hq
  rw [ho] at hcw hlw
  have hb : VecClone.blk d1 d2 = ptrAt d2.dmem (L m) := by unfold VecClone.blk ptrAt; rw [ho]
  rw [hb, hn] at hz hnz
  rw [hb, hn, ho] at hfr
  rw [hs] at hnz
  have hcap : capAt d2.dmem (L m) = nC m := by unfold capAt nC; rw [hcw, hrdx]
  have hlen : lenAt d2.dmem (L m) = nC m := by unfold lenAt nC; rw [hlw, hrdx]
  have hn16 := hpre.n16
  have hlB : ∀ q, live d1.dmem q = live m.dmem q := GrowKit.live_of_same hf1 fun i hi h => by
    have := B_in hpre (by decide) h
    rw [inRange_iff (by omega_only [hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at this
    omega_only [this, wG, hi]
  have hWR : (RustAllocKit.WR 48 d1).toNat = (rspOf m).toNat - (stack + 160) := by
    unfold RustAllocKit.WR
    rw [hsp, toNat_below (by omega_only [hB, h0]), hB]
    omega_only [h0]
  have hZ : (VecClone.Zc d1).toNat = (rspOf m).toNat - 168 := by
    unfold VecClone.Zc
    rw [hsp, toNat_below (by omega_only [hB, h0]), hB]
    omega_only [h0]
  have hfr' : SameOutside m.dmem d2.dmem (fun q => InRange (ptrAt d2.dmem (L m)) (capAt d2.dmem (L m) * 16) q ∨
      InRange base size q ∨ InRange (W 296 m) (stack + 296) q) := by
    refine (hf1.trans hfr).mono fun q h => ?_
    have inW : ∀ {a : BitVec 64} {n o : Nat}, a.toNat = (rspOf m).toNat - o → o ≤ stack + 296 →
        n + (stack + 296) ≤ o + stack + 296 → InRange a n q → InRange (W 296 m) (stack + 296) q :=
      fun ha ho hn h => by
        unfold InRange at *
        rw [BitVec.toNat_sub] at h ⊢
        have := q.isLt
        omega_only [ha, hW, h0, w0, h, this, ho, hn]
    rcases h with h | h | h | h | h | h
    · exact .inr (.inr (B_in hpre (by decide) h))
    · exact .inr (.inr (inW hL (by omega_only []) (by omega_only []) h))
    · rw [hcap, Nat.mul_comm]; exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (inW hWR (by omega_only []) (by omega_only []) h))
    · exact .inr (.inr (inW hZ (by omega_only []) (by omega_only []) h))
  have hxs1 : elems d1.dmem (eP m) 2 (nC m) = xsOf m := elems_keep hf1 fun i hi h => by
    have h' := B_in hpre (by decide) h
    have eW := hpre.eW
    have eN := hpre.eN
    unfold Apart at eW
    unfold NoWrap at eN
    rw [inRange_iff (by omega_only [hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [eN, hi])] at h'
    omega_only [h', eW, hi]
  rcases Nat.eq_zero_or_pos (nC m) with h0' | hpos
  · obtain ⟨-, hsame⟩ := hz h0'
    have hc0 : capAt d2.dmem (L m) = 0 := by rw [hcap, h0']
    refine ⟨⟨by rw [hlen, hcap]; exact Nat.le_refl _, by rw [hc0]; decide, fun h => absurd hc0 h⟩, hcap, hlen, ?_,
      fun i hi => by rw [hc0] at hi; omega, fun q _ => (hsame q).trans (hlB q), hfr'⟩
    unfold xsOf
    rw [h0']
    rfl
  · obtain ⟨hp0, -, hF, hby, hA⟩ := hnz (by omega)
    have hk2 : Kept d1.dmem d2.dmem := hsv.2.1
    have hc' : capAt d2.dmem (L m) * 16 = 16 * nC m := by rw [hcap, Nat.mul_comm]
    have hfresh : ∀ i < 16 * nC m, m.dmem.get? (ptrAt d2.dmem (L m) + BitVec.ofNat 64 i) = none := fun i hi => by
      have e := hF.2.1 i hi
      rcases hm : m.dmem.get? (ptrAt d2.dmem (L m) + BitVec.ofNat 64 i) with _ | x
      · rfl
      · have := hk _ (by rw [hm]; rfl)
        rw [e] at this
        exact absurd this (by decide)
    obtain ⟨oM, oN⟩ := part_ok hpre.stk.wMap hpre.stk.wNw hk (b := L m) (n := 24)
      (by omega_only [hL, hW, h0]) (by omega_only [hL, hW, h0])
    refine ⟨⟨by rw [hlen, hcap]; exact Nat.le_refl _, by rw [hcap]; omega, fun _ => ?_⟩, hcap, hlen, ?_,
      by rw [hc']; exact hfresh,
      fun q hq => (hA.2 q (hq (by omega))).trans (hlB q), hfr'⟩
    · rw [hc']
      exact ⟨hp0, hA.1, hF.2.2.1, hF.1, hF.2.2.2,
        apart_fresh hF.2.1 hF.1 oM (by omega) (by decide)⟩
    · rw [← hxs1]
      refine elems_of_bytes (by rw [show 8 * (2 * nC m) = 16 * nC m by omega]; exact hby) ?_ ?_
      · rw [show 8 * (2 * nC m) = 16 * nC m by omega]; exact hpre.eM.of_kept hk
      · rw [show 8 * (2 * nC m) = 16 * nC m by omega]; exact hF.2.2.1

/-- **The entry and `clone`**: the pushes, the call, the local vector the source's elements. -/
theorem entry {k : Nat} (hp : Placed code k) (hcl : Spec (Labels.label cloneL) VecClone.Pre VecClone.Post)
    {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 14) ∧ Hc m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hB, hW, h0, w0, wG, b0, s0, sW, sG, o0, oW, oG, hL⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre
  have hrsp : rspOf m = B m + BitVec.ofNat 64 80 := (below_add _ _).symm
  have sB : (B m).toNat + 88 ≤ (srcOf m).toNat ∨ (srcOf m).toNat + 40 ≤ (B m).toNat := by
    omega_only [hB, hW, h0, w0, s0, sW]
  have hBn' := hBn
  have hsN' := hpre.sN
  unfold NoWrap at hBn' hsN'
  let E := Env.ofMachine m [(B m, 88), (srcOf m, 40)] (fun _ => 0) (Host.addrOf (k + 14)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨hpre.sM, hpre.sN⟩] [sB, hBn', hsN']
  have hm : Match E SA m := by
    match_with using [SA] [hrsp] []
    exact (ptr0 rfl).symm
  ok_split wA_ok with hk hbx hdx hsi hdi hsp h14 h15 hw0 hw40 hw48 hw56 hw64 hw72 hw80 hww hr
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hW8 : ∀ o, o + 8 ≤ 88 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 88) (by rw [hr]; rfl) rfl ho
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (B m) 80) := by
    refine (hm1.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals
      simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      rw [inRange_iff (by omega_only [hBn'])]
      omega_only [h1, h2]
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = L m := (reg_of hm1 hdi).trans (eval_ptr rfl 16)
  have hsM : Mapped m.dmem (srcOf m) 40 := hpre.sM
  have hsi1 : reg st1.data .rsi = eP m := (reg_of hm1 hsi).trans (load_eq (r := 1) rfl hsM (by decide))
  have hdx1 : reg st1.data .rdx = word m.dmem (srcOf m + BitVec.ofNat 64 16) :=
    (reg_of hm1 hdx).trans (load_eq (r := 1) rfl hsM (by decide))
  have hcf1 : CallFrame m (B m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW8 40 (by decide)).trans (by rw [hw40]; rfl)
    · exact (hW8 48 (by decide)).trans (by rw [hw48]; rfl)
    · exact (hW8 56 (by decide)).trans (by rw [hw56]; rfl)
    · exact (hW8 64 (by decide)).trans (by rw [hw64]; rfl)
    · exact (hW8 72 (by decide)).trans (by rw [hw72]; rfl)
    · refine (hW8 80 (by decide)).trans ?_
      rw [hw80]
      show E.load 0 80 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hBm (by decide), ← hrsp]
  have hWR : (RustAllocKit.WR 48 st1.data).toNat = (rspOf m).toNat - (stack + 160) := by
    unfold RustAllocKit.WR
    rw [hsp1, toNat_below (by omega_only [hB, h0]), hB]
    omega_only [h0]
  have hZ : (VecClone.Zc st1.data).toNat = (rspOf m).toNat - 168 := by
    unfold VecClone.Zc
    rw [hsp1, toNat_below (by omega_only [hB, h0]), hB]
    omega_only [h0]
  have hBm1 : Mapped st1.data.dmem (B m) 88 := hBm.of_kept hk1
  refine CallFrame.step hcf1 hpc1 hcl (clonePre hpre hdi1 hsi1 hdx1 hsp1 hk1 hm1.df)
    (X := fun q => InRange (L m) 24 q ∨ st1.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (RustAllocKit.WR 48 st1.data) (stack + 80) q ∨ InRange (VecClone.Zc st1.data) 40 q)
    (fun d' hq => ⟨hq.2.2.2.2.1.mono fun q h => ?_, hq.2.2.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · rcases h with h | h | h | h | h
    · exact .inl (by rw [show VecClone.outOf st1.data = L m from hdi1] at h; exact h)
    · right; left
      rcases Nat.eq_zero_or_pos (VecClone.nOf st1.data) with h0' | hpos
      · rw [h0'] at h; unfold InRange at h; omega
      · obtain ⟨-, -, hF, -, -⟩ := hq.2.2.2.1 (by omega)
        obtain ⟨j, hj, e⟩ := of_inRange h
        rw [e]
        exact hF.2.1 j hj
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  · intro p hp j hj
    have ho : 40 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + (p.1 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho, hj])]
    rintro (h | h | h | h | h)
    · rw [inRange_iff (by omega_only [hL, hW, h0, w0]), e, hL] at h
      omega_only [h, hB, h0, ho, hj]
    · have := hBm1 (p.1 + j) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, h] at this
      exact absurd this (by decide)
    · rw [inRange_iff (by omega_only [b0]), e] at h
      omega_only [h, hB, hW, h0, w0, wG, ho, hj]
    · rw [inRange_iff (by omega_only [hWR, hW, h0, w0]), e, hWR] at h
      omega_only [h, hB, h0, ho, hj]
    · rw [inRange_iff (by omega_only [hZ, hW, h0, w0]), e, hZ] at h
      omega_only [h, hB, h0, ho, hj]
  · obtain ⟨hV, hcap, hlen, hxs, hfresh, hreg, hfr⟩ := afterClone hpre hdi1 hsi1 hdx1 hsp1 hf1 hk1 hq
    exact .done _ ⟨hpc2, ⟨(hcs2 _ rfl).trans (reg_of hm1 hbx), (hcs2 _ rfl).trans ((reg_of hm1 h14).trans (ptr0 rfl)),
      (hcs2 _ rfl).trans ((reg_of hm1 h15).trans (eval_ptr rfl 16)), (hcs2 _ rfl).trans (keep_of hm1 hk (by simp)),
      by rw [hsp2, hsp1], hcf2, hV, hcap, hlen, hxs, hfresh, hreg, hfr⟩⟩

end

end X86.Pilot.Cells
