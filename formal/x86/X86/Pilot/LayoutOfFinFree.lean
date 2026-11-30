module

public import X86.Pilot.LayoutOfFinPL3
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfFinWalks2

/-!
# `cpu::layout::layout_of`: the placements' `Vec` and the first `free`

Past the loop (463): the placements' header stored at frame 240, the offsets' block freed (`stepD463`, to `D473`).
`DB` through a walk that writes only the return address (`DB.walk`) and through a `free` of a block apart from the
placements' (`DB.free`); two blocks apart are distinct (`ne_of_apart`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

theorem ne_of_apart {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') (hn : 0 < n) (hn' : 0 < n') : b ≠ a :=
  fun e => by unfold Apart at h; rw [e] at h; omega

variable [XHost] [AllocModel]

/-- **`DB` through a walk** writing only the return address's slot. -/
theorem DB.walk {m : MachineData} (hpre : Pre m) {d0 : DataMem} {pb : BitVec 64} {st st1 : MachineState}
    (hb : DB m d0 pb st) {S : SState} {ret : BitVec 64}
    (hm1 : Match (Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) ret) S st1.data)
    (hwf : (Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) ret).WF) (hww : writesWithin S [(0, 8, 16)] = true)
    (hrbx : reg st1.data .rbx = reg st.data .rbx) : DB m d0 pb st1 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk0 := hb.ke.k0
  have f1 := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hmiss : ∀ i < 2528, ¬∃ x ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (Fb m).toNat + x.2.1 ≤ (pb + BitVec.ofNat 64 i).toNat ∧ (pb + BitVec.ofNat 64 i).toNat < (Fb m).toNat + x.2.2 :=
    fun i hi => lim_miss hpre hk0 (by decide) (hb.pf0 i hi)
  have w1 : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => f1.word fun i hi hx => by
    obtain ⟨x, hx', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
    subst hx'; dsimp only at a b; omega
  have hl1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    have hwG := hpre.wG
    have hbw := AllocModel.base_nw
    unfold Apart at hwG
    unfold NoWrap at hbw
    obtain ⟨p, hp', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    subst hp'; dsimp only at a b; omega
  exact ⟨KE.walkR hpre hb.ke rfl hm1 hwf hww (by decide) (avoid_of (ws_off' m) (by omega) rfl) (avoidE m (by decide)),
    hb.pf0, fun i hi => by rw [f1 _ (hmiss i hi)]; exact hb.pmap i hi, (hl1 pb).trans hb.plv, hb.pne, hb.pnw, hb.prg,
    hb.pw.keep f1 (by decide) hmiss, (w1 16 (by omega)).trans hb.w16, (w1 248 (by omega)).trans hb.w248,
    (w1 256 (by omega)).trans hb.w256, hrbx.trans hb.rbx⟩

/-- **`DB` through a `free`** of a block apart from the placements'. -/
theorem DB.free {m : MachineData} (hpre : Pre m) {d0 : DataMem} {pb : BitVec 64} {st1 st2 : MachineState}
    (hb : DB m d0 pb st1) (hke : KE m d0 st2) (hsp1 : rspOf st1.data = F m - 8#64) {b : BitVec 64} {n : Nat}
    (hfr : SameOutside st1.data.dmem st2.data.dmem (FX b n st1))
    (hfw : ∀ o, o + 8 ≤ 944 →
      word st2.data.dmem (F m + BitVec.ofNat 64 o) = word st1.data.dmem (F m + BitVec.ofNat 64 o))
    (hbn : NoWrap b n) (hpb : Apart pb 2528 b n) (hrbx : reg st2.data .rbx = reg st1.data .rbx)
    (hl : live st2.data.dmem pb = live st1.data.dmem pb) : DB m d0 pb st2 :=
  have hmiss := FX_fresh hpre hb.ke.k0 hsp1 hb.pf0 hb.pnw hb.prg hpb hbn
  ⟨hke, hb.pf0, fun i hi => by rw [hfr _ (hmiss i hi)]; exact hb.pmap i hi, hl.trans hb.plv, hb.pne, hb.pnw, hb.prg,
    hb.pw.keep hfr (by decide) hmiss, (hfw 16 (by omega)).trans hb.w16, (hfw 248 (by omega)).trans hb.w248,
    (hfw 256 (by omega)).trans hb.w256, hrbx.trans hb.rbx⟩

/-- **Past the loop**: the placements' header, the offsets' block freed. -/
theorem stepD463 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q cb : BitVec 64} {cc : Nat} {ob pb : BitVec 64}
    (st : MachineState) (h : D463 k m d0 q cb cc ob pb st) : Eventually (stepX) (D473 k m d0 q cb cc pb) st := by
  obtain ⟨hpc, hb⟩ := h
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := hb.ke.cf.kept
  have hk0 := hb.ke.k0
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 473)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, hb.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have hr10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 94 := hb.r10
  walk_open hp f463 hwf hpc hm [hr10] [] as st1 hm1 hc1 hpc1
  ok_split f463_ok with a1kp a1di a1sp a1ra a1w256 a1w264 a1w272 a1ww a1rg
  have hke1 : KE m d0 st1 := KE.walkR hpre hb.ke (R := [(Fb m, 960)]) rfl hm1 hwf a1ww (by decide)
    (avoid_of (ws_off' m) (by omega) rfl) (avoidE m (by decide))
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hlim : ∀ {b : BitVec 64} {n : Nat}, (∀ i < n, d0.get? (b + BitVec.ofNat 64 i) = none) →
      ∀ i < n, ¬∃ x ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 256, 280)],
        (Fb m).toNat + x.2.1 ≤ (b + BitVec.ofNat 64 i).toNat ∧ (b + BitVec.ofNat 64 i).toNat < (Fb m).toNat + x.2.2 :=
    fun hb0 i hi => lim_miss hpre hk0 (by decide) (hb0 i hi)
  have hlv1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    have hwG := hpre.wG
    have hbw := AllocModel.base_nw
    unfold Apart at hwG
    unfold NoWrap at hbw
    obtain ⟨p, hp', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    rcases hp' with rfl | rfl <;> dsimp only at a b <;> omega
  have w1 : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 240 ∨ 264 ≤ o) →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho h1 => f1.word fun i hi hx => by
      obtain ⟨x, hx', a, b⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
      rcases hx' with rfl | rfl <;> dsimp only at a b <;> omega
  have hw1 : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym f463.S1.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega)
  have hobk := hb.eb.obk
  have hpbk := hb.pbk
  have hcv := hb.eb.cv
  have hkb := hb.eb.kb
  refine KE.free hfree hpre hke1 hpc1 hsp1 ((reg_of hm1 a1di).trans hb.r13) hobk.ne (by decide)
    ((hlv1 _).trans hobk.lv) (hobk.map.of_kept hk1) hobk.nw hobk.rg hobk.f0
    fun st2 hpc2 hsp2 hke2 hcs2 hfr hfw hlq => .done _ ?_
  have hqo : q ≠ ob := ne_of_apart hobk.aq (by decide) (by decide)
  have hmq := FX_fresh hpre hk0 hsp1 hkb.f0 hkb.nw hkb.rg hobk.aq.symm hobk.nw
  have hfw2 : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 240 ∨ 264 ≤ o) →
      word st2.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho h1 => (hfw o ho).trans (w1 o ho h1)
  have hdb1 : DB m d0 pb st1 := by
    refine ⟨hke1, hpbk.f0, hpbk.map.of_kept hk1, (hlv1 pb).trans hpbk.lv, hpbk.ne, hpbk.nw, hpbk.rg,
      hb.pw.keep f1 (by decide) (hlim hpbk.f0),
      (w1 16 (by omega) (.inl (by omega))).trans hb.w16, ?_, ?_, (reg_all hm1 a1kp (by simp)).trans hb.rbx⟩
    · rw [show F m + 248#64 = F m + BitVec.ofNat 64 248 from rfl, hw1 248 (by omega), a1w264]
      exact (ld0 hpre hk (o := 512) (by omega)).trans hb.w512
    · rw [show F m + 256#64 = F m + BitVec.ofNat 64 256 from rfl, hw1 256 (by omega), a1w272]
      exact hb.rcx
  refine ⟨hpc2, hsp2, hdb1.free hpre hke2 hsp1 hfr hfw hobk.nw hpbk.ao (hcs2 .rbx rfl)
    (hlq pb (ne_of_apart hpbk.ao (by decide) (by decide)).symm), ?_, ?_, hpbk.aq,
    hpbk.ac, (hfw2 64 (by omega) (.inl (by omega))).trans hb.w64, ?_,
    (hcs2 .rbp rfl).trans ((reg_all hm1 a1kp (by simp)).trans hb.rbp),
    (hcs2 .r12 rfl).trans ((reg_all hm1 a1kp (by simp)).trans hb.r12)⟩
  · exact (hkb.keep f1 (hlim hkb.f0) (hlv1 q)).keep hfr hmq (hlq q hqo)
  · refine (hcv.keep f1 (fun hc => hlim (hcv.own hc).2.2.2.2.2.1) (fun _ => hlv1 _)).keep hfr (fun hc => ?_)
      (fun hc => hlq cb (ne_of_apart (hobk.ac hc) (by decide) (by have := hcv.c63; omega)))
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hcv.own hc
    exact FX_fresh hpre hk0 hsp1 o6 o4 o5 (hobk.ac hc).symm hobk.nw
  · rw [← hb.w144]; unfold capAt
    rw [show F m + 144#64 = F m + BitVec.ofNat 64 144 from rfl, hfw2 144 (by omega) (.inl (by omega))]

end

end X86.Pilot.LayoutOf
