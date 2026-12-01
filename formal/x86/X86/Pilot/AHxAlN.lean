module

public import X86.Pilot.AHxAlX2

/-!
# `cpu::execute::alloc`: `note(base)`

`step37`: from the point 37 with `L37` at its memory, `w37` calls `GPow::note(g, base)` (its precondition from `GS`
and the frame), and at its return (`gstep`) the point 41 (`H41`) with `L41` at `note`'s memory: `GS`, `next_free = nf`,
the powers past `base`, `g^base` the model's (`pv`), the calls so far (`XC`, `NC`).
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit X86.Code.F.Execute_alloc_be46df7b X86.Pilot.AHxAlWalks X86.Cfg
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

/-- `GPow::note`. -/
def noteL : Label := "_RNvMs_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB4_4GPow4note"

variable [AllocModel]

/-- What holds at `note`'s memory `e`: see the module doc. -/
structure L41 (m : MachineData) (e : DataMem) : Prop where
  gs : GS m e
  nf : wordN e (pOf m) 4 = BitVec.ofNat 64 (nfA m)
  len : bA m < lenW e (gOf m)
  pw : GPowX.pw e (gOf m) (bA m) = pv m
  hist : ∃ d1 e1 d2 e2 : MachineData, XC m d1 e1 ∧ NC m e1 d2 e2 ∧ e2.dmem = e
  nfle : nfA m ≤ 2 ^ 28
  clt : clA m < 2 ^ 28

section
variable [XHostV]

/-- The point 41: as 37. -/
structure H41 (k : Nat) (m : MachineData) (e : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 41)
  rsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = MOf m
  rbp : reg st.data .rbp = reg m .rbp
  r12 : reg st.data .r12 = BitVec.ofNat 64 (bA m)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (nfA m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (clA m)
  r15 : reg st.data .r15 = gOf m
  ws : WordsAt st.data.dmem (R 112 m) (ws m)
  df : st.data.df = m.df
  so : SameOutside e st.data.dmem (WinN N m)
  kp : Kept e st.data.dmem

theorem step37 {k : Nat} (hp : Placed code k) (hnote : Spec (Labels.label noteL) GPowN.Pre GPowN.Post)
    {m : MachineData} (hpre : Pre m) {e : DataMem} (hL : L37 m e) {st : MachineState} (h : H37 k m e st)
    (cont : ∀ e' st', L41 m e' → H41 k m e' st' → Eventually (stepX) (Ret m) st') :
    Eventually (stepX) (Ret m) st := by
  have hA := hpre.mem
  obtain ⟨g1, g2, g3, g4⟩ := geo hA
  have hNc : N = 4296 := rfl
  have gs := hL.gs
  have fr : Mapped st.data.dmem (R 112 m) 120 ∧ NoWrap (R 112 m) 120 := fr_map gs.mem (fun q _ hs => h.kp q hs)
  obtain ⟨fM, fN⟩ := fr
  let E := Env.ofMachine st.data [(R 112 m, 120)] (fun _ => 0) (Host.addrOf (k + 41)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S37 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w37_ok with c1 c2 c3 c4 c5 c6 c7 c8
  walk_open hp w37 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 112 m) 8) := by
    have h1 := hm1.sameOutside_range hwf c7 (r := 0) (sz := 120) (lo := 0) (hi := 8) rfl (fN.mono (by decide)) rfl
    simp only [BitVec.add_zero, Nat.sub_zero] at h1
    exact h1
  have hso : SameOutside e st1.data.dmem (WinN N m) :=
    (h.so.trans hf1).mono fun q hq => hq.elim id fun hq => fr_winR hA (hq.mono (by decide))
  have hkp : Kept e st1.data.dmem := h.kp.trans (hm1.kept hwf)
  have hrsp : rspOf st1.data = R 112 m := (hm1.regs .rsp _ c5).trans (ptr0 rfl)
  have hrdi : reg st1.data .rdi = gOf m := (hm1.regs .rdi _ c4).trans h.r15
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 (bA m) := (hm1.regs .rsi _ c3).trans h.r12
  have hdf : st1.data.df = false := hm1.df.trans (h.df.trans hpre.mem.stk.df)
  obtain ⟨gpd, e8, ec, el, epw, hiIs, hiP, hcIs, hcP⟩ :=
    frameX gs.gp (fun q hq => winX gs.mem gs.gp gs.aw hq) hso hkp
  have hbn : bA m ≤ nfA m := Nat.le_add_right _ _
  have hnfle := hL.nfle
  have hhiN : GPowX.mN st1.data.dmem (gOf m + BitVec.ofNat 64 24) = GPowX.mN e (gOf m + BitVec.ofNat 64 24) :=
    hiIs.1
  have hhcN : GPowX.mN st1.data.dmem (gOf m + BitVec.ofNat 64 56) = GPowX.mN e (gOf m + BitVec.ofNat 64 56) :=
    hcIs.1
  have eWN : (GPowN.WN st1.data).toNat = (rspOf m).toNat - 112 - (stack + 312) := by
    unfold GPowN.WN; rw [hrsp, toNat_below (by rw [g2]; omega_only [g3, hNc]), g2]
  have hself : GPowX.selfOf st1.data = gOf m := hrdi
  have hup : GPowX.upOf st1.data = bA m := by
    show (reg st1.data .rsi).toNat = _
    rw [hrsi, BitVec.toNat_ofNat]; omega
  have hal := hpre.mem.al
  have hwn := hpre.mem.stk.wNw
  have hP : GPowN.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hdf, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrsp, g2]; omega_only [g3, hNc]
    · rw [hrsp, g2]; omega_only [hal, g3, hNc]
    · have wM : Mapped st1.data.dmem (W N m) (stack + N + 8) := gs.mem.stk.wMap.of_kept hkp
      exact mapped_sub wM hwn (by rw [eWN, g1]; omega_only [g3, hNc])
        (by rw [eWN, g1]; omega_only [g3, hNc])
    · unfold NoWrap; rw [eWN]; omega_only [g3, g4, g1, hNc]
    · exact apart_symm (LogBelow.apart_in (apart_symm hpre.mem.stk.wG) (by rw [eWN, g1]; omega_only [g3, hNc])
        (by rw [eWN, g1]; omega_only [g3, hNc]))
    · rw [hself]; exact gpd
    · rw [hself]
      exact GPowN.awaySub (GPowN.awayCongr gs.aw e8 ec hiP hhiN hcP hhcN) (by rw [eWN, g1]; omega_only [g3, hNc])
        (by rw [eWN, g1]; omega_only [g3, hNc])
    · rw [hup]; omega
    · rw [hself]; exact (hcIs.2.1) ▸ hL.cl
    · rw [hself]; exact (hiIs.2.1) ▸ hL.il
  refine call_leaf hpc1 hnote hP fun st2 hpc2 hsp2 hq => ?_
  have hq0 := hq
  obtain ⟨gp2, hlen2, hpw2, -, -, n1, n2, n3, hgl2, hcs2, hdf2⟩ := hq
  rw [hself] at gp2 hlen2 hpw2 n1 n2 n3 hgl2
  rw [hup] at hlen2 hpw2
  obtain ⟨gs2, slotK, frK⟩ := gstep hpre gs (d := st1.data) ⟨hrsp, hso, hkp, hdf⟩
    (by rw [eWN, g1]; omega_only [g3, hNc]) (by rw [eWN, g2]; omega_only [g3, hNc]) hgl2 gp2 n1 n2 n3
  have hlen1 : nfA m < lenW st1.data.dmem (gOf m) := by rw [el]; exact hL.len
  obtain ⟨d1, e1, hX, he1⟩ := hL.hist
  have hNC : NC m e1 st1.data st2.data :=
    ⟨⟨hrsp, by rw [he1]; exact hso, by rw [he1]; exact hkp, hdf⟩, hrdi, hrsi, hq0⟩
  refine cont st2.data.dmem st2 ⟨gs2, (wordN_congr slotK).trans hL.nf, by rw [hlen2]; omega, ?_,
    ⟨d1, e1, st1.data, st2.data, hX, hNC, rfl⟩, hL.nfle, hL.clt⟩
    ⟨hpc2, hsp2.trans (by rw [hrsp]), (hcs2 .rbx rfl).trans ((reg_all hm1 c1 (q := .rbx) (by simp)).trans h.rbx),
      (hcs2 .rbp rfl).trans ((reg_all hm1 c1 (q := .rbp) (by simp)).trans h.rbp),
      (hcs2 .r12 rfl).trans ((reg_all hm1 c1 (q := .r12) (by simp)).trans h.r12),
      (hcs2 .r13 rfl).trans ((reg_all hm1 c1 (q := .r13) (by simp)).trans h.r13),
      (hcs2 .r14 rfl).trans ((reg_all hm1 c1 (q := .r14) (by simp)).trans h.r14),
      (hcs2 .r15 rfl).trans ((reg_all hm1 c1 (q := .r15) (by simp)).trans h.r15),
      fun p hp => ?_, hdf2.trans (hm1.df.trans h.df), fun _ _ => rfl, Kept.refl _⟩
  · have hbl : bA m < lenW st1.data.dmem (gOf m) := by omega
    have hbc : bA m < capW e (gOf m) := Nat.lt_of_lt_of_le (by rw [← el]; exact hbl) gs.gp.lenle
    rw [hpw2 _ (by omega), AHxCa.powM_lt hbl, epw _ hbc, hL.pw _ hbn]
    rfl
  · have ho : 72 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (word_congr fun i hi => ?_).trans ((ws_keep hf1 (fun t ht1 ht2 hx => ?_) h.ws) p hp)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frK _ (by omega) (by omega)
    · rw [X86.Sym.inRange_iff (fN.mono (by decide)), frame_nat fN (o := t) ht2] at hx
      omega

end

end

end X86.Pilot.AHxAl
