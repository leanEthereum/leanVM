module

public import X86.Pilot.DRdS209
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym

/-!
# `round`: the return (213)

The walk from 213 copies `fold(m)`'s result (the frame's 80) to `m`'s header, pops the saves and returns. `F4.post`:
the contract's `Post` from the cut `A213` and the walk's facts; `F4.ret213`: the walk and the exit. Each vector's
block is in the layout (`NewB`, `Sep` by a permutation), `m`'s new block apart from the registry by `hb`.
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round X86.Pilot.DRd.F4

@[expose] public section

section
variable [XHost] [AllocModel] {K : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
/-- Bytes of a range separated from `m`'s header, kept by writes in it. -/
theorem F4.rkM {d d' : DataMem} (hF : SameOutside d d' (InRange (mOf m) 24)) (hM : NoWrap (mOf m) 24)
    {r : BitVec 64 × Nat} (hs : SepR (mOf m, 24) r) (hr : NoWrap r.1 r.2) : RK d d' r := fun i hi => by
  refine hF _ (nin hs hM hr ?_)
  have := addN hr hi
  unfold NoWrap at hr
  omega

/-- **`Post`** from the cut and the words the walk wrote to `m`'s header. -/
theorem F4.post {k : Nat} {st : MachineState} {d' : MachineData} (hpre : Pre K m) (hA : A213 k K m st)
    (hF : SameOutside st.data.dmem d'.dmem (InRange (mOf m) 24)) (hk : Kept st.data.dmem d'.dmem)
    (hdf : d'.df = st.data.df) (hsv : ∀ q, calleeSaved q = true → reg d' q = reg m q)
    (wc : word d'.dmem (mOf m) = word st.data.dmem (B m + BitVec.ofNat 64 80))
    (wp : word d'.dmem (mOf m + BitVec.ofNat 64 8) = word st.data.dmem (B m + BitVec.ofNat 64 88))
    (wl : word d'.dmem (mOf m + BitVec.ofNat 64 16) = word st.data.dmem (B m + BitVec.ofNat 64 96))
    (hb : Apart (outB m st.data.dmem (mOf m)).1 (outB m st.data.dmem (mOf m)).2 base size) : Post K m d' := by
  have hL := hA.h2.lay
  have hmM : mOf m ∈ hdrs m := by simp [hdrs]
  obtain ⟨hMm, hMn⟩ := hL.fx (mOf m, 24) (hdrFx hmM)
  dsimp only at hMm hMn
  have sM : ∀ r ∈ [blkR st.data.dmem (msOf m) 16, blkR st.data.dmem (csOf m) 16, blkR st.data.dmem (uOf m) 16,
      outB m st.data.dmem (mOf m)], RK st.data.dmem d'.dmem r := fun r hr =>
    rkM hF hMn (lay_fxp hL (hdrFx hmM) (List.mem_cons_of_mem _ hr)) (hL.map r hr).2
  have hdr : ∀ v ∈ [msOf m, csOf m, uOf m], RK st.data.dmem d'.dmem (v, 24) := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · have a := Lay.ap hL (i := 1) (j := 4) (by decide) (by simp)
      simp only [Fx, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at a
      exact rkM hF hMn (sepR_symm a) (hL.fx _ (hdrFx (by simp [hdrs]))).2
    · have a := Lay.ap hL (i := 2) (j := 4) (by decide) (by simp)
      simp only [Fx, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at a
      exact rkM hF hMn (sepR_symm a) (hL.fx _ (hdrFx (by simp [hdrs]))).2
    · have a := Lay.ap hL (i := 3) (j := 4) (by decide) (by simp)
      simp only [Fx, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at a
      exact rkM hF hMn (sepR_symm a) (hL.fx _ (hdrFx (by simp [hdrs]))).2
  have sS : RK st.data.dmem d'.dmem (selfOf m, 232) := by
    have a := Lay.ap hL (i := 0) (j := 4) (by decide) (by simp)
    simp only [Fx, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at a
    exact rkM hF hMn (sepR_symm a) hpre.rd.sNw
  have hlv : ∀ q, live d'.dmem q = live st.data.dmem q := live_eq hF fun i hi =>
    nin (lay_fxp hL (hdrFx hmM) (List.mem_cons_self ..)) hMn base_nw (by
      have := addN (base_nw (self := ‹AllocModel›)) hi
      have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      dsimp only
      omega)
  have hL' := hL.keep hk hlv
  obtain ⟨-, -, hu2, -, hlm, hmle, -, hmc⟩ := um_blk hpre
  obtain ⟨o1, o2, o3, o4, -⟩ := hA.out
  have hn1 : 1 ≤ lenAt m.dmem (mOf m) / 2 := by omega
  have hnlt : lenAt m.dmem (mOf m) / 2 < 2 ^ 64 := by
    have : capAt m.dmem (mOf m) < 2 ^ 59 := by omega
    omega
  have hcap : capAt d'.dmem (mOf m) = lenAt m.dmem (mOf m) / 2 := by
    unfold capAt; rw [wc, o1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnlt
  have hlen : lenAt d'.dmem (mOf m) = lenAt m.dmem (mOf m) / 2 := by
    unfold lenAt; rw [wl, o2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnlt
  have hptr : ptrAt d'.dmem (mOf m) = word st.data.dmem (B m + BitVec.ofNat 64 88) := wp
  have eM : blkR d'.dmem (mOf m) 16 = outB m st.data.dmem (mOf m) := by
    unfold blkR blkAt outB
    rw [hptr, hcap, ite_eq_right (by omega)]
  have e1 := (hdr_words (hdr (msOf m) (by simp))).2.2.2.2
  have e2 := (hdr_words (hdr (csOf m) (by simp))).2.2.2.2
  have e3 := (hdr_words (hdr (uOf m) (by simp))).2.2.2.2
  have vM : VecAt d'.dmem (mOf m) 16 := by
    have hmem : outB m st.data.dmem (mOf m) ∈ [blkR st.data.dmem (msOf m) 16, blkR st.data.dmem (csOf m) 16,
        blkR st.data.dmem (uOf m) 16, outB m st.data.dmem (mOf m)] := by simp
    refine ⟨by rw [hlen, hcap]; exact Nat.le_refl _, by rw [hcap]; omega, fun _ => ?_⟩
    rw [hcap, hptr]
    have hb0 : (outB m st.data.dmem (mOf m)).2 ≠ 0 := by unfold outB; dsimp only; omega
    have hlv' := hL'.lv _ hmem hb0
    have hmp := hL'.map _ hmem
    have hsep := lay_fxp hL (hdrFx hmM) (List.mem_cons_of_mem _ hmem) (by simp) hb0
    unfold outB at hlv' hmp hsep hb
    dsimp only at hlv' hmp hsep hb
    rw [Nat.mul_comm] at hlv' hmp hsep hb ⊢
    exact ⟨o3, hlv', hmp.1, hmp.2, hb, hsep.symm⟩
  have vK : ∀ v ∈ [msOf m, csOf m, uOf m], VecAt st.data.dmem v 16 → blkR st.data.dmem v 16 ∈
      [blkR st.data.dmem (msOf m) 16, blkR st.data.dmem (csOf m) 16, blkR st.data.dmem (uOf m) 16,
        outB m st.data.dmem (mOf m)] → VecAt d'.dmem v 16 ∧ vecV d'.dmem v = vecV st.data.dmem v :=
    fun v hv hV hr => vec_keep hV (hdr v hv) (sM _ hr) hL' hr
  obtain ⟨ms1, ms2⟩ := vK _ (by simp) hA.ms.1 (by simp)
  obtain ⟨cs1, cs2⟩ := vK _ (by simp) hA.cs.1 (by simp)
  obtain ⟨u1, u2⟩ := vK _ (by simp) hA.u.1 (by simp)
  have nb := hL.nb
  refine ⟨⟨?_, fun v hv => ?_, ms2.trans hA.ms.2, cs2.trans hA.cs.2, u2.trans hA.u.2, ?_, ?_, ?_, ?_⟩,
    g0_congr sS hA.h2.g0, fun q hq hb => (hlv q).trans (hA.h2.lay.ol q hq hb)⟩
  · rw [fsOf_congr sS]; exact hA.h2.fs
  · simp only [hdrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨ms1, by rw [e1]; exact nb _ (by simp)⟩
    · exact ⟨cs1, by rw [e2]; exact nb _ (by simp)⟩
    · exact ⟨u1, by rw [e3]; exact nb _ (by simp)⟩
    · exact ⟨vM, by rw [eM]; exact nb _ (by simp)⟩
  · show elV d'.dmem (ptrAt d'.dmem (mOf m)) (lenAt d'.dmem (mOf m)) = _
    rw [hptr, hlen, elV_keep (p := word st.data.dmem (B m + BitVec.ofNat 64 88))
      (n := lenAt m.dmem (mOf m) / 2) fun i hi => sM (outB m st.data.dmem (mOf m)) (by simp) i
      (by unfold outB; dsimp only at hi ⊢; omega)]
    exact o4
  · have hs : Sep ([(selfOf m, 232), (msOf m, 24), (csOf m, 24), (uOf m, 24), (mOf m, 24)] ++
        ([blkR st.data.dmem (msOf m) 16, blkR st.data.dmem (csOf m) 16, blkR st.data.dmem (uOf m) 16,
          outB m st.data.dmem (mOf m)] ++ [(W K m, stack + K + 8), (base, size)])) :=
      sep_perm (l := [(selfOf m, 232), (msOf m, 24), (csOf m, 24), (uOf m, 24), (mOf m, 24)] ++
        ([(W K m, stack + K + 8), (base, size)] ++ [blkR st.data.dmem (msOf m) 16, blkR st.data.dmem (csOf m) 16,
          blkR st.data.dmem (uOf m) 16, outB m st.data.dmem (mOf m)])) hL'.sep
        (List.Perm.append_left _ List.perm_append_comm)
    rw [show (hdrs m).map (fun v => blkR d'.dmem v 16) = [blkR st.data.dmem (msOf m) 16,
      blkR st.data.dmem (csOf m) 16, blkR st.data.dmem (uOf m) 16, outB m st.data.dmem (mOf m)] by
      simp only [hdrs, List.map_cons, List.map_nil, e1, e2, e3, eM]]
    exact hs
  · refine (hA.h2.dty.trans hF).mono fun q hq => ?_
    rcases hq with hq | hq
    · exact hq
    · exact .inr (.inl ⟨(mOf m, 24), by simp [hdrs], hq⟩)
  · exact ⟨hsv, fun q hq hmq => hk q (hA.h2.cf.kept q hq hmq), hdf.trans hA.h2.cf.df⟩


/-- **213 to the return**, `m`'s new block apart from the registry. -/
theorem F4.ret213 {k : Nat} (hp : Placed code k) {st : MachineState} (hpre : Pre K m) (hA : A213 k K m st)
    (hb : Apart (outB m st.data.dmem (mOf m)).1 (outB m st.data.dmem (mOf m)).2 base size) :
    Eventually stepX (Ret K m) st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL := hA.h2.lay
  obtain ⟨hwn, hBW⟩ := w_geo hpre hL
  obtain ⟨hWm, hWn⟩ := hL.fx _ wFx
  dsimp only at hWm hWn
  obtain ⟨hBm, hBn⟩ := part_ok hWm hWn (Kept.refl _) (b := B m) (n := 160) (by omega) (by omega)
  have hmM : mOf m ∈ hdrs m := by simp [hdrs]
  obtain ⟨hMm, hMn⟩ := hL.fx (mOf m, 24) (hdrFx hmM)
  dsimp only at hMm hMn
  have aMW := hdr_W hL hmM (by simp) (by omega)
  unfold Apart at aMW
  dsimp only at aMW
  unfold NoWrap at hBn hMn
  let E := Env.ofMachine st.data [(B m, 160), (mOf m, 24)] (fun _ => 0) (Host.addrOf (k + 213)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E DRdWalks.S213 st.data := by
    have h0 : Match E (init [160, 24] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.h2.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign ?_).withAlias ?_
    · rw [Env.base_eq (b := B m) (n := 160) rfl]
      have := hpre.rd.al
      omega
    · show reg st.data .r14 = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := mOf m) (n := 24) rfl, hA.r14]; simp
  ok_split w213_ok with k0 a0 b0 p0 s0 r12 r13 r14 r15 l1 l2 l3 ww0 rg0
  walk_leaves hp w213 hwf hA.pc hm []
  have hk1 := hm'.kept hwf
  have hfr := frR hm' hwf ww0 (r := 1) rfl (by decide)
  have hF : SameOutside st.data.dmem st'.data.dmem (InRange (mOf m) 24) := hfr.mono fun q hq => by
    have := inLim (lo := 0) (hi := 24) (by decide) hq
    rw [inRange_iff hMn]
    omega
  have hw : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (mOf m + BitVec.ofNat 64 o) =
      (loadSym w213.S0.mem 1 o 8).eval E := fun o ho => hm'.word hwf (r := 1) (by rw [rg0]; rfl) rfl ho
  have ld : ∀ o, o + 8 ≤ 160 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl hBm ho
  have wc : word st'.data.dmem (mOf m) = word st.data.dmem (B m + BitVec.ofNat 64 80) := by
    have := hw 0 (by decide)
    simp only [add_ofNat_zero, l2] at this
    exact this.trans (ld 80 (by decide))
  have wp : word st'.data.dmem (mOf m + BitVec.ofNat 64 8) = word st.data.dmem (B m + BitVec.ofNat 64 88) := by
    have := hw 8 (by decide)
    rw [l1] at this
    exact this.trans (ld 88 (by decide))
  have wl : word st'.data.dmem (mOf m + BitVec.ofNat 64 16) = word st.data.dmem (B m + BitVec.ofNat 64 96) := by
    have := hw 16 (by decide)
    rw [l3] at this
    exact this.trans (ld 96 (by decide))
  have pop : ∀ {q : Reg64} {o : Nat} {v : BitVec 64}, w213.S0.reg q = some (.load 0 o 8) → (o, v) ∈ ws m →
      o + 8 ≤ 160 → reg st'.data q = v := fun h hw ho => (reg_of hm' h).trans ((ld _ ho).trans (hA.h2.cf.words _ hw))
  have hsv : ∀ q, calleeSaved q = true → reg st'.data q = reg m q := by
    intro q hq
    cases q <;> simp [calleeSaved] at hq
    all_goals first
      | exact pop b0 (by simp [ws]) (by decide)
      | exact pop p0 (by simp [ws]) (by decide)
      | exact pop r12 (by simp [ws]) (by decide)
      | exact pop r13 (by simp [ws]) (by decide)
      | exact pop r14 (by simp [ws]) (by decide)
      | exact pop r15 (by simp [ws]) (by decide)
  refine .done _ ⟨exit_ret (r := 0) rfl hBm (o := 152) (by decide)
    (hA.h2.cf.words (152, word m.dmem (rspOf m)) (by simp [ws])) hpc', exit_rsp hm' rfl s0 (k := 160) ?_,
    F4.post hpre hA hF hk1 hm'.df hsv wc wp wl hb⟩
  unfold B
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **213 to the return**, given `m`'s new block apart from the registry at the cut. -/
theorem s213_of {k : Nat} (hp : Placed code k)
    (hb : ∀ m st, Pre K m → A213 k K m st →
      Apart (outB m st.data.dmem (mOf m)).1 (outB m st.data.dmem (mOf m)).2 base size) : S213 k K :=
  fun m st hpre hA => F4.ret213 hp hpre hA (hb m st hpre hA)

end

end

end X86.Pilot.DRd
