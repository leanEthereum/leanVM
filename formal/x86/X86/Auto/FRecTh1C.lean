module

public import X86.Auto.FRecTh1B
public import X86.Auto.RulesCallW
public import X86.Auto.LinkCall
public import X86.Pilot.AutoThSVProgram
public meta import X86.Auto.FRecCuts
public meta import X86.Sym

/-!
# `fors_recover`: the call to `th` for the leaf

`th(pk_seed, fors_node_adrs(idx, c, 0, s), secret)` writing the leaf's block: the views and the move through its
window and output, the leaf as `thS` of the seed, the address and the secret.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfF (adrsF)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)
open X86.Code.F.Fors_fors_recover_532f93ae

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- `th`'s window below the entry's frame. -/
theorem thF_eq (hp : PreV hs m) {d : MachineData} (hr : rspOf d = rspOf m - BitVec.ofNat 64 560) :
    HashTh.F d = W FRF m + BitVec.ofNat 64 (stack + 224) := by
  have h' : stack + 1872 ≤ (rspOf m).toNat := hp.sp
  rw [w_add hp (o := stack + 224) (x := 1648) (by omega)]
  unfold HashTh.F
  rw [hr]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_below (by rw [toNat_below (by omega_only [h'])]; omega_only [h']), toNat_below (by omega_only [h']),
    toNat_below (by omega_only [h'])]
  omega_only [h']

/-- The window and the output of `th` inside the stack cell. -/
theorem thF_wi (hp : PreV hs m) {d : MachineData} (hr : rspOf d = rspOf m - BitVec.ofNat 64 560) :
    Wi (HashTh.F d, 1088) (W FRF m, stack + FRF + 8) := by
  rw [thF_eq hp hr]
  have e : FRF = 1872 := rfl
  exact wi_off (hp.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])) (by omega) (by omega)

omit [XHostV] [AllocModel] in
theorem wi_ext {c' : Rng} {x : BitVec 64} {n n' : Nat} (h : Wi c' (x, n)) (hn : n ≤ n') : Wi c' (x, n') :=
  ⟨h.1, Nat.le_trans h.2 (Nat.add_le_add_left hn _)⟩

theorem fr_add (hp : PreV hs m) {o x : Nat} (h : o + x = 560) :
    rspOf m - BitVec.ofNat 64 560 + BitVec.ofNat 64 o = rspOf m - BitVec.ofNat 64 x := by
  have h' : stack + 1872 ≤ (rspOf m).toNat := hp.sp
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by have := (rspOf m).isLt; rw [toNat_below (by omega_only [h'])]; omega_only [h', h, this]),
    toNat_below (by omega_only [h', h]), toNat_below (by omega_only [h', h])]
  omega_only [h', h]

/-- A piece of the stack cell below the return slot. -/
theorem stk_wi (hp : PreV hs m) {o l : Nat} (h : o + l ≤ stack + 1872) (hl : 0 < l) :
    Wi (W FRF m + BitVec.ofNat 64 o, l) (W FRF m, stack + FRF) := by
  have hn := hp.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
  have e : FRF = 1872 := rfl
  exact wi_off (nowrap_within ⟨Nat.le_refl _, by show (W FRF m).toNat + (stack + FRF) ≤ _ ; omega⟩ hn) h hl

theorem fw_in (hp : PreV hs m) {c : Rng} (hw : Wi c (W FRF m, stack + FRF)) :
    ∀ a, In c a → ∃ c' ∈ Fw m, In c' a := by
  have hn := hp.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
  have hn' : NoWrap (W FRF m) (stack + FRF) := by
    unfold NoWrap at hn ⊢
    dsimp only at hn
    omega_only [hn]
  exact fun a ha => ⟨_, List.mem_cons_self .., in_wi hw hn' ha⟩

/-- A cell ending before the roots array misses it. -/
theorem before_roots (hp : PreV hs m) {x : BitVec 64} {n : Nat} (hn : NoWrap x n)
    (hx : x.toNat + n ≤ (rootA m).toNat) {a : BitVec 64} (ha : In (x, n) a) : ¬ In (rootA m, 384) a := by
  have hr := roots_nw hp
  intro hb
  have h1 : InRange x n a := ha
  have h2 : InRange (rootA m) 384 a := hb
  rw [inRange_iff hn] at h1
  rw [inRange_iff hr] at h2
  omega

/-- **Back from the leaf's `th`**: the views, the move and the kept cells. -/
theorem thInv2 (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1' st2 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cC (IC hs m) g st)
    (hm : Match (cC.envAt k g st.data) vC.S0 st1'.data) (hq : HashTh.Post st1'.data st2.data) :
    InvH hs m g st2.data := by
  have hI1 := thInv1 hpre hA hm
  obtain ⟨hdi, hsi, hdx, hcx, hr8⟩ := thRegs1 hA hm
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
  have hrsp0 := At2H.rsp_call hA hm (by decide +kernel : frameCall cC.toCut vC.S0 560 = true)
  have hrsp : rspOf st1'.data = rspOf m - BitVec.ofNat 64 560 := hrsp0
  have hdi' : reg st1'.data .rdi = rspOf m - BitVec.ofNat 64 448 := by
    rw [hdi, hf17, fr_add hpre (o := 112) (x := 448) (by omega)]
  have hout : HashTh.outOf st1'.data = rspOf m - BitVec.ofNat 64 448 := hdi'
  have hWF := thF_wi hpre hrsp
  have hwo : Wi (HashTh.outOf st1'.data, 16) (W FRF m, stack + FRF + 8) := by
    rw [hout, ← w_add hpre (o := stack + 1424) (x := 448) (by omega)]
    have h := stk_wi hpre (o := stack + 1424) (l := 16) (by omega) (by decide)
    exact wi_ext h (by omega)
  have hF : All2 (WIn (own m)) [0, 0] [(HashTh.F st1'.data, 1088), (HashTh.outOf st1'.data, 16)] :=
    .cons ⟨_, rfl, hWF⟩ (.cons ⟨_, rfl, hwo⟩ .nil)
  have hso' : SameOutside st1'.data.dmem st2.data.dmem fun a =>
      ∃ c ∈ [(HashTh.F st1'.data, 1088), (HashTh.outOf st1'.data, 16)], In c a :=
    hq.2.2.1.mono fun a h => by
      rcases h with h | h
      · exact ⟨(HashTh.outOf st1'.data, 16), List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩
      · exact ⟨(HashTh.F st1'.data, 1088), List.mem_cons_self .., h⟩
  obtain ⟨hV2, hM2, hown2, hro2, -⟩ := PfF.HintsV.leafM hI1.2.1 hI1.2.2.1 hF hso' hq.2.2.2.2.1 (iH := 1) rfl
    (by decide) (fun a ⟨c, hc, h⟩ => .inl (by
      rcases List.mem_cons.mp hc with rfl | hc
      · refine fw_in hpre ?_ a h
        rw [thF_eq hpre hrsp]
        exact stk_wi hpre (o := stack + 224) (l := 1088) (by omega) (by decide)
      · rw [List.mem_singleton.mp hc, hout, ← w_add hpre (o := stack + 1424) (x := 448) (by omega)] at h
        exact fw_in hpre (stk_wi hpre (o := stack + 1424) (l := 16) (by omega) (by decide)) a h))
  have hK2 : Kp m st2.data.dmem := Kp.step hI1.2.2.2.2.2 (fun i c hc hi => hown2 i c hc (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) hro2
  have hnwO : NoWrap (HashTh.outOf st1'.data) 16 := nowrap_within hwo (hpre.hv.sep.nw _ (by simp [own]))
  have hnwF : NoWrap (HashTh.F st1'.data) 1088 :=
    nowrap_within (thF_wi hpre hrsp) (hpre.hv.sep.nw _ (by simp [own]))
  have hrs2 : SameOn st1'.data.dmem st2.data.dmem (rootA m, 384) := fun a ha =>
    hq.2.2.1 a fun h => by
      have h' : stack + 1872 ≤ (rspOf m).toNat := hpre.sp
      rcases h with h | h
      · refine before_roots hpre hnwO ?_ h ha
        rw [hout]
        unfold rootA
        rw [toNat_below (by omega_only [h']), toNat_below (by omega_only [h'])]
        omega_only [h']
      · refine before_roots hpre hnwF ?_ h ha
        rw [thF_eq hpre hrsp, w_add hpre (o := stack + 224) (x := 1648) (by omega)]
        unfold rootA
        rw [toNat_below (by omega_only [h']), toNat_below (by omega_only [h'])]
        omega_only [h']
  have h14' : st2.data.regs.get64 .r14 = st1'.data.regs.get64 .r14 := hq.2.2.2.1 .r14 rfl
  exact ⟨hI1.1, hV2, hM2, roots_keep (by have := hI1.1; omega) hI1.2.2.2.1 hrs2 (roots_nw hpre),
    by rw [h14']; exact hI1.2.2.2.2.1, hK2⟩

omit [XHostV] [AllocModel] in
theorem sec_in {x : BitVec 64} (hon : NoWrap x 4224) {c i : Nat} (hc : c < 24) (hi : i < 16) :
    In (x, 4224) (x + BitVec.ofNat 64 (176 * c + 160) + BitVec.ofNat 64 i) := by
  exact inRange_off hon (by omega)

/-- **Back from the leaf's `th`**: the leaf's block. -/
theorem thCur2 (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1' st2 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cC (IC hs m) g st)
    (hm : Match (cC.envAt k g st.data) vC.S0 st1'.data) (hq : HashTh.Post st1'.data st2.data) :
    dgAt st2.data.dmem (curA m) = leafF m (g 18).toNat := by
  have hI1 := thInv1 hpre hA hm
  obtain ⟨hdi, hsi, hdx, hcx, hr8⟩ := thRegs1 hA hm
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
  have hdi' : reg st1'.data .rdi = rspOf m - BitVec.ofNat 64 448 := by
    rw [hdi, hf17, fr_add hpre (o := 112) (x := 448) (by omega)]
  have hout : HashTh.outOf st1'.data = rspOf m - BitVec.ofNat 64 448 := hdi'
  have hpost := (ThS.postV hq).1
  have hpk : bytesOf st1'.data.dmem (HashTh.pkOf st1'.data) 16 = pkB m := by
    rw [show HashTh.pkOf st1'.data = pkF m from hsi]
    unfold bytesOf pkB
    refine List.map_congr_left fun i hi => ?_
    exact congrArg (fun x => x.getD 0)
      (hI1.2.2.2.2.2.1 3 (pkF m, 16) rfl (by decide) _ (in_off _ (List.mem_range.mp hi)))
  have hon := hpre.hv.sep.nw (opF m, 4224) (by simp [own])
  have hmsg : bytesOf st1'.data.dmem (HashTh.msOf st1'.data) (HashTh.mlOf st1'.data) = secB m (g 18).toNat := by
    have hml : HashTh.mlOf st1'.data = 16 := congrArg BitVec.toNat hr8
    rw [show HashTh.msOf st1'.data = opF m + BitVec.ofNat 64 (176 * (g 18).toNat + 160) from hcx, hml]
    unfold bytesOf secB
    refine List.map_congr_left fun i hi => ?_
    have hz := hI1.1
    refine congrArg (fun x => x.getD 0) (hI1.2.2.2.2.2.1 5 (opF m, 4224) rfl (by decide) _ ?_)
    exact sec_in hon hz (List.mem_range.mp hi)
  have hadr : bytesOf st1'.data.dmem (HashTh.adOf st1'.data) 32 = adrsF (idxF m) (g 18).toNat 0 (sF m (g
    18).toNat) := by
    rw [show HashTh.adOf st1'.data = g 17 + BitVec.ofNat 64 32 from hdx]
    exact thAdr1 hA hm
  rw [hout, hpk, hadr, hmsg] at hpost
  exact hpost

/-- The call's writes: the window below the frame, the leaf's block. -/
theorem thFoot1 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1' st2 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cC (IC hs m) g st)
    (hm : Match (cC.envAt k g st.data) vC.S0 st1'.data) (hq : HashTh.Post st1'.data st2.data) :
    SameOutside st1'.data.dmem st2.data.dmem fun a =>
      InLim (cC.envAt k g st.data) [(0, 0, 8), (0, 112, 128)] a ∨
        InRange (rspOf st1'.data - BitVec.ofNat 64 1088) 1088 a ∨ InRange base size a ∨
          st1'.data.dmem.get? a = none ∨ InOuter J a := by
  have hd : HashTh.outOf st1'.data = fb (E0 hs m) 560 + BitVec.ofNat 64 112 := by
    have := (thRegs1 hA hm).1
    rw [Fixed.frame (m0 := E0 hs m) hA.fixed] at this
    exact this
  exact hq.2.2.1.mono fun a h => by
    rcases h with h | h
    · exact .inl (At2H.inLim0 hA rfl (clim := [(0, 0, 8), (0, 112, 128)]) (lo := 112) (hi := 128) (by simp)
        (by omega) (by rw [← hd]; exact h))
    · exact .inr (.inl h)

/-- **The call to `th` for the leaf**. -/
theorem stepTh1 (hp : Placed code k) (hpre : PreV hs m)
    (hth : Spec (Labels.label X86.Code.F.Hash_th_f887c0e6.sym) HashTh.Pre HashTh.Post)
    {J : List (BitVec 64 × Nat)} (hJ : J1 (E0 hs m) J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cC (IC hs m) g st) :
    Eventually (stepX) (fun st2 => ∃ J', J1 (E0 hs m) J' ∧ ∃ g',
      At2H k (E0 hs m) 560 (allocO m 560 cW ++ J') cL (IL hs m) g' st2 ∧ g' 18 = g 18) st := by
  have hb : ((Sym.var 18).eval (cC.envAt k g st.data)).toNat < 24 := hA.p.1.1
  refine At2H.walkB hp hA hb vC (by walk_ret) ?_
  auto_leaves (fail "no ret") (fail "no cut")
    (intro st1 hl
     refine (At2H.callOJ hA hJ (allocWinE hpre) hth (σ0 := [(20, .load 2 0 8)]) (res := []) (resM := [])
       (clim := [(0, 0, 8), (0, 112, 128)]) (K := 1088) FRecC.okTh rfl (by show 1088 ≤ stack + 1312; omega)
       (fun st1' hm hk hso hdf hr hK0 hWm hWn hWg => ?_)
       (fun st1' st2 hm hfoot hq => ?_) st1 hl).mono fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h, by auto_ghosts⟩
     · exact ThS.preV (thPre1 hpre hA hm hr (hdf.trans hpre.df))
     · have hI2 := thInv2 hpre hA hm hq
       have hcur := thCur2 hpre hA hm hq
       refine ⟨?_, hq.2.2.2.1, fun q _ h => hq.2.2.2.2.1 q h, hq.2.2.2.2.2, ?_⟩
       · exact thFoot1 hA hm hq
       · unfold IL
         auto_ghosts
         refine ⟨InvH.congr (by auto_ghosts) hI2, hcur, ?_⟩
         show (cC.envAt k g st.data).load 2 0 8 = _
         rw [evS1 hA]
         simp [sF])
    (fail "no trap")

end

end

end X86.Auto.FRec
