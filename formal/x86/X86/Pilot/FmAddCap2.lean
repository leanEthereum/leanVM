module

public import X86.Pilot.FmAddCap

/-!
# `leaf::Formula::add`: from the capacity test to the store

`capOk`: at 129, `wN` reaches the store (135) when the vector has room; on a full vector it calls `grow_one`, whose
result (`growPost`, `mid_grow`) `wA` carries to the store.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

variable [XHostV] [AllocModel]

/-- **The capacity test**: the store, through `grow_one` on a full vector. -/
theorem capOk {k : Nat} (hp : Placed code k) (hc : Calls) {m : MachineData} (hpre : Pre m) {t : Tm} {u : V}
    {st : MachineState} (hA : AtP k m t u 129 st) : Eventually stepX (RetR m (pushT t u (ts0 m), kv0 m)) st := by
  have hM := hA.mid
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hal := hpre.al
  have hbm := frame_mapped hpre hM
  have hvm := hdr_mapped hpre hM
  have hbn := bNw hpre
  have hvN := hpre.vN
  have hvW := hpre.vW
  unfold NoWrap at hbn hvN
  unfold Apart at hvW
  let E := Env.ofMachine st.data [(B m, 224), (vOf m, 24)] (fun _ => 0) (Host.addrOf (k + 134)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SN st.data := by
    have h0 : Match E (init [224, 24] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := vOf m) (n := 24) rfl, ofInt_natLit, add_ofNat_zero]
    exact hA.rbx
  have hcap : E.load 1 0 8 = word st.data.dmem (vOf m) := by
    rw [load_eq (r := 1) rfl hvm (by decide), add_ofNat_zero]
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (lenAt st.data.dmem (vOf m)) := hA.rbp
  have hLt : lenAt st.data.dmem (vOf m) < 2 ^ 64 := (word _ _).isLt
  have hle := hM.vec.le
  have hfit := hM.fit
  ok_split wN_ok with k0 sp0 mem0 di1 sp1 k1 ww1 r1
  walk_leaves hp wN hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  · have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hne : lenAt st.data.dmem (vOf m) ≠ (word st.data.dmem (vOf m)).toNat := by leaf_nat hc1 [hrbp, hcap]
    have kr : ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data q = reg st.data q :=
      fun q hq => reg_all hm1 k0 hq
    refine storeOk hp hpre ⟨hpc1, (reg_of hm1 sp0).trans (eval_ptr rfl 16), ?_, ?_, ?_, ?_, ?_, ?_, by rw [hd]; exact
      hA.words, hm1.df.trans hA.df, by rw [hd]; exact hA.kind, ?_, hA.app, by rw [hd]; exact hA.mid⟩
      (by rw [hd]; have := hle; unfold capAt at this ⊢; omega)
    · rw [kr _ (by simp)]; exact hA.rbx
    · rw [kr _ (by simp), hd]; exact hA.rbp
    · rw [kr _ (by simp), hd]; exact hA.r13
    · rw [kr _ (by simp)]; exact hA.r12
    · rw [kr _ (by simp)]; exact hA.r15
    · rw [kr _ (by simp), hd]; exact hA.rax
    · rw [kr _ (by simp), hd]; exact hA.tm
  · have heq : lenAt st.data.dmem (vOf m) = capAt st.data.dmem (vOf m) := by
      unfold capAt; leaf_nat hc1 [hrbp, hcap]
    have kr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data q = reg st.data q :=
      fun q hq => reg_all hm1 k1 hq
    have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 sp1).trans (eval_ptr rfl 8)
    have hb8 : (B m + BitVec.ofNat 64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
    have hgw : (GrowOne.W st1.data).toNat = (B m).toNat + 8 - (stack + 216) := by
      unfold GrowOne.W; rw [hsp1, toNat_below (by omega), hb8]
    have hf1' : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8) :=
      (frR hm1 hwf ww1 (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_singleton] at hp
        subst hp
        simp only at h1 h2
        rw [inRange_iff (by omega), hb8]
        omega
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (W (nK m) m) (stack + nK m)) :=
      hf1'.mono fun q h => by rw [inRange_iff (by omega), hb8] at h; rw [inRange_iff (by omega)]; omega
    have hM1 := mid_stack hpre hM hf1 (hm1.kept hwf)
    have hv1 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (vOf m + BitVec.ofNat 64 o) =
        word st.data.dmem (vOf m + BitVec.ofNat 64 o) := fun o ho => hf1.word fun i hi h => by
      rw [← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    have hl1 : lenAt st1.data.dmem (vOf m) = lenAt st.data.dmem (vOf m) := by unfold lenAt; rw [hv1 16 (by decide)]
    have hc1' : capAt st1.data.dmem (vOf m) = capAt st.data.dmem (vOf m) := by
      have := hv1 0 (by decide); rw [add_ofNat_zero] at this; unfold capAt; rw [this]
    have heq1 : lenAt st1.data.dmem (vOf m) = capAt st1.data.dmem (vOf m) := by rw [hl1, hc1']; exact heq
    obtain ⟨n1, n2, n3⟩ := ncap_gt (capAt st1.data.dmem (vOf m))
    have hfitg : ncap 40 (capAt st1.data.dmem (vOf m)) * 40 ≤ 2 ^ 63 - 8 := by
      have := hM1.fit; omega
    have hdi : reg st1.data .rdi = vOf m := by
      rw [show reg st1.data .rdi = _ from reg_of hm1 di1]; exact hA.rbx
    have hwG := hpre.stk.wG
    have hwN := hpre.stk.wNw
    unfold Apart at hwG
    unfold NoWrap at hwN
    have hwM : Mapped st1.data.dmem (GrowOne.W st1.data) (stack + 224) := by
      have hww : Mapped st1.data.dmem (W (nK m) m) (stack + nK m + 8) :=
        mapped_mid hpre hM1.ko hpre.stk.wMap hpre.stk.wNw hpre.bW
      have e : GrowOne.W st1.data = W (nK m) m + BitVec.ofNat 64 (nK m - 424) := by
        apply BitVec.eq_of_toNat_eq
        rw [hgw, toNat_add_ofNat _ _ (by omega)]
        omega
      rw [e]
      exact hww.shift (by omega)
    have hvW1 : Apart (vOf m) 24 (GrowOne.W st1.data) (stack + 224) := by unfold Apart; rw [hgw]; omega
    have hgN : NoWrap (GrowOne.W st1.data) (stack + 224) := by unfold NoWrap; rw [hgw]; omega
    have hvm1 := hdr_mapped hpre hM1
    refine call_leaf (env := E) hpc1 hc.gro (growPre hdi hM1.vec hfitg (by rw [hsp1, hb8]; omega)
      (by rw [hsp1, hb8]; omega) hwM hgN (by unfold Apart; rw [hgw]; omega) hvm1 hpre.vN hpre.vG hvW1
      (fun h0 => by have := hM1.bW h0; unfold Apart at this ⊢; rw [hgw]; omega)
      (hm1.df.trans (hA.df.trans hpre.stk.df))) fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hV2, hcap2, hlen2, -, hMv, hF, hS⟩ := growPost (w := 5) hdi hM1.vec heq1 hfitg (by decide) rfl
      (by decide) hvm1 hpre.vN hpre.vG hvW1 hgN hq
    have hWg : ∀ q, InRange (GrowOne.W st1.data) (stack + 216) q → InRange (W (nK m) m) (stack + nK m) q :=
      fun q h => by rw [inRange_iff (by rw [hgw]; omega), hgw] at h; rw [inRange_iff (by omega)]; omega
    obtain ⟨hM2, hroom⟩ := mid_grow hpre hM1 heq1 hV2 hcap2 hlen2 hMv hF hWg hS.2.1
    have hfr2 : ∀ o, 16 ≤ o → o + 8 ≤ 224 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
        word st1.data.dmem (B m + BitVec.ofNat 64 o) :=
      fun o h1 h2 => grow_frame hpre hM1 hF (by rw [hgw]; omega) (fun q hq hq0 => hMv.not_new hq hq0) h1 h2
    have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 16 := by
      rw [hsp2, hsp1, BitVec.add_assoc]; rfl
    have hbm2 := frame_mapped hpre hM2
    have hvm2 := hdr_mapped hpre hM2
    have kr2 : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := fun q hq => by
      rw [hS.1 q hq]
      have h := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact kr q (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    let E2 := Env.ofMachine st2.data [(B m, 224), (vOf m, 24)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_auto
    have hm2 : Match E2 SN st2.data := by
      have h0 : Match E2 (init [224, 24] [(.rsp, .ptr 0 16)]) st2.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
      refine h0.withAlias ?_
      rw [Env.base_eq (b := vOf m) (n := 24) rfl, ofInt_natLit, add_ofNat_zero]
      exact (kr2 .rbx rfl).trans hA.rbx
    ok_split wA_ok with a0 ak asp amem
    walk_leaves hp wA hwf2 hpc2 hm2 [] as st3 hm3 hc3 hpc3
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 amem
    have kr3 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st3.data q = reg st.data q :=
      fun q hq => (reg_all hm3 ak hq).trans (kr2 q (by
        simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl))
    have hl3 : lenAt st3.data.dmem (vOf m) = lenAt st.data.dmem (vOf m) := by rw [hd3, hlen2, hl1]
    have w32 := hfr2 32 (by decide) (by decide)
    have w40 := hfr2 40 (by decide) (by decide)
    have hwd1 : WordsAt st1.data.dmem (B m) (ws m) := hA.words.keep hf1' fun p hp i hi h => by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [← add_ofNat_add, inRange_iff (by omega), hb8] at h
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only at h; rw [toNat_add_ofNat _ _ (by omega)] at h; omega)
    have k32 : word st1.data.dmem (B m + BitVec.ofNat 64 32) = word st.data.dmem (B m + BitVec.ofNat 64 32) :=
      hf1'.word fun i hi h => by
        rw [← add_ofNat_add, inRange_iff (by omega), hb8, toNat_add_ofNat _ _ (by omega)] at h; omega
    have k40 : word st1.data.dmem (B m + BitVec.ofNat 64 40) = word st.data.dmem (B m + BitVec.ofNat 64 40) :=
      hf1'.word fun i hi h => by
        rw [← add_ofNat_add, inRange_iff (by omega), hb8, toNat_add_ofNat _ _ (by omega)] at h; omega
    refine storeOk hp hpre ⟨hpc3, (reg_of hm3 asp).trans (eval_ptr rfl 16), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hm3.df.trans (hS.2.2.trans (hm1.df.trans hA.df)), ?_, ?_, hA.app, by rw [hd3]; exact hM2⟩
      (by rw [hd3]; exact hroom)
    · rw [kr3 _ (by simp)]; exact hA.rbx
    · rw [kr3 _ (by simp), hl3]; exact hA.rbp
    · rw [kr3 _ (by simp), hl3]; exact hA.r13
    · rw [kr3 _ (by simp)]; exact hA.r12
    · rw [kr3 _ (by simp)]; exact hA.r15
    · rw [show reg st3.data .rax = _ from reg_of hm3 a0, hd3]
      exact load_eq (r := 1) rfl hvm2 (by decide)
    · rw [hd3]
      refine fun p hp => (hfr2 p.1 ?_ ?_).trans (hwd1 p hp) <;>
        (simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
         rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl)
    · rw [hd3, w32, k32]; exact hA.kind
    · rw [hd3, w32, k32, w40, k40, kr3 _ (by simp)]; exact hA.tm

end

end X86.Pilot.FmAdd
