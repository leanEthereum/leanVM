module

public import X86.Auto.Pfx
public import X86.Auto.PfxLeaf2
public meta import X86.Auto.PfxCuts
public meta import X86.Sym

/-!
# `path_fold`: the call to `th`
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Pilot.HasherModel (keccak256L)
open X86.Model.Keccak (lane KeccakState)
open X86.Code.F.Keccak256_path_fold_f50d39a1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m d : MachineData} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **The call leaf**: the views after the walk's writes, its registers, `th`'s input. -/
theorem callIn (hpre : PreV m) (hS : At2H k m 168 [(Wb m, 1288)] cS (InvS m) g st)
    (hm : Match (cS.envAt k g st.data) S d) (hsh : Shapes S) :
    VP m d.dmem ∧ rspOf d = b0 m + BitVec.ofNat 64 8 ∧ d.regs.get64 .rdi = curOf m ∧
      d.regs.get64 .rsi = ppOf m ∧ d.regs.get64 .rdx = b0 m + BitVec.ofNat 64 28 ∧
      d.regs.get64 .rcx = b0 m + BitVec.ofNat 64 48 ∧ d.regs.get64 .r8 = BitVec.ofNat 64 32 ∧
      XmssTh.inp d = ppB m ++ addrNode ((g 18).toNat + 1) (eOf m >>> ((g 18).toNat + 1)) ++
        dgB (kids (eOf m) (g 18).toNat (dgAt st.data.dmem (curOf m)) (sibOf m (g 18).toNat)).1 ++
        dgB (kids (eOf m) (g 18).toNat (dgAt st.data.dmem (curOf m)) (sibOf m (g 18).toNat)).2 := by
  obtain ⟨⟨hz, hV0, hc⟩, h19⟩ := id hS.p
  have hV := (At2H.leafV hS rfl hm hsh.lim (by decide) hV0 (I := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    (by cells; all_goals exact wiW hpre (by dsimp only; omega) (by dsimp only; omega))).1
  have hsi : d.regs.get64 .rsi = ppOf m :=
    (At2H.argV hm .rsi 8 hsh.rsi).trans (Fixed.r8 hS.fixed)
  have hdx : d.regs.get64 .rdx = b0 m + BitVec.ofNat 64 28 := At2H.reg0 hS rfl hm 28 hsh.rdx
  have hcx : d.regs.get64 .rcx = b0 m + BitVec.ofNat 64 48 := At2H.reg0 hS rfl hm 48 hsh.rcx
  have hr8 : d.regs.get64 .r8 = BitVec.ofNat 64 32 := (hm.regs .r8 (.lit 32) hsh.r8).trans (ev_lit _ _)
  refine ⟨hV, At2H.reg0 hS rfl hm 8 hsh.rsp, ?_, hsi, hdx, hcx, hr8,
    facts hpre hS hV hm hsi hdx hcx hr8 hsh.s28 hsh.s32 hsh.s36 hsh.s37 hsh.s48 hsh.s56 hsh.s64 hsh.s72⟩
  have := At2H.argP hm (r := 1) (j := 4) (sz := 16) rfl .rdi 0 hsh.rdi
  rw [Fixed.rsi hS.fixed, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact this

/-- **`th`'s effect on the views**: the window, the frame's first bytes and the leaf's block. -/
theorem viewsTh (hpre : PreV m) (hV : VP m d.dmem) (hrsp : rspOf d = b0 m + BitVec.ofNat 64 8)
    (hdi : d.regs.get64 .rdi = curOf m) {d' : MachineData} (hq : XmssTh.Post d d') : VP m d'.dmem := by
  have hF := thF hpre hrsp
  obtain ⟨he, -⟩ := postTh hq
  have hs : SameOutside d.dmem d'.dmem fun a => ∃ c ∈ [(XmssTh.F d, 1296), (XmssTh.outOf d, 16)], In c a :=
    hq.2.2.1.mono fun a h => by
      rcases h with h | h
      · exact ⟨(XmssTh.outOf d, 16), by simp, h⟩
      · exact ⟨(XmssTh.F d, 1296), by simp, h⟩
  refine (Views.leaf hV he hs (I := [0, 1]) ?_).1
  have e1 : XmssTh.outOf d = curOf m := hdi
  exact All2.cons ⟨_, rfl, by rw [hF]; exact ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    (All2.cons ⟨_, rfl, by rw [e1]; exact wi_refl _⟩ All2.nil)

omit [XHostV] [AllocModel] in
theorem nodeH_eq (pp : List UInt8) (lev j : Nat) (l r : Dg) :
    nodeH pp lev j l r = ((lane (keccak256L (pp ++ addrNode lev j ++ dgB l ++ dgB r)) 0).toBitVec,
      (lane (keccak256L (pp ++ addrNode lev j ++ dgB l ++ dgB r)) 1).toBitVec) := by
  unfold nodeH
  rfl

/-- **`th`'s output**: the leaf's block holds the fold over the first `z + 1` entries. -/
theorem callOut (hpre : PreV m) (hS : At2H k m 168 [(Wb m, 1288)] cS (InvS m) g st)
    (hm : Match (cS.envAt k g st.data) wS.S0 d) {d' : MachineData} (hq : XmssTh.Post d d') :
    dgAt d'.dmem (curOf m) = foldH (ppB m) (eOf m) (sibOf m) (leafOf m) ((g 18).toNat + 1) := by
  obtain ⟨⟨hz, hV0, hc⟩, h19⟩ := id hS.p
  obtain ⟨hV1, hrsp, hdi, hsi, hdx, hcx, hr8, hinp⟩ := callIn hpre hS hm shapesS
  obtain ⟨h0, h1, -, -⟩ := hq
  have e : XmssTh.outOf d = curOf m := hdi
  rw [e, hinp] at h0 h1
  have key : ∀ s : KeccakState, word d'.dmem (curOf m) = (lane s 0).toBitVec →
      word d'.dmem (curOf m + BitVec.ofNat 64 8) = (lane s 1).toBitVec →
      dgAt d'.dmem (curOf m) = ((lane s 0).toBitVec, (lane s 1).toBitVec) := fun s a b => Prod.ext a b
  rw [show foldH (ppB m) (eOf m) (sibOf m) (leafOf m) ((g 18).toNat + 1) =
    stepH (ppB m) (eOf m) (g 18).toNat (foldH (ppB m) (eOf m) (sibOf m) (leafOf m) (g 18).toNat)
      (sibOf m (g 18).toNat) from rfl, ← hc, stepH_kids, nodeH_eq]
  exact key _ h0 h1

/-- **`th`'s writes**: the output block, the window, the frame's first bytes. -/
theorem callFoot (hpre : PreV m) (hS : At2H k m 168 [(Wb m, 1288)] cS (InvS m) g st)
    (hm : Match (cS.envAt k g st.data) wS.S0 d) {d' : MachineData} (hq : XmssTh.Post d d') :
    SameOutside d.dmem d'.dmem fun a => InLim (cS.envAt k g st.data) [(0, 0, 8), (1, 0, 16)] a ∨
      InOuter [(Wb m, 1288)] a := by
  obtain ⟨hV1, hrsp, hdi, -⟩ := callIn hpre hS hm shapesS
  have hF := thF hpre hrsp
  refine hq.2.2.1.mono fun a h => ?_
  rcases h with h | h
  · refine .inl (At2H.inLimR hS (r := 1) (j := 4) (sz := 16) rfl (lo := 0) (hi := 16) (by simp) (by decide) ?_)
    have e : g 4 + BitVec.ofNat 64 0 = XmssTh.outOf d := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact (Fixed.rsi hS.fixed).trans hdi.symm
    show InRange (g 4 + BitVec.ofNat 64 0) (16 - 0) a
    rw [e]
    exact h
  · rw [hF] at h
    rcases splitF hpre h with h | h
    · exact .inr ⟨(Wb m, 1288), List.mem_singleton_self _, h⟩
    · refine .inl (At2H.inLim0 hS rfl (lo := 0) (hi := 8) (by simp) (by decide) ?_)
      show InRange (fb m 168 + BitVec.ofNat 64 0) (8 - 0) a
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact h

/-- **The call**: from the carved entry, `th(pp, tweak, children)` into the leaf's block; back at `z + 1`. -/
theorem callStep (hp : Placed code k)
    (hth : Spec (Labels.label X86.Code.F.Hash_th_f3ef5305.sym) XmssTh.Pre XmssTh.Post)
    (hpre : PreV m) (hS : At2H k m 168 [(Wb m, 1288)] cS (InvS m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k m 168 [(Wb m, 1288)] cC (InvC m) g' st2 ∧
      (g' 18).toNat = (g 18).toNat) st := by
  obtain ⟨⟨hz, hV, hc⟩, h19⟩ := id hS.p
  refine At2H.walkA hp hS rfl (halF hpre) wS (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callL hS hth (B := cC) (P' := InvC m) (clim := [(0, 0, 8), (1, 0, 16)])
       (by decide +kernel) rfl (fun st1' hm hk hf hdf => ?_) (fun st1' st2 hm hf hq => ?_) st1 hl).mono
       fun st2 h => ⟨_, h, ?_⟩
     · obtain ⟨hV1, hrsp, hdi, hsi, hdx, hcx, hr8, -⟩ := callIn hpre hS hm shapesS
       exact preThOf hpre hV1 hrsp hdi hsi hdx hcx hr8 (hdf.trans hpre.df)
     · obtain ⟨hV1, hrsp, hdi, -⟩ := callIn hpre hS hm shapesS
       have hVq := viewsTh hpre hV1 hrsp hdi hq
       have hout := callOut hpre hS hm hq
       exact ⟨callFoot hpre hS hm hq, hq.2.2.2, by auto_vc [InvC]⟩
     · auto_vc)

end

end

end X86.Auto.Pfx
