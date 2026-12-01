module

public import X86.Pilot.GFrSetup2
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: the template's copy

`memcpy` of the absorbed copy's lanes (168) to 376 (`w37`, `setup3`), back at `A42`.
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- Back from the second `memcpy` (42): the template's copy at 376. -/
structure A42 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 42)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = reg m .rdx
  rbp : reg st.data .rbp = G m + BitVec.ofNat 64 376
  r12 : reg st.data .r12 = G m + BitVec.ofNat 64 168
  r13 : reg st.data .r13 = BitVec.ofNat 64 (bitsOf m)
  r14 : reg st.data .r14 = G m + BitVec.ofNat 64 144
  r15 : reg st.data .r15 = selfOf m
  tAt : TAt st.data.dmem (G m + BitVec.ofNat 64 144) (tA (tIn m))
  cpy : lanesAt st.data.dmem (G m + BitVec.ofNat 64 376) = L m
  fx : SFix K m st.data

/-- **`memcpy` of the template.** -/
theorem setup3 {K D k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (h : Pre K D m) {st : MachineState} (hA : A37 K k m st) :
    Eventually stepX (A42 K k m) st := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hk0 := hA.fx.kept
  let E := Env.ofMachine st.data [(G m, 632)] (fun _ => 0) (Host.addrOf (k + 42)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM.of_kept hk0, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S37 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.r12.trans (eval_ptr rfl 168).symm, hA.r14.trans (eval_ptr rfl 144).symm,
      hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w37_0 with hk hdx hsi hdi hbp hsp h12 h14 l0 hww hrg
  refine walk_then hp w37 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 632) (lo := 0) (hi := 8) rfl (fN.mono (by omega)) (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hk01 : Kept m.dmem st1.data.dmem := hk0.trans hk1
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have z1 : (Memcpy.zone st1.data).toNat = (G m).toNat - 40 := by
    unfold Memcpy.zone; rw [hsp1, toNat_below (by omega)]
  have hd : Memcpy.dst st1.data = G m + BitVec.ofNat 64 376 := (reg_of hm1 hdi).trans (eval_ptr rfl 376)
  have hs : Memcpy.src st1.data = G m + BitVec.ofNat 64 168 := (reg_of hm1 hsi).trans (eval_ptr rfl 168)
  have hl : Memcpy.len st1.data = 200 := by
    unfold Memcpy.len; rw [show reg st1.data .rdx = BitVec.ofNat 64 200 from reg_of hm1 hdx]; rfl
  have d0 : (G m + BitVec.ofNat 64 376).toNat = (G m).toNat + 376 := toNat_add_ofNat _ _ (by omega)
  have s0 : (G m + BitVec.ofNat 64 168).toNat = (G m).toNat + 168 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨dM, dN⟩ := part_ok fM fN hk01 (b := G m + BitVec.ofNat 64 376) (n := 200) (by omega) (by omega)
  obtain ⟨sM1, sN1⟩ := part_ok fM fN hk01 (b := G m + BitVec.ofNat 64 168) (n := 200) (by omega) (by omega)
  obtain ⟨zM, zN⟩ := part_ok h.gf.stk.wMap h.gf.stk.wNw hk01 (b := Memcpy.zone st1.data) (n := 48)
    (by omega) (by omega)
  have hP : Memcpy.Pre st1.data :=
    ⟨by rw [hd, hl]; exact dM, by rw [hd, hl]; exact dN, by rw [hs, hl]; exact sM1, by rw [hs, hl]; exact sN1,
      by rw [hd, hs, hl]; unfold Apart; omega, zM, zN, by rw [hd, hl]; unfold Apart; omega,
      by rw [hs, hl]; unfold Apart; omega, by rw [hsp1]; have := h.gf.al; omega, hm1.df.trans hA.fx.df |>.trans
        h.gf.stk.df⟩
  refine call_leaf (env := E) hpc1 hmc hP fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hby, -, hfc, hcs, hkc, hdfc⟩ := hQ
  rw [hd, hs, hl] at hby
  rw [hd, hl] at hfc
  -- every byte from 8 to 376 is kept by both
  have hkw : ∀ o, 8 ≤ o → o + 8 ≤ 376 →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    (hfc.word fun i hi hr => by
      rw [← add_ofNat_add] at hr
      rcases hr with hr | hr
      · rw [inRange_iff (by omega), d0, toNat_add_ofNat _ _ (by omega)] at hr
        omega
      · rw [inRange_iff (by omega), z1, toNat_add_ofNat _ _ (by omega)] at hr
        omega).trans (hf1.word fun i hi hr => by
      rw [← add_ofNat_add, BitVec.add_zero, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr
      omega)
  have hT : TAt st2.data.dmem (G m + BitVec.ofNat 64 144) (tA (tIn m)) :=
    ⟨fun j hj => by
      rw [← add_ofNat_add, hkw _ (by omega) (by omega), add_ofNat_add]
      exact hA.tAt.1 j hj,
     by rw [← add_ofNat_add, hkw _ (by omega) (by omega), add_ofNat_add]; exact hA.tAt.2⟩
  have hcp : lanesAt st2.data.dmem (G m + BitVec.ofNat 64 376) = L m := by
    unfold L stT lanesAt
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    have hj := j.isLt
    rw [word_of_bytesOf hby sM1 (dM.of_kept hkc) (o := 8 * j.val) (by omega), ← add_ofNat_add,
      show 168 + 8 * j.val = 144 + (24 + 8 * j.val) by omega]
    rw [hf1.word (a := G m + BitVec.ofNat 64 (144 + (24 + 8 * j.val))) fun i hi hr => by
      rw [← add_ofNat_add, BitVec.add_zero, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr
      omega, add_ofNat_add]
    exact hA.tAt.1 j.val hj
  have hfx : SFix K m st2.data := (hA.fx.keep hf1 (fun q hq => by
      rw [BitVec.add_zero, inRange_iff (by omega)] at hq
      rw [inRange_iff (by omega)]
      omega) (fun o ho hr => by
      rw [BitVec.add_zero, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr
      omega) hk1 hm1.df).keep hfc (fun q hq => by
      rcases hq with hq | hq
      · rw [inRange_iff (by omega), d0] at hq
        rw [inRange_iff (by omega)]
        omega
      · rw [inRange_iff (by omega), z1] at hq
        rw [inRange_iff (by omega)]
        omega) (fun o ho hr => by
      rcases hr with hr | hr
      · rw [inRange_iff (by omega), d0, toNat_add_ofNat _ _ (by omega)] at hr
        omega
      · rw [inRange_iff (by omega), z1, toNat_add_ofNat _ _ (by omega)] at hr
        omega) hkc hdfc
  exact ⟨hpc2, by rw [hsp2, hsp1], (hcs .rbx rfl).trans ((keep_of hm1 hk (by simp)).trans hA.rbx),
    (hcs .rbp rfl).trans ((reg_of hm1 hbp).trans (eval_ptr rfl 376)),
    (hcs .r12 rfl).trans ((reg_of hm1 h12).trans (eval_ptr rfl 168)),
    (hcs .r13 rfl).trans ((keep_of hm1 hk (by simp)).trans hA.r13),
    (hcs .r14 rfl).trans ((reg_of hm1 h14).trans (eval_ptr rfl 144)),
    (hcs .r15 rfl).trans ((keep_of hm1 hk (by simp)).trans hA.r15), hT, hcp, hfx⟩

end

end

end X86.Pilot.GFr
