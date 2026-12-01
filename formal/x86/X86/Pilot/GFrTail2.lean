module

public import X86.Pilot.GFrTail
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: the permutation and the return

`keccak_f(self + 24)` (`w82`, `tail2`, back at `A85`), then the exit (`w85`, `tail3`): `GrindN.GFPost` for `n0`.
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- Back from `keccak_f` (85): `self`'s lanes the nonce's permutation. -/
structure A85 (K k : Nat) (m : MachineData) (n0 : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 85)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = selfOf m + BitVec.ofNat 64 24
  rbp : reg st.data .rbp = BitVec.ofNat 64 n0
  r15 : reg st.data .r15 = selfOf m
  ln : ∀ j < 25, word st.data.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = (lane (permN (tIn m) n0) j).toBitVec
  tf : TailFix K m st.data

/-- **The permutation.** -/
theorem tail2 {K D k : Nat} (hp : Placed code k)
    (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post) {m : MachineData} (h : Pre K D m) {n0 : Nat}
    {st : MachineState} (hH : A82 K k m n0 st) : Eventually stepX (A85 K k m n0) st := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hk0 := hH.tf.kept
  let E := Env.ofMachine st.data [(G m, 632)] (fun _ => 0) (Host.addrOf (k + 85)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM.of_kept hk0, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S82 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w82_0 with hk hbx hdi hsp l0 hww hrg
  refine walk_then hp w82 hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 632) (lo := 0) (hi := 8) rfl (fN.mono (by omega)) (by decide)
  have hlo : ∀ q, InRange (G m + BitVec.ofNat 64 0) (8 - 0) q → Lo K m q := fun q hq => by
    rw [BitVec.add_zero, inRange_iff (by omega)] at hq
    unfold Lo
    rw [inRange_iff (by omega)]
    omega
  have hT1 : TailFix K m st1.data := hH.tf.call h hf1 (fun q hq => .inl (hlo q hq)) (hm1.kept hwf) hm1.df
  have hs1 : ∀ o, o + 8 ≤ 232 → word st1.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      word st.data.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho => hf1.word fun i hi hr => by
    have := lo_in h (hlo _ hr)
    rw [← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have h104 : E.load 0 104 8 = selfOf m + BitVec.ofNat 64 24 := by
    rw [load_eq (r := 0) rfl (fM.of_kept hk0) (by omega)]
    exact hH.tf.ws (104, selfOf m + BitVec.ofNat 64 24) (by simp [wsF])
  have ha : KeccakF.a st1.data = selfOf m + BitVec.ofNat 64 24 := (reg_of hm1 hdi).trans h104
  have s24 : (selfOf m + BitVec.ofNat 64 24).toNat = (selfOf m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hGp : (Permute.G st1.data).toNat = (G m).toNat - 288 := by
    unfold Permute.G; rw [hsp1, toNat_below (by omega)]
  obtain ⟨aM, aN⟩ := part_ok h.gf.sM h.gf.sN hT1.kept (b := selfOf m + BitVec.ofNat 64 24) (n := 200) (by omega)
    (by omega)
  obtain ⟨gM, gN⟩ := part_ok h.gf.stk.wMap h.gf.stk.wNw hT1.kept (b := Permute.G st1.data) (n := 296) (by omega)
    (by omega)
  have rcW := h.gf.rcW
  have rcS := h.gf.rcS
  have rcG := h.rcG
  have rcN := h.gf.rcNw
  have bg := base_nw (self := ‹AllocModel›)
  unfold Apart at rcW rcS rcG
  unfold NoWrap at rcN bg
  have hrc : BytesAt st1.data.dmem (tbl rcL) rcBytes := h.gf.rcAt.of_sameOutside hT1.fr fun i hi hr => by
    rw [rcBytes_length] at hi
    rcases hr with hr | hr | hr
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr; omega
    · rw [inRange_iff bg, toNat_add_ofNat _ _ (by omega)] at hr; omega
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr; omega
  have hP : Permute.Pre st1.data :=
    ⟨by rw [ha]; exact aM, by rw [ha]; exact aN, by rw [hsp1]; omega, gM, gN, by rw [ha]; unfold Apart; omega,
      hrc, h.gf.rcNw, by rw [ha]; unfold Apart; omega, by unfold Apart; omega⟩
  refine call_leaf (env := E) hpc1 hkf hP fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hln, hfk, hcs, hkk, hdfk⟩ := hQ
  rw [ha] at hln hfk
  have hA : KeccakF.A st1.data = stT (absorb (tIn m) (BitVec.ofNat 64 n0) 0 4) := by
    unfold KeccakF.A stT lanesAt
    rw [ha]
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    rw [← add_ofNat_add, hs1 _ (by omega)]
    exact hH.tAt.1 j.val j.isLt
  rw [hA] at hln
  refine ⟨hpc2, by rw [hsp2, hsp1], (hcs .rbx rfl).trans ((reg_of hm1 hbx).trans h104),
    (hcs .rbp rfl).trans ((keep_of hm1 hk (by simp)).trans hH.rbp),
    (hcs .r15 rfl).trans ((keep_of hm1 hk (by simp)).trans hH.r15), fun j hj => ?_,
    hT1.call h hfk (fun q hq => ?_) hkk hdfk⟩
  · rw [add_ofNat_add]
    exact hln j hj
  · rcases hq with hq | hq
    · refine .inr ?_
      rw [inRange_iff (by omega), s24] at hq
      rw [inRange_iff (by omega)]
      omega
    · refine .inl ?_
      rw [inRange_iff (by omega), hGp] at hq
      unfold Lo
      rw [inRange_iff (by omega)]
      omega

end

end

end X86.Pilot.GFr
