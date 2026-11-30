module

public import X86.Pilot.FvPHS213

/-!
# `leanvm_fv_prove`'s guest: the push into the last group with room (213 to 250)

`s213A`: `w213` from the push point with `n' + 1` groups, the last of the record's pc and with room: the leaves to 264
(no group, a null element, another pc) and the `grow_one` call refuted, the leaf at 250 gives `A250`. `storeA`:
`StoreA` (with `s250`).
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPHSWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **To the store with room** (213 to 250). -/
theorem s213A (hp : Placed code k) (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8} {n' : Nat}
    {st : MachineState} (hP : P213 k K m j hd ops l hs rest pc h rest2 st) (hn : hs.length = n' + 1)
    (hpc : (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).1 = pc)
    (hroom : lenAt st.data.dmem (lastV m st.data.dmem n') < capAt st.data.dmem (lastV m st.data.dmem n')) :
    Eventually stepX (A250 k K m j hd ops l hs rest pc h rest2 n') st := by
  have hB := hP.bd
  have hk := hB.kept
  obtain ⟨cap, ptr, hvr, hS⟩ := hP.vec
  have hh := hP.hl.hints
  obtain ⟨hE, hle, -⟩ := last_g hS hh hn
  obtain ⟨em, enw, -, -⟩ := el_ok hS hh hn
  have hcap := hh.vec.capOk
  have hv : VecAt st.data.dmem (lastV m st.data.dmem n') 40 := (hh.inner n' (by omega)).1
  have hcv := hv.capOk
  have hE0 := hE.1
  have hEnw := hE.2.2.2.1
  unfold NoWrap at hEnw
  dsimp only at hE0 hEnw
  have h6400 : word st.data.dmem (fa m 6400) = BitVec.ofNat 64 (n' + 1) := by
    have e := hh.len
    rw [len_fa, hn] at e
    apply BitVec.eq_of_toNat_eq
    rw [e, BitVec.toNat_ofNat]
    omega
  have h24 : word st.data.dmem (fa m 24) = ptrAt st.data.dmem (fa m 6384) := hP.p24.trans (ptr_fa 6384).symm
  have hwf := E213_wf hpre hk hS hh hn (Host.addrOf (k + 239)).toBitVec
  have hm := m213 hpre hk hB.rsp h6400 h24 (Host.addrOf (k + 239)).toBitVec
  have L1 : ∀ o w, o + w ≤ 32 → (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).load 1 o w =
      wordN st.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 o) w :=
    fun o w hw => load_eqN rfl em hw
  have L8 : ∀ o, o + 8 ≤ 32 → (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).load 1 o 8 =
      word st.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 o) :=
    fun o hw => load_eq rfl em hw
  have l1 : (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).load 0 6416 8 = BitVec.ofNat 64 (n' + 1) :=
    (ldW hpre hk _ _ (o := 6400) (by decide)).trans h6400
  have l2 : (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).load 0 40 8 = ptrAt st.data.dmem (fa m 6384) :=
    (ldW hpre hk _ _ (o := 24) (by decide)).trans h24
  -- the length and the capacity words of the last group's vector
  have hlenW : word st.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 24) =
      BitVec.ofNat 64 (lenAt st.data.dmem (lastV m st.data.dmem n')) := by
    unfold lenAt lastV vv
    rw [← add_ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcapW : (word st.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 8)).toNat =
      capAt st.data.dmem (lastV m st.data.dmem n') := rfl
  ok_split f213 with sp mm rg kp ax cx dx r14 r15
  refine walk_then hp w213 hwf (by walk_ret) hP.pc' hm
    ⟨fun st1 hh1 => ?_, fun st1 hh1 => ?_, fun st1 hh1 => ?_, fun st1 hh1 => ?_, fun st1 hh1 => ?_, trivial⟩
  · -- no group
    have hc : c0.eval (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec) = true := hh1.2.1.1
    rw [c0_eval, l1, beqF (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)] at hc
    exact absurd hc Bool.false_ne_true
  · -- a null element
    have hc : c1.eval (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec) = true := hh1.2.1.1
    rw [c1_eval, eT_eval l1 l2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hc
    have hne : (eAt (ptrAt st.data.dmem (fa m 6384)) n').toNat ≠ (0#64).toNat := by
      unfold eAt
      rw [toNat_add_ofNat _ _ (by omega), BitVec.toNat_ofNat]
      intro e
      exact hE0 (BitVec.eq_of_toNat_eq (by show _ = 0; omega))
    rw [beqF hne] at hc
    exact absurd hc Bool.false_ne_true
  · -- another pc
    have hc : c2.eval (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec) = true := hh1.2.1.1
    rw [c2_eval, L1 0 4 (by decide), BitVec.add_zero] at hc
    have hpc' := hh.pc n' (by omega)
    have hlt := hh.pcLt n' (by omega)
    have hlast : hs[n']'(by omega) = hs.getLast (List.ne_nil_of_length_eq_add_one hn) := by
      rw [List.getLast_eq_getElem]; simp [hn]
    rw [hlast, hpc] at hpc' hlt
    unfold eAt at hc
    rw [hpc'] at hc
    have he : (low .W32 (BitVec.ofNat 64 pc) == low .W32 (reg st.data .rdi)) = true := by
      rw [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_low, toNat_low, BitVec.toNat_ofNat]
      have := hP.edi
      unfold lo32 at this
      simp only [Width.bits]
      omega
    rw [show (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).regs .rdi = reg st.data .rdi from rfl, he] at hc
    exact absurd hc Bool.false_ne_true
  · -- the store with room
    obtain ⟨hm1, -, hpc1⟩ := hh1
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ sp).trans ((E213_base _ _ _ _ 16).trans (by bv_omega))
    have kr : ∀ r ∈ stRs, reg st1.data r = reg st.data r := fun r hr => FvPG.keepR_reg hm1 kp hr
    have hL := hroom
    refine .done _ ⟨hpc1, FvPG.body_same hB st1.pc hd1 hsp1 hm1.df, by rw [hd1]; exact hP.hl, hP.step,
      by rw [hd1]; exact hP.rd, by rw [hd1]; exact hP.p24,
      by rw [kr .rdi (.tail _ (.head _))]; exact hP.edi, by rw [hd1]; exact hP.s56, hP.t16,
      ⟨cap, ptr, VR.congr (kr .r9 (by simp [stRs])) (kr .r10 (by simp [stRs])) (kr .r11 (by simp [stRs]))
        (kr .r13 (by simp [stRs])) (kr .rbx (.head _)) hvr, by rw [hd1]; exact hS⟩, hn, hpc,
      by rw [hd1]; exact hroom, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show reg st1.data .rax = _ from hm1.regs .rax _ ax, hd1]
      show (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).load 1 16 8 = _
      rw [L8 16 (by decide)]
      show _ = word st.data.dmem (vv (eAt (ptrAt st.data.dmem (fa m 6384)) n') + BitVec.ofNat 64 8)
      have e16 : ∀ x : BitVec 64, x + BitVec.ofNat 64 16 = x + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 :=
        fun x => add_ofNat_add x 8 8
      unfold vv
      rw [e16]
    · rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ cx, hd1]
      show BinOp.apply .add .W64 ((E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).load 1 24 8)
        (BinOp.apply .mul .W64 ((E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).load 1 24 8)
          (BitVec.ofNat 64 4)) = _
      rw [L8 24 (by decide), hlenW]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [show reg st1.data .r14 = _ from hm1.regs .r14 _ r14, hd1]
      show (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).load 1 24 8 = _
      rw [L8 24 (by decide), hlenW]
    · rw [show reg st1.data .r15 = _ from hm1.regs .r15 _ r15, hd1, eR_eval l1 l2]
      rfl
    · rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ dx]
      show (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).load 0 112 4 = _
      exact (ldN hpre hk _ _ (o := 96) (w := 4) (by decide)).trans hP.s96
    · have e : rvOf m st.data.dmem st1.data (h.w.getD 0 0) = rvOf m st.data.dmem st.data (h.w.getD 0 0) :=
        rvOf_congr rfl rfl (congrArg lo32 (kr .r8 (by simp [stRs]))) (congrArg lo32 (kr .r9 (by simp [stRs])))
          (congrArg lo32 (kr .r10 (by simp [stRs]))) (congrArg lo32 (kr .r11 (by simp [stRs])))
          (congrArg lo32 (kr .r13 (by simp [stRs]))) (kr .rbx (.head _))
      rw [hd1, e]
      exact hP.rcd
  · -- the last group full: refuted by the room
    have hc : c3.eval (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec) = false := hh1.2.1.1
    rw [c3_eval, Bool.not_eq_false', beq_iff_eq, L8 24 (by decide), L8 8 (by decide), hlenW] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, hcapW] at this
    omega

/-- **`StoreA`**: the store into the last group with room. -/
theorem storeA : StoreA M k K Kn Kc := fun hp _ _ hpre _ _ _ _ _ _ _ _ _ _ _ hP hn hpc hr =>
  Eventually.bind (s213A hp hpre hP hn hpc hr) fun _ hA => s250 hp hpre hA

end

end

end X86.Pilot.FvPH
