module

public import X86.Pilot.FvPHB3

/-!
# `leanvm_fv_prove`'s guest: the push into the last group, full (213 to 239)

`s213B`: `w213` from the push point with `n' + 1` groups, the last of the record's pc and full: the leaves to 264 and
250 refuted, the call leaf (`c4_of`, `gH`, `growPre`) and `grow_one`'s contract (`post239`) give `G239`. `storeB`:
`StoreB` (with `s239`, `s250`).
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

/-- **To `grow_one` on the last group's full vector and back** (213 to 239). -/
theorem s213B (hp : Placed code k) (hc : FvPCalls.Calls M Kn Kc) (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat}
    {ops : List (List Nat)} {l : Nat} {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV}
    {rest2 : List UInt8} {n' : Nat} {st : MachineState} (hP : P213 k K m j hd ops l hs rest pc h rest2 st)
    (hn : hs.length = n' + 1) (hpc : (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).1 = pc)
    (hfull : lenAt st.data.dmem (lastV m st.data.dmem n') = capAt st.data.dmem (lastV m st.data.dmem n')) :
    Eventually stepX (G239 k K m j hd ops l hs rest pc h rest2 n' st.data) st := by
  have hB := hP.bd
  have hk := hB.kept
  obtain ⟨cap, ptr, hvr, hS⟩ := hP.vec
  have hh := hP.hl.hints
  obtain ⟨hE, hle, -⟩ := last_g hS hh hn
  obtain ⟨em, -, -, -⟩ := el_ok hS hh hn
  have hcap := hh.vec.capOk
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
  have hlenW : word st.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 24) =
      BitVec.ofNat 64 (lenAt st.data.dmem (lastV m st.data.dmem n')) := by
    unfold lenAt lastV vv
    rw [← add_ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcapW : (word st.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 8)).toNat =
      capAt st.data.dmem (lastV m st.data.dmem n') := rfl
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
    have hlast : hs[n']'(by omega) = hs.getLast (List.ne_nil_of_length_eq_add_one hn) := by
      rw [List.getLast_eq_getElem]; simp [hn]
    rw [hlast, hpc] at hpc'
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
  · -- room: refuted by the full vector
    have hc : c3.eval (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec) = true := hh1.2.1.1
    rw [c3_eval, L8 24 (by decide), L8 8 (by decide), hlenW] at hc
    have e : BitVec.ofNat 64 (lenAt st.data.dmem (lastV m st.data.dmem n')) =
        word st.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 8) := by
      rw [hfull, ← hcapW, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [e, beq_self_eq_true] at hc
    exact absurd hc Bool.false_ne_true
  · -- the call
    obtain ⟨hm1, -, hpc1⟩ := hh1
    have c := c4_of hpre hP hn hfull hm1
    have hk1' : Kept m.dmem st1.data.dmem := hk.trans c.kp
    obtain ⟨cap1, ptr1, -, hS1⟩ := c.vec
    have hh1 := c.hl.hints
    obtain ⟨hfit, hsp, hal, hwM, hwN, hwG, hvM, hvN, hvG, hvW, hbW⟩ := gH hpre hS1 hh1 hn hk1' c.sp c.c32
    have hV1 : VecAt st1.data.dmem (lastV m st1.data.dmem n') 40 := (hh1.inner n' (by omega)).1
    have pre := growPre c.di hV1 hfit hsp hal hwM hwN hwG hvM hvN hvG hvW hbW
      (by rw [c.df]; exact hB.df.trans hpre.stk.df)
    exact call_leaf hpc1 hc.gOp pre fun st2 hpc2 hsp2 hpost => .done _ (post239 hpre hP hn hpc c hpc2 hsp2 hpost)

/-- **`StoreB`**: the store into the last group, full: `grow_one` first. -/
theorem storeB : StoreB M k K Kn Kc := fun hp hc _ hpre _ _ _ _ _ _ _ _ _ _ _ hP hn hpc hf =>
  Eventually.bind (s213B hp hc hpre hP hn hpc hf) fun _ hG =>
    Eventually.bind (s239 hp hpre hG) fun _ hA => s250 hp hpre hA

end

end

end X86.Pilot.FvPH
