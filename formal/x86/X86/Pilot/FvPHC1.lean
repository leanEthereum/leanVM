module

public import X86.Pilot.FvPHB4
public import X86.Pilot.FvPHCWalks

/-!
# `leanvm_fv_prove`'s guest: to a new hint group (213 to 264)

`A264`: the push point's facts (at 213's state), no group of the record's pc last, RBP the groups' count, R15 32
times it. `a264_of`: from a leaf to 264 (`at264`). `s213C`: `w213z` (no group) or `w213` (the leaves of another pc
last; the store's leaves refuted).
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPHSWalks (at264 stRs c0 c2 w213 f264 eT eR)
open X86.Pilot.FvPHCWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] (k K : Nat) (m : MachineData)

/-- **At 264**: a new group for the record's pc. -/
structure A264 (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat) (hs : List (Nat × List HintV))
    (rest : List UInt8) (pc : Nat) (h : HintV) (rest2 : List UInt8) (st : MachineState) : Prop where
  pc' : st.pc = Host.addrOf (k + 264)
  p : P213 k K m j hd ops l hs rest pc h rest2 ⟨st.data, Host.addrOf (k + 213)⟩
  nw : ∀ hne : hs ≠ [], (hs.getLast hne).1 ≠ pc
  rbp : reg st.data .rbp = BitVec.ofNat 64 hs.length
  r15 : reg st.data .r15 = BitVec.ofNat 64 (32 * hs.length)

end

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **A leaf to 264** in an environment whose region 0 is the frame. -/
theorem a264_of {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8}
    {st : MachineState} (hP : P213 k K m j hd ops l hs rest pc h rest2 st)
    (hnw : ∀ hne : hs ≠ [], (hs.getLast hne).1 ≠ pc) {rs : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hwf : (Sym.Env.ofMachine st.data ((G m - 16#64, 19680) :: rs) (fun _ => 0) ret).WF)
    (hld : (Sym.Env.ofMachine st.data ((G m - 16#64, 19680) :: rs) (fun _ => 0) ret).load 0 6416 8 =
      BitVec.ofNat 64 hs.length)
    {S : SState} (hS : at264 S = true) {st1 : MachineState}
    (hm1 : Match (Sym.Env.ofMachine st.data ((G m - 16#64, 19680) :: rs) (fun _ => 0) ret) S st1.data)
    (hpc1 : st1.pc = Host.addrOf (k + 264)) : A264 k K m j hd ops l hs rest pc h rest2 st1 := by
  have hB := hP.bd
  have hS' := hS
  unfold at264 at hS'
  ok_split hS' with sp mm kp bp r15
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
  have hsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ sp).trans ((eval_ptr rfl 16).trans (by bv_omega))
  have kr : ∀ r ∈ stRs, reg st1.data r = reg st.data r := fun r hr => FvPG.keepR_reg hm1 kp hr
  obtain ⟨cap, ptr, hvr, hHS⟩ := hP.vec
  have hlen : hs.length < 2 ^ 58 := by
    have := hP.hl.hints.vec.capOk
    have := hP.hl.hints.vec.le
    rw [hP.hl.hints.len] at this
    omega
  refine ⟨hpc1, ⟨rfl, FvPG.body_same hB _ hd1 hsp1 hm1.df, by rw [hd1]; exact hP.hl, hP.step,
    by rw [hd1]; exact hP.rd, by rw [hd1]; exact hP.p24, by rw [kr .rdi (.tail _ (.head _))]; exact hP.edi,
    by rw [hd1]; exact hP.s56, by rw [hd1]; exact hP.s96, hP.t16,
    ⟨cap, ptr, VR.congr (kr .r9 (by simp [stRs])) (kr .r10 (by simp [stRs])) (kr .r11 (by simp [stRs]))
      (kr .r13 (by simp [stRs])) (kr .rbx (.head _)) hvr, by rw [hd1]; exact hHS⟩, ?_⟩, hnw, ?_, ?_⟩
  · have e : rvOf m st.data.dmem st1.data (h.w.getD 0 0) = rvOf m st.data.dmem st.data (h.w.getD 0 0) :=
      rvOf_congr rfl rfl (congrArg lo32 (kr .r8 (by simp [stRs]))) (congrArg lo32 (kr .r9 (by simp [stRs])))
        (congrArg lo32 (kr .r10 (by simp [stRs]))) (congrArg lo32 (kr .r11 (by simp [stRs])))
        (congrArg lo32 (kr .r13 (by simp [stRs]))) (kr .rbx (.head _))
    show RecOk st1.data.dmem (rvOf m st1.data.dmem st1.data (h.w.getD 0 0)) h
    rw [hd1, e]
    exact hP.rcd
  · exact (hm1.regs .rbp _ bp).trans hld
  · rw [show reg st1.data .r15 = _ from hm1.regs .r15 _ r15]
    show BinOp.apply .shl .W64 ((Sym.Env.ofMachine st.data ((G m - 16#64, 19680) :: rs) (fun _ => 0) ret).load
      0 6416 8) (BitVec.ofNat 64 5) = _
    rw [hld]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits]
    rw [Nat.shiftLeft_eq]
    omega

/-- **To a new group** (213 to 264). -/
theorem s213C (hp : Placed code k) (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8}
    {st : MachineState} (hP : P213 k K m j hd ops l hs rest pc h rest2 st)
    (hnw : ∀ hne : hs ≠ [], (hs.getLast hne).1 ≠ pc) :
    Eventually stepX (A264 k K m j hd ops l hs rest pc h rest2) st := by
  have hB := hP.bd
  have hk := hB.kept
  obtain ⟨cap, ptr, hvr, hS⟩ := hP.vec
  have hh := hP.hl.hints
  have hcap := hh.vec.capOk
  have hle := hh.vec.le
  rw [hh.len] at hle
  have h6400 : word st.data.dmem (fa m 6400) = BitVec.ofNat 64 hs.length := by
    have e := hh.len
    rw [len_fa] at e
    apply BitVec.eq_of_toNat_eq
    rw [e, BitVec.toNat_ofNat]
    omega
  rcases hn : hs.length with _ | n'
  · -- no group
    have hwf := E_wf hpre hk (Host.addrOf (k + 239)).toBitVec
    have hm := E_match hB.rsp (Host.addrOf (k + 239)).toBitVec
    have hld : (E m st.data (Host.addrOf (k + 239)).toBitVec).load 0 6416 8 = BitVec.ofNat 64 hs.length :=
      (ldW hpre hk [] _ (o := 6400) (by decide)).trans h6400
    rw [hn] at hld
    ok_split f213z with a0 rg
    refine walk_then hp w213z hwf (by walk_ret) hP.pc' hm
      ⟨fun st1 hh1 => ?_, fun st1 hh1 => ?_, fun st1 hh1 => ?_, trivial⟩
    · obtain ⟨hm1, -, hpc1⟩ := hh1
      have := a264_of hP hnw (rs := []) hwf (by rw [hn]; exact hld) a0 hm1 hpc1
      exact .done _ this
    · have hc : c0.eval (E m st.data (Host.addrOf (k + 239)).toBitVec) = false := hh1.2.1.2.1
      rw [c0_eval, hld] at hc
      exact absurd hc (by decide)
    · have hc : c0.eval (E m st.data (Host.addrOf (k + 239)).toBitVec) = false := hh1.2.1.2.1
      rw [c0_eval, hld] at hc
      exact absurd hc (by decide)
  · -- another pc last
    have hn' : hs.length = n' + 1 := hn
    have hwf := E213_wf hpre hk hS hh hn' (Host.addrOf (k + 239)).toBitVec
    have h24 : word st.data.dmem (fa m 24) = ptrAt st.data.dmem (fa m 6384) := hP.p24.trans (ptr_fa 6384).symm
    have hm := m213 hpre hk hB.rsp (h6400.trans (by rw [hn'])) h24 (Host.addrOf (k + 239)).toBitVec
    obtain ⟨em, -, -, -⟩ := el_ok hS hh hn'
    have hld : (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).load 0 6416 8 = BitVec.ofNat 64 hs.length :=
      (ldW hpre hk _ _ (o := 6400) (by decide)).trans h6400
    ok_split f264 with a0 a1 a2
    have pcR : ∀ {S : SState} {st1 : MachineState},
        Match (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec) S st1.data →
        c2.eval (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec) = false → False := fun _ hc => by
      rw [c2_eval, Bool.not_eq_false', beq_iff_eq,
        show (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).load 1 0 4 =
          wordN st.data.dmem (eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 0) 4 from
          load_eqN rfl em (by decide), BitVec.add_zero] at hc
      have hpc' := hh.pc n' (by omega)
      have hlt := hh.pcLt n' (by omega)
      unfold eAt at hc
      rw [hpc'] at hc
      have := congrArg BitVec.toNat hc
      rw [toNat_low, toNat_low, BitVec.toNat_ofNat] at this
      have he := hP.edi
      unfold lo32 at he
      simp only [Width.bits] at this
      have hlast : hs[n']'(by omega) = hs.getLast (List.ne_nil_of_length_eq_add_one hn') := by
        rw [List.getLast_eq_getElem]; simp [hn']
      refine hnw (List.ne_nil_of_length_eq_add_one hn') ?_
      rw [← hlast]
      show hs[n'].1 = pc
      rw [show (E213 m st.data n' (Host.addrOf (k + 239)).toBitVec).regs .rdi = reg st.data .rdi from rfl] at this
      omega
    refine walk_then hp w213 hwf (by walk_ret) hP.pc' hm
      ⟨fun st1 hh1 => ?_, fun st1 hh1 => ?_, fun st1 hh1 => ?_, fun st1 hh1 => ?_, fun st1 hh1 => ?_, trivial⟩
    · exact .done _ (a264_of hP hnw hwf hld a0 hh1.1 hh1.2.2)
    · exact .done _ (a264_of hP hnw hwf hld a1 hh1.1 hh1.2.2)
    · exact .done _ (a264_of hP hnw hwf hld a2 hh1.1 hh1.2.2)
    · exact (pcR hh1.1 hh1.2.1.2.1).elim
    · exact (pcR hh1.1 hh1.2.1.2.1).elim

end

end

end X86.Pilot.FvPH
