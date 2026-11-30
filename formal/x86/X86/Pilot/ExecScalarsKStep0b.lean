module

public import X86.Pilot.ExecScalarsKStep0
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm's address loop

`k0`: from the arm, the walk of `OutCells`' byte (`wK0`, `wK1`, `wK2`), its 28, 30 or 52 bound checks refuted by the
cells' bounds the model's success gives, then `post_wK`.
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsHeadStep X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsKW
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost] {S : Sem}

theorem k0 (GR : GRep S) {kk : Nat} (hp : Placed code kk) (hrd : ReadSpec) {m : MachineData} {s : StW S.G}
    {st : MachineState} {k : KOp} {r : ArmR S} (hop : (ctx m).op s.pc = .keccak k) (hA : ArmAt GR kk m s st)
    (hok : opStep S (ctx m) s.pc s.fp s.mem s.g (.keccak k) = .ok r) : Eventually stepX (KR GR kk m s k 0) st := by
  have bd := hA.bd
  have hs := bd.stk
  have hj := hA.jt
  obtain ⟨hk, hoc, hio, hoo⟩ := op_k bd.prog hA.lt hop
  obtain ⟨hall, hrok, -⟩ := keccak_ok hok
  have hpc : st.pc = Host.addrOf (kk + 540) := by rw [hA.pc, hop]; rfl
  have p0 := f8_map hs bd
  have mS : Mapped m.dmem swT 3 := swBytes_length ▸ F64Inv.mapped_of_bytes hj.swAt
  have mK : Mapped m.dmem kcT 416 := kcBytes_length ▸ F64Inv.mapped_of_bytes hj.kcAt
  have aS := ExecScalarsFetch.agree_m bd mS hj.swNw hj.swW hj.swG
  have aK := ExecScalarsFetch.agree_m bd mK hj.kcNw hj.kcW hj.kcG
  have p1 : Mapped st.data.dmem swT 3 ∧ NoWrap swT 3 := ⟨ExecScalarsLiveKit.Agree.mapped aS mS, hj.swNw⟩
  have p2 : Mapped st.data.dmem kcT 416 ∧ NoWrap kcT 416 := ⟨ExecScalarsLiveKit.Agree.mapped aK mK, hj.kcNw⟩
  have e3 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have a01 : Apart (F8 m) 1752 swT 3 :=
    ExecScalarsFetch.apart_sub (apart_symm hj.swW) (by omega_only [e3, e2, hsp, hc])
      (by unfold nWn; omega_only [e3, e2, hsp, hc]) (Nat.le_refl _) (Nat.le_refl _)
  have a02 : Apart (F8 m) 1752 kcT 416 :=
    ExecScalarsFetch.apart_sub (apart_symm hj.kcW) (by omega_only [e3, e2, hsp, hc])
      (by unfold nWn; omega_only [e3, e2, hsp, hc]) (Nat.le_refl _) (Nat.le_refl _)
  have hwf : (EK st m kk).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨p0, p1, p2, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
      exact ⟨⟨a01, a02⟩, hj.swKc⟩
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 k.oc := by
    rw [show st.data.regs.get64 .r13 = _ from hA.r13, hk]
    exact (ofNat_tn _).symm
  have hm : ∀ b, k.oc = b → Match (EK st m kk) (SK b) st.data := fun b hb => by
    have h0 : Match (EK st m kk) (init [1752, 3, 416] [(.rsp, .ptr 0 8), (.r13, .lit b)] [(swL, 1), (kcL, 2)])
        st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hrsp8.trans (eval_ptr rfl 8).symm, hr13.trans (by rw [hb]; rfl),
        trivial⟩ ⟨rfl, rfl, trivial⟩ trivial trivial
    exact (h0.withKnownTable (r := 1) (fun i hi => (aS i (swBytes_length ▸ hi)).trans (hj.swAt i hi))
      swKnown_ok).withKnownTable (r := 2) (fun i hi => (aK i (kcBytes_length ▸ hi)).trans (hj.kcAt i hi)) kcKnown_ok
  have hoff := offs hA hk (rs := [(F8 m, 1752), (swT, 3), (kcT, 416)]) (v := fun _ => 0)
    (ret := (Host.addrOf (kk + 583)).toBitVec)
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 s.fp := hA.rbp
  have o0 : UnOp.apply .trunc .W32 (st.data.regs.get64 .rax) = BitVec.ofNat 64 (k.off 0) := hoff 0 (by decide)
  have o1 : UnOp.apply (.bytes 0 4) .W64 (st.data.regs.get64 .r12) = BitVec.ofNat 64 (k.off 1) := hoff 1 (by decide)
  have o2 : UnOp.apply (.bytes 4 4) .W64 (st.data.regs.get64 .r12) = BitVec.ofNat 64 (k.off 2) := hoff 2 (by decide)
  have o3 : UnOp.apply (.bytes 0 4) .W64 (st.data.regs.get64 .rcx) = BitVec.ofNat 64 (k.off 3) := hoff 3 (by decide)
  have o4 : UnOp.apply (.bytes 4 4) .W64 (st.data.regs.get64 .rcx) = BitVec.ofNat 64 (k.off 4) := hoff 4 (by decide)
  have o5 : UnOp.apply .trunc .W32 (st.data.regs.get64 .rsi) = BitVec.ofNat 64 (k.off 5) := hoff 5 (by decide)
  have o6 : UnOp.apply .trunc .W32 (st.data.regs.get64 .rdi) = BitVec.ofNat 64 (k.off 6) := hoff 6 (by decide)
  have o7 : UnOp.apply .trunc .W32 (st.data.regs.get64 .r8) = BitVec.ofNat 64 (k.off 7) := hoff 7 (by decide)
  have hW := written_ge k
  have a0 : s.fp + k.off 0 < 268435456 := (hall 0 (by omega)).1
  have a1 : s.fp + k.off 1 < 268435456 := (hall 1 (by omega)).1
  have a2 : s.fp + k.off 2 < 268435456 := (hall 2 (by omega)).1
  have a3 : s.fp + k.off 3 < 268435456 := (hall 3 (by omega)).1
  have a4 : s.fp + k.off 4 + 3 < 268435456 := (hall 7 (by omega)).2
  have a5 : s.fp + k.off 5 < 268435456 := (hall 8 (by omega)).1
  have a6 : s.fp + k.off 6 + 3 < 268435456 := (hall 12 (by omega)).2
  have hfp := hA.ok.fp
  rcases (show k.oc = 0 ∨ k.oc = 1 ∨ k.oc = 2 by omega) with hb | hb | hb
  · have a7 : s.fp + k.off 7 + 0 < 268435456 := (hall 13 (by omega)).2
    walk_open1 hp wK0 hwf hpc (hm 0 hb) [hrbp, o0, o1, o2, o3, o4, o5, o6, o7] [a0, a1, a2, a3, a4, a5, a6, a7, hfp]
      as st1 hm1 hc1 hpc1
    exact post_wK GR hrd hA hop hk hb ⟨hio, hoo, hoc⟩ hall hrok hwf hm1 wK_f.1 hpc1
  · have hW' : k.written = 15 := by unfold KOp.written KOp.outN; simp [hb]
    have a7 : s.fp + k.off 7 + 1 < 268435456 := (hall 14 (by omega)).2
    walk_open1 hp wK1 hwf hpc (hm 1 hb) [hrbp, o0, o1, o2, o3, o4, o5, o6, o7] [a0, a1, a2, a3, a4, a5, a6, a7, hfp]
      as st1 hm1 hc1 hpc1
    exact post_wK GR hrd hA hop hk hb ⟨hio, hoo, hoc⟩ hall hrok hwf hm1 wK_f.2.1 hpc1
  · have hW' : k.written = 26 := by unfold KOp.written KOp.outN; simp [hb]
    have a7 : s.fp + k.off 7 + 12 < 268435456 := (hall 25 (by omega)).2
    walk_open1 hp wK2 hwf hpc (hm 2 hb) [hrbp, o0, o1, o2, o3, o4, o5, o6, o7] [a0, a1, a2, a3, a4, a5, a6, a7, hfp]
      as st1 hm1 hc1 hpc1
    exact post_wK GR hrd hA hop hk hb ⟨hio, hoo, hoc⟩ hall hrok hwf hm1 wK_f.2.2 hpc1

end

end X86.Pilot.ExecScalarsK
