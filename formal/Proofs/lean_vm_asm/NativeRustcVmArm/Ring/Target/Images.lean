module

public import NativeRustcVmArm.Ring.Target.Loop

namespace NativeRustcVmArm.Ring.Target

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVmArm.Vm.RingTarget

public section

variable [Host] {m0 m : MachineData} {k : Nat}

theorem step_store (hp : Placed code k) (h : P m0) {i : Nat} (hi : i < 64) (b : Inv m0 i m)
    (hv : NativeRustcVm.EWAt m.dmem (atF m0 1584) (img m0 i)) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k+b1Offset) ∧ i+1 < 64 ∧ Inv m0 (i+1) st.data) ∨
      (st.pc = Host.addrOf (k+b3Offset) ∧ EvalCtx m0 st.data)) ⟨m, Host.addrOf (k+b2Offset)⟩ := by
  let env := Env.ofMachine m [(atF m0 1584,24),(atF m0 (48+24*i),24)]
  have a0 := (h.argF b.fr (lo := 1584) (n := 24) (N := 0) (by native_decide) (by native_decide)).1
  have a1 := (h.argF b.fr (lo := 48+24*i) (n := 24) (N := 0) (by omega) (by native_decide)).1
  have hwf : env.WF := Env.wf_of ⟨a0, a1, trivial⟩ (List.pairwise_pair.mpr
    (apart_frame_range h (a := 1584) (n := 24) (b := 48+24*i) (k := 24) (by native_decide) (by omega) (.inr (by omega))))
  have hm : Match env storeS m :=
    match_ofMachine ⟨rfl, fun _ ↦ by rw [h.atF_nat (by native_decide)]; have := h.st.1; omega,
      rfl, fun he ↦ False.elim (by contradiction), trivial⟩
      (by
        rw [b.fr.sp]
        change fb m0 = fb m0 + 1584#64 + BitVec.ofInt 64 (-1584)
        rw [BitVec.add_assoc, show (1584#64 + BitVec.ofInt 64 (-1584)) = 0#64 by native_decide, BitVec.add_zero])
      trivial trivial trivial
      ⟨by simp [Sym.eval, BinOp.apply, Env.ofMachine_regs, b.x24, b.x23, NativeRustcVm.addr_add_add], trivial⟩
  refine exec_then (hb b2_in_code (by native_decide) hp) run_b2 hwf hm fun st hm' hpc ↦ ?_
  have wins {S : SState} (hm : S.mem = [⟨1,16,8,.load 0 16 8⟩,⟨1,8,8,.load 0 8 8⟩,
      ⟨1,0,8,.load 0 0 8⟩]) {q : BitVec 64} (hq : Written env S q) : InRange (atF m0 (48+24*i)) 24 q := by
    obtain ⟨w, hw, a, n, ha, h0, h1⟩ := hq
    have hw' : ∀ w ∈ ([⟨1,16,8,.load 0 16 8⟩,⟨1,8,8,.load 0 8 8⟩,⟨1,0,8,.load 0 0 8⟩] : List Write),
        w.r = 1 ∧ w.off+w.n ≤ 24 := by native_decide
    obtain ⟨hr, hh⟩ := hw' _ (hm ▸ hw)
    rw [hr] at ha
    change some (atF m0 (48+24*i),24) = some (a,n) at ha
    cases ha
    exact (Sym.inRange_iff a1.2).2 ⟨by omega,by omega⟩
  have hf : TFr m0 st.data := by
    refine b.fr.step (Match.sp_eq hm hm' rfl)
      (fun r hr ↦ by
        rcases (show r = .X27 ∨ r = .X28 by simpa [keep] using hr) with rfl | rfl <;> exact Match.reg_eq hm hm' rfl rfl)
      (hm'.kept hwf) (hm'.sameOutside hwf) (fun q hq ↦ .inl ?_) ?_
    · have hh := wins rfl hq
      rw [Sym.inRange_iff a1.2, h.atF_nat (by omega)] at hh
      rw [Sym.inRange_iff (base_noWrap h.hN), base_toNat h.hN]
      have he : 1712 ≤ ringTargetStack := by native_decide
      have hn := h.hN
      omega
    · intro a ha j hj hq
      have hs := slots_le a ha
      have hs' := slots_ge a ha
      have hh := wins rfl hq
      rw [NativeRustcVm.addr_add_add, Sym.inRange_iff a1.2, h.atF_nat (by omega), h.atF_nat (by omega)] at hh
      omega
  have hprefix : NativeRustcVm.EWsAt st.data.dmem (atF m0 48) ((imgs m0).toList.take i) := by
    refine NativeRustcVm.BytesAt.of_sameOutside b.pref (hm'.sameOutside hwf) fun j hj hq ↦ ?_
    rw [NativeRustcVm.length_ewsBytes, List.length_take, imgs_length] at hj
    have hh := wins rfl hq
    rw [NativeRustcVm.addr_add_add, Sym.inRange_iff a1.2, h.atF_nat (by omega), h.atF_nat (by omega)] at hh
    omega
  have he : NativeRustcVm.EWAt st.data.dmem (atF m0 (48+24*i)) (img m0 i) := by
    have cc := KeccakGkr.Match.ewAt_write3 hm' (r := 1) (o := 0) (pre := []) (ws := [])
      (v0 := .load 0 0 8) (v1 := .load 0 8 8) (v2 := .load 0 16 8) rfl (by simp)
      (b := atF m0 (48+24*i)) (sz := 24) rfl (by native_decide)
    have hl := KeccakGkr.load_ew (env := env) (r := 0) (o := 0) (by rw [NativeRustcVm.addr_add_zero]; exact hv)
    simpa [Sym.eval, hl.1, hl.2.1, hl.2.2] using cc
  have hh : i < (imgs m0).toList.length := by simpa only [imgs_length] using hi
  have happ : NativeRustcVm.EWsAt st.data.dmem (atF m0 48) ((imgs m0).toList.take (i+1)) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hh, imgs_get hh, Option.toList_some, NativeRustcVm.ewsAt_append_iff,
      NativeRustcVm.ewsAt_singleton_iff, List.length_take, imgs_length, Nat.min_eq_left (by omega : i ≤ 64)]
    refine ⟨hprefix, ?_⟩
    change NativeRustcVm.EWAt st.data.dmem (fb m0 + BitVec.ofNat 64 48 + BitVec.ofNat 64 (24*i)) _
    rwa [NativeRustcVm.addr_add_add]
  have e23 : (.bin .add .W64 (.reg .X23) (.lit 24) : Sym).eval env = BitVec.ofNat 64 (24*(i+1)) := by
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    rw [Nat.mul_succ, BitVec.ofNat_add]
    exact congrArg (· + BitVec.ofNat 64 24) b.x23
  have hcond : ((SBool.cmp .eq .W64 (.bin .add .W64 (.reg .X23) (.lit 24)) (.lit 1536)).not.eval env) =
      decide (i+1 < 64) := by
    simp only [SBool.eval, CmpOp.apply, Sym.low_W64, e23]
    change (!(BitVec.ofNat 64 (24*(i+1)) == BitVec.ofNat 64 1536)) = decide (i+1 < 64)
    by_cases hn : i+1 < 64
    · have hh : BitVec.ofNat 64 (24*(i+1)) ≠ BitVec.ofNat 64 1536 := by
        intro he
        have he' := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at he'
        change 24*(i+1) = 1536 at he'
        omega
      simp [hn, hh]
    · have he : i+1 = 64 := by omega
      simp [he]
  change st.pc = (if _ then Labels.label label_1 else Host.addrOf (k+b2Offset+b2.length)) at hpc
  rw [hcond] at hpc
  have e19 := (congrArg UInt64.toBitVec (Match.reg_eq hm hm' (r := .X19) (v := .reg .X19) rfl rfl)).trans b.x19
  have e20 := (congrArg UInt64.toBitVec (Match.reg_eq hm hm' (r := .X20) (v := .reg .X20) rfl rfl)).trans b.x20
  by_cases hn : i+1 < 64
  · have hlabel : Labels.label label_1 = Host.addrOf (k+b1Offset) := hp.label label_1_at
    have hpc' : st.pc = Host.addrOf (k+b1Offset) := by simpa [hn,hlabel] using hpc
    refine .done _ (.inl ⟨hpc',hn,hf,e19,e20,?_,?_,?_,?_,happ⟩)
    · rw [Match.reg_eq hm hm' rfl rfl]; exact b.x21
    · rw [Match.reg_eq hm hm' rfl rfl]; exact b.x22
    · exact (hm'.regs .X23 _ rfl).trans e23
    · rw [Match.reg_eq hm hm' rfl rfl]; exact b.x24
  · have hdone : i+1 = 64 := by omega
    simp [hn, Nat.add_assoc, b2_next] at hpc
    rw [hdone, List.take_of_length_le (by rw [imgs_length])] at happ
    exact .done _ (.inr ⟨hpc, hf, e19, e20, happ⟩)

theorem images (hp : Placed code k) (h : P m0)
    (hs : Spec (Labels.label Vm.RingPsi.entryLabel) RingPsiPre RingPsiPost)
    (hi : Inv m0 0 m) {R : MachineState → Prop}
    (cont : ∀ m', EvalCtx m0 m' → Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k+b3Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b1Offset)⟩ := by
  refine Eventually.bind (p := fun st ↦ st.pc = Host.addrOf (k+b3Offset) ∧ EvalCtx m0 st.data) ?_
    fun ⟨m,pc⟩ ⟨hpc,hc⟩ ↦ by cases hpc; exact cont m hc
  refine Sym.loop (I := fun n st ↦ ∃ j, n = 64-j ∧ j < 64 ∧ st.pc = Host.addrOf (k+b1Offset) ∧ Inv m0 j st.data)
    (fun n ⟨m,pc⟩ ⟨j,hn,hj,hpc,hI⟩ ↦ ?_) ⟨0,rfl,by native_decide,rfl,hi⟩
  simp only at hpc
  subst pc
  refine step_psi hp h hs hj hI fun m hI hv ↦ ?_
  refine (step_store hp h hj hI hv).mono fun st hs ↦ ?_
  rcases hs with ⟨hpc,hnext,hI⟩ | he
  · exact .inr ⟨64-(j+1),by omega,j+1,rfl,hnext,hpc,hI⟩
  · exact .inl he

end

end NativeRustcVmArm.Ring.Target
