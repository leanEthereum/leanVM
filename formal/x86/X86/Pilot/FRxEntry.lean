module

public import X86.Pilot.FoldReduceSpec

/-!
# `fold_reduce` with an exact frame: the entry

`FoldReduce.Post` keeps every byte outside the stack, the registry and what was not data memory. These files
(`FRx*`) re-prove `fold_reduce`'s chain (`FoldReduceEntry` to `FoldReduceSpec`) with the frame over the stack, the
registry and the buffer (`Fx`) until `free`, after which the buffer's bytes are again not data memory: every byte
outside the stack and the registry as it was, and the one registry entry gone the buffer's, which was not data
memory (`GFr.FRPost`). Here: `Fx`, and the entry to `__rust_alloc`'s return (`toA17x`, a copy of `toA17`).
-/

namespace X86.Pilot.FRx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks X86.Pilot.FoldReduce
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.Code.F.Stable_parallel_fold_reduce

@[expose] public section

section
variable [AllocModel] [XHost]

/-- The bytes a step may change: the stack, the registry, the buffer at `p`. -/
def Fx (D : Nat) (m : MachineData) (p q : BitVec 64) : Prop :=
  InRange (K D m) (Z D) q ∨ InRange base size q ∨ InRange p (16 * nb m) q

omit [XHost] in
/-- `Fx` within `Fr`: the buffer's bytes were not data memory. -/
theorem fx_fr {D : Nat} {m : MachineData} {d d' : DataMem} {p : BitVec 64} (hown : Fresh m.dmem d p (16 * nb m))
    (hf : SameOutside m.dmem d' (Fx D m p)) : SameOutside m.dmem d' (Fr D m) :=
  hf.mono fun _ hq ↦ hq.imp_right fun h ↦ h.imp_right fun h ↦ fresh_none hown h

/-- **The entry to `__rust_alloc`'s return**, with the frame over the stack, the registry and the buffer. -/
theorem toA17x {D k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre D m) :
    Eventually stepX (fun st ↦ At17 D k m st ∧ SameOutside m.dmem st.data.dmem (Fx D m (reg st.data .rax)))
      ⟨m, Host.addrOf k⟩ := by
  have hN := nums h
  have zR := hN.zR
  have r8 := hN.r8
  have kN := hN.kN
  have bN := hN.bN
  have nb128 := hN.nb128
  have n64 := hN.n64
  unfold Z at zR kN
  obtain ⟨b0m, b0n, b0g, -⟩ := reg0 h
  have b0nw := b0n
  unfold NoWrap at b0nw
  let E := Env.ofMachine m [(B0 m, 120)] (fun _ ↦ 0) (Host.addrOf (k + 17)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(b112 m).symm.trans (eval_ptr rfl 112).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with a_di a_bx a_si a_15 a_sp a_k a16 a24 a32 a_push a_ww a_rg
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  have hs := stk h
  have hsp3 : rspOf st3.data = R 112 m := (hm3.regs .rsp _ a_sp).trans ((ptr0 rfl).trans (r112 m).symm)
  have hk3 : Kept m.dmem st3.data.dmem := hm3.kept hwf
  have hww3 : SameOutside m.dmem st3.data.dmem (InRange (B0 m + BitVec.ofNat 64 0) (112 - 0)) :=
    hm3.sameOutside_range hwf a_ww (r := 0) (sz := 120) (lo := 0) (hi := 112) rfl (b0n.mono (by decide))
      (by decide)
  rw [BitVec.add_zero, Nat.sub_zero] at hww3
  have hf3 : SameOutside m.dmem st3.data.dmem (InRange (R 112 m) 112) := by rw [r112]; exact hww3
  have hal : RustAlloc.alignOf st3.data = 2 ^ (RustAlloc.alignOf st3.data).log2 := by
    unfold RustAlloc.alignOf
    rw [show reg st3.data .rsi = _ from hm3.regs .rsi _ a_si]
    show (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2
    decide +kernel
  have hpre1 := rustAllocPre hs hsp3 hk3 (hm3.df.trans rfl) hal
  have hbl : blS.eval E = BitVec.ofNat 64 (nb m) := blS_eval E
  have hsz : szS.eval E = BitVec.ofNat 64 (16 * nb m) := szS_eval E
  -- The frame's words at the call.
  have hW : ∀ o, o + 8 ≤ 120 → word st3.data.dmem (B0 m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval E :=
    fun o ho ↦ hm3.word hwf (r := 0) (sz := 120) (by rw [a_rg]; rfl) rfl ho
  have hpush : ∀ q o, (q, o) ∈ pushL → word st3.data.dmem (B0 m + BitVec.ofNat 64 o) = reg m q := fun q o hq ↦ by
    have e := beq_iff_eq.mp (List.all_eq_true.mp a_push (q, o) hq)
    have ho : o + 8 ≤ 120 := by
      simp only [pushL, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hq
      rcases hq with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    exact (hW o ho).trans (congrArg (Sym.eval E) e)
  have cf3 : CallFrame m (B0 m) (wsA m) st3.data := by
    refine ⟨fun w hw ↦ ?_, hm3.df, hk3⟩
    simp only [wsA, wsS, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW 16 (by decide)).trans (congrArg (Sym.eval E) a16)
    · exact (hW 24 (by decide)).trans (congrArg (Sym.eval E) a24)
    · exact (hW 32 (by decide)).trans ((congrArg (Sym.eval E) a32).trans hbl)
    · exact hpush .rbx 80 (by simp [pushL])
    · exact hpush .r12 88 (by simp [pushL])
    · exact hpush .r14 96 (by simp [pushL])
    · exact hpush .r15 104 (by simp [pushL])
    · have e := hww3.word (a := B0 m + BitVec.ofNat 64 112) fun i hi hx ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        have := inN (b0n.mono (by decide)) hx
        rw [toNat_add_ofNat _ _ (by omega)] at this
        omega
      exact e.trans (by rw [b112])
  refine call_leaf hpc3 hra hpre1 fun st4 hpc4 hsp4 hq ↦ .done _ ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hs hsp3 hk3 hf3 hq
  have hdi : (reg st3.data .rdi).toNat = 16 * nb m := by
    rw [show reg st3.data .rdi = _ from hm3.regs .rdi _ a_di, hsz, BitVec.toNat_ofNat]
    omega
  rw [hdi] at hF hadd hfr hfr1
  have hWR : (WR 112 m).toNat = (rspOf m).toNat - (stack + 32 + 112) := toNat_below (by omega)
  have cf4 : CallFrame m (B0 m) (wsA m) st4.data := cf3.call hsv hfr1 fun w hw j hj hx ↦ by
    have ho := wsA_le w hw
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (b0m _ (by omega)) hx
    · exact not_inRange_of_apart b0g b0n base_nw (by omega) hx
    · have hb : (B0 m + BitVec.ofNat 64 (w.1 + j)).toNat = (B0 m).toNat + (w.1 + j) :=
        toNat_add_ofNat _ _ (by omega)
      have := (inRange_iff (x := WR 112 m) (n := stack + 32) (by rw [hWR]; omega)).mp hx
      rw [hb, hWR] at this
      omega
  have hfx : SameOutside m.dmem st4.data.dmem (Fx D m (reg st4.data .rax)) := hfr.mono fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inr (.inr hq)
    · exact .inr (.inl hq)
    · refine .inl ?_
      have hw := h.wNw
      unfold NoWrap at hw
      have := (inRange_iff (hs.wNw.mono (by omega))).mp hq
      rw [hWR] at this
      refine (inRange_iff (x := K D m) (n := Z D) (by omega)).mpr ?_
      rw [kN]
      unfold Z at *
      omega
  refine ⟨⟨hpc4, ?_, hp0, ?_, ?_, cf4, hF, hadd.1, hadd.2, fx_fr hF hfx,
    (hsv.1 .rbp rfl).trans (keepR hm3 a_k (by simp)), (hsv.1 .r13 rfl).trans (keepR hm3 wA_r13 (by simp))⟩, hfx⟩
  · rw [hsp4, hsp3, r112]
  · exact (hsv.1 .r15 rfl).trans ((hm3.regs .r15 _ a_15).trans hbl)
  · exact (hsv.1 .rbx rfl).trans ((hm3.regs .rbx _ a_bx).trans hsz)

end

end

end X86.Pilot.FRx
