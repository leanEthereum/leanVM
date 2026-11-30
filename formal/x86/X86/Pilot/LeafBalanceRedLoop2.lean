module

public import X86.Pilot.LeafBalanceRedLoop1

/-!
# `prove_balance`: the reduce loop's XOR and copy back (1118 to 1132)

From `C1118`: the walk `wD` XORs the partial's copy (864) into the accumulator's (672) and steps R12 to the next
partial, then `memcpy(frame 160, frame 672, 192)`: the accumulator holds the first `b + 1` partials XORed (`N1132`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE eAt)

@[expose] public section

theorem parW_succ (d : DataMem) (p : BitVec 64) (b o : Nat) :
    parW d p (b + 1) o = parW d p b o ^^^ word d (p + BitVec.ofNat 64 (192 * b + o)) := by
  unfold parW
  rw [List.range_succ, List.foldl_append]
  rfl

section
variable [XHost] [AllocModel]

variable (k K : Nat)

/-- **The accumulator updated** (1132): the first `b + 1` partials XORed, R12 past partial `b`. -/
structure N1132 (m : MachineData) (sq : MachineState) (p : BitVec 64) (nb b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1132)
  lr : LR K m sq p nb b st
  r12 : reg st.data .r12 = p + BitVec.ofNat 64 (192 * (b + 1))
  acc : ∀ i < 24, word st.data.dmem (fa m (160 + 8 * i)) = parW sq.data.dmem p (b + 1) (8 * i)

variable {k K} {C : LeafBalanceModel.Callees} {I : In} {m : MachineData}

/-- **The XOR and the copy back** (1118 to 1132). -/
theorem cp1118 (hK : 64 ≤ K) {Kc Kg D : Nat} (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m)
    {sq : MachineState} (hbd0 : Body K m sq) {p : BitVec 64} {nb b : Nat} {st : MachineState}
    (h : C1118 k K m sq p nb b st) : Eventually stepX (N1132 k K m sq p nb b) st := by
  have hlr := h.lr
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM0, fN⟩ := frame_ok hpre (by omega) hbd0
  have fM := fM0.of_kept hlr.kept
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 1132)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hlr.rsp.trans (b0_add m).symm
  have hm : Match E LeafBalanceRedW.S0 st.data := by match_with using [LeafBalanceRedW.S0] [hrsp] [hal]
  ok_split LeafBalanceRedW.wD_ok with kp dx si di sp l24 ww rg r12 xo
  walk_open hp LeafBalanceRedW.wD hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32), (0, 704, 896)]) :=
    frR hm1 hwf ww (r := 0) rfl rfl
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hr1 : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg st1.data q = reg st.data q :=
    fun q hq => reg_all hm1 kp hq
  -- the XOR
  have hx : ∀ i < 24, word st1.data.dmem (fa m (672 + 8 * i)) =
      word st.data.dmem (fa m (672 + 8 * i)) ^^^ word st.data.dmem (fa m (864 + 8 * i)) := fun i hi => by
    have e := hm1.word hwf (r := 0) (sz := 2400) (o := 704 + 8 * i) (by rw [rg]; rfl) rfl (by omega_only [hi])
    rw [b0_off m (by omega), show 704 + 8 * i - 32 = 672 + 8 * i by omega_only [hi],
      beq_iff_eq.mp (List.all_eq_true.mp xo i (List.mem_range.mpr hi))] at e
    rw [e]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [load_eq (r := 0) rfl fM (by omega_only [hi]), load_eq (r := 0) rfl fM (by omega_only [hi]),
      b0_off m (by omega), b0_off m (by omega), show 704 + 8 * i - 32 = 672 + 8 * i by omega_only [hi],
      show 896 + 8 * i - 32 = 864 + 8 * i by omega_only [hi]]
  -- `memcpy(frame 160, frame 672, 192)`
  have hdst : Memcpy.dst st1.data = fa m 160 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di]
    exact hlr.r14
  have hsrc : Memcpy.src st1.data = fa m 672 := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 si]
    exact hlr.r15
  have hlen : Memcpy.len st1.data = 192 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 dx]; rfl
  have f160 := fa_toNat hpre (m := m) (o := 160) (by decide)
  have f672 := fa_toNat hpre (m := m) (o := 672) (by decide)
  have hk0 : Kept sq.data.dmem st1.data.dmem := hlr.kept.trans hk1
  obtain ⟨sM, sN⟩ := part_ok fM0 fN hk0 (b := fa m 672) (n := 192) (by omega) (by omega)
  obtain ⟨dM, -⟩ := part_ok fM0 fN hk0 (b := fa m 160) (n := 192) (by omega) (by omega)
  have hP := mcPre hpre hK hbd0 hk0 hs1 (a := 160) (by decide) hdst hsrc hlen sM sN
    (by omega) (by omega) (hm1.df.trans (hlr.df.trans (hbd0.df.trans hpre.stk.df)))
  refine call_leaf hpc1 hc.mc hP fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hf2, hk2, hcs2, hdf2, hw2⟩ := mcPost hpre hK hs1 hdst hsrc hlen sM dM hq
  have hrsp2 : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, b0_add]
  refine ⟨hpc2, hlr.mc hpre hK (by decide) hf1 hk1 hm1.df hr1 (by decide) hf2 hk2 hcs2 hdf2 hrsp2, ?_,
    fun i hi => ?_⟩
  · rw [hcs2 .r12 rfl]
    show st1.data.regs.get64 .r12 = _
    rw [reg_of hm1 r12]
    show BitVec.ofNat 64 192 + st.data.regs.get64 .r12 = _
    rw [show st.data.regs.get64 .r12 = _ from h.r12, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.mul_succ]
  · rw [hw2 _ (by omega_only [hi]), fa_add, hx i hi, h.cp i hi, h.pt i hi, parW_succ]

end

end

end X86.Pilot.LeafBalanceRound
