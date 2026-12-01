module

public import X86.Pilot.AHxAlG2

/-!
# `cpu::execute::alloc`: `grow_to(nf)`

`L37 m e`: what holds at the memory `e` after `grow_to` (`GS`, `next_free = nf`, the powers past `nf` and the model's,
the maps' lengths, `XC`). `H37`: the point 37 with its registers and frame. `extPre`: `extend`'s precondition at its
call. `crsM_len`: the coarse map grows by at most one entry a turn. `idxKeep`: `extend` keeps the index map's header.
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

theorem crsM_len (s : GPowX.St) (p : Nat → BitVec 64) (a : Nat) :
    ∀ i, (GPowX.crsM s p a i).2.2 ≤ s.2.2 + i
  | 0 => Nat.le_refl _
  | i + 1 => by
    have ih := crsM_len s p a i
    unfold GPowX.crsM
    split
    · have := GPowX.lenOut_le (GPowX.crsM s p a i).1 (GPowX.crsM s p a i).2.1 (GPowX.crsM s p a i).2.2
        (GPowX.powM p a (a + i))
      show GetOrInsert.lenOut _ _ _ _ ≤ _
      omega
    · omega

variable [AllocModel]

/-- What holds at the memory `e` after `grow_to(nf)`: see the module doc. -/
structure L37 (m : MachineData) (e : DataMem) : Prop where
  gs : GS m e
  nf : wordN e (pOf m) 4 = BitVec.ofNat 64 (nfA m)
  len : nfA m < lenW e (gOf m)
  pw : ∀ j ≤ nfA m, GPowX.pw e (gOf m) j = GPowX.powM (GPowX.pw m.dmem (gOf m)) (lenW m.dmem (gOf m)) j
  cl : GPowX.mL e (gOf m + BitVec.ofNat 64 56) < 2 ^ 36
  il : GPowX.mL e (gOf m + BitVec.ofNat 64 24) < 2 ^ 37
  hist : ∃ d1 e1 : MachineData, XC m d1 e1 ∧ e1.dmem = e
  nfle : nfA m ≤ 2 ^ 28
  clt : clA m < 2 ^ 28

section
variable [XHostV]

/-- The point 37: the registers, the caller's words, memory changed since `e` in the window only. -/
structure H37 (k : Nat) (m : MachineData) (e : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 37)
  rsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = MOf m
  rbp : reg st.data .rbp = reg m .rbp
  r12 : reg st.data .r12 = BitVec.ofNat 64 (bA m)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (nfA m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (clA m)
  r15 : reg st.data .r15 = gOf m
  ws : WordsAt st.data.dmem (R 112 m) (ws m)
  df : st.data.df = m.df
  so : SameOutside e st.data.dmem (WinN N m)
  kp : Kept e st.data.dmem

end

/-- **`extend`'s precondition** at a call from `alloc`'s frame with `GS` at its memory. -/
theorem extPre {m : MachineData} (hp : Pre m) {d : MachineData} (hs : GS m d.dmem) (hr : rspOf d = R 112 m)
    (hdi : reg d .rdi = gOf m) (hsi : reg d .rsi = BitVec.ofNat 64 (nfA m)) (hnf : nfA m ≤ 2 ^ 28)
    (hdf : d.df = false) (hcl : GPowX.mL d.dmem (gOf m + BitVec.ofNat 64 56) < 2 ^ 36) : GPowX.Pre d := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hp.mem
  have hNc : N = 4296 := rfl
  have hal := hp.mem.al
  have hwn := hp.mem.stk.wNw
  have eWE : (GPowX.WE d).toNat = (rspOf m).toNat - 112 - (stack + 280) := by
    unfold GPowX.WE; rw [hr, toNat_below (by rw [g2]; omega_only [g3, hNc]), g2]
  have wM : Mapped d.dmem (W N m) (stack + N + 8) := hs.mem.stk.wMap
  have hself : GPowX.selfOf d = gOf m := hdi
  refine ⟨?_, ?_, ?_, ?_, ?_, hdf, ?_, ?_, ?_, ?_⟩
  · rw [hr, g2]; omega_only [g3, hNc]
  · rw [hr, g2]; omega_only [hal, g3, hNc]
  · exact mapped_sub wM hwn (by rw [eWE, g1]; omega_only [g3, hNc]) (by rw [eWE, g1]; omega_only [g3, hNc])
  · unfold NoWrap; rw [eWE]; omega_only [g3, g4, g1, hNc]
  · exact apart_symm (LogBelow.apart_in (apart_symm hp.mem.stk.wG) (by rw [eWE, g1]; omega_only [g3, hNc])
      (by rw [eWE, g1]; omega_only [g3, hNc]))
  · rw [hself]; exact hs.gp
  · rw [hself]
    exact GPowN.awaySub hs.aw (by rw [eWE, g1]; omega_only [g3, hNc]) (by rw [eWE, g1]; omega_only [g3, hNc])
  · show (reg d .rsi).toNat < 2 ^ 30
    rw [hsi, BitVec.toNat_ofNat]; omega
  · rw [hself]; exact hcl

/-- `extend` keeps the index map's header. -/
theorem idxKeep {d0 d : DataMem} {s W : BitVec 64} {nW : Nat} (gp : GPowX.GPowOk d0 s) (hW : Apart s 88 W nW)
    (hwn : NoWrap W nW) (hg : GPowX.Gl d0 s W nW d) {o : Nat} (ho : o + 8 ≤ 32) :
    word d (s + BitVec.ofNat 64 24 + BitVec.ofNat 64 o) = word d0 (s + BitVec.ofNat 64 24 + BitVec.ofNat 64 o) := by
  have sn := gp.sNw
  have sn' : s.toNat + 88 ≤ 2 ^ 64 := sn
  have m88 := GPowN.gpM88 gp
  refine hg.so.word fun i hi hx => ?_
  have hq : s + BitVec.ofNat 64 24 + BitVec.ofNat 64 o + BitVec.ofNat 64 i = s + BitVec.ofNat 64 (24 + o + i) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  rw [hq] at hx
  have e1 : (s + BitVec.ofNat 64 (24 + o + i)).toNat = s.toNat + 24 + o + i := by
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  rcases hx with hx | hx | hx | hx | hx | hx
  · rw [X86.Sym.inRange_iff (by omega), e1] at hx; omega
  · rw [X86.Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), e1,
      toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · rcases hx with hx | hx
    · exact not_inRange_of_apart gp.pS.symm sn gp.pNw (by omega) hx
    · by_cases hn : GPowX.mN d0 (s + BitVec.ofNat 64 56) = 0
      · rw [hn] at hx; unfold InRange at hx; omega
      · exact not_inRange_of_apart (gp.cS hn).symm sn (gp.crs.tbl hn).2.1 (by omega) hx
  · exact not_inRange_of_apart gp.sG sn base_nw (by omega) hx
  · exact not_inRange_of_apart hW sn hwn (by omega) hx
  · have := m88 (24 + o + i) (by omega)
    rw [hx] at this
    exact absurd this (by decide)

end

end X86.Pilot.AHxAl
