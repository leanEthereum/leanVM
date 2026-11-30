module

public import X86.Pilot.BSNzRest2

/-!
# `deferred::bytecode_sums`: to the blocks loop

What the cuts hold through a step leaving data memory as it was (`NBlk.same`, `Slots.same`, `AccB.same`); the walk
`w110` (the accumulator's pointer and length from its `Vec`): to `L113` at block 0 (`nz110`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [AllocModel]

theorem Slots.same {m : MachineData} {w bb : BitVec 64} {sp : Nat → BitVec 64} {d d' : DataMem} {lo : Nat}
    (h : Slots m w bb sp d lo) (hw : ∀ a, word d' a = word d a) (hk : Kept d d') (hl : ∀ q, live d' q = live d q) :
    Slots m w bb sp d' lo :=
  ⟨fun b h1 h2 => (hw _).trans (h.cap b h1 h2), fun b h1 h2 => (hw _).trans (h.ptr b h1 h2),
    fun b h1 h2 => (hw _).trans (h.len b h1 h2), fun b h1 h2 => (h.bk b h1 h2).keep hk (hl _),
    fun b h1 h2 t ht j hj => (hw _).trans (h.val b h1 h2 t ht j hj), h.ap, h.apW, h.apB⟩

theorem AccB.same {m : MachineData} {w bb : BitVec 64} {sp : Nat → BitVec 64} {a : BitVec 64} {d d' : DataMem}
    {lo : Nat} (h : AccB m w bb sp a d lo) (hk : Kept d d') (hl : ∀ q, live d' q = live d q) :
    AccB m w bb sp a d' lo :=
  ⟨h.bk.keep hk (hl _), h.apW, h.apB, h.apS, h.al⟩

theorem Wts.same {m : MachineData} {w : BitVec 64} {d d' : DataMem} (h : Wts m w d) (hw : ∀ a, word d' a = word d a)
    (hk : Kept d d') (hl : ∀ q, live d' q = live d q) : Wts m w d' :=
  ⟨⟨(hw _).trans h.hd.1, (hw _).trans h.hd.2.1, (hw _).trans h.hd.2.2⟩, h.bk.keep hk (hl _),
    fun i hi j hj => (hw _).trans (h.val i hi j hj)⟩

omit [AllocModel] in
theorem Hd.same {m : MachineData} {o c : Nat} {p : BitVec 64} {l : Nat} {d d' : DataMem} (h : Hd m o c p l d)
    (hw : ∀ a, word d' a = word d a) : Hd m o c p l d' :=
  ⟨(hw _).trans h.1, (hw _).trans h.2.1, (hw _).trans h.2.2⟩

variable [XHost]

/-- **To the blocks loop**: `L113` at block 0. -/
theorem nz110 {k D : Nat} : Nz110 k D := fun ⟨hp, _⟩ m hpre w bb sp a st h => by
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.nf.cf.kept
  have hz := hpre.nz h.nz
  have hnb : 0 < nB m := by have := hz.ps0; unfold nB nW; omega_only [this]
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.nf.rsp
  have hm : Match E S110 st.data := by match_with using [S110] [hrsp, h.r12, h.rbx] [hal]
  have hl : ∀ o, o + 8 ≤ 240 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq rfl (hBm.of_kept hk) ho
  ok_split w110_ok with c0kp c0bx c0sp c0r12 c0r14 c0r15 c0mem c0rg
  walk_open hp w110 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hww : writesWithin w110.S0 [] = true := by rw [writesWithin, c0mem]; rfl
  have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf hww).mono fun _ ⟨_, hp', _⟩ => absurd hp' List.not_mem_nil
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hwd : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun a => hf.word fun _ _ h => h
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre (hf.mono fun _ h => h.elim)
  refine .done _ ⟨hpc1, ⟨⟨(reg_of hm1 c0sp).trans (eval_ptr rfl 16),
    X86.Cfg.CallFrame.walk1 h.nf.cf hm1 hwf hww (r := 0) (sz := 240) rfl (ws_av m) rfl,
    (h.nf.fr.trans hf).mono fun q hq => hq.elim id False.elim, fun q hq => (hl1 q).trans (h.nf.lv q hq),
    (hwd _).trans h.nf.out⟩, h.nz, h.wts.same hwd hk1 hl1, h.bk.keep hk1 (hl1 _), h.ap, h.hd.same hwd,
    (hwd _).trans h.w72,
    (reg_all hm1 c0kp (by simp)).trans h.rbp,
    (reg_of hm1 c0r12).trans ((hl 32 (by decide)).trans h.hd.2.2),
    (reg_all hm1 c0kp (by simp)).trans h.r13,
    (reg_of hm1 c0r15).trans ((hl 24 (by decide)).trans h.hd.2.1),
    (reg_of hm1 c0bx).trans (eval_ptr rfl 96)⟩,
    hnb, h.sl.same hwd hk1 hl1, h.acc.same hk1 hl1, fun t ht j hj => (hwd _).trans (h.av t ht j hj), ?_⟩
  rw [reg_of hm1 c0r14, Nat.mul_zero, BitVec.add_zero]
  exact h.rbp

end

end X86.Pilot.BS
