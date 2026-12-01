module

public import X86.Pilot.TfBArith
public import X86.Pilot.TfBEntry
public import X86.Pilot.RustAllocKit

/-!
# `transform_block`: the machine at 65

From `At65` (walk `w22`'s leaf in the entry's environment): the registers and frame words as the model's numbers
(`St65`), and the fresh environments of path B's walks (`EF`: region 0 the stack from `Bm`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Transform_block_d4d1c2fa X86.Cfg

@[expose] public section

/-- A walk's environment on path B: region 0 the stack from `Bm`, the return address after the call at `i`. -/
def EF [XHostV] (k i : Nat) (m d : MachineData) : Env :=
  Env.ofMachine d [(Bm m, 216)] (fun _ => 0) (Host.addrOf (k + i)).toBitVec

section
variable [AllocModel] [XHostV]

theorem Pre.bm {m : MachineData} (hpre : Pre m) : Mapped m.dmem (Bm m) 216 ∧ NoWrap (Bm m) 216 ∧
    Apart (Bm m) 216 base size ∧ Apart (Bm m) 216 (blkOf m) (8 * lenOf m) ∧ Apart (Bm m) 216 (outOf m) (oN m) := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  exact hpre.win (b := Bm m) (k := 216) (by omega) (by unfold wN; omega)

theorem ef_wf {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (k i : Nat) : (EF k i m d).WF :=
  Env.wf_of ⟨⟨hpre.bm.1.of_kept hk, hpre.bm.2.1⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem ef_load {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) {k i o : Nat} (ho : o + 8 ≤ 216) :
    (EF k i m d).load 0 o 8 = X86.word d.dmem (Bm m + BitVec.ofNat 64 o) :=
  load_eq rfl (hpre.bm.1.of_kept hk) ho

omit [AllocModel] in
theorem ef_matchF {m d : MachineData} {k i : Nat} (hsp : rspOf d = Bm m + 40#64) : Match (EF k i m d) SF d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial

omit [AllocModel] [XHostV] in
theorem keeps_reg {S : SState} {qs : List Reg64} {q : Reg64} (h : keeps S qs = true) (hq : q ∈ qs) :
    S.reg q = some (.reg q) :=
  beq_iff_eq.mp (List.all_eq_true.mp h q hq)

omit [AllocModel] [XHostV] in
/-- A byte data memory at `d0` is not in a block fresh since. -/
theorem fresh_miss {d0 : DataMem} {v q : BitVec 64} {n : Nat} (hF : ∀ i < n, d0.get? (v + BitVec.ofNat 64 i) = none)
    (hq : (d0.get? q).isSome) : ¬InRange v n q := fun h => by
  have e : v + BitVec.ofNat 64 (q - v).toNat = q := by
    rw [ofNat_toNat64, BitVec.add_comm]; exact BitVec.sub_add_cancel q v
  have := hF _ h
  rw [e] at this
  rw [this] at hq
  exact absurd hq (by decide)

theorem rbm32 {m : MachineData} (hpre : Pre m) : Bm m + BitVec.ofNat 64 32 = R 144 m := by
  have g := hpre.geo
  have gs := g.sp
  have gws := g.ws
  exact bm_sub m 32 (by omega) (by omega)

/-- A frame byte at `o ≥ 32` is outside `__rust_alloc`'s window, the registry and a fresh block. -/
theorem frame_miss {m : MachineData} (hpre : Pre m) {v : BitVec 64} {n : Nat}
    (hF : ∀ i < n, m.dmem.get? (v + BitVec.ofNat 64 i) = none) {o i : Nat} (ho : 32 ≤ o) (hi : o + i < 216) :
    ¬(InRange v n (Bm m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange base size (Bm m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange (RustAllocKit.WR 144 m) (stack + 32) (Bm m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gws := g.ws
  have gt := g.top
  obtain ⟨rM, rN, rG, -, -⟩ := hpre.bm
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rintro (h | h | h)
  · exact fresh_miss hF (rM _ hi) h
  · exact not_inRange_of_apart rG rN base_nw hi h
  · have hw : (RustAllocKit.WR 144 m).toNat = (rspOf m).toNat - (stack + 176) := by
      unfold RustAllocKit.WR; exact toNat_below (by omega)
    unfold NoWrap at rN
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega

omit [XHostV] in
theorem frS_fr {m : MachineData} {q : BitVec 64} (h : FrS m q) : Fr m q := by
  rcases h with h | h | h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- The frame from 32 is in the stack window. -/
theorem w32in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : InRange (Bm m + BitVec.ofNat 64 32) 144 q) :
    FrS m q := by
  rcases fr32 hpre hq with h | h | h | h | h
  · exact absurd h (by
      have g := hpre.geo
      have gs := g.sp
      have gb := g.b
      have gws := g.ws
      have gt := g.top
      obtain ⟨-, rN, -, rB, -⟩ := hpre.bm
      have e : (Bm m + BitVec.ofNat 64 32).toNat = (Bm m).toNat + 32 :=
        toNat_add_ofNat _ _ (by unfold NoWrap at rN; omega)
      have hb := hpre.bNw
      unfold NoWrap at rN hb
      unfold Apart at rB
      rw [inRange_iff (by rw [e]; omega), e] at hq
      rw [inRange_iff hb]
      omega)
  · exact absurd h (by
      have g := hpre.geo
      have gs := g.sp
      have gb := g.b
      have gws := g.ws
      have gt := g.top
      obtain ⟨-, rN, -, -, rO⟩ := hpre.bm
      have e : (Bm m + BitVec.ofNat 64 32).toNat = (Bm m).toNat + 32 :=
        toNat_add_ofNat _ _ (by unfold NoWrap at rN; omega)
      have hb := hpre.oNw
      unfold NoWrap at rN hb
      unfold Apart at rO
      rw [inRange_iff (by rw [e]; omega), e] at hq
      rw [inRange_iff hb]
      omega)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- `__rust_alloc`'s window is in `Fr`. -/
theorem fr_wr {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (RustAllocKit.WR 144 m) (stack + 32) q) :
    FrS m q := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  have hw : (RustAllocKit.WR 144 m).toNat = (rspOf m).toNat - (stack + 176) := by
    unfold RustAllocKit.WR; exact toNat_below (by omega)
  exact .inl (inR_sub (hpre.wNw.mono (by unfold wN; omega)) (by unfold NoWrap; omega) (by omega) (by omega) h)

/-- The registry kept by a walk writing the frame only. -/
theorem live_frame {m d d' : MachineData} (hpre : Pre m) (hf : SameOutside d.dmem d'.dmem
    (InRange (Bm m + BitVec.ofNat 64 32) 144)) : live d'.dmem = live d.dmem := by
  obtain ⟨-, rN, rG, -, -⟩ := hpre.bm
  refine AllocModel.live_congr fun i hi => hf _ fun h => ?_
  have hb := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hb rN
  unfold Apart at rG
  have e : (Bm m + BitVec.ofNat 64 32).toNat = (Bm m).toNat + 32 := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e]; omega), e, toNat_add_ofNat _ _ (by omega)] at h
  omega

/-- The machine at 65, in the model's numbers. -/
structure St65 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 65)
  rsp : rspOf st.data = Bm m + 40#64
  rax : st.data.regs.get64 .rax = m.regs.get64 .rdx
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 0
  rbx : st.data.regs.get64 .rbx = outOf m
  rdi : st.data.regs.get64 .rdi = selfOf m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (subOf m)
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .rdx
  r14 : st.data.regs.get64 .r14 = blkOf m
  r15 : st.data.regs.get64 .r15 = m.regs.get64 .r9
  cf : CallFrame m (Bm m) (ws m) st.data
  fw : WordsAt st.data.dmem (Bm m) (fwA m)
  f : SameOutside m.dmem st.data.dmem (InRange (Bm m + BitVec.ofNat 64 32) 144)

theorem r8_eq {m : MachineData} (hpre : Pre m) : m.regs.get64 .r8 = BitVec.ofNat 64 (2 ^ rOf m) :=
  BitVec.eq_of_toNat_eq ((hpre.ol : (m.regs.get64 .r8).toNat = _).trans
    (toN (Nat.pow_lt_pow_right (by omega) (by have := hpre.rLt; omega))).symm)

/-- **The machine at 65.** -/
theorem at65 {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : At65 k m st) : St65 k m st := by
  obtain ⟨rM, rN, -, -, -⟩ := hpre.bm
  have hwf : (E0 k m).WF := Env.wf_of ⟨⟨rM, rN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm := hA.hm
  ok_split w22_1 with a1 a2 a3 a4 a5 a6 a7 a8 a9 asy aww arg
  have hrl := hpre.rLt
  have hdiv : BinOp.apply .udiv .W64 ((E0 k m).regs .rdx) ((E0 k m).regs .r9) = BitVec.ofNat 64 (2 ^ rOf m) := by
    rw [udivE]
    exact congrArg (BitVec.ofNat 64) hpre.rows2
  have hg : gS.eval (E0 k m) = BitVec.ofNat 64 (gOf m) := gS_eval _ (by omega) hdiv
  have hsub := hpre.sub
  have hld : ∀ o, o + 8 ≤ 216 → (Sym.load 0 o 8).eval (E0 k m) = X86.word m.dmem (Bm m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl rM ho
  have hW := words_walk hm hwf (r := 0) (sz := 216) (by rw [arg]; rfl) rfl asy
  simp only [List.map] at hW
  obtain ⟨h48, hW⟩ := wuncons hW
  obtain ⟨h56, hW⟩ := wuncons hW
  obtain ⟨h64, hW⟩ := wuncons hW
  obtain ⟨h72, hW⟩ := wuncons hW
  obtain ⟨h80, hW⟩ := wuncons hW
  obtain ⟨h88, hW⟩ := wuncons hW
  obtain ⟨h104, hW⟩ := wuncons hW
  obtain ⟨h120, hW⟩ := wuncons hW
  obtain ⟨h128, hW⟩ := wuncons hW
  obtain ⟨h136, hW⟩ := wuncons hW
  obtain ⟨h144, hW⟩ := wuncons hW
  obtain ⟨h152, hW⟩ := wuncons hW
  obtain ⟨h160, hW⟩ := wuncons hW
  obtain ⟨h168, hW⟩ := wuncons hW
  obtain ⟨h176, hW⟩ := wuncons hW
  obtain ⟨h184, hW⟩ := wuncons hW
  obtain ⟨h192, hW⟩ := wuncons hW
  obtain ⟨h200, hW⟩ := wuncons hW
  obtain ⟨h208, -⟩ := wuncons hW
  refine ⟨hA.pc, (hm.regs _ _ a5).trans (eval_ptr rfl 40), hm.regs _ _ a1, hm.regs _ _ a3, hm.regs _ _ a2,
    hm.regs _ _ a4, ?_, hm.regs _ _ a7, hm.regs _ _ a8, hm.regs _ _ a9, ⟨?_, hm.df, hm.kept hwf⟩, ?_,
    hm.sameOutside_range hwf aww (r := 0) (sz := 216) (lo := 32) (hi := 176) rfl (rN.mono (by omega)) (by decide)⟩
  · rw [hm.regs _ _ a6]
    show BinOp.apply .shr .W64 (m.regs.get64 .rdx) (gS.eval (E0 k m)) = _
    rw [hg, shrE _ (by have := gle3 m; omega)]
    exact congrArg (BitVec.ofNat 64) hsub.1
  · refine wcons h128 (wcons h136 (wcons h144 (wcons h152 (wcons h160 (wcons h168 ?_)))))
    refine wcons (h176.trans ((hld 176 (by omega)).trans (by rw [bm_add m 0 176 rfl, BitVec.add_zero])))
      (wcons (h184.trans ((hld 184 (by omega)).trans (by rw [bm_add m 8 184 rfl]))) ?_)
    refine wcons (h192.trans ((hld 192 (by omega)).trans (by rw [bm_add m 16 192 rfl]; rfl)))
      (wcons (h200.trans ((hld 200 (by omega)).trans (by rw [bm_add m 24 200 rfl]; rfl)))
      (wcons (h208.trans ((hld 208 (by omega)).trans (by rw [bm_add m 32 208 rfl]; rfl))) wnil))
  · refine wcons (h48.trans hdiv) (wcons (h56.trans ((hld 192 (by omega)).trans (by rw [bm_add m 16 192 rfl]; rfl)))
      (wcons (h64.trans ((hld 184 (by omega)).trans ?_)) (wcons (h72.trans (r8_eq hpre)) (wcons h80
      (wcons (h88.trans hg) (wcons (h104.trans ((hld 208 (by omega)).trans (by rw [bm_add m 32 208 rfl]; rfl)))
      (wcons (h120.trans ((hld 200 (by omega)).trans (by rw [bm_add m 24 200 rfl]; rfl))) wnil)))))))
    rw [bm_add m 8 184 rfl]
    exact (ofNat_toNat64 _).symm

end

end

end X86.Pilot.TfB
