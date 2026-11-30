module

public import X86.Pilot.EqTableSerialModel

/-!
# `multilinear::eq_table_serial`: the entry, `calloc(16 · 2^n, 1)`, the header and `eq[0] = 1`

The entry walk (the pushes, the size check) to `calloc`; its block zeroed, 16-byte aligned; then the header
`Vec { cap: 2^n, ptr, len: 2^n }` and `eq[0]`'s low word, and the return for `n = 0` or the first outer head.
-/

namespace X86.Pilot.EqTableSerial

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_eq_table_serial
open X86.Pilot.LayerMulAdd (tV tVal tV_val)
open X86.Pilot.VecLanes (G0 G1)
open X86.Pilot.FromElemUsize (zero_test word_zero)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The frame's place: mapped, not wrapping, apart from the registry, the output, `r` and the table. -/
theorem Pre.geo {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (R 48 m) 56 ∧ NoWrap (R 48 m) 56 ∧ Apart (R 48 m) 56 base size ∧
      Apart (R 48 m) 56 (outOf m) 24 ∧ Apart (R 48 m) 56 (rP m) (16 * nOf m) ∧ Apart (R 48 m) 56 T 16 := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn⟩ := hs.frame
  have hs0 := hs.sp
  have w0 := hs.wNw
  have oW := hpre.oW
  have rW := hpre.rW
  have tW := hpre.tW
  unfold NoWrap at w0
  unfold Apart at oW rW tW
  exact ⟨hRm, hRn, hs.frameG, by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega⟩

/-- The entry's environment: the frame. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(R 48 m, 56)] (fun _ => 0) (Host.addrOf (k + 25)).toBitVec

/-- After `calloc`: the frame, the output, `eq[0]`, the table. -/
abbrev EB (m d : MachineData) (q : BitVec 64) : Env :=
  Env.ofMachine d [(R 48 m, 56), (outOf m, 24), (q, 16), (T, 16)] (fun _ => 0) 0

/-- Where `calloc` returns: its block, the frame carried, the registers `wB` reads. -/
structure AtB (k : Nat) (m : MachineData) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 25)
  q0 : q ≠ 0
  rax : reg st.data .rax = q
  al : q.toNat % 16 = 0
  fresh : Fresh m.dmem st.data.dmem q (szOf m)
  zero : ∀ i < szOf m, st.data.dmem.get? (q + BitVec.ofNat 64 i) = some 0
  adds : Adds m.dmem st.data.dmem q (szOf m)
  frame : SameOutside m.dmem st.data.dmem (fun a => InRange q (szOf m) a ∨ InRange base size a ∨
    InRange (W 48 m) (stack + 48) a)
  cf : CallFrame m (R 48 m) (ws m) st.data
  rsp : rspOf st.data = R 48 m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = outOf m
  r14 : reg st.data .r14 = rP m
  rbx : reg st.data .rbx = reg m .rdx
  r12 : reg st.data .r12 = reg m .rdx
  cs : ∀ r ∈ [Reg64.rbp, .r13], reg st.data r = reg m r

/-- **`calloc`**: from the entry, the size check passes and `calloc(16 · 2^n, 1)` returns a zeroed block. -/
theorem toCalloc {k : Nat} (hp : Placed code k)
    (hcal : Spec (Labels.label "calloc") CallocPre (NonNull CallocPost)) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => ∃ q, AtB k m q st) ⟨m, Host.addrOf k⟩ := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG, aRo, aRr, aRt⟩ := hpre.geo
  have hs0 := hs.sp
  have hn58 := hpre.n58
  have hwf : (EA k m).WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (EA k m) SE m := match_ofMachine ⟨rfl, trivial⟩
    ⟨((eval_ptr rfl 48).trans (r_add 48 m)).symm, trivial⟩ trivial trivial trivial
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · ok_split wE_ok with e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 48 m) 48) := by
      have h := hm1.sameOutside_range hwf e14 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hRn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hsp1 : rspOf st1.data = R 48 m := (hm1.regs .rsp _ e3).trans (ptr0 rfl)
    have hW1 : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (R 48 m + BitVec.ofNat 64 o) =
        (loadSym wE.S0.mem 0 o 8).eval (EA k m) := fun o ho =>
      hm1.word hwf (r := 0) (sz := 56) (by rw [e15]; rfl) rfl ho
    have hcf1 : CallFrame m (R 48 m) (ws m) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df, hk1⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact (hW1 16 (by decide)).trans (by rw [e9]; rfl)
      · exact (hW1 24 (by decide)).trans (by rw [e10]; rfl)
      · exact (hW1 32 (by decide)).trans (by rw [e11]; rfl)
      · exact (hW1 40 (by decide)).trans (by rw [e12]; rfl)
      · refine (hW1 48 (by decide)).trans ?_
        rw [e13]
        show (EA k m).load 0 48 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl hRm (by decide), r_add]
    have hkS : kS.eval (EA k m) = reg m .rdx := kS_val _ hn58
    have hdi : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = szOf m := by
      rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ e1, show reg st1.data .rsi = _ from hm1.regs .rsi _ e2]
      show (BinOp.apply .shl .W64 (BitVec.ofNat 64 16) (kS.eval (EA k m))).toNat * (BitVec.ofNat 64 1).toNat = _
      have h2 := pow_lt hn58
      rw [hkS, ofNatTo (reg m .rdx), shlB _ (by unfold nOf at hn58; omega)]
      unfold szOf lenOf
      unfold nOf at h2 ⊢
      simp only [BitVec.toNat_ofNat]
      omega
    refine call_leaf (env := EA k m) (k := k) (i := 25) hpc1 hcal (mallocPre hs hsp1 hk1 hm1.df)
      fun st2 hpc2 hsp2 hq => .done _ ⟨reg st2.data .rax, ?_⟩
    obtain ⟨hp0, -, hF, hz, h16, hadd, hfr, hfr1, hsv⟩ := afterCalloc hs hsp1 hk1 hf1 hq
    rw [hdi] at hF hz hadd hfr hfr1
    have hcf2 : CallFrame m (R 48 m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
      have ho : 16 ≤ p.1 ∧ p.1 ≤ 48 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
      · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
      · revert hx
        rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
        unfold NoWrap at hRn
        range_omega
    have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
    refine ⟨hpc2, hp0, rfl, h16, hF, hz, hadd, hfr, hcf2, hsp2.trans (by rw [hsp1]),
      (hreg .r15 rfl).trans (hm1.regs .r15 _ e4), (hreg .r14 rfl).trans (hm1.regs .r14 _ e5),
      (hreg .rbx rfl).trans (hm1.regs .rbx _ e6), (hreg .r12 rfl).trans ((hm1.regs .r12 _ e7).trans hkS),
      fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hreg .rbp rfl).trans (hm1.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp e8 .rbp (by simp))))
    · exact (hreg .r13 rfl).trans (hm1.regs .r13 _ (beq_iff_eq.mp (List.all_eq_true.mp e8 .r13 (by simp))))
  · exfalso
    have h : okS.eval (EA k m) = false := hc.1
    rw [okS_true (E := EA k m) hn58] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.EqTableSerial
