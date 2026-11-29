module

public import X86.Pilot.PairSteps2

/-!
# `keccak_gkr::table::Summand::pair`: a lane's head

From the lane loop's head, the two calls of `along` (`b` and `c`) and the turn loop's first head (`lane`).
-/

namespace X86.Pilot.PairSteps3

open X86.Sym X86.Code.F.Pair X86.Pilot.PairWalks X86.Pilot.PairModel X86.Pilot.PairInv X86.Pilot.PairSteps
open X86.Pilot.PairSteps2 (inL)
open X86.Pilot.Along (along)

@[expose] public section

section
variable [Host]

theorem alPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = G m + BitVec.ofNat 64 56) {j : Nat} (hj : j < 3) (hsi : d.regs.get64 .rsi = BitVec.ofNat 64 j) :
    Along.Pre d := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hsi, lt64 (by omega)]; omega
  · rw [hsp]; exact (mapP hpre hk (by decide) (by decide)).1
  · rw [hsp]; exact (mapP hpre hk (by decide) (by decide)).2

omit [Host] in
theorem add1 (l : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 l) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (l + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]

/-- The lane's first walk and call: `along(64 l, 1)`, the next lane's index at 88. -/
theorem laneB {kk : Nat} (hp : Placed code kk) (hal : Spec (Labels.label alL) Along.Pre Along.Post) {m : MachineData}
    (hpre : Pre m) {l : Nat} (st : MachineState) (hO : OH kk m l st) :
    Eventually (step1 Host.exe) (fun st2 => st2.pc = Host.addrOf (kk + 50) ∧ Fix m st2 ∧
      rspOf st2.data = G m + BitVec.ofNat 64 64 ∧ st2.data.regs.get64 .rax = BitVec.ofNat 64 (along (64 * l) 1) ∧
      st2.data.regs.get64 .rbx = BitVec.ofNat 64 (64 * l) ∧ st2.data.regs.get64 .r14 = m.regs.get64 .r8 ∧
      st2.data.regs.get64 .r15 = highP m ∧ word st2.data.dmem (G m + BitVec.ofNat 64 88) = BitVec.ofNat 64 (l + 1) ∧
      AccD m st2.data.dmem (8 * l)) st := by
  have hlt := hO.lt
  have hkd := hO.fix.kept
  obtain ⟨hwf, hld⟩ := envO hpre hkd (Host.addrOf (kk + 50)).toBitVec
  have hm := matchO hpre hO.rsp (Host.addrOf (kk + 50)).toBitVec
  ok_split wO_ok with di si bx sp kr l88 ww rg
  refine walk_then hp wO hwf (by walk_ret) hO.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf ww (r := 0) (b := G m) (sz := 2304) rfl (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hkd.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, (q == .rbx) = false → st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq hb =>
    hm1.regs q (.reg q) (by
      have := List.all_eq_true.mp kr q hq
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      exact this.resolve_left (by rw [hb]; decide))
  have hsh : st1.data.regs.get64 .rbx = BitVec.ofNat 64 (64 * l) := by
    rw [hm1.regs .rbx _ bx]
    show BinOp.apply .shl .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 6) = _
    rw [hO.rax, shl6, lt64 (by omega)]
  have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (64 * l) := by
    rw [hm1.regs .rdi _ di]
    show BinOp.apply .shl .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 6) = _
    rw [hO.rax, shl6, lt64 (by omega)]
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 56 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 56)
  refine call_leaf hpc1 hal (alPre hpre hk1 hsp1 (j := 1) (by decide) (hm1.regs .rsi _ si)) fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hax, hd, hsv⟩ := hQ
  have hf : SameOutside st.data.dmem st2.data.dmem
      (fun q => ∃ p ∈ [(0, 56, 64), (0, 88, 96)], (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) := by
    rw [hd]; exact hf1
  have hk2 : Kept st.data.dmem st2.data.dmem := by rw [hd]; exact hm1.kept hwf
  refine .done _ ⟨hpc2,
      fix_walk hpre hO.fix hf (by decide) ((hsv.1 .rbp rfl).trans (hkq .rbp (by simp [keepR]) (by decide)))
    (hsv.2.2.trans hm1.df) hk2, by rw [hsp2, hsp1, BitVec.add_assoc]; rfl, ?_, (hsv.1 .rbx rfl).trans hsh,
    (hsv.1 .r14 rfl).trans ((hkq .r14 (by simp [keepR]) (by decide)).trans hO.r14),
    (hsv.1 .r15 rfl).trans ((hkq .r15 (by simp [keepR]) (by decide)).trans hO.r15), ?_,
    accKeep hpre hf (fun p hp => outLim (o := 992) (n := 512) (by decide) hp) hO.acc⟩
  · rw [hax, hdi, lt64 (by omega), hm1.regs .rsi _ si]
    rfl
  · rw [hd, hm1.word hwf (r := 0) (sz := 2304) (by rw [rg]; rfl) rfl (o := 88) (by decide), l88]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
    rw [hO.rax, add1]

/-- The lane's second walk and call: `along(64 l, 2)`, then the turn loop's first head. -/
theorem lane {kk : Nat} (hp : Placed code kk) (hal : Spec (Labels.label alL) Along.Pre Along.Post) {m : MachineData}
    (hpre : Pre m) {l : Nat} (st : MachineState) (hO : OH kk m l st) :
    Eventually (step1 Host.exe) (MH kk m (8 * l)) st := by
  have hlt := hO.lt
  refine Eventually.bind (laneB hp hal hpre st hO) fun st ⟨hpc, hF, hsp, hax, hbx, h14, h15, h88, hacc⟩ => ?_
  have hkd := hF.kept
  obtain ⟨hwf, hld⟩ := envO hpre hkd (Host.addrOf (kk + 55)).toBitVec
  have hm := matchO hpre hsp (Host.addrOf (kk + 55)).toBitVec
  ok_split wA_ok with di si sp kr l152 l160 ww rg
  refine walk_then hp wA hwf (by walk_ret) hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf ww (r := 0) (b := G m) (sz := 2304) rfl (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hkd.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kr q hq))
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 56 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 56)
  refine call_leaf hpc1 hal (alPre hpre hk1 hsp1 (j := 2) (by decide) (hm1.regs .rsi _ si)) fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hax2, hd2, hsv2⟩ := hQ
  have hF2 : Fix m st2 := fix_walk hpre hF (by rw [hd2]; exact hf1) (by decide)
    ((hsv2.1 .rbp rfl).trans (hkq .rbp (by simp [keepR]))) (hsv2.2.2.trans hm1.df) (by rw [hd2]; exact hm1.kept hwf)
  have hsp2' : rspOf st2.data = G m + BitVec.ofNat 64 64 := by rw [hsp2, hsp1, BitVec.add_assoc]; rfl
  have hw1 : ∀ o, o + 8 ≤ 2304 → word st2.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym wA.S0.mem 0 o 8).eval (Env.ofMachine st.data [(G m,
          2304)] (fun _ => 0) (Host.addrOf (kk + 55)).toBitVec) :=
    fun o ho => by rw [hd2]; exact hm1.word hwf (r := 0) (sz := 2304) (by rw [rg]; rfl) rfl ho
  obtain ⟨hwf2, hld2⟩ := envO hpre hF2.kept (Host.addrOf (kk + 60)).toBitVec
  have hm2 := matchO hpre hsp2' (Host.addrOf (kk + 60)).toBitVec
  ok_split wQ_ok with sp3 r8 r9 r10 kr3 l144 ww3 rg3
  refine walk_then hp wQ hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hf3 := frR hm3 hwf2 ww3 (r := 0) (b := G m) (sz := 2304) rfl (by decide)
  have hkq3 : ∀ q ∈ keepR, st3.data.regs.get64 q = st2.data.regs.get64 q := fun q hq =>
    hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kr3 q hq))
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
  have hl3 : ∀ o, o + 8 ≤ 2400 → (o + 8 ≤ 144 ∨ 152 ≤ o) →
      word st3.data.dmem (G m + BitVec.ofNat 64 o) = word st2.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho h =>
    keepG hpre hf3 ho fun p hp => by have := inL (lo := 144) (hi := 152) (by decide) hp; omega
  have hl2 : ∀ o, o + 8 ≤ 2400 → (o + 8 ≤ 56 ∨ 64 ≤ o) → (o + 8 ≤ 152 ∨ 168 ≤ o) →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho h h' =>
    keepG hpre (by rw [hd2]; exact hf1) ho fun p hp => by
      have := outLim (o := o) (n := 8) (lim := [(0, 56, 64), (0, 152, 168)]) (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
        omega) hp
      omega
  have h8 : 8 * l % 8 = 0 := by omega
  have h8' : 8 * l / 8 = l := by omega
  refine ⟨hpc3, by omega, fix_walk hpre hF2 hf3 (by decide) (hkq3 .rbp (by simp [keepR])) hm3.df hk3,
    (hm3.regs .rsp _ sp3).trans (eval_ptr rfl 64), (hm3.regs .r8 _ r8).trans (eval_ptr rfl 1632), ?_, ?_,
    (hkq3 .r14 (by simp [keepR])).trans ((hsv2.1 .r14 rfl).trans ((hkq .r14 (by simp [keepR])).trans h14)),
    (hkq3 .r15 (by simp [keepR])).trans ((hsv2.1 .r15 rfl).trans ((hkq .r15 (by simp [keepR])).trans h15)), ?_, ?_,
        ?_, ?_, ?_⟩
  · rw [hm3.regs .r9 _ r9, h8]; rfl
  · rw [hm3.regs .r10 _ r10, h8]; rfl
  · rw [hl3 88 (by decide) (by decide), hl2 88 (by decide) (by decide) (by decide), h88, h8']
  · rw [hl3 160 (by decide) (by decide), hw1 160 (by decide), l160, h8']
    exact hbx
  · rw [hl3 152 (by decide) (by decide), hw1 152 (by decide), l152, h8']
    exact hax
  · rw [hm3.word hwf2 (r := 0) (sz := 2304) (by rw [rg3]; rfl) rfl (o := 144) (by decide), l144, h8']
    show st2.data.regs.get64 .rax = _
    rw [hax2, hm1.regs .rdi _ di, hm1.regs .rsi _ si]
    show BitVec.ofNat 64 (along (st.data.regs.get64 .rbx).toNat (BitVec.ofNat 64 2).toNat) = _
    rw [hbx, lt64 (by omega)]
    rfl
  · exact accKeep hpre hf3 (fun p hp => outLim (o := 992) (n := 512) (by decide) hp)
      (accKeep hpre (by rw [hd2]; exact hf1) (fun p hp => outLim (o := 992) (n := 512) (by decide) hp) hacc)

end

end

end X86.Pilot.PairSteps3
