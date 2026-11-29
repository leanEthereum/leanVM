module

public import X86.Pilot.NC7Steps5
public import X86.Pilot.NC7Facts1

/-!
# `New_call_7`: a task's second `calloc`

From 74 (the state's block at RAX, kept in R15) to `calloc(102400, 1)` for `u`, back at 80 (`A80`).
-/

namespace X86.Pilot.NC7Steps6

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5
  X86.Pilot.NC7Facts1

@[expose] public section

variable [Host] [AllocModel]

/-- A frame byte past a range of the frame is not in it. -/
theorem notIn_fr {m : MachineData} (hpre : Pre m) {lo n o : Nat} (h1 : lo + n ≤ o) (h2 : o < 41720) :
    ¬InRange (G m + BitVec.ofNat 64 lo) n (G m + BitVec.ofNat 64 o) := by
  obtain ⟨-, hG, -⟩ := nums hpre
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- **After the second `calloc`** (80): `u`'s block at RAX, the state's in R15. -/
structure A80 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 80)
  lo : sOf m ≤ g
  hi : g < eOf m
  cf : CallFrame m (G m) (ws74 m g) st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rax : reg st.data .rax = uP
  rbx : reg st.data .rbx = BitVec.ofNat 64 (4096 * g)
  r12 : reg st.data .r12 = inW m 3
  r13 : reg st.data .r13 = inW m 0
  r14 : reg st.data .r14 = inW m 2
  r15 : reg st.data .r15 = sP
  done : ∀ g', sOf m ≤ g' → g' < g → Done m g' st.data.dmem
  frame : SameOutside m.dmem st.data.dmem (XT m g)
  keep : st.data.dmem.get? (G m + BitVec.ofNat 64 23) = some (keepB m)
  sB : Blk m st.data.dmem sP 102400
  sZ : ∀ i < 102400, st.data.dmem.get? (sP + BitVec.ofNat 64 i) = some 0
  sD : ∀ g', sOf m ≤ g' → g' < g →
    Apart sP 102400 (word st.data.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)
  uB : Blk m st.data.dmem uP 102400
  su : Apart sP 102400 uP 102400
  uD : ∀ g', sOf m ≤ g' → g' < g →
    Apart uP 102400 (word st.data.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)

/-- **74 to the second `calloc`**. -/
theorem t74 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP : BitVec 64}
    (st : MachineState) (hA : A74 k m g sP st)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost)) :
    Eventually (step1 Host.exe) (fun st => ∃ uP, A80 k m g sP uP st) st := by
  have hP := hpre.toPre
  have hcf := hA.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hne : reg st.data .rax ≠ 0 := by rw [hA.rax]; exact hA.sB.ne
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 80)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hA.rsp]
  ok_split yA1_1 with si di sp r15 k1 k2 ra ww rg
  walk_leaves hp yA1 hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  all_goals try (exfalso
                 have h0 := NC7Conds.zero_t hc1.1
                 simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at h0
                 exact hne (BitVec.eq_of_toNat_eq (y := 0) h0))
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
      (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m := by reg_auto []
  have hcf1 : CallFrame m (G m) (ws74 m g) st1.data := by cf_walk hcf hm1 hwf ww
  have hkm1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hws : InFrame (ws74 m g) := inFrame_of (by simp [ws74, wsG, wsE, wsX])
  have hdi : reg st1.data .rdi = BitVec.ofNat 64 102400 := by show st1.data.regs.get64 .rdi = _; reg_auto []
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 1 := by show st1.data.regs.get64 .rsi = _; reg_auto []
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 (reg_notG hP (by decide))
  have hsB1 : Blk m st1.data.dmem sP 102400 :=
    ⟨hA.sB.ne, hA.sB.nw, hA.sB.map.of_kept hk1, hA.sB.rg, hA.sB.fresh, (hl1 sP).trans hA.sB.lv⟩
  have hD1 : ∀ g', sOf m ≤ g' → g' < g → Done m g' st1.data.dmem := fun g' h1 h2 =>
    Done.keep hP hcf.kept (hA.done g' h1 h2) h1 (by have := hA.hi; omega) hf1
      (fun q h => .inl (fr_in0 hP h (by decide))) hk1 (hl1 _)
  refine calloc_step (env := E) hP hcf1 hws hpc1 hca hsp1 fun st2 hpc2 hsp2 hq hcf2 hf2 hcs =>
    .done _ ⟨reg st2.data .rax, ?_⟩
  obtain ⟨hB, -, hF, hL⟩ := calloc_blk hkm1 hq (n := 102400) (by rw [hdi, hsi]; rfl)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.1.2.2.2.1
  have hsu : sP ≠ reg st2.data .rax := fun he => by
    have h0 := hsB1.map 0 (by decide)
    rw [he, hF.2.1 0 (by decide)] at h0
    exact absurd h0 (by decide)
  have hne2 : ∀ g', sOf m ≤ g' → g' < g →
      word st1.data.dmem (slot m g' + BitVec.ofNat 64 8) ≠ reg st2.data .rax := fun g' h1 h2 he => by
    have h0 := (hD1 g' h1 h2).blk.map 0 (by have := len_pos hP; omega)
    rw [he, hF.2.1 0 (by decide)] at h0
    exact absurd h0 (by decide)
  have hw2 : ∀ g', sOf m ≤ g' → g' < g → word st2.data.dmem (slot m g' + BitVec.ofNat 64 8) =
      word st.data.dmem (slot m g' + BitVec.ofNat 64 8) := fun g' h1 h2 =>
    (slot_word hP hkm1 h1 (by have := hA.hi; omega) hf2 (fun q h => ax_out hP hsp1 h) (by decide)).trans
      (slot_word hP hcf.kept h1 (by have := hA.hi; omega) hf1 (fun q h => .inl (fr_in0 hP h (by decide)))
        (by decide))
  refine ⟨hpc2, hA.lo, hA.hi, hcf2, hsp2, rfl, ?_, ?_, ?_, ?_, ?_, fun g' h1 h2 => ?_, ?_, ?_,
    ⟨hsB1.ne, hsB1.nw, hsB1.map.of_kept hk2, hsB1.rg, hsB1.fresh, (hL sP hsu).trans hsB1.lv⟩, fun i hi => ?_,
    fun g' h1 h2 => ?_, hB, ?_, fun g' h1 h2 => ?_⟩
  · rw [show reg st2.data .rbx = reg st1.data .rbx from hcs .rbx rfl]
    show st1.data.regs.get64 .rbx = _
    reg_auto [hA.rbx]
  · rw [show reg st2.data .r12 = reg st1.data .r12 from hcs .r12 rfl]
    show st1.data.regs.get64 .r12 = _
    reg_auto [hA.r12]
  · rw [show reg st2.data .r13 = reg st1.data .r13 from hcs .r13 rfl]
    show st1.data.regs.get64 .r13 = _
    reg_auto [hA.r13]
  · rw [show reg st2.data .r14 = reg st1.data .r14 from hcs .r14 rfl]
    show st1.data.regs.get64 .r14 = _
    reg_auto [hA.r14]
  · rw [show reg st2.data .r15 = reg st1.data .r15 from hcs .r15 rfl]
    show st1.data.regs.get64 .r15 = _
    reg_auto [hA.rax]
  · exact Done.keep hP hkm1 (hD1 g' h1 h2) h1 (by have := hA.hi; omega) hf2 (fun q h => ax_out hP hsp1 h) hk2
      (hL _ (hne2 g' h1 h2))
  · refine (hA.frame.trans (hf1.trans hf2)).mono fun q h => ?_
    rcases h with h | h | h
    · exact h
    · exact .inl (fr_in0 hP h (by decide))
    · exact ax_xt hP hkm1 hsp1 h
  · rw [hf2 _ (frame_notAX hP hkm1 hsp1 (by decide)), hf1 _ (notIn_fr hP (by decide) (by decide))]
    exact hA.keep
  · rw [hf2 _ fun h => blk_out hP hsB1 hi (ax_out hP hsp1 h),
      hf1 _ fun h => blk_out hP hA.sB hi (.inl (fr_in0 hP h (by decide)))]
    exact hA.sZ i hi
  · rw [hw2 g' h1 h2]
    exact hA.sD g' h1 h2
  · exact (AllocZeroed.fresh_apart hF (by decide) hsB1.map (by decide) hsB1.nw).symm
  · rw [hw2 g' h1 h2, ← slot_word hP hcf.kept h1 (by have := hA.hi; omega) hf1
      (fun q h => .inl (fr_in0 hP h (by decide))) (by decide)]
    exact AllocZeroed.fresh_apart hF (by decide) (hD1 g' h1 h2).blk.map (by have := len_pos hP; omega)
      (hD1 g' h1 h2).blk.nw

end

end X86.Pilot.NC7Steps6
