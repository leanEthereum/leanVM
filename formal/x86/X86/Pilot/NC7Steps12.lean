module

public import X86.Pilot.NC7Steps11
public import X86.Pilot.NC7Facts4

/-!
# `New_call_7`: the committed rows stored

150 (`K150`): the 64 rows to the state's column `sP + 4096 l + 8 w` (`col_store`), then the next block (121), the
next lane (111) or the inputs' end (238).
-/

namespace X86.Pilot.NC7Steps12

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps11 X86.Pilot.NC7Facts4

@[expose] public section

variable [Host] [AllocModel]

omit [Host] [AllocModel] in
/-- A lane's eight blocks loaded: the next lane's head. -/
theorem Loaded.next {m : MachineData} {g : Nat} {sP : BitVec 64} {l : Nat} {d : DataMem}
    (h : Loaded m g sP l 8 d) : Loaded m g sP (l + 1) 0 d := fun k hk => by
  rw [h k hk]
  have hiff : (k / 512 < l ∨ (k / 512 = l ∧ k % 8 < 8)) ↔ (k / 512 < l + 1 ∨ (k / 512 = l + 1 ∧ k % 8 < 0)) := by
    constructor <;> intro h' <;> omega
  simp only [hiff]

/-- The state's block apart from the frame, as numbers. -/
theorem s_frame {m : MachineData} (hpre : Pre m) {d : DataMem} {sP : BitVec 64} (hb : Blk m d sP 102400) :
    (G m).toNat + 41720 ≤ sP.toNat ∨ sP.toNat + 102400 ≤ (G m).toNat := by
  obtain ⟨e, -, -⟩ := nums hpre
  have hsa := blk_apart hpre hb (by decide)
  unfold Apart at hsa
  simp only [← Nat.add_assoc] at hsa
  generalize (G m).toNat = a at *
  generalize (WB m).toNat = b at *
  omega

/-- A frame byte is not in the state. -/
theorem frame_notS {m : MachineData} (hpre : Pre m) {d : DataMem} {sP : BitVec 64} (hb : Blk m d sP 102400)
    {o : Nat} (ho : o < 41720) : ¬InRange sP 102400 (G m + BitVec.ofNat 64 o) := by
  obtain ⟨-, hG, -⟩ := nums hpre
  have hs := s_frame hpre hb
  have hn := hb.nw
  unfold NoWrap at hn
  rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The column's store** (from 150): the task's facts, lane `l`'s block `w` loaded, the frame as it was. -/
theorem col_store {k : Nat} {m : MachineData} (hP : Pre m) {g : Nat} {sP uP : BitVec 64} {l w : Nat}
    {st : MachineState} (hK : K150 k m g sP uP l w st) {S : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)]
      (fun _ => 0) 0) S st1.data)
    (hwf : (Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)]
      (fun _ => 0) 0).WF)
    (ww : writesWithin S col64 = true) (rg : S.regions = [41720, 4040])
    (hcol : (List.range 64).all (fun i => loadSym S.mem 1 (0 + 64 * i) 8 == .load 0 (184 + 8 * i) 8) = true)
    (hsp : rspOf st1.data = G m + BitVec.ofNat 64 8) :
    TF m g sP uP (wsB m g sP uP) st1.data ∧ Loaded m g sP l (w + 1) st1.data.dmem ∧
      ∀ o, o + 8 ≤ 41720 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) := by
  have hl := hK.l25
  have hw := hK.w8
  have hsB := hK.tf.sB
  have hsnw := hsB.nw
  unfold NoWrap at hsnw
  obtain ⟨hmG, -⟩ := mapG hP hK.tf.cf.kept
  have hc : (sP + BitVec.ofNat 64 (4096 * l + 8 * w)).toNat = sP.toNat + (4096 * l + 8 * w) :=
    toNat_add_ofNat _ _ (by omega)
  have hf : SameOutside st.data.dmem st1.data.dmem
      (fun q => ∃ i < 64, InRange (sP + BitVec.ofNat 64 (4096 * l + 8 * w + 64 * i)) 8 q) := by
    refine (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    unfold col64 at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi' := List.mem_range.mp hi
    dsimp only at hb h1 h2
    simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨i, hi', ?_⟩
    rw [hc] at h1 h2
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have hS : ∀ q, (∃ i < 64, InRange (sP + BitVec.ofNat 64 (4096 * l + 8 * w + 64 * i)) 8 q) →
      InRange sP 102400 q := fun q ⟨i, hi, h⟩ => h.widen (by omega) hsB.nw (by decide)
  have hk : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hfw : ∀ o, o + 8 ≤ 41720 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj h => frame_notS hP hsB (o := o + j) (by omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact hS _ h)
  have hcf : CallFrame m (G m) (wsB m g sP uP) st1.data :=
    hK.tf.cf.keep hf (fun p hp j hj h => frame_notS hP hsB (o := p.1 + j)
      (by have := inFrame_of (ws := wsB m g sP uP) (by simp [wsB, wsG, wsE, wsX]) p hp; omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact hS _ h)) hm1.df hk
  refine ⟨TF.step hP hK.tf hcf hsp hf (fun q h => .inr (hS q h)) hk fun h => frame_notS hP hsB (by decide) (hS _ h),
    Loaded.col hl hw hsB.nw hK.st0 hf (fun q h => h) fun i hi => ?_, hfw⟩
  have h1 := hm1.word hwf (r := 1) (sz := 4040) (o := 64 * i) (by rw [rg]; rfl) rfl (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
  rw [h1]
  have hci := List.all_eq_true.mp hcol i (List.mem_range.mpr hi)
  simp only [beq_iff_eq, Nat.zero_add] at hci
  rw [hci]
  show (Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)] (fun _ => 0) 0).load
    0 (184 + 8 * i) 8 = _
  rw [load_eq (r := 0) rfl hmG (by omega)]
  exact hK.rows i hi

omit [Host] [AllocModel] in
theorem ofNat_inj {a c : Nat} (h : BitVec.ofNat 64 a = BitVec.ofNat 64 c) (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    a = c := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at this

/-- **150 to the next block, lane or the inputs' end**. -/
theorem k150 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l w : Nat} (st : MachineState) (hK : K150 k m g sP uP l w st) :
    Eventually (step1 Host.exe) (fun st' => K121 k m g sP uP l (w + 1) st' ∨ K111 k m g sP uP (l + 1) st' ∨
      A238 k m g sP uP st') st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  have hl := hK.l25
  have hw := hK.w8
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hsB := hK.tf.sB
  have hsG := s_frame hP hsB
  have hsnw := hsB.nw
  unfold NoWrap at hsnw
  have hc : (sP + BitVec.ofNat 64 (4096 * l + 8 * w)).toNat = sP.toNat + (4096 * l + 8 * w) :=
    toNat_add_ofNat _ _ (by omega)
  have hmC : Mapped st.data.dmem (sP + BitVec.ofNat 64 (4096 * l + 8 * w)) 4040 := hsB.map.shift (by omega)
  let E := Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SCol .r13) st.data := by match_auto using [SCol] [hK.tf.rsp, hK.r13]
  have l24 : E.load 0 24 8 = inW m 1 := (load_eq (r := 0) rfl hmG (by decide)).trans hK.kl.w24
  have l32 : E.load 0 32 8 = BitVec.ofNat 64 (w + 1) := (load_eq (r := 0) rfl hmG (by decide)).trans hK.w32
  have l64 : E.load 0 64 8 = BitVec.ofNat 64 (l * (inW m 2).toNat + 512 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans hK.kl.w64
  have l80 : E.load 0 80 8 = inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g)) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans hK.kl.w80
  have l88 : E.load 0 88 8 = BitVec.ofNat 64 (l + 1) := (load_eq (r := 0) rfl hmG (by decide)).trans hK.kl.w88
  have l96 : E.load 0 96 8 = sP + BitVec.ofNat 64 (4096 * l) := (load_eq (r := 0) rfl hmG (by decide)).trans hK.kl.w96
  walk_leaves hp zK92 hwf hK.pc hm [] as st1 hm1 hc1 hpc1
  · ok_split zK92_0 with ax bx cx di bp sp r9 r13 r15 k1 hcol ww rg
    obtain ⟨htf, hst, hfw⟩ := col_store hP hK hm1 hwf ww rg hcol (by reg_auto [hK.tf.rsp])
    have hne := NC7Conds.neq_t hc1.1
    simp only [Sym.eval] at hne
    rw [l32] at hne
    have hw1 : w + 1 < 8 := by
      have : w + 1 ≠ 8 := fun h => hne (by rw [h])
      omega
    refine .done _ (.inl ⟨hpc1, htf, hK.com, hl, hw1, ⟨(hfw 24 (by decide)).trans hK.kl.w24,
      (hfw 64 (by decide)).trans hK.kl.w64, (hfw 80 (by decide)).trans hK.kl.w80,
      (hfw 88 (by decide)).trans hK.kl.w88, (hfw 96 (by decide)).trans hK.kl.w96, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      hst⟩)
    · show st1.data.regs.get64 .r12 = _
      reg_auto [hK.kl.r12]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hK.kl.r14]
    · show st1.data.regs.get64 .r9 = _
      reg_auto [l32]
    · show st1.data.regs.get64 .rbp = _
      reg_auto [hK.rbp]
    · show st1.data.regs.get64 .rbx = _
      reg_auto [hK.rbx]
    · show st1.data.regs.get64 .r15 = _
      reg_auto [hK.r15]
    · show st1.data.regs.get64 .r13 = _
      reg_auto [hK.r13]
    · show st1.data.regs.get64 .rdi = _
      reg_auto [l24]
  all_goals
    ok_split zK92_1 with ax bx cx di bp sp r9 r13 r15 k1 hcol ww rg
    obtain ⟨htf, hst, hfw⟩ := col_store hP hK hm1 hwf ww rg hcol (by reg_auto [hK.tf.rsp])
    have h8 := NC7Conds.neq_f hc1.2.1
    simp only [Sym.eval] at h8
    rw [l32] at h8
    have hw8 : w + 1 = 8 := ofNat_inj h8 (by omega) (by decide)
    rw [hw8] at hst
    have hst' := Loaded.next hst
  · have hne := NC7Conds.neq_t hc1.1
    simp only [Sym.eval] at hne
    rw [l88] at hne
    have hl1 : l + 1 < 25 := by
      have : l + 1 ≠ 25 := fun h => hne (by rw [h])
      omega
    refine .done _ (.inr (.inl ⟨hpc1, htf, hK.com, hl1, (hfw 24 (by decide)).trans hK.kl.w24, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, hst'⟩))
    · show st1.data.regs.get64 .rcx = _
      reg_auto [l88]
    · rw [show (l + 1) * (inW m 2).toNat = l * (inW m 2).toNat + (inW m 2).toNat from Nat.succ_mul _ _]
      show st1.data.regs.get64 .rax = _
      reg_auto [l80, hK.kl.r14]
    · rw [show (l + 1) * (inW m 2).toNat = l * (inW m 2).toNat + (inW m 2).toNat from Nat.succ_mul _ _]
      show st1.data.regs.get64 .rbx = _
      reg_auto [l64, hK.kl.r14]
    · show st1.data.regs.get64 .r13 = _
      reg_auto [l96]
    · show st1.data.regs.get64 .r12 = _
      reg_auto [hK.kl.r12]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hK.kl.r14]
    · show st1.data.regs.get64 .rdi = _
      reg_auto [l24]
  · have h25 := NC7Conds.neq_f hc1.1
    simp only [Sym.eval] at h25
    rw [l88] at h25
    have hl1 : l + 1 = 25 := ofNat_inj h25 (by omega) (by decide)
    rw [hl1] at hst'
    exact .done _ (.inr (.inr ⟨hpc1, htf, hst'⟩))

end

end X86.Pilot.NC7Steps12
