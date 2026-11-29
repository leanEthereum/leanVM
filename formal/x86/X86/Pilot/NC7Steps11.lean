module

public import X86.Pilot.NC7Steps10

/-!
# `New_call_7`: the committed rows transposed

145 (`K145`): block `w`'s count to frame word 32, `transpose64` on the rows at `G + 184` (its window the 96 bytes
below the frame), to 150 (`K150`): the rows are the state's words of lane `l`, block `w`.
-/

namespace X86.Pilot.NC7Steps11

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Facts1

@[expose] public section

/-- `transpose64`'s symbol. -/
def trL : Label := "_RNvNtCshHhTsIzsM6C_17stable_keccak_gkr7witness11transpose64"

variable [Host] [AllocModel]

/-- The frame's bytes are not in the 96 bytes below it. -/
theorem below_notIn {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 41720) :
    ¬InRange (G m - BitVec.ofNat 64 96) 96 (G m + BitVec.ofNat 64 o) := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hw : 96 ≤ WIN := by unfold WIN; omega
  have hb : (G m - BitVec.ofNat 64 96).toNat = (G m).toNat - 96 := toNat_below (by omega)
  rw [inRange_iff (by rw [hb]; omega), hb, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The 96 bytes below the frame are in the windows. -/
theorem below_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (G m - BitVec.ofNat 64 96) 96 q) :
    InRange (WB m) (WIN + 41712) q := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hw : 96 ≤ WIN := by unfold WIN; omega
  have hb : (G m - BitVec.ofNat 64 96).toNat = (G m).toNat - 96 := toNat_below (by omega)
  have hn := hpre.fNw
  unfold NoWrap at hn
  simp only [← Nat.add_assoc] at hn
  have h2 : (WB m).toNat + (WIN + 41712) ≤ 2 ^ 64 := by rw [← Nat.add_assoc]; omega
  rw [inRange_iff (by rw [hb]; omega), hb] at h
  rw [inRange_iff h2, ← Nat.add_assoc]
  clear h2 hn
  generalize (G m).toNat = a at *
  generalize (WB m).toNat = b at *
  generalize q.toNat = c at *
  omega

/-- **`transpose64`'s precondition** at the call from the frame: the rows at `G + 184`, RSP at `G`. -/
theorem tr_pre {m d : MachineData} (hpre : Pre m) {g : Nat} (hg : g ≤ eOf m) (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (XT m g)) (hdi : reg d .rdi = G m + BitVec.ofNat 64 184)
    (hsp : rspOf d = G m) : Transpose64.Pre d := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hB : Transpose64.B d = G m - BitVec.ofNat 64 96 := by unfold Transpose64.B; rw [hsp]
  have ha : Transpose64.aOf d = G m + BitVec.ofNat 64 184 := hdi
  have hw : 96 ≤ WIN := by unfold WIN; omega
  have hb : (G m - BitVec.ofNat 64 96).toNat = (G m).toNat - 96 := toNat_below (by omega)
  have hr : (G m + BitVec.ofNat 64 184).toNat = (G m).toNat + 184 := toNat_add_ofNat _ _ (by omega)
  have hmT : Mapped m.dmem Transpose64.tbl 48 := fun i hi => by
    rw [hpre.tAt i (by rw [Transpose64.maskBytes_length]; exact hi)]
    rfl
  have hxT := notXT hpre hmT hpre.tNw hpre.fT hpre.oT hpre.rT hg
  have hT := hpre.fT
  have hTn := hpre.tNw
  have hn := hpre.fNw
  unfold Apart at hT
  unfold NoWrap at hTn hn
  simp only [← Nat.add_assoc] at hT hn
  refine ⟨?_, ?_, ?_, ?_, fun i h => ?_, hpre.tNw, ?_, ?_, ?_⟩
  · rw [ha]
    exact (mapG hpre hk).1.shift (by decide)
  · rw [ha]
    unfold NoWrap
    omega
  · rw [hB]
    refine (mapped_sub hpre.fMap hpre.fNw ?_ ?_).of_kept hk
    · rw [hb]
      omega
    · rw [hb]
      simp only [← Nat.add_assoc]
      omega
  · rw [hB]
    unfold NoWrap
    omega
  · rw [hf _ (hxT i (by rw [Transpose64.maskBytes_length] at h; exact h))]
    exact hpre.tAt i h
  · rw [ha, hB]
    unfold Apart
    omega
  · rw [ha]
    unfold Apart
    omega
  · rw [hB]
    unfold Apart
    omega

/-- **Committed inputs, the rows transposed** (150): row `i` is the state's word of lane `l`, position `i`, block
`w`; block `w + 1` in frame word 32. -/
structure K150 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 150)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  com : inW m 0 ≠ 0
  l25 : l < 25
  w8 : w < 8
  kl : KL m g sP l st.data
  w32 : word st.data.dmem (G m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (w + 1)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (512 * g + 64 * w)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (l * (inW m 2).toNat + 512 * g + 64 * w)
  r15 : reg st.data .r15 = inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g + 64 * w))
  r13 : reg st.data .r13 = sP + BitVec.ofNat 64 (4096 * l + 8 * w)
  rows : ∀ i < 64, word st.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) =
    NC7Model.load (inpOf m) g (512 * l + 8 * i + w)
  st0 : Loaded m g sP l w st.data.dmem

omit [Host] [AllocModel] in
/-- The state's word of lane `l`, position `i`, block `w`: row `i` of the transposed instances. -/
theorem load_lw (inp : Lanes) (g l i w : Nat) (hi : i < 64) (hw : w < 8) :
    NC7Model.load inp g (512 * l + 8 * i + w) = tr (fun i' => inp (512 * g + 64 * w + i') l) i := by
  unfold NC7Model.load
  rw [show (512 * l + 8 * i + w) % 8 = w by omega, show (512 * l + 8 * i + w) / 8 / 64 = l by omega,
    show (512 * l + 8 * i + w) / 8 % 64 = i by omega]

/-- **145 to 150**: the rows through `transpose64`. -/
theorem k145 {k : Nat} (hp : Placed code k) (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post)
    {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64} {l w : Nat} (st : MachineState)
    (hK : K145 k m g sP uP l w st) : Eventually (step1 Host.exe) (K150 k m g sP uP l w) st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 150)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hK.tf.rsp]
  ok_split yK91_0 with di sp k1 k2 ra w32 ww rg
  walk_leaves hp yK91 hwf hK.pc hm [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem
      (fun q => InRange (G m + BitVec.ofNat 64 0) 8 q ∨ InRange (G m + BitVec.ofNat 64 32) 8 q) := by
    refine (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals
      simp +zetaDelta only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
    · refine .inl ?_
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · refine .inr ?_
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
  have hX1 : ∀ q, (InRange (G m + BitVec.ofNat 64 0) 8 q ∨ InRange (G m + BitVec.ofNat 64 32) 8 q) →
      InRange (WB m) (WIN + 41712) q := fun q h => h.elim (fun h => fr_in0 hP h (by decide))
        (fun h => fr_in0 hP h (by decide))
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (G m) (wsB m g sP uP) st1.data := by cf_walk hcf hm1 hwf ww
  have hsp1 : rspOf st1.data = G m := by reg_auto []
  have hdi1 : reg st1.data .rdi = G m + BitVec.ofNat 64 184 := by
    show st1.data.regs.get64 .rdi = _
    reg_auto []
  have hfr1 : SameOutside m.dmem st1.data.dmem (XT m g) :=
    (hK.tf.frame.trans hf1).mono fun q h => h.elim id fun h => .inl (hX1 q h)
  have hws : InFrame (wsB m g sP uP) := inFrame_of (by simp [wsB, wsG, wsE, wsX])
  have h32 : word st1.data.dmem (G m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (w + 1) := by
    rw [hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl (by decide), w32]
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    exact hK.r9
  have hB1 : Transpose64.B st1.data = G m - BitVec.ofNat 64 96 := by unfold Transpose64.B; rw [hsp1]
  refine CallFrame.step (env := E) hcf1 hpc1 htr (tr_pre hP (Nat.le_of_lt hK.tf.hi) hcf1.kept hfr1 hdi1 hsp1)
    (X := fun p => InRange (Transpose64.aOf st1.data) 512 p ∨ InRange (Transpose64.B st1.data) 96 p)
    (fun d' hq => ⟨hq.2.1, hq.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs => .done _ ?_
  · intro p hp j hj h
    rw [show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, hB1] at h
    rcases h with h | h
    · exact ws_off hP (wsB_off m g sP uP) (o := 184) (n := 512) (by decide) (by decide) (by decide) p hp j hj h
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact below_notIn hP (by have := hws p hp; omega) h
  have hXc : ∀ q, (InRange (Transpose64.aOf st1.data) 512 q ∨ InRange (Transpose64.B st1.data) 96 q) →
      InRange (WB m) (WIN + 41712) q := fun q h => by
    rw [show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, hB1] at h
    exact h.elim (fun h => fr_in0 hP h (by decide)) (below_in hP)
  have hfc := hq.2.1
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.2.2.2.1
  have hf2 := hf1.trans hfc
  have hX2 : ∀ q, ((InRange (G m + BitVec.ofNat 64 0) 8 q ∨ InRange (G m + BitVec.ofNat 64 32) 8 q) ∨
      (InRange (Transpose64.aOf st1.data) 512 q ∨ InRange (Transpose64.B st1.data) 96 q)) →
      InRange (WB m) (WIN + 41712) q := fun q h => h.elim (hX1 q) (hXc q)
  have hn23 : ∀ q, q = G m + BitVec.ofNat 64 23 → ¬((InRange (G m + BitVec.ofNat 64 0) 8 q ∨
      InRange (G m + BitVec.ofNat 64 32) 8 q) ∨
      (InRange (Transpose64.aOf st1.data) 512 q ∨ InRange (Transpose64.B st1.data) 96 q)) := by
    rintro q rfl h
    rw [show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, hB1] at h
    rcases h with (h | h) | (h | h)
    · exact notIn_fr2 hP (by decide) (by decide) (by decide) h
    · exact notIn_fr2 hP (by decide) (by decide) (by decide) h
    · exact notIn_fr2 hP (by decide) (by decide) (by decide) h
    · exact below_notIn hP (by decide) h
  have htf := TF.step hP hK.tf hcf2 (by rw [hsp2, hsp1]) hf2 (fun q h => .inl (hX2 q h)) (hk1.trans hk2)
    (hn23 _ rfl)
  have hfw : ∀ o, o + 8 ≤ 184 → 8 ≤ o → o + 8 ≤ 32 ∨ 40 ≤ o →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) := by
    intro o ho h0 h32'
    refine hf2.word fun j hj h => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, hB1] at h
    rcases h with (h | h) | (h | h)
    · exact notIn_fr2 hP (by omega) (by decide) (by omega) h
    · exact notIn_fr2 hP (by omega) (by decide) (by omega) h
    · exact notIn_fr2 hP (by omega) (by decide) (by omega) h
    · exact below_notIn hP (by omega) h
  have hrg : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := fun q hq => by
    show st2.data.regs.get64 q = st.data.regs.get64 q
    rw [hcs q hq]
    cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (refine reg_all hm1 k2 ?_; simp; done) |
      (exfalso; revert hq; decide)
  refine ⟨hpc2, htf, hK.com, hK.l25, hK.w8, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_,
    Loaded.keep hP hK.tf.sB hK.st0 hf2 hX2⟩
  · rw [hfw 24 (by decide) (by decide) (by decide)]
    exact hK.kl.w24
  · rw [hfw 64 (by decide) (by decide) (by decide)]
    exact hK.kl.w64
  · rw [hfw 80 (by decide) (by decide) (by decide)]
    exact hK.kl.w80
  · rw [hfw 88 (by decide) (by decide) (by decide)]
    exact hK.kl.w88
  · rw [hfw 96 (by decide) (by decide) (by decide)]
    exact hK.kl.w96
  · exact (hrg .r12 rfl).trans hK.kl.r12
  · exact (hrg .r14 rfl).trans hK.kl.r14
  · rw [hfc.word fun j hj h => ?_]
    · exact h32
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, hB1] at h
    rcases h with h | h
    · exact notIn_fr2 hP (by omega) (by decide) (by omega) h
    · exact below_notIn hP (by omega) h
  · exact (hrg .rbp rfl).trans hK.rbp
  · exact (hrg .rbx rfl).trans hK.rbx
  · exact (hrg .r15 rfl).trans hK.r15
  · exact (hrg .r13 rfl).trans hK.r13
  · have hr := hq.1 i hi
    rw [show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, BitVec.add_assoc,
      ← BitVec.ofNat_add] at hr
    rw [hr, load_lw _ _ _ _ _ hi hK.w8]
    unfold tr Transpose64.words
    congr 2
    refine List.map_congr_left fun i' hi' => ?_
    have hi'' := List.mem_range.mp hi'
    rw [show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    rw [hf1.word fun j hj h => ?_]
    · exact hK.rows i' hi''
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with h | h
    · exact notIn_fr2 hP (by omega) (by decide) (by omega) h
    · exact notIn_fr2 hP (by omega) (by decide) (by omega) h

end

end X86.Pilot.NC7Steps11
