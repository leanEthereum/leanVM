module

public import X86.Pilot.PutKit2

/-!
# `Mem::put`: the entry through `store(cell, v)`

`w0` pushes, spills `v`'s high word and calls `store`; `A19` is the point after it returns: on the tag 1 the model's
`store` failed, else it gave the decoded `Mem` with the linked byte, the invariant and the effect.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

variable [AllocModel]

theorem eff_refl {d : DataMem} {M : BitVec 64} {X : BitVec 64 → Prop} (hi : MemInv d M) : Eff d d M X :=
  ⟨fun _ _ => rfl, fun _ hb _ hi' => .inl (inMem_of hi hb hi'), fun _ _ _ hq _ _ => hq, fun _ _ hs => hs⟩

variable [XHostV]

/-- Back from the first `store`. -/
structure A19 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 19)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = F m + BitVec.ofNat 64 16
  rbp : reg st.data .rbp = BitVec.ofNat 64 (cOf m)
  r14 : reg st.data .r14 = (vOf m).1
  r15 : reg st.data .r15 = MOf m
  vhi : word st.data.dmem (F m + BitVec.ofNat 64 40) = (vOf m).2
  cf : CallFrameOut m (F m) (ws m) (InMem m.dmem (MOf m)) st.data
  err : wordN st.data.dmem (F m + BitVec.ofNat 64 16) 1 = 1#64 →
    ∃ f, MemW.store (memOf m.dmem (MOf m)) (cOf m) (vOf m) = .error f
  ok : wordN st.data.dmem (F m + BitVec.ofNat 64 16) 1 ≠ 1#64 → ∃ lk : Bool,
    MemW.store (memOf m.dmem (MOf m)) (cOf m) (vOf m) = .ok (lk, memOf st.data.dmem (MOf m)) ∧
    wordN st.data.dmem (F m + BitVec.ofNat 64 16 + BitVec.ofNat 64 1) 1 = (if lk then 1#64 else 0#64) ∧
    MemInv st.data.dmem (MOf m) ∧ HdrApart st.data.dmem (MOf m) ∧ Eff m.dmem st.data.dmem (MOf m) (X0 m)

omit [XHostV] in
/-- A frame byte is a window byte. -/
theorem fr_win {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t < 120) : Win m (F m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have e : (F m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 112 + t := by
    rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht]), g2]
  exact win_of hpre (by rw [e]; omega_only [g3]) (by rw [e]; omega_only [g3, ht])

omit [XHostV] in
/-- The frame, data memory at the entry. -/
theorem fr_map {m : MachineData} (hpre : Pre m) : Mapped m.dmem (F m) 120 ∧ NoWrap (F m) 120 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hcs : cStk = 4096 := rfl
  exact part_ok hpre.call.stk.wMap hpre.call.stk.wNw (Kept.refl _) (by rw [g1, g2]; omega_only [g3])
    (by rw [g1, g2]; omega_only [g3, g4, hcs])

theorem stepA {k : Nat} (hp : Placed code k) (hst : Spec (Labels.label storeL) Store.Pre Store.PostX)
    {m : MachineData} (hpre : Pre m) : Eventually (stepX) (A19 k m) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have mF := fr_map hpre
  have hc := hpre.call
  let E := Env.ofMachine m [(F m, 120)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec
  have hwf : E.WF := by env_with [mF] []
  have hm : Match E S0 m := by match_with using [S0] [r_add 112 m] [g2, g3]
  ok_split w0_ok with hk0 hcx hdx hsi hdi hbp hsp h8 h12 h14 h15 hr0 h40 h64 h72 h80 h88 h96 h104 hww hrg
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (fun q => ∃ t < 112, q = F m + BitVec.ofNat 64 t) :=
    (frR hm1 hwf hww (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      refine ⟨(q - F m).toNat, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rcases hp with rfl | rfl | rfl <;> dsimp only at h1 <;>
          omega))]
        rcases hp with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hY : ∀ q, (∃ t < 112, q = F m + BitVec.ofNat 64 t) → Win m q := fun q ⟨t, ht, he⟩ => by
    rw [he]; exact fr_win hpre (by omega)
  have hYN : ∀ q, (∃ t < 112, q = F m + BitVec.ofNat 64 t) → ¬Near m.dmem (MOf m) q := fun q h =>
    win_near hpre (eff_refl (X := X0 m) hc.inv) (hY q h)
  obtain ⟨hi1, eB1, eD1⟩ := inv_keep hc.inv hf1 hYN hc.hNw hk1
  have he1 : Eff m.dmem st1.data.dmem (MOf m) (X0 m) :=
    eff_keep hc.inv hf1 hYN (fun q h => .inl (hY q h)) hc.hNw hk1
  have hhd1 : HdrApart st1.data.dmem (MOf m) := fun b hb => by rw [eB1] at hb; exact hpre.hdr b hb
  have hsp1 : rspOf st1.data = F m := by reg_fast [] []
  have hdi1 : reg st1.data .rdi = F m + BitVec.ofNat 64 16 := by show st1.data.regs.get64 _ = _; reg_fast [] []
  have hsi1 : reg st1.data .rsi = MOf m := by show st1.data.regs.get64 _ = _; reg_fast [MOf] []
  have hc32 := hpre.c32
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 (cOf m) := by
    show st1.data.regs.get64 _ = _
    rw [reg_of hm1 hdx]
    refine (Store.trunc32 (m.regs.get64 .rsi)).trans ?_
    unfold cOf at hc32 ⊢; rw [Nat.mod_eq_of_lt hc32]
  have hbp1 : reg st1.data .rbp = BitVec.ofNat 64 (cOf m) := by
    show st1.data.regs.get64 _ = _
    rw [reg_of hm1 hbp]
    refine (Store.trunc32 (m.regs.get64 .rsi)).trans ?_
    unfold cOf at hc32 ⊢; rw [Nat.mod_eq_of_lt hc32]
  have hcx1 : reg st1.data .rcx = (vOf m).1 := by show st1.data.regs.get64 _ = _; reg_fast [vOf] []
  have h81 : reg st1.data .r8 = (vOf m).2 := by show st1.data.regs.get64 _ = _; reg_fast [vOf] []
  have hk1o : KeptOut m.dmem st1.data.dmem (InMem m.dmem (MOf m)) := KeptOut.of_kept hk1 _
  have hP := storePre hpre hsp1 (o := 16) (.inl rfl) hdi1 hsi1 hi1 he1 hk1o hm1.df
  have hFm1 : Mapped st1.data.dmem (F m) 120 := mF.1.of_kept hk1
  have hw1 : ∀ o, o + 8 ≤ 120 → word st1.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 120) (by rw [hrg]; rfl) rfl ho
  have hcf1 : CallFrame m (F m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hw1 64 (by decide)).trans (by rw [h64]; rfl)
    · exact (hw1 72 (by decide)).trans (by rw [h72]; rfl)
    · exact (hw1 80 (by decide)).trans (by rw [h80]; rfl)
    · exact (hw1 88 (by decide)).trans (by rw [h88]; rfl)
    · exact (hw1 96 (by decide)).trans (by rw [h96]; rfl)
    · exact (hw1 104 (by decide)).trans (by rw [h104]; rfl)
    · dsimp only
      rw [hf1.word fun i hi ⟨t, ht, he⟩ => by
        have e1 : (F m + BitVec.ofNat 64 (112 + i)).toNat = (F m).toNat + (112 + i) :=
          toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, hi])
        have e2 : (F m + BitVec.ofNat 64 t).toNat = (F m).toNat + t :=
          toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht])
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at he
        have := congrArg BitVec.toNat he
        rw [e1, e2] at this
        omega, show F m + BitVec.ofNat 64 112 = rspOf m from r_add 112 m]
  have hcO : Store.cOf st1.data = cOf m := by
    unfold Store.cOf; rw [hdx1, BitVec.toNat_ofNat]; have := hpre.c32; omega
  have hsv1 : sv st1.data = vOf m := by unfold sv Store.vlo Store.vhi; rw [hcx1, h81]
  have hfrX : ∀ t, 32 ≤ t → t < 120 → ¬(Near st1.data.dmem (MOf m) (F m + BitVec.ofNat 64 t) ∨
      SY st1.data (F m + BitVec.ofNat 64 t) ∨ st1.data.dmem.get? (F m + BitVec.ofNat 64 t) = none) :=
    fun t h1 h2 h => by
      rcases h with h | h | h
      · exact win_near hpre he1 (fr_win hpre h2) h
      · exact notSY hpre hsp1 (.inl rfl) hdi1 (.inr h1) h2 h
      · have := hFm1 t h2; rw [h] at this; exact absurd this (by decide)
  refine CallFrame.free hcf1 hpc1 hst hP (X := fun q => Near st1.data.dmem (MOf m) q ∨ SY st1.data q ∨
    st1.data.dmem.get? q = none) (Rf := InArr st1.data.dmem (MOf m)) (fun d' hq => ⟨fun q hq' => ?_, ?_⟩)
    (fun p hp j hj => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ ?_
  · have hs : (st1.data.dmem.get? q).isSome := by
      rcases h : st1.data.dmem.get? q with _ | x
      · exact absurd (.inr (.inr h)) hq'
      · rfl
    exact (storeAfter hpre hsp1 (.inl rfl) hdi1 hsi1 hi1 hhd1 he1 hk1o hm1.df hq).2.2.2.1 q
      (fun h => hq' (.inl h)) (fun h => hq' (.inr (.inl h))) hs
  · obtain ⟨-, -, -, -, -, -, -, -, hsv⟩ := hq
    rwa [show Store.MOf st1.data = MOf m from hsi1] at hsv
  · have hp1 : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfrX _ (by omega) (by omega)
  obtain ⟨hE, hO, hW, -, -, -, -, -⟩ := storeAfter hpre hsp1 (.inl rfl) hdi1 hsi1 hi1 hhd1 he1 hk1o hm1.df hq
  rw [eD1, hcO, hsv1] at hE hO
  have hv2 : word st2.data.dmem (F m + BitVec.ofNat 64 40) = (vOf m).2 := by
    have e : ∀ i < 8, st2.data.dmem.get? (F m + BitVec.ofNat 64 40 + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (F m + BitVec.ofNat 64 40 + BitVec.ofNat 64 i) := fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hW _ (fr_win hpre (by omega)) (notSY hpre hsp1 (.inl rfl) hdi1 (.inr (by omega)) (by omega))
        (hFm1 _ (by omega))
    rw [word_congr e]
    exact (hw1 40 (by decide)).trans (by rw [h40]; rfl)
  refine ⟨hpc2, by rw [hsp2, hsp1], by show st2.data.regs.get64 _ = _; rw [hcs2 .r12 rfl]; reg_fast [] [],
    by show st2.data.regs.get64 _ = _; rw [hcs2 .rbp rfl]; exact hbp1,
    by show st2.data.regs.get64 _ = _; rw [hcs2 .r14 rfl]; reg_fast [vOf] [],
    by show st2.data.regs.get64 _ = _; rw [hcs2 .r15 rfl]; reg_fast [MOf] [], hv2,
    ⟨hcfo.words, hcfo.df, fun q hq hs => ?_⟩, hE,
    fun h => (hO h).imp fun _ ⟨a, b, c, d, e, _⟩ => ⟨a, b, c, d, e⟩⟩
  · by_cases ha : InArr st1.data.dmem (MOf m) q
    · rcases he1.inMem ⟨_, mem_arr, ha⟩ with h | h
      · exact absurd h hq
      · rw [h] at hs; exact absurd hs (by decide)
    · exact hcfo.kept q ha hs

end

end X86.Pilot.Put
