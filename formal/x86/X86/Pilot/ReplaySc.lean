module

public import X86.Pilot.ReplayScTurnE

/-!
# Pilot: `verifier::transcript::replay_sumcheck`

`entry`: no rounds returns `Ok` at once; else the pushes, to the loop's head with nothing read (`H 0`). A round
(`turn`): `turnA` (`skip_scalars`, `sample`), `turnB` (the option's test), `turnC` (the capacity, `grow_one`),
`turnE` (the store). `spec`: the loop by `Sym.loop`, the rounds left as measure.
-/

namespace X86.Pilot.ReplaySc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.ReplayScWalks X86.Code.F.Transcript_replay_sumcheck_d20929a6
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf len_pending)

@[expose] public section

variable [AllocModel] [XHostV]

/-- The replay's memory at the entry. -/
theorem mem0 {m : MachineData} (hpre : Pre m) :
    Mem m (runRS m 0).s (runRS m 0).off (runRS m 0).chs m.dmem := by
  refine ⟨hpre.ground, rfl, by show (spongeOf m.dmem (selfOf m)).pending.length ≤ 4; rw [len_pending]; exact hpre.n4,
    ?_, (word m.dmem (selfOf m + BitVec.ofNat 64 336)).isLt, SameOutside.refl _ _, fun q _ h => h,
    fun hv => VecRel.refl (hpre.vec hv), fun _ => (List.append_nil _).symm⟩
  show _ = BitVec.ofNat 64 (offN m)
  unfold offN
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The entry's environment: the frame. -/
abbrev E0 (m : MachineData) : Env := Env.ofMachine m [(B m, 72)] (fun _ => 0) 0

/-- **The entry**: no rounds returns `Ok`, else the loop's head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually stepX (fun st => Ret m st ∨ H k m 0 st) ⟨m, Host.addrOf k⟩ := by
  have hM0 := mem0 hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM0
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hwf : (E0 m).WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (E0 m) SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 64).trans (B_ret m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with sax ssp scs smem spu sw8 ssp1 s12 s13 s14 s15 sww srg
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval (E0 m) = b →
      (b = true ↔ rndOf m = 0) := fun b hb => by
    rw [← hb]
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg m .rdx) (reg m .rdx)) (BitVec.ofNat 64 0) = true ↔ _
    rw [andZ, eqN]
    simp only [decide_eq_true_eq]
    rfl
  have hret : (Sym.load 0 64 8).eval (E0 m) = word m.dmem (rspOf m) := by
    show (E0 m).load 0 64 8 = _
    rw [load_eq (r := 0) rfl hBm (by decide), B_ret]
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- no rounds
    have h0r := (hz _ hc'.1).mp rfl
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf smem
    have hcs := hm'.calleeSaved scs
    refine ⟨by rw [hpc', hret]; rfl, (reg_of hm' ssp).trans ((eval_ptr rfl 72).trans (B_ret8 m)), ?_⟩
    unfold Post
    rw [h0r]
    refine ⟨reg_of hm' sax, by rw [hd]; exact hM0.sp, by rw [hd]; exact hM0.off, by rw [hd]; exact hM0.ground,
      fun hv => by rw [hd]; exact ⟨hM0.vec hv, hM0.els hv⟩, by rw [hd]; exact SameOutside.refl _ _,
      fun r hr => hcs r hr, fun q _ h => by rw [hd]; exact h, hm'.df⟩
  · -- the head
    have hne : rndOf m ≠ 0 := fun h => absurd ((hz _ hc'.1).mpr h) (by decide)
    have hf : SameOutside m.dmem st'.data.dmem (InRange (B m + BitVec.ofNat 64 8) (64 - 8)) :=
      hm'.sameOutside_range hwf sww (r := 0) (sz := 72) (lo := 8) (hi := 64) rfl (hBn.mono (by decide)) (by decide)
    have hfW : ∀ q, InRange (B m + BitVec.ofNat 64 8) (64 - 8) q → InRange (W m) (stack + 1128) q := fun q h => by
      unfold InRange at h ⊢
      rw [BitVec.toNat_sub] at h ⊢
      rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, hW, w0])] at h
      have := q.isLt
      omega_only [h, hB, hW, h0, w0, this]
    have hs : ∀ i < 344, st'.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
        m.dmem.get? (selfOf m + BitVec.ofNat 64 i) :=
      fun i hi => hf _ fun h => nin0 hpre.sN (wNw hpre.stk) hpre.sW (by omega_only []) hi (hfW _ h)
    have hn : (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := hpre.n4
    have hs8 : ∀ i < 8, st'.data.dmem.get? (selfOf m + BitVec.ofNat 64 336 + BitVec.ofNat 64 i) =
        m.dmem.get? (selfOf m + BitVec.ofNat 64 336 + BitVec.ofNat 64 i) := fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hs (336 + i) (by omega)
    have hM : Mem m (runRS m 0).s (runRS m 0).off (runRS m 0).chs st'.data.dmem :=
      hM0.through hpre hf (fun q h => .inr (hfW q h)) (fun q h => .inr (.inr (.inr (.inl (hfW q h))))) (hm'.kept hwf)
        (by rw [word_congr fun i hi => hs i (by omega)]; exact hM0.ground)
        (by rw [SpongeModel.spongeOf_congr hn fun i hi => hs i (by omega)]; exact hM0.sp) hM0.pend
        (by rw [word_congr hs8]; exact hM0.off) hM0.olt
    have hwd : ∀ o, o + 8 ≤ 72 → word st'.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym wE.S1.mem 0 o 8).eval (E0 m) := fun o ho => hm'.word hwf (r := 0) (sz := 72) (by rw [srg]; rfl) rfl ho
    have hpw : ∀ p ∈ pushes, word st'.data.dmem (B m + BitVec.ofNat 64 p.2) = reg m p.1 := fun p hp => by
      have h := List.all_eq_true.mp spu p hp
      simp only [beq_iff_eq] at h
      have hle : p.2 + 8 ≤ 72 := by
        simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hwd _ hle, h]
      rfl
    have hc1 := hpre.c1
    refine ⟨hpc', Nat.pos_of_ne_zero hne, rfl, ?_, ?_, ?_, (reg_of hm' s14), (reg_of hm' ssp1).trans (eval_ptr rfl 8),
      fun p hp => ?_, hm'.df, hM⟩
    · rw [show reg st'.data .r15 = _ from reg_of hm' s15, Nat.sub_zero]
      show reg m .rdx = _
      unfold rndOf
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [show reg st'.data .r12 = _ from reg_of hm' s12]
      show BinOp.apply .sub .W64 (reg m .rsi) (BitVec.ofNat 64 1) = _
      have : reg m .rsi = BitVec.ofNat 64 (cntOf m) := by unfold cntOf; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [this, subN hc1]
      rfl
    · exact reg_of hm' s13
    · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show word st'.data.dmem (B m + BitVec.ofNat 64 8) = selfOf m
        rw [hwd 8 (by decide), sw8]
        rfl
      · exact hpw (.rbx, 16) (by simp [pushes])
      · exact hpw (.r12, 24) (by simp [pushes])
      · exact hpw (.r13, 32) (by simp [pushes])
      · exact hpw (.r14, 40) (by simp [pushes])
      · exact hpw (.r15, 48) (by simp [pushes])
      · exact hpw (.rbp, 56) (by simp [pushes])
      · show word st'.data.dmem (B m + BitVec.ofNat 64 64) = word m.dmem (rspOf m)
        rw [hf.word fun j hj => ?_, B_ret]
        have e8 : (B m + BitVec.ofNat 64 8).toNat = (B m).toNat + 8 :=
          toNat_add_ofNat _ _ (by omega_only [hB, h0, hW, w0])
        have e64 : (B m + BitVec.ofNat 64 (64 + j)).toNat = (B m).toNat + (64 + j) :=
          toNat_add_ofNat _ _ (by omega_only [hB, h0, hW, w0, hj])
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [e8]; omega_only [hB, h0, hW, w0]), e8, e64]
        omega_only [hj]

/-- **A round**: to the head again or the return. -/
theorem turn {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label ssL) SkipScalars.Pre SkipScalars.Post)
    (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) {m : MachineData} (hpre : Pre m)
    {t : Nat} {st : MachineState} (hH : H k m t st) :
    Eventually stepX (fun st' => Ret m st' ∨ H k m (t + 1) st') st :=
  Eventually.bind (turnA hp hss hsm hpre hH) fun _ h1 => h1.elim (fun r => .done _ (.inl r)) fun hA =>
    Eventually.bind (turnB hp hpre hA) fun _ h2 => by
      rcases h2 with r | hH' | hP
      · exact .done _ (.inl r)
      · exact .done _ (.inr hH')
      · exact Eventually.bind (turnC hp hg hpre hP) fun _ hS => turnE hp hpre hS

/-- **The contract of `transcript::replay_sumcheck`**: placed anywhere, given `skip_scalars`', `Sponge::sample`'s and
`grow_one`'s (16-byte elements) contracts, the rounds replayed as `runRS` says. -/
theorem spec {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label ssL) SkipScalars.Pre SkipScalars.Post)
    (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => h.elim (fun r => .done _ r) fun hH => ?_
  exact Sym.loop (Q := Ret m) (fun n st => ∃ t, n = rndOf m - t ∧ H k m t st)
    (fun _ st ⟨t, hn, hH⟩ => Eventually.mono (turn hp hss hsm hg hpre hH) fun st' h =>
      h.elim .inl fun hH' => .inr ⟨rndOf m - (t + 1), by have := hH.lt; omega, t + 1, rfl, hH'⟩)
    ⟨0, rfl, hH⟩

end

end X86.Pilot.ReplaySc
