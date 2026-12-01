module

public import X86.Pilot.NC7RgSteps1
public import X86.Pilot.NC7Steps20

/-!
# `New_call_7`'s output `calloc` and its last round's `free`s, with the registry's effect

`NC7Steps17.aft`, `NC7Steps18.o238`, `NC7Steps20.n306` again, each also stating the registry's effect.
-/

namespace X86.Pilot.NC7Rg

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Walks2
  X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2
  X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8
  X86.Pilot.NC7Steps16 X86.Pilot.NC7Steps17 X86.Pilot.NC7Steps18 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps20
  X86.Pilot.NC7Facts3

@[expose] public section

variable [XHostV] [AllocModel]

/-- `aft`, the registry's other entries kept. -/
theorem aftRg {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {sP uP : BitVec 64} {st st1 : MachineState}
    {env : Env} (hA : A238 k m g sP uP st) (hcf1 : CallFrame m (G m) (ws285 m g sP uP) st1.data)
    (hsp1 : rspOf st1.data = G m) {X1 : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem st1.data.dmem X1)
    (hX1 : ∀ q, X1 q → InRange (WB m) (WIN + 41712) q) (h23 : ¬X1 (G m + BitVec.ofNat 64 23))
    (hk1 : Kept st.data.dmem st1.data.dmem)
    (hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = 8 * lenOf m)
    (hbx : reg st1.data .rbx = 0) (h12 : reg st1.data .r12 = sP)
    (h15 : reg st1.data .r15 = BitVec.ofNat 64 NC7Inv2.mag5)
    (hbp : reg st1.data .rbp = G m + BitVec.ofNat 64 21216) (hpc : Stop.Ok env k st1 (.call "calloc" 285))
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost)) :
    Eventually (stepX) (fun st' => ∃ oP, (∀ q, q ≠ oP → live st'.data.dmem q = live st.data.dmem q) ∧
      A285 k m g sP uP oP st') st1 := by
  have htf := hA.tf
  have hkm := htf.cf.kept
  have hkm1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hws : InFrame (ws285 m g sP uP) := inFrame_of (by simp [ws285, wsB, wsG, wsE, wsX])
  have hreg : ∀ i < size, ¬X1 (base + BitVec.ofNat 64 i) := fun i hi h =>
    not_inRange_of_apart hpre.fR.symm base_nw hpre.fNw hi ((hX1 _ h).mono (by omega))
  have hl1 := MallocKit.live_eq hf1 hreg
  have hlp := len_pos hpre
  refine calloc_step (env := env) hpre hcf1 hws hpc hca hsp1 fun st2 hpc2 hsp2 hq hcf2 hf2 hcs =>
    .done _ ⟨reg st2.data .rax, ?_⟩
  obtain ⟨hB, hZ, hF, hL⟩ := calloc_blk hkm1 hq hn
  refine ⟨fun q hq => (hL q hq).trans (hl1 q), ?_⟩
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.1.2.2.2.1
  have hne : ∀ p, (st1.data.dmem.get? (p + BitVec.ofNat 64 0)).isSome → p ≠ reg st2.data .rax := fun p hp he => by
    rw [he, hF.2.1 0 (by omega)] at hp
    exact absurd hp (by decide)
  have hf : SameOutside st.data.dmem st2.data.dmem fun q => X1 q ∨ AX st1.data q := hf1.trans hf2
  have hX : ∀ q, (X1 q ∨ AX st1.data q) → Out m st.data.dmem q ∨ False := fun q h => by
    rcases h with h | h
    · exact .inl (.inl (hX1 q h))
    · exact .inl (out_back hk1 (ax_out hpre hsp1 h))
  have hw2 : ∀ g', sOf m ≤ g' → g' < g → word st2.data.dmem (slot m g' + BitVec.ofNat 64 8) =
      word st.data.dmem (slot m g' + BitVec.ofNat 64 8) := fun g' h1 h2 =>
    slot_wordB hpre hkm h1 (by have := htf.hi; omega) hf hX (fun _ h => h.elim) (by decide)
  have hD1 : ∀ g', sOf m ≤ g' → g' < g →
      Mapped st1.data.dmem (word st.data.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m) :=
    fun g' h1 h2 => (htf.done g' h1 h2).blk.map.of_kept hk1
  have hl : ∀ p, (st1.data.dmem.get? (p + BitVec.ofNat 64 0)).isSome → live st2.data.dmem p = live st.data.dmem p :=
    fun p hp => (hL p (hne p hp)).trans (hl1 p)
  have hsm := htf.sB.map.of_kept hk1
  have hum := htf.uB.map.of_kept hk1
  have htf2 : TF m g sP uP (ws285 m g sP uP) st2.data :=
    TF.stepB hpre htf hcf2 hsp2 hf hX (hk1.trans hk2)
      (fun h => h.elim (fun h => h23 h) fun h => frame_notAX hpre hkm1 hsp1 (by decide) h) (fun _ h => h.elim)
      (fun _ _ _ _ _ h => h.elim) (hl sP (hsm 0 (by decide))) (hl uP (hum 0 (by decide)))
      fun g' h1 h2 => hl _ (hD1 g' h1 h2 0 (by omega))
  refine ⟨hpc2, htf2, hB, hZ, AllocZeroed.fresh_apart hF (by omega) hsm (by decide) htf.sB.nw,
    AllocZeroed.fresh_apart hF (by omega) hum (by decide) htf.uB.nw, fun g' h1 h2 => ?_, rfl, ?_, ?_, ?_, ?_,
    fun j hj => ?_⟩
  · rw [hw2 g' h1 h2]
    exact AllocZeroed.fresh_apart hF (by omega) (hD1 g' h1 h2) (by omega) (htf.done g' h1 h2).blk.nw
  · rw [show reg st2.data .rbx = reg st1.data .rbx from hcs .rbx rfl]
    exact hbx
  · rw [show reg st2.data .r12 = reg st1.data .r12 from hcs .r12 rfl]
    exact h12
  · rw [show reg st2.data .r15 = reg st1.data .r15 from hcs .r15 rfl]
    exact h15
  · rw [show reg st2.data .rbp = reg st1.data .rbp from hcs .rbp rfl]
    exact hbp
  · rw [← hA.st0 j hj]
    refine hf.word fun i hi hq => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    rcases hX _ hq with h | h
    · exact blk_out hpre htf.sB (i := 8 * j + i) (by omega) h
    · exact h

end

end X86.Pilot.NC7Rg
