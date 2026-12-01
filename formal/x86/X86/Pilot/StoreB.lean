module

public import X86.Pilot.StoreA

/-!
# `Mem::store`: after `at`, the `Ok` returns

`w13` from `A13` with the frame (region 0), the cell (21 bytes, region 1) and the result (2 bytes, region 2): two
returns that write the cell (`okLeaf`), one call to `fault`.
-/

namespace X86.Pilot.Store

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Store_57b0a0e0

@[expose] public section

theorem load1_lt (env : Env) (r off : Nat) : (env.load r off 1).toNat < 256 := by
  unfold Env.load
  have hlt := natOfBytes_lt ((List.range 1).map fun i =>
    (env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0)
  simp only [List.length_map, List.length_range] at hlt
  rw [ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  omega

variable [AllocModel]

theorem mapF {m : MachineData} (hpre : Pre m) : Mapped m.dmem (F m) 104 ∧ NoWrap (F m) 104 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  exact part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (by omega) (by omega)

/-- The frame lies in the window. -/
theorem apW {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : Apart a n (W 424 m) (stack + 432)) :
    Apart a n (F m) 104 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  unfold Apart at h ⊢
  omega

variable [XHostV]

/-- `w13`'s environment: the frame, the cell, the result. -/
def E13 (k : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(F m, 104), (cA m st.data.dmem, 21), (outOf m, 2)] (fun _ => 0)
    (Host.addrOf (k + 33)).toBitVec

theorem cellOk {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : A13 k m st) :
    Mapped st.data.dmem (cA m st.data.dmem) 21 ∧ NoWrap (cA m st.data.dmem) 21 ∧
      Apart (F m) 104 (cA m st.data.dmem) 21 ∧ Apart (outOf m) 16 (cA m st.data.dmem) 21 := by
  obtain ⟨-, -, hpm, hpn, -⟩ := hA.gr.pages.own _ hA.lt
  have hc : cOf m % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have mF := mapF hpre
  have aF := page_apart hpre.pg hA.gr hA.lt (by decide) mF.1 mF.2 (fun hc => apW hpre (hpre.aW hc))
    fun i hi => apW hpre (hpre.pW i hi)
  have aO := page_apart hpre.pg hA.gr hA.lt (by decide) hpre.oM hpre.oN hpre.oA hpre.oP
  unfold NoWrap at hpn
  unfold Apart at aF aO
  have e : (cA m st.data.dmem).toNat =
      (pptr st.data.dmem (MOf m) (cOf m / 65536)).toNat + 24 * (cOf m % 65536) :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨mapped_sub hpm (by unfold NoWrap; omega) (by omega) (by omega), by unfold NoWrap; omega,
    by unfold Apart; omega, by unfold Apart; omega⟩

theorem env13 {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : A13 k m st) :
    (E13 k m st).WF := by
  obtain ⟨hcm, hcn, aFC, aOC⟩ := cellOk hpre hA
  have mF := mapF hpre
  have hFd : Mapped st.data.dmem (F m) 104 :=
    hA.cf.kept_of mF.1 fun i hi => notArr_of hpre.pg mF.2 (fun hc => apW hpre (hpre.aW hc)) hi
  have hOd : Mapped st.data.dmem (outOf m) 2 :=
    (hA.cf.kept_of hpre.oM fun i hi => notArr_of hpre.pg hpre.oN hpre.oA hi).mono (by decide)
  have aFO : Apart (F m) 104 (outOf m) 16 := (apW hpre hpre.oW).symm
  unfold Apart at aFC aOC aFO
  env_with [⟨hFd, mF.2⟩, ⟨hcm, hcn⟩, ⟨hOd, hpre.oN.mono (by decide)⟩] [aFC, aOC, aFO] using [E13]

theorem match13 {k : Nat} {m : MachineData} {st : MachineState} (hA : A13 k m st) :
    Match (E13 k m st) S13 st.data := by
  match_with using [S13, E13] [hA.rsp, hA.rax, hA.rbx] []

/-- **An `Ok` return**: the cell takes `v`, the result `Ok(state == Linked)`. -/
theorem okLeaf {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : A13 k m st)
    (hwf : (E13 k m st).WF) {S : SState} (hS : okOk S = true) {st' : MachineState}
    (hm' : Match (E13 k m st) S st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 96 8).eval (E13 k m st))) (hnc : ¬Conflict m st.data.dmem) :
    Ret m st' := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  obtain ⟨hcm, -, -, -⟩ := cellOk hpre hA
  have hFd : Mapped st.data.dmem (F m) 104 := hwf.mapped 0 _ _ rfl
  have hOd : Mapped st.data.dmem (outOf m) 2 := hwf.mapped 2 _ _ rfl
  unfold okOk at hS
  ok_split hS with hpop hsp h20 h21 hst h8 h0 hww hrg
  have hw : ∀ o, o + 8 ≤ 104 → ∀ v, (o, v) ∈ ws m → word st.data.dmem (F m + BitVec.ofNat 64 o) = v :=
    fun o _ v h => hA.cf.words (o, v) h
  have hnz : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => BitVec.add_zero x
  refine ⟨exit_ret (r := 0) rfl hFd (by decide) (hw 96 (by decide) _ (by simp [ws])) hpc',
    exit_rsp hm' (r := 0) rfl hsp (by rw [show BitVec.ofNat 64 104 = BitVec.ofNat 64 96 + 8#64 from rfl,
      ← BitVec.add_assoc, f96]), st.data.dmem, hA.gr, hA.used, hA.uok, hA.lt, hA.ext, fun h => absurd h hnc,
    fun _ => ?_, ⟨exit_saved hm' (r := 0) rfl hFd hpop (fun p hp => ?_) (fun q hq hn => ?_),
      fun q hq hs => hm'.kept hwf q (hA.cf.kept q hq hs), hm'.df.trans hA.cf.df⟩⟩
  rotate_left
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw 64 (by decide) _ (by simp [ws])⟩
    · exact ⟨by decide, hw 72 (by decide) _ (by simp [ws])⟩
    · exact ⟨by decide, hw 80 (by decide) _ (by simp [ws])⟩
    · exact ⟨by decide, hw 88 (by decide) _ (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn
    · exact hA.r12
    · exact hA.r13
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn
  have hy : (E13 k m st).load 1 20 1 = stOf m st.data.dmem := load_eqN (r := 1) rfl hcm (by decide)
  have hyl := load1_lt (E13 k m st) 1 20
  rw [hy] at hyl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := match_wordN hm' hwf (r := 2) (o := 0) (w := 1) (sz := 2) (by rw [hrg]; rfl) rfl (by decide)
      (by decide)
    rw [hnz, h20] at h
    exact h
  · have h := match_wordN hm' hwf (r := 2) (o := 1) (w := 1) (sz := 2) (by rw [hrg]; rfl) rfl (by decide)
      (by decide)
    rw [h21] at h
    refine h.trans ?_
    simp only [okB, stB, Sym.eval, SBool.eval]
    simp only [show (E13 k m st).load 1 20 1 = _ from hy, cmp8 _ _ hyl 1 (by decide)]
    by_cases hs : stOf m st.data.dmem = 1#64
    · simp only [hs, decide_true, ↓reduceIte]; rfl
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · have h := hm'.word hwf (r := 1) (sz := 21) (o := 0) (by rw [hrg]; rfl) rfl (by decide)
    rw [hnz, h0] at h
    exact h.trans hA.r15
  · have h := hm'.word hwf (r := 1) (sz := 21) (o := 8) (by rw [hrg]; rfl) rfl (by decide)
    rw [h8] at h
    exact h.trans hA.r14
  · have h := match_wordN hm' hwf (r := 1) (o := 20) (w := 1) (sz := 21) (by rw [hrg]; rfl) rfl (by decide)
      (by decide)
    rw [hst] at h
    exact h
  · refine (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    obtain ⟨-, hcn, -, -⟩ := cellOk hpre hA
    have hon : NoWrap (outOf m) 2 := hpre.oN.mono (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [E13, Env.ofMachine_regions] at hb <;> cases hb <;>
      dsimp only at h1 h2
    · exact .inl (by rw [inRange_iff hcn]; omega)
    · exact .inl (by rw [inRange_iff hcn]; omega)
    · exact .inr (.inl (by rw [inRange_iff hon]; omega))

end

end X86.Pilot.Store
