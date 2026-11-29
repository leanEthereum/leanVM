module

public import X86.Pilot.NC32Inner

/-!
# `New_call_32`: the owned element, and a chunk's eight elements
-/

namespace X86.Pilot.NC32

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_32 X86.Pilot.NC32Walks

@[expose] public section

section
variable [Host]

/-- **Element `j` owned**: the source element into slot `j`, the next turn. -/
theorem mStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState)
    (hM : Mid k m i j st) : Eventually (step1 Host.exe) (Inner k m i (j + 1)) st := by
  obtain ⟨hpc, hj, hb, hlt, hbp⟩ := hM
  obtain ⟨a, hfe, ha⟩ := wJ_some hj
  have hid := hpre.bnd i hb.ge hb.lt j hj hlt
  have hle := hb.lt
  have hk : Mapped st.data.dmem (F m) 328 := hpre.kMap.of_kept hb.cf.kept
  have s0 := hpre.sNw
  have sK := hpre.sK
  have k0 := hpre.kNw
  unfold NoWrap at s0 k0
  unfold Apart at sK
  obtain ⟨A, hAd⟩ : ∃ A, A = srcP m + BitVec.ofNat 64 (16 * idx m i j) := ⟨_, rfl⟩
  have hA : A.toNat = (srcP m).toNat + 16 * idx m i j := by rw [hAd]; exact toNat_add_ofNat _ _ (by omega)
  have hsm : Mapped st.data.dmem A 16 := hAd ▸ (hpre.sMap.shift (by omega)).of_kept hb.cf.kept
  have hsn : NoWrap A 16 := hAd ▸ hpre.sNw.shift (by omega) (by omega)
  let E := Env.ofMachine st.data [(F m, 328), (A, 16)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hk, hpre.kNw⟩, ⟨hsm, hsn⟩] [sK, hA, hid, s0]
  have hal : BinOp.apply .add .W64 (st.data.regs.get64 .r11)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 4)) = A := by
    have hidn : idx m i j < 2 ^ 64 := by omega
    rw [hb.r11, hbp, shl_ofNat _ (by decide), hAd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidn,
      show idx m i j * 2 ^ 4 = 16 * idx m i j by omega]
    rfl
  have hm : Match E (SJ j) st.data := by
    match_with using [SJ] [hb.rsp, hb.r12] []
    show _ = E.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := A) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact hal
  have hw0 : word st.data.dmem A = eLo m i j := by
    rw [hAd, keepA hpre (by omega) hb.frame hpre.sNw hpre.oS.symm hpre.sK (o := 16 * idx m i j) (by omega)]
    simp only [eLo, hlt, ↓reduceIte]
  have hw8 : word st.data.dmem (A + BitVec.ofNat 64 8) = eHi m i j := by
    rw [hAd, BitVec.add_assoc, ← BitVec.ofNat_add,
      keepA hpre (by omega) hb.frame hpre.sNw hpre.oS.symm hpre.sK (o := 16 * idx m i j + 8) (by omega)]
    simp only [eHi, hlt, ↓reduceIte]
  unfold jLeaf at ha
  ok_split ha with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine walk_then hp hfe hwf ⟨by simp only [a0, Stop.RetOk], trivial⟩ hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hww := hm'.sameOutside_range hwf a9 (r := 0) (sz := 328) (lo := 8 + 16 * j) (hi := 24 + 16 * j) rfl
    (hpre.kNw.mono (by omega)) (by simp)
  rw [show 24 + 16 * j - (8 + 16 * j) = 16 by omega] at hww
  have hwd : ∀ o, o + 8 ≤ 328 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym a.S.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 328) (by rw [a2]; rfl) rfl ho
  refine ⟨?_, Body.next hpre hb hj (fun q hq => kreg hm' a6 hq) ((hm'.regs .rsp _ a3).trans (eval_ptr rfl 120))
    ?_ ?_ hww (hm'.kept hwf) hm'.df ?_ ?_⟩
  · rw [a0] at hpc'
    rw [show st'.pc = _ from hpc']
    unfold nx
    split <;> rename_i h <;> simp only [show (j + 1 = 8) = (j = 7) by simp, h] <;> rfl
  · rw [hm'.regs .r13 _ a5]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
    rw [hb.r13, addN]
  · rw [hm'.regs .r12 _ a4]
    show BitVec.ofNat 64 (16 * j + 16) = _
    rw [show 16 * j + 16 = 16 * (j + 1) by omega]
  · rw [hwd _ (by omega), a7, ← hw0]
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl hsm (by decide), BitVec.add_zero]
  · rw [hwd _ (by omega), a8, ← hw8]
    exact load_eq (r := 1) rfl hsm (by decide)

/-- **A chunk's elements**: from element `j`'s turn to the copy. -/
theorem innerLoop {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState)
    (hI : Inner k m i j st) : Eventually (step1 Host.exe) (Inner k m i 8) st := by
  refine Sym.loop (Q := Inner k m i 8) (fun n st => ∃ j, n = 8 - j ∧ Inner k m i j st)
    (fun n st ⟨j, hn, hI⟩ => ?_) ⟨j, rfl, hI⟩
  by_cases h8 : j = 8
  · subst h8
    exact .done _ (.inl hI)
  · have hj8 : j < 8 := by have := hI.2.j8; omega
    refine Eventually.bind (iStep hp hpre hj8 st hI) fun st1 h1 => ?_
    rcases h1 with h1 | h1
    · exact .done _ (.inr ⟨8 - (j + 1), by omega, j + 1, rfl, h1⟩)
    · exact Eventually.mono (mStep hp hpre st1 h1) fun st2 h2 => .inr ⟨8 - (j + 1), by omega, j + 1, rfl, h2⟩

end

end

end X86.Pilot.NC32
