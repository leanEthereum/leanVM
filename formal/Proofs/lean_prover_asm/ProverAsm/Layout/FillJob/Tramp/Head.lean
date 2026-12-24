module

public import ProverAsm.Layout.FillJob.Tramp.Next

/-!
# The fills' trampolines: from the entry to the first task's head

`entry_step`: the claim is not empty, so the entry's walk reaches the first task's head (`c47`) with the task's frame
words stored, the memory as at the entry but in the frame (`MemOk`), nothing of the windows written.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Layout

public section

theorem edgeOk2_writes [Kraken.Labels] {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

section
variable [Host] {O : Offs} {x : Ctx} {k : Nat}

/-- **A walk's writes in the frame's first `hi` bytes.** -/
theorem frameWritesIn {env : Env} (h0 : env.regions[0]? = some (x.fr O, O.fsz + 8)) {S : SState}
    {d : MachineData} (hm : Match env S d) (hwf : env.WFRo) {lim : List (Nat × Nat × Nat)} {hi : Nat}
    (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ hi) (hw : writesWithin S lim = true) :
    SameOutside env.mem0 d.dmem (fun a ↦ ∃ i < hi, a = x.fr O + BitVec.ofNat 64 i) := by
  refine (hm.sameOutside_within hwf hw).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  obtain ⟨hq0, hqh⟩ := hlim q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨i, hi', e⟩ := addr_of_range (n := hi) (Nat.le_trans (Nat.le_add_right _ _) h1) (by omega)
  exact ⟨i, hi', e⟩

/-- **A walk's writes in the frame**: on the claim's stack. -/
theorem Ok.frameWrites (hx : Ok O x) {env : Env} (h0 : env.regions[0]? = some (x.fr O, O.fsz + 8)) {S : SState}
    {d : MachineData} (hm : Match env S d) (hwf : env.WFRo) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ O.fsz) (hw : writesWithin S lim = true) :
    SameOutside env.mem0 d.dmem (fun a ↦ scratchRet x.m0 x.S a) :=
  (frameWritesIn h0 hm hwf (hi := O.fsz) hlim hw).mono fun _ ⟨_, hi, e⟩ ↦ e ▸ (hx.frameByte (by omega)).1

omit [Host] in
theorem limF_ok : ∀ q ∈ limF O, q.1 = 0 ∧ q.2.2 ≤ O.fsz := by
  intro q hq; simp only [limF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_refl _⟩

/-- **The memory facts and the windows survive a change on the claim's stack.** -/
theorem Ok.stackChange (hx : Ok O x) {d d' : MachineData} {t c n : Nat} (hM : MemOk x d)
    (hW : WinOk x t c n d.dmem) (hk : Kept d.dmem d'.dmem) (hs : SameOutside d.dmem d'.dmem (fun a ↦ scratchRet x.m0 x.S a))
    (hdf : d'.df = false) : MemOk x d' ∧ WinOk x t c n d'.dmem :=
  ⟨hM.frame hx hk hs (fun _ h ↦ .inl h) hdf, hW.frame hs (fun _ h ↦ hx.stk_notWin h) hx.layout⟩

/-- **The entry, to the first task's head.** -/
theorem entry_step {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (ho : OffsOk O) (hx : Ok O x) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, At2 k x.m0 O.fsz (x.Out O) NoH (c47 O) (P47 O x) g st)
      ⟨x.m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) ho hx
  obtain ⟨S0, S1, hrun, hok⟩ := hw.wE
  have h0 : ((entry O).regions (g0 O x))[0]? = some (x.fr O, O.fsz + 8) := by rw [entry_regions hx]; rfl
  refine At2.walk hp hA hrun ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · exfalso
    have h := hc.1
    simp only [cE, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_true'] at h
    change BitVec.ult (g0 O x 4) (g0 O x 3) = false at h
    rw [g0_4 (O := O), g0_3 (O := O)] at h
    have h1 := hx.rsi; have h2 := hx.rdx; have h3 := hx.claim
    simp only [BitVec.ult, decide_eq_false_iff_not] at h
    omega
  · obtain ⟨hR, hT, h25⟩ := gE_base (k := k) hx
    have hreg := regions_rsT (c := c47 O) rfl hR
    have hwf := hA.wf
    have hs := hx.frameWrites h0 hm hwf limF_ok (edgeOk2_writes hok)
    have hk : Kept x.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hwf)
    obtain ⟨hM, hWin⟩ := hx.stackChange hx.memOk (winOk_init x) hk hs (hm.df.trans hx.df)
    have hAd : ∀ q ∈ (entry O).dirty, q = (0, 0, O.fsz) := fun q hq ↦ by cases hq
    have hro : ∀ r, 0 < r → r ≤ (envRegs O x).length → r ∈ (c47 O).ro := fun r h1 h2 ↦ by
      have h2' : r ≤ 6 := h2
      show r ∈ roT
      simp only [roT, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hal : ∀ q ∈ (c47 O).aliases, q.1.eval ((c47 O).envAt k (gE k O x) st'.data) =
        ((c47 O).envAt k (gE k O x) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦
      envAliases_ok (E := []) (by rw [List.append_nil]; exact hreg) hR q (by simpa [c47, base] using hq)
    have hP : P47 O x (gE k O x) st'.data := ⟨hR, hT, hM, by simp only [tk, h25]; exact hWin⟩
    exact .done _ ⟨_, hx.next (B := c47 O) (σ := σE) hA hm hpc (p := 3) (by decide) hok limF_ok h0 hAd rfl rfl hreg
      hx.envRegs_ok hro hal rfl hP⟩

end

end

end ProverAsm.Contract.Layout.FillTramp
