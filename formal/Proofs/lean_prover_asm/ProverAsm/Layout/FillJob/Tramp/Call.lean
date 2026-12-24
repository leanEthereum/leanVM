module

public import ProverAsm.Layout.FillJob.Tramp.Head
public import ProverAsm.Witness.X64.Tramp.Stream

/-!
# The fills' trampolines: the calls of `memcpy`

At every call RSP is the frame's base `fr` (the return address at the frame's offset `0`); `memcpy`'s stack, the
`x.Sm` bytes below it, lies in the outer stack (`Ok.calleeLow`, `Ok.calleeStack`).

`Ok.memcpyCall`: a call of `memcpy` from cut `A` to cut `B` of the frame, its destination either a range of the frame
(`clim`) or outer memory, the caller's facts at the return from the copy.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout
open ProverAsm.Witness.X64.Tramp (Copied)

public section

section
variable [Host] {O : Offs} {x : Ctx} {k : Nat}

/-- `memcpy`'s scratch at a call lies in the outer stack. -/
theorem Ok.calleeLow (hx : Ok O x) {m1 : MachineData} (hr : rspOf m1 = x.fr O) {a : BitVec 64}
    (h : scratch m1 x.Sm a) : InRange x.lo (x.fr O - x.lo).toNat a := by
  have hf := hx.fr_toNat; have hl := hx.lo_le_fr; have hlo := hx.lo_toNat
  have e : (x.fr O - BitVec.ofNat 64 x.Sm).toNat = (x.fr O).toNat - x.Sm := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (x.fr O).isLt
    rw [Nat.mod_eq_of_lt (by omega : x.Sm < 2 ^ 64)]
    omega
  simp only [scratch, InRange, hr] at h ⊢
  rw [BitVec.toNat_sub, e] at h
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := a.isLt; have := (x.fr O).isLt; have := x.lo.isLt
  omega

/-- `memcpy`'s stack at a call: its scratch and the return address, on the claim's stack. -/
theorem Ok.calleeStack (hx : Ok O x) {m1 : MachineData} (hr : rspOf m1 = x.fr O)
    (hk : Kept x.m0.dmem m1.dmem) : StackOk m1 x.Sm := by
  have hf := hx.fr_toNat; have hl := hx.lo_le_fr; have hlo := hx.lo_toNat; have := hx.rsp0_lt
  have := hx.big; have h1 : x.S ≤ x.rsp0.toNat := hx.stack.1
  refine ⟨by rw [hr]; omega, by rw [hr]; omega, fun i hi ↦ hk _ (hx.stackMapped (hx.stackOf ?_ ?_))⟩ <;>
  · rw [hr, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x.Sm < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    have := (x.fr O).isLt
    omega

/-- The ghosts after a call without results. -/
theorem gC_nil {σ : List (Nat × Sym)} {env : Env} {d : MachineData} : gC σ [] [] env d = gOf σ env := rfl

/-- **A call of `memcpy`** from cut `A` to cut `B` of the frame (`B`'s regions no new ones): its destination a range
of the frame (`clim`) or outer memory, its scratch outer memory; the facts at `B` from the copy. -/
theorem Ok.memcpyCall (hx : Ok O x) (hspec : MemcpySpec x.Sm) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH A P g st) (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i) {σ : List (Nat × Sym)}
    {p : Nat} {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 σ [] [] A B p S lim clim [] = true)
    (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ O.fsz)
    (hp : B.rs.length ≤ p) (hA0 : (A.regions g)[0]? = some (x.fr O, O.fsz + 8))
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, O.fsz)) (hAborn : A.born = []) (hBd : B.dirty = [(0, 0, O.fsz)])
    (hB0 : (B.regions (gOf σ (A.envAt k g st.data)))[0]? = some (x.fr O, O.fsz + 8)) (hbd : B.bounds = [])
    (hclim : ∀ q ∈ clim, q.1 = 0 ∧ q.2.2 ≤ O.fsz)
    (hrsp : rspOf st1.data = x.fr O) (hdf : st1.data.df = false) (hpre : MemcpyPre st1.data)
    (hsc : ∀ j < (reg st1.data .rdx).toNat, ¬ scratch st1.data x.Sm (reg st1.data .rdi + BitVec.ofNat 64 j))
    (hdW : ∀ a, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a →
      InLim (A.envAt k g st.data) clim a ∨ x.Out O a)
    (hal : ∀ st2 : MachineState, ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st2.data) =
        (B.envAt k (gOf σ (A.envAt k g st.data)) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : ∀ st2 : MachineState,
      Copied st1.data.dmem st2.data.dmem (reg st1.data .rdi) (reg st1.data .rsi) (reg st1.data .rdx).toNat →
      SameOutside st1.data.dmem st2.data.dmem
        (fun a ↦ InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a ∨ scratch st1.data x.Sm a) →
      Kept st1.data.dmem st2.data.dmem → (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      st2.data.df = false → P' (gOf σ (A.envAt k g st.data)) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ At2 k x.m0 O.fsz (x.Out O) NoH B P' (gOf σ (A.envAt k g st.data)) st2) st1 := by
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have h0A : (A.envAt k g st.data).regions[0]? = some (x.fr O, O.fsz + 8) := hA0
  refine At2.call hA hm hpc hspec ⟨hpre, hx.calleeStack hrsp hk1, hdf⟩ hi (σ := σ) (res := []) (resM := [])
    (p := p) (lim := lim) (clim := clim) (cp := [])
    (Rc := fun a ↦ scratch st1.data x.Sm a ∨
      (InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a ∧ x.Out O a)) hok fun st2 ⟨hup, hdf2⟩ ↦ ?_
  obtain ⟨hc, hso, hk, hsv⟩ := Copied.of_memcpy hup hpre.2.2.1 hsc
  have rc : ∀ a, (scratch st1.data x.Sm a ∨
      (InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a ∧ x.Out O a)) → x.Out O a := fun a h ↦
    h.elim (fun h ↦ .inl (hx.calleeLow hrsp h)) (·.2)
  have h0B : ∀ d, (B.envAt k (gC σ [] [] (A.envAt k g st.data) d) d).regions[0]? = some (x.fr O, O.fsz + 8) :=
    fun _ ↦ hB0
  refine ⟨⟨hso.mono fun a h ↦ ?_, fun a h ↦ .inl (rc a h), fun r b n hb j hj hrc ↦ ?_, hk, hsv⟩,
    (fun c hc ↦ by cases hc), fresh2_none hp, hal st2, (fun q hq ↦ by rw [hbd] at hq; cases hq),
    fun a ha ↦ ?_, hP st2 hc hso hk hsv hdf2⟩
  · rcases h with h | h
    · rcases hdW a h with h' | h'
      · exact .inl h'
      · exact .inr (.inl (.inr ⟨h, h'⟩))
    · exact .inr (.inl (.inl h))
  · exact hA.outer r b n hb (by rw [hAborn]; exact List.not_mem_nil) j hj (rc _ hrc)
  · rcases ha with ha | ha
    · refine .inl ?_
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
      have hq0 : q.1 = 0 ∧ q.2.2 ≤ O.fsz := by
        rcases List.mem_append.mp hq with h | h
        · rcases List.mem_append.mp h with h | h
          · rw [hAd q h]; exact ⟨rfl, le_refl _⟩
          · exact hlim q h
        · exact hclim q h
      rw [hq0.1, h0A, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hBd]
      exact ⟨_, List.mem_singleton_self _, _, _, h0B st2.data, by simp only; omega, by simp only; omega⟩
    · exact ha.elim

end

end

end ProverAsm.Contract.Layout.FillTramp
