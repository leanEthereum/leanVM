module

public import ProverAsm.Bus.X64.Coarsen.Exit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Coarsen.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrCoarsen

/-!
# `gkr::coarsen`: the first loop

From the entry to the first loop's head (`entry_step`); the head (`h1_step`: the exit with an empty
`Vec` when no run is left, else the run); the run (`l1_step`: back to the head when it coarsens to
nothing, else `malloc(64)` through the GOT).
-/

namespace ProverAsm.Bus.X64.Coarsen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverX64V3Clmul.Bus.GkrCoarsen

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wH1 := run code (jumpTable code) cuts h1.i h1.S

sym_walk wL1 := run code (jumpTable code) cuts l1.i l1.S

theorem shl4_eq (x : BitVec 64) : x <<< 4 = BitVec.ofNat 64 (16 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  congr 1
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ones : List (Nat × Nat)}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}

/-! ## The entry's walk -/

/-- The entry's edge to `h1`: the slice's end, the first run, the bytes left. -/
def σE : List (Nat × Sym) :=
  [(19, .bin .add .W64 (.var 4) (.bin .shl .W64 (.var 3) (.lit 4))), (20, .var 4),
    (21, .bin .shl .W64 (.var 3) (.lit 4))]

/-- **From the entry to the first loop's head.** -/
theorem entry_step (hp : Placed code k) (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) h1 (PH1 rt σ0 m0 ones) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre hS
  obtain ⟨hdf, hrt0, -, hlen, -, -, -, -⟩ := pre_parts hpre
  have hn := len16 hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hrt : RtAt rt σ0 m0 σ0 st'.data :=
    rtAt_leaf (lim := [(0, 0, 96)]) hpre hS hA rfl rfl hm (by decide +kernel) (by decide +kernel)
      ⟨hrt0.2.1, hrt0.2.2.1, fun a h => .inl h⟩
  have h3 : (entry.envAt k (g0 m0) m0).vars 3 = reg m0 .rdx := g0_reg .rdx
  have h4 : (entry.envAt k (g0 m0) m0).vars 4 = reg m0 .rsi := g0_reg .rsi
  refine .done _ ⟨_, hA.next (B := h1) hm hpc (σ := σE) (p := 3) (lim := [(0, 0, 96)])
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨hm.df.trans hdf, hrt, 0, Nat.zero_le _, ⟨?_, ?_⟩, ?_, by simp [outOf, ProverAsm.Model.Gkr.coarsen]⟩⟩
  · show (Sym.bin .add .W64 (.var 4) (.bin .shl .W64 (.var 3) (.lit 4))).eval _ = _
    simp only [Sym.eval, add64, shl4, h3, h4]
    rw [shl4_eq, hlen]
  · show (Sym.var 4).eval _ = _
    simp only [Sym.eval, h4, Nat.mul_zero, BitVec.add_zero]
  · show ((Sym.bin .shl .W64 (.var 3) (.lit 4)).eval _).toNat = _
    simp only [Sym.eval, shl4, h3]
    rw [shl4_toNat _ (by rw [hlen]; omega), hlen, Nat.sub_zero]

/-! ## The runs -/

/-- The address of run `j`, as `toNat`. -/
theorem run_addr (hpre : CoarsenPre rt S σ0 ones m0) {j i : Nat} (hj : 16 * j + i < 16 * ones.length) :
    (reg m0 .rsi + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 i).toNat =
      (reg m0 .rsi).toNat + 16 * j + i := by
  obtain ⟨-, -, -, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨⟨hnw, -⟩, -⟩ := hall (reg m0 .rsi, 16 * ones.length) (by simp)
  unfold NoWrap at hnw
  simp only at hnw
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]

/-- **Run `j`'s bytes**: not wrapping, apart from the frame and the result, the function's to
read. -/
theorem run_facts (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) {j : Nat}
    (hj : j < ones.length) :
    let b := reg m0 .rsi + BitVec.ofNat 64 (16 * j)
    NoWrap b 16 ∧ Apart b 16 (rspOf m0 - BitVec.ofNat 64 96) 104 ∧ Apart b 16 (reg m0 .rdi) 24 ∧
      ∀ i < 16, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  intro b
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨-, -, -, -, -, ⟨hall, hpw⟩, -⟩ := pre_parts hpre
  obtain ⟨⟨hnw, hap⟩, -⟩ := hall (reg m0 .rsi, 16 * ones.length) (by simp)
  have hb : b.toNat = (reg m0 .rsi).toNat + 16 * j := by
    have := run_addr hpre (j := j) (i := 0) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this
    exact this
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
    List.Pairwise.nil, and_true] at hpw
  unfold NoWrap at hnw
  unfold Apart at hap hpw
  rw [rsp_sub hS0] at hap
  simp only at hnw hap hpw
  refine ⟨by unfold NoWrap; omega, by unfold Apart; rw [hb, rsp_sub (by omega)]; omega,
    by unfold Apart; rw [hb]; omega, fun i hi => ?_⟩
  have := ones_mine hpre (i := 16 * j + i) (by omega)
  show Mine σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 i)
  rw [addr_add]
  exact this

/-- **Run `j`'s words** at the entry: its start and end. -/
theorem run_words (hpre : CoarsenPre rt S σ0 ones m0) {j : Nat} (hj : j < ones.length) :
    UsizeAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0) ones[j].1 ∧
      UsizeAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) ones[j].2 := by
  obtain ⟨-, -, -, -, hr, -⟩ := pre_parts hpre
  obtain ⟨h1, h2⟩ := hr.2 j hj
  rw [addr_add, Nat.add_zero]
  rw [addr_add]
  exact ⟨h1, h2⟩

/-! ## The first loop's head -/

/-- The empty result. -/
theorem nil_post (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) {d : MachineData}
    (hsv : Saved m0 d) (hdf : d.df = false)
    (hso : SameOutside m0.dmem d.dmem (fun a => InRange (rspOf m0 - BitVec.ofNat 64 96) 96 a ∨
      InRange (reg m0 .rdi) 24 a ∨ σ0.own a ∨ Unm m0 a ∨ Out σ0 S m0 a))
    (hrt : RtAt rt σ0 m0 σ0 d) (hc : UsizeAt d.dmem (reg m0 .rdi) 0)
    (hpw : UsizeAt d.dmem (off (reg m0 .rdi) 8) 8) (hl : UsizeAt d.dmem (off (reg m0 .rdi) 16) 0)
    (hnil : ProverAsm.Model.Gkr.coarsen ones 1 = []) : CoarsenPost rt S σ0 ones m0 d :=
  post_of hpre hS (p := 8#64) hsv hdf hso hrt (fun _ h => h) hc hpw hl (by rw [hnil]; rfl)
    (Nat.le_refl _) (by decide) (by decide) (by decide)
    (by rw [hnil]; exact ⟨by unfold NoWrap; decide, fun i h => absurd h (Nat.not_lt_zero _)⟩)
    (.inl rfl)

/-- The ghosts of `h1`'s state. -/
theorem h1_vars {g : Nat → BitVec 64} {d : MachineData} (j : Nat) : (h1.envAt k g d).vars j = g j := rfl

/-- **The first loop's head**: the exit with no run left, else the run. -/
theorem h1_step (hp : Placed code k) (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) h1 (PH1 rt σ0 m0 ones) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 ones m0 st' ∨
      At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) l1 (PL1 rt σ0 m0 ones) g st') st := by
  obtain ⟨hdf, hrt, j, hj, hpos, h21, hout⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wH1 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no run left: the empty `Vec`
    have hc1 : (BinOp.apply .and .W64 (g 21) (g 21) == 0#64) = true := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64, h1_vars] using this
    have h0 : g 21 = 0#64 := by simpa [and64] using hc1
    have hjn : j = ones.length := by rw [h0] at h21; simp at h21; omega
    subst hjn
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
    have hrt' := rtAt_leaf (lim := [(1, 0, 24)]) hpre hS hA rfl rfl hm (by decide +kernel)
      (by decide +kernel) hrt
    have hb1 : (h1.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
      have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
      show some (g 5, 24) = _; rw [h5]
    have w0 := usize_leaf (off := 0) (v := .lit 0) hm hb1 (by decide) (by decide +kernel)
    have w8 := usize_leaf (off := 8) (v := .lit 8) hm hb1 (by decide) (by decide +kernel)
    have w16 := usize_leaf (off := 16) (v := .lit 0) hm hb1 (by decide) (by decide +kernel)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    refine .done _ (.inl (.inl ⟨e1, e2, nil_post hpre hS e3 ((df_leaf hm).trans hdf)
      (exit_frame hpre hS hA rfl rfl (by decide +kernel) e4) hrt' w0 w8 w16 ?_⟩))
    simpa only [outOf, List.take_length] using hout
  · -- a run left
    have hc1 : (BinOp.apply .and .W64 (g 21) (g 21) == 0#64) = false := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64, h1_vars] using this
    have h0 : g 21 ≠ 0#64 := by simpa [and64] using hc1
    have hjn : j < ones.length := by
      have : (g 21).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    obtain ⟨hnw, hapf, hapr, hmine⟩ := run_facts hpre hS hjn
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have h20 : g 20 = reg m0 .rsi + BitVec.ofNat 64 (16 * j) := hpos.2
    have h17 := base17 hA
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    refine .done _ (.inr (hA.next (B := l1) hm hpc (σ := []) (p := 3) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(df_leaf hm).trans hdf, rtAt_leaf (lim := []) hpre hS hA rfl rfl hm (by decide +kernel)
        (by decide +kernel) hrt, j, hjn, hpos, h21, hout⟩))
    intro r hr b n hb
    have hr3 : r = 3 := by
      have := regions_lt (B := l1.toCut) hb
      have : l1.rs.length = 4 := rfl
      omega
    subst hr3
    have hb' : (b, n) = (g 20, 16) := by
      have : (some (g 20, 16) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      exact (Option.some.inj this).symm
    simp only [Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [h20]
    refine ⟨fun i hi => hk _ (hmine i hi).1, hnw, fun r2 b2 n2 hne hb2 hro => ?_,
      fun _ i hi => (hmine i hi).not_out hpre, fun h => by simp [l1] at h⟩
    match r2, hb2 with
    | 0, hb2 =>
      have : (some (g 17, 104) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rw [h17]; exact hapf
    | 1, hb2 =>
      have : (some (g 5, 24) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rw [h5]; exact hapr
    | 2, _ => exact absurd hro (by simp [l1])
    | 3, _ => exact absurd rfl hne

end

end

end ProverAsm.Bus.X64.Coarsen
