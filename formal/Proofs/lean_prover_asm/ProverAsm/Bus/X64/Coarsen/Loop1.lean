module

public import ProverAsm.Bus.X64.Coarsen.Exit
public import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.RtPost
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

open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)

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
      (fun st => ∃ g, At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) h1 (PH1 rt σ0 m0 ones) g st (rtRel σ0.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hA := (entry_at (k := k) hpre hS).toRel (rel := rtRel σ0.own)
  obtain ⟨hdf, hrt0, -, hlen, -, -, -, -⟩ := pre_parts hpre
  have hn := len16 hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hrt : RtAt rt σ0 m0 σ0 st'.data :=
    rtAt_leaf (lim := [(0, 0, 96)]) hpre.base hS hA rfl rfl hm (by decide +kernel) (by decide +kernel)
      ⟨hrt0.2.1, ⟨hrt0.2.2.1, hrt0.2.2.2.2.1, rfl, rfl⟩, fun a h => .inl h⟩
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
  obtain ⟨⟨hnw, -⟩, -⟩ := (pre_runs hpre (by omega)).1 (reg m0 .rsi, 16 * ones.length) (by simp)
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
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.base
  obtain ⟨hall, hpw⟩ := pre_runs hpre (by omega)
  obtain ⟨⟨hnw, hap⟩, -⟩ := hall (reg m0 .rsi, 16 * ones.length) (by simp)
  have hb : b.toNat = (reg m0 .rsi).toNat + 16 * j := by
    have := run_addr hpre (j := j) (i := 0) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this
    exact this
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
    List.Pairwise.nil, and_true] at hpw
  unfold NoWrap at hnw
  unfold Apart at hap hpw
  rw [toNat_sub_ofNat hS0] at hap
  simp only at hnw hap hpw
  refine ⟨by unfold NoWrap; omega, by unfold Apart; rw [hb, toNat_sub_ofNat (by omega)]; omega,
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

/-- The empty result, for a run that states what it keeps with `rtRel`. -/
theorem nil_post_rt (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) {d : MachineData}
    (hsv : SavedRel (rtRel σ0.own) m0 d) (hdf : d.df = false)
    (hso : SameOutside m0.dmem d.dmem (fun a => InRange (rspOf m0 - BitVec.ofNat 64 96) 96 a ∨
      InRange (reg m0 .rdi) 24 a ∨ σ0.own a ∨ Unm m0 a ∨ Out σ0 S m0 a))
    (hrt : RtAt rt σ0 m0 σ0 d) (hc : UsizeAt d.dmem (reg m0 .rdi) 0)
    (hpw : UsizeAt d.dmem (off (reg m0 .rdi) 8) 8) (hl : UsizeAt d.dmem (off (reg m0 .rdi) 16) 0)
    (hnil : ProverAsm.Model.Gkr.coarsen ones 1 = []) : CoarsenPost rt S σ0 ones m0 d :=
  post_of_rt hpre hS (p := 8#64) hsv hdf hso hrt (fun _ h => h) hc hpw hl (by rw [hnil]; rfl)
    (Nat.le_refl _) (by decide) (by decide) (by decide)
    (by rw [hnil]; exact ⟨by unfold NoWrap; decide, fun i h => absurd h (Nat.not_lt_zero _)⟩)
    (.inl rfl) (.inl ⟨rfl, rfl⟩)

/-- The ghosts of `h1`'s state. -/
theorem h1_vars {g : Nat → BitVec 64} {d : MachineData} (j : Nat) : (h1.envAt k g d).vars j = g j := rfl

/-- **The first loop's head**: the exit with no run left, else the run. -/
theorem h1_step (hp : Placed code k) (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) h1 (PH1 rt σ0 m0 ones) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 ones m0 st' ∨
      At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) l1 (PL1 rt σ0 m0 ones) g st' (rtRel σ0.own)) st := by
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
    have hrt' := rtAt_leaf (lim := [(1, 0, 24)]) hpre.base hS hA rfl rfl hm (by decide +kernel)
      (by decide +kernel) hrt
    have hb1 : (h1.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
      have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
      show some (g 5, 24) = _; rw [h5]
    have w0 := usize_leaf (off := 0) (v := .lit 0) hm hb1 (by decide) (by decide +kernel)
    have w8 := usize_leaf (off := 8) (v := .lit 8) hm hb1 (by decide) (by decide +kernel)
    have w16 := usize_leaf (off := 16) (v := .lit 0) hm hb1 (by decide) (by decide +kernel)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    refine .done _ (.inl (.inl ⟨e1, e2, nil_post_rt hpre hS e3 ((df_leaf hm).trans hdf)
      (exit_frame hpre.base hS hA rfl rfl (by decide +kernel) e4) hrt' w0 w8 w16 ?_⟩))
    simpa only [outOf, List.take_length] using hout
  · -- a run left
    have hc1 : (BinOp.apply .and .W64 (g 21) (g 21) == 0#64) = false := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64, h1_vars] using this
    have h0 : g 21 ≠ 0#64 := by simpa [and64] using hc1
    have hjn : j < ones.length := by
      have : (g 21).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    obtain ⟨hnw, hapf, hapr, hmine⟩ := run_facts hpre hS hjn
    have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have h20 : g 20 = reg m0 .rsi + BitVec.ofNat 64 (16 * j) := hpos.2
    have h17 := base17 hA
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    refine .done _ (.inr (hA.next (B := l1) hm hpc (σ := []) (p := 3) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(df_leaf hm).trans hdf, rtAt_leaf (lim := []) hpre.base hS hA rfl rfl hm (by decide +kernel)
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
    refine ⟨fun i hi => hk.getRt (hmine i hi).2.1 (hmine i hi).1, hnw, fun r2 b2 n2 hne hb2 hro => ?_,
      fun _ i hi => (hmine i hi).not_out hpre.base, fun h => by simp [l1] at h⟩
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

/-! ## The run -/

/-- The run's words in the current state, read by loads of region `r` at base `g 20`. -/
theorem run_loads {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk c = true) {j r : Nat}
    (hj : j < ones.length) (h20 : g 20 = reg m0 .rsi + BitVec.ofNat 64 (16 * j))
    (hb : (c.envAt k g st.data).regions[r]? = some (g 20, 16)) :
    (c.envAt k g st.data).load r 0 8 = BitVec.ofNat 64 ones[j].1 ∧
      (c.envAt k g st.data).load r 8 8 = BitVec.ofNat 64 ones[j].2 := by
  obtain ⟨w1, w2⟩ := run_words hpre hj
  obtain ⟨-, -, -, hmine⟩ := run_facts hpre hS hj
  have he : ∀ o < 16, st.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) =
      m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) :=
    fun o ho => mine_kept hpre.base hS hA hc (hmine o ho)
  refine ⟨load_usize hb ?_, load_usize hb ?_⟩
  · rw [h20]
    exact UsizeAt.of_eq w1 fun i hi => by rw [addr_add]; exact he (0 + i) (by omega)
  · rw [h20]
    exact UsizeAt.of_eq w2 fun i hi => by rw [addr_add]; exact he (8 + i) (by omega)

end

/-! ## The machine's test of a run -/

theorem ceil_ofNat {x : Nat} (hx : x < 2 ^ 64) :
    (BinOp.apply .sub .W64 (BitVec.ofNat 64 x) (BinOp.apply .shr .W64 (BitVec.ofNat 64 x) 1#64)).toNat =
      (x + 1) / 2 := by
  rw [sub64, shr1, ceil_half, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

theorem floor_ofNat {y : Nat} (hy : y < 2 ^ 64) :
    (BinOp.apply .shr .W64 (BitVec.ofNat 64 y) 1#64).toNat = y / 2 := by
  rw [shr1, floor_half, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy]

/-- **The test of a run**: its coarsening is not empty. -/
theorem run_test {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .ult .W64
      (BinOp.apply .sub .W64 (BitVec.ofNat 64 x) (BinOp.apply .shr .W64 (BitVec.ofNat 64 x) 1#64))
      (BinOp.apply .shr .W64 (BitVec.ofNat 64 y) 1#64) = decide ((x + 1) / 2 < y / 2) := by
  rw [ult64, ceil_ofNat hx, floor_ofNat hy]

/-- The next run's address. -/
theorem next16 (x : BitVec 64) (j : Nat) :
    x + BitVec.ofNat 64 (16 * j) + BitVec.ofInt 64 16 = x + BitVec.ofNat 64 (16 * (j + 1)) := by
  rw [BitVec.add_assoc, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add,
    show 16 * j + 16 = 16 * (j + 1) by omega]

/-- The empty run's edge to `h1`. -/
def σA : List (Nat × Sym) :=
  [(20, .ptr 3 16), (21, .bin .add .W64 (.lit 18446744073709551600) (.var 21))]

/-- The run's coarsened start and end. -/
def ceilS : Sym := .bin .sub .W64 (.load 3 0 8) (.bin .shr .W64 (.load 3 0 8) (.lit 1))
def floorS : Sym := .bin .shr .W64 (.load 3 8 8) (.lit 1)

/-- The call of `malloc`'s edge to `pm`. -/
def σM : List (Nat × Sym) := [(20, .ptr 3 16), (23, ceilS), (24, floorS)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {ones : List (Nat × Nat)}
  {m0 : MachineData}

/-! ## The stack of a callee -/

/-- A callee's stack, entered 96 bytes below the entry's RSP with `Sr` bytes, is the function's. -/
theorem callee_stack (hB : Base rt S σ0 m0) (hSr : Sr + 96 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 96) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 88 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  have h96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 96 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 96 - Sr :=
    by rw [toNat_sub_ofNat (by omega), h96]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack is the function's outer memory. -/
theorem callee_out (hB : Base rt S σ0 m0) (hSr : Sr + 96 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 96) {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  have h96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 96 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 96 - Sr :=
    by rw [toNat_sub_ofNat (by omega), h96]
  rw [inRange_iff (by omega), h3] at ha
  refine .inr ?_
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- **A callee's stack**, entered 96 bytes below the entry's RSP: its `Sr` bytes data memory. -/
theorem callee_stackOk (hB : Base rt S σ0 m0) (hSr : Sr + 96 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 96) (hk : Kept m0.dmem d.dmem) : StackOk d Sr := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  have h96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
  refine ⟨by rw [hd, h96]; omega, by rw [hd, h96]; omega, fun i hi => ?_⟩
  have := hk _ (hB.1.1.2.2 (S - 96 - Sr + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 96 - Sr + i) =
      rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
      toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega), h96]; omega), toNat_sub_ofNat (by omega), h96]
    omega
  rwa [he] at this

/-- **A callee's stack** under the runtime's kept memory (`rtRel`): its `Sr` bytes data memory. -/
theorem callee_stackOk_rt (hB : Base rt S σ0 m0) (hSr : Sr + 96 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 96) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) :
    StackOk d Sr := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  have h96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
  refine ⟨by rw [hd, h96]; omega, by rw [hd, h96]; omega, fun i hi => ?_⟩
  have hsc : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 96 - Sr + i)) := by
    unfold scratchRet
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega),
      toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  have := hk.getRt (hB.1.2.2.2.1 _ hsc) (hB.1.1.2.2 (S - 96 - Sr + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 96 - Sr + i) =
      rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
      toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega), h96]; omega), toNat_sub_ofNat (by omega), h96]
    omega
  rwa [he] at this

/-- **A callee's runtime precondition**, entered 96 bytes below the entry's RSP. -/
theorem callee_rtPre (hB : Base rt S σ0 m0) (hSr : Sr + 96 ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 96) (hk : Kept m0.dmem d.dmem)
    (hrt : RtAt rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  refine ⟨callee_stackOk hB hSr hd hk, hrt.1, hrt.2.1.1, fun a ha ho => ?_, hrt.got,
    fun l hl i hi h => hB.1.2.2.2.2.2 l hl i hi (callee_stack hB hSr hd h).1⟩
  obtain ⟨hs, -⟩ := callee_stack hB hSr hd ha
  obtain ⟨hm, hn⟩ := stack_ok hB hs
  rcases hrt.2.2 a ho with h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **A callee's runtime precondition** under `rtRel`, entered 96 bytes below the entry's RSP. -/
theorem callee_rtPre_rt (hB : Base rt S σ0 m0) (hSr : Sr + 96 ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 96) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hrt : RtAt rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  refine ⟨callee_stackOk_rt hB hSr hd hk, hrt.1, hrt.2.1.1, fun a ha ho => ?_, hrt.got,
    fun l hl i hi h => hB.1.2.2.2.2.2 l hl i hi (callee_stack hB hSr hd h).1⟩
  obtain ⟨hs, -⟩ := callee_stack hB hSr hd ha
  obtain ⟨hm, hn⟩ := stack_ok hB hs
  rcases hrt.2.2 a ho with h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- The GOT slot's base ghost is the slot's address, at a cut that places it. -/
theorem got18 {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 96 Out' H c P g st (rtRel σ0.own)) (hrs : c.rs[2]? = some (18, 8))
    (hl : c.S.labels.lookup (gotLabel "malloc") = some 2) : g 18 = gotAddr "malloc" := by
  have hb : (c.envAt k g st.data).regions[2]? = some (g 18, 8) := by
    show (c.regions g)[2]? = _; rw [Cut.regions_get, hrs]; rfl
  rw [← Env.base_eq hb]
  exact hA.m.labels _ _ hl

/-- **`l1`'s regions**: the frame, or bytes the function only reads. -/
theorem l1_regions (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) l1 (PL1 rt σ0 m0 ones) g st (rtRel σ0.own))
    {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (l1.envAt k g d).regions[r]? = some (b, n)) :
    (b = rspOf m0 - BitVec.ofNat 64 96 ∧ n = 104) ∨ ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, j, hj, hpos, -, -⟩ := hA.p
  have hr : (l1.envAt k g d).regions = [(g 17, 104), (g 5, 24), (g 18, 8), (g 20, 16)] := rfl
  rw [hr] at h
  match r, h with
  | 0, h =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨base17 hA, rfl⟩
  | 1, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    exact .inr fun i hi => h5 ▸ res_mine hpre.base hi
  | 2, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [got18 hA rfl rfl]
    exact .inr fun i hi => (got_mine hpre.base (by decide) hi).1
  | 3, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hpos.2]
    exact .inr (run_facts hpre hS hj).2.2.2
  | r + 4, h => simp at h

/-- **The run**: back to the head when it coarsens to nothing, else `malloc(64)`. -/
theorem l1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 96 ≤ S)
    (hpre : CoarsenPre rt S σ0 ones m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) l1 (PL1 rt σ0 m0 ones) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) h1 (PH1 rt σ0 m0 ones) g' st' (rtRel σ0.own) ∧
        jOf m0 g' = jOf m0 g + 1) ∨
      (∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 m0 ones) g' st' (rtRel σ0.own) ∧
        jOf m0 g' = jOf m0 g + 1)) st := by
  have hS : 96 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.base
  obtain ⟨hdf, hrt, j, hj, hpos, h21, hout⟩ := hA.p
  have h20 : g 20 = reg m0 .rsi + BitVec.ofNat 64 (16 * j) := hpos.2
  have hb3 : (l1.envAt k g st.data).regions[3]? = some (g 20, 16) := rfl
  obtain ⟨hx0, hy0⟩ := run_loads hpre hS hA (by decide +kernel) hj h20 hb3
  have hx := (run_words hpre hj).1.1
  have hy := (run_words hpre hj).2.1
  have hstep := coarsen_take_succ ones hj
  have h3 : (l1.envAt k g st.data).base 3 = g 20 := Env.base_eq hb3
  have hg20 : (Sym.ptr 3 16).eval (l1.envAt k g st.data) =
      reg m0 .rsi + BitVec.ofNat 64 (16 * (j + 1)) := by
    show (l1.envAt k g st.data).base 3 + BitVec.ofInt 64 16 = _
    rw [h3, h20, next16]
  have hceil : (ceilS.eval (l1.envAt k g st.data)).toNat = (ones[j].1 + 1) / 2 := by
    show (BinOp.apply .sub .W64 ((l1.envAt k g st.data).load 3 0 8)
      (BinOp.apply .shr .W64 ((l1.envAt k g st.data).load 3 0 8) (BitVec.ofNat 64 1))).toNat = _
    rw [hx0]; exact ceil_ofNat hx
  have hfloor : (floorS.eval (l1.envAt k g st.data)).toNat = ones[j].2 / 2 := by
    show (BinOp.apply .shr .W64 ((l1.envAt k g st.data).load 3 8 8) (BitVec.ofNat 64 1)).toNat = _
    rw [hy0]; exact floor_ofNat hy
  have htest : (SBool.cmp .ult .W64 ceilS floorS).eval (l1.envAt k g st.data) =
      decide ((ones[j].1 + 1) / 2 < ones[j].2 / 2) := by
    show CmpOp.apply .ult .W64 (ceilS.eval _) (floorS.eval _) = _
    rw [ult64, hceil, hfloor]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wL1 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the run coarsens to nothing
    have hc1 : (SBool.cmp .ult .W64 ceilS floorS).eval (l1.envAt k g st.data) = false := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_true'] at this
      exact this
    rw [htest] at hc1
    have hlt : ¬ (ones[j].1 + 1) / 2 < ones[j].2 / 2 := by simpa using hc1
    refine .done _ (.inl ⟨_, hA.next (B := h1) hm hpc (σ := σA) (p := 3) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(df_leaf hm).trans hdf, rtAt_leaf (lim := []) hpre.base hS hA rfl rfl hm (by decide +kernel)
        (by decide +kernel) hrt, j + 1, hj, ⟨hpos.1, hg20⟩, ?_, ?_⟩,
      by rw [jOf_eq hpre hj hg20, jOf_eq hpre hj.le h20]⟩)
    · show (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (g 21)).toNat = _
      rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := (g 21).isLt
      omega
    · show ProverAsm.Model.Gkr.coarsen (ones.take (j + 1)) 1 = []
      rw [hstep, show ProverAsm.Model.Gkr.coarsen (ones.take j) 1 = [] from hout]
      simp [hlt]
  · -- `malloc(64)`
    have hc1 : (SBool.cmp .ult .W64 ceilS floorS).eval (l1.envAt k g st.data) = true := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at this
      exact this
    rw [htest] at hc1
    have hlt : (ones[j].1 + 1) / 2 < ones[j].2 / 2 := by simpa using hc1
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have h17 := base17 hA
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 96 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (l1.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := l1.envAt k g st.data) (b := g 17) (n := 104) rfl, h17]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = BitVec.ofNat 64 64 := hm.regs .rdi (.lit 64) rfl
    have hrt1 : RtAt rt σ0 m0 σ0 st1.data :=
      rtAt_leaf (lim := [(0, 0, 96)]) hpre.base hS hA rfl rfl hm (by decide +kernel) (by decide +kernel) hrt
    have hPc := callee_rtPre_rt hpre.base hSr hrsp hk0 hrt1
    have h96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
    refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, by rw [hrdi]; decide, (df_leaf hm).trans hdf⟩ rfl
      (σ := σM) (res := [(.rax, 22)]) (resM := []) (p := 2) (lim := [(0, 0, 96)]) (clim := [])
      (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inr ⟨_, h, by rw [jOf_eq hpre hj hg20, jOf_eq hpre hj.le h20]⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    have hinv := hpost.inv
    have hapart := hpost.apart
    have hgot := hpost.got
    refine ⟨CallEff.of_rt hpost hk0 (fun a h => .inl h) (fun a h => .inl (.inl h))
        (fun a h => .inl (callee_out hpre.base hSr hrsp h)) (fun a h => h.elim)
        (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 22)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
    · -- the callee's footprint misses `l1`'s regions
      have hnw := hA.wf.noWrap r b n hr
      have hsc : ∀ {a : BitVec 64}, scratch st1.data Sr a → a.toNat < (rspOf m0).toNat - 96 ∧
          scratchRet m0 S a := fun {a} ha => by
        have hs : scratchRet st1.data Sr a := by
          unfold scratch at ha; unfold scratchRet
          rw [hrsp] at ha ⊢
          have h3 : (rspOf m0 - BitVec.ofNat 64 96 - BitVec.ofNat 64 Sr).toNat =
              (rspOf m0).toNat - 96 - Sr := by rw [toNat_sub_ofNat (by omega), h96]
          rw [inRange_iff (by omega), h3] at ha ⊢
          omega
        refine ⟨?_, (callee_stack hpre.base hSr hrsp hs).1⟩
        unfold scratch at ha
        rw [hrsp] at ha
        have h3 : (rspOf m0 - BitVec.ofNat 64 96 - BitVec.ofNat 64 Sr).toNat =
            (rspOf m0).toNat - 96 - Sr := by rw [toNat_sub_ofNat (by omega), h96]
        rw [inRange_iff (by omega), h3] at ha
        omega
      rcases l1_regions hpre hS hA hr with ⟨rfl, rfl⟩ | hmine
      · have hfr : (rspOf m0 - BitVec.ofNat 64 96 + BitVec.ofNat 64 i).toNat =
            (rspOf m0).toNat - 96 + i := by rw [toNat_add_ofNat _ _ (by omega), h96]
        rcases h with h | h | h
        · exact (frame_ok hpre.base hS (by rw [hfr]; omega) (by rw [hfr]; omega)).2.1 h
        · have := (hsc h).1; rw [hfr] at this; omega
        · exact h
      · rcases h with h | h | h
        · exact (hmine i hi).2.1 h
        · exact (hmine i hi).2.2 (hsc h).2
        · exact h
    · -- after the call
      have hg : ∀ q, (sv σM q).eval (l1.envAt k g st.data) =
          gC σM [(.rax, 22)] [] (l1.envAt k g st.data) st2.data q ∨ q = 22 := fun q => by
        by_cases hq : q = 22
        · exact .inr hq
        · refine .inl ?_
          unfold gC
          rw [List.find?_eq_none.mpr (by
            intro x hx
            simp only [List.mem_singleton] at hx
            subst hx
            simp only [beq_iff_eq]
            exact fun h => hq h.symm)]
          rfl
      have e19 : gC σM [(.rax, 22)] [] (l1.envAt k g st.data) st2.data 19 = g 19 :=
        ((hg 19).resolve_right (by decide)).symm
      have e20 : gC σM [(.rax, 22)] [] (l1.envAt k g st.data) st2.data 20 =
          reg m0 .rsi + BitVec.ofNat 64 (16 * (j + 1)) := by
        rw [← (hg 20).resolve_right (by decide)]; exact hg20
      have e23 : (gC σM [(.rax, 22)] [] (l1.envAt k g st.data) st2.data 23).toNat =
          (ones[j].1 + 1) / 2 := by rw [← (hg 23).resolve_right (by decide)]; exact hceil
      have e24 : (gC σM [(.rax, 22)] [] (l1.envAt k g st.data) st2.data 24).toNat =
          ones[j].2 / 2 := by rw [← (hg 24).resolve_right (by decide)]; exact hfloor
      have e22 : gC σM [(.rax, 22)] [] (l1.envAt k g st.data) st2.data 22 = reg st2.data .rax := rfl
      refine ⟨hdf2, ⟨j + 1, hj, ⟨e19 ▸ hpos.1, e20⟩, ?_⟩, σ1,
        ⟨hinv, ⟨hapart, hpost.got, hpost.threads⟩, fun a h => ?_⟩, ?_⟩
      · show ProverAsm.Model.Gkr.coarsen (ones.take (j + 1)) 1 = _
        rw [hstep, show ProverAsm.Model.Gkr.coarsen (ones.take j) 1 = [] from hout, e23, e24]
        simp [hlt]
      · rcases hpost.owns a h with h | h | h
        · exact .inl h
        · exact (hk0.isNoneRt h).elim (fun h => .inl h) .inr
        · exact h.elim
      · rw [e22]
        rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, hal16, hl⟩
        · exact .inl ⟨h0, hl⟩
        · have h64 : (reg st1.data .rdi).toNat = 64 := by rw [hrdi]; rfl
          rw [h64] at hl hH hal16
          refine .inr ⟨h0, hl, ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩,
            hal16 4 (by decide) (by decide)⟩
          rcases (hH.2.2 i hi).1 with h | h | h
          · exact .inl h
          · exact (hk0.isNoneRt h).elim (fun h => .inl h) .inr
          · exact h.elim

end

end

end ProverAsm.Bus.X64.Coarsen
