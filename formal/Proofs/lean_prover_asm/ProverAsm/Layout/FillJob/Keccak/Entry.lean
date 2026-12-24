module

public import ProverAsm.Layout.FillJob.Keccak.Regions
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.FirstDispatch
public import ProverAsm.Heavy

/-!
# `KECCAK`'s fill's trampoline: from the entry to the task loop's head

`entry_at`: the entry is at the cut `entry`. `to_c10`: the prologue's walk reaches `c10`, the frame
aligned. `c10_step`: the claim is not empty, so the walk from `c10` reaches the task loop's head at
the claim's first task, the environment's words in the frame.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne inRange_one byteOf_eq)
open ProverX64V3Clmul.Witness.Closure0Closure2

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The runtime and `TABLES` at some runtime state. -/
def RtC (x : Ctx) (d : DataMem) : Prop := ∃ σ, RtCur x σ d

/-- At `c10`: the frame's ghost, the runtime. -/
def P10 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FrameG x g ∧ RtC x d.dmem ∧ d.df = false

/-- At the head: the ghosts, the runtime, the claim's earlier tasks done. -/
def Ph (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ RtC x d.dmem ∧ Done x (g 26).toNat d.dmem ∧ d.df = false

end

theorem entry_rs : entry.rs = [(17, 56), (5, 40), (18, 8), (19, 8)] := rfl

section
variable [Host] {k : Nat} {x : Ctx}

/-- A byte of the claim's stack above the outer stack is not outer memory. -/
theorem Ok.stackNotOut (hx : Ok x) {p : BitVec 64} (hs : scratchRet x.m0 x.S p)
    (hlow : ¬ InRange x.lo (x.fr - 8#64 - x.lo).toNat p) : ¬ x.Out p := by
  obtain ⟨a1, -, a3, a4⟩ := hx.stackOff hs
  rintro (h | h | ⟨i, hi, h⟩ | h | h)
  · exact hlow h
  · exact a1 h
  · exact a3.2.2 i hi (.inr h)
  · exact a4 (.inr (.inr (.inr h)))
  · exact a4 (hx.col_J (fillW_windows h))

theorem g0_17 : g0 x 17 = x.rsp0 - 48#64 := by
  show entryG _ _ _ 17 = _
  rw [entryG_low (by decide)]; rfl

theorem g0_5 (hx : Ok x) : g0 x 5 = x.y.data := by
  show entryG _ _ _ 5 = _
  rw [entryG_low (by decide), ← hx.rdi]; exact fixedG_reg x.m0 48 .rdi

theorem g0_18 : g0 x 18 = gotAddr "memcpy" := by
  show entryG _ _ _ 18 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem g0_19 : g0 x 19 = (Kraken.label! cpiL).toBitVec := by
  show entryG _ _ _ 19 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

/-- The entry's regions. -/
theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 40) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 8) := by
  have h' : (entry.rs[r]?).map (fun p ↦ (g p.1, p.2)) = some (b, n) := by
    rw [← Cut.regions_get]; exact h
  rw [entry_rs] at h'
  match r, h' with
  | 0, h' => simp at h'; exact .inl ⟨rfl, h'.1.symm, h'.2.symm⟩
  | 1, h' => simp at h'; exact .inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩)
  | 2, h' => simp at h'; exact .inr (.inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩))
  | 3, h' => simp at h'; exact .inr (.inr (.inr ⟨rfl, h'.1.symm, h'.2.symm⟩))
  | r + 4, h' => simp at h'

/-- The environment's words' bytes. -/
theorem Ok.dataByte (hx : Ok x) {i : Nat} (hi : i < 40) :
    ¬ x.Out (x.y.data + BitVec.ofNat 64 i) ∧ ¬ scratchRet x.m0 x.S (x.y.data + BitVec.ofNat 64 i) ∧
      ¬ Unm x.m0 (x.y.data + BitVec.ofNat 64 i) :=
  let h := hx.envByte (envRegions_of data_mem hi); ⟨h.1, h.2.1, h.2.2.1⟩

theorem Ok.maskByte (hx : Ok x) {i : Nat} (hi : i < 8) :
    ¬ x.Out ((Kraken.label! cpiL).toBitVec + BitVec.ofNat 64 i) ∧
      ¬ scratchRet x.m0 x.S ((Kraken.label! cpiL).toBitVec + BitVec.ofNat 64 i) ∧
      ¬ Unm x.m0 ((Kraken.label! cpiL).toBitVec + BitVec.ofNat 64 i) :=
  let h := hx.envByte (mask_of hi); ⟨h.1, h.2.1, h.2.2.1⟩

omit [Host] in
theorem isSome_of_not_unm {m0 : MachineData} {p : BitVec 64} (h : ¬ Unm m0 p) : (m0.dmem.get? p).isSome := by
  unfold Unm at h
  cases e : m0.dmem.get? p
  · rw [e] at h; exact absurd rfl h
  · rfl

theorem Ok.gotNotStack (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.S p) {i : Nat} (hi : i < 8) :
    p ≠ gotAddr "memcpy" + BitVec.ofNat 64 i :=
  fun e ↦ (hx.gotByte hi).2.1 (e ▸ hp)

theorem entry_wf (hx : Ok x) : (entry.envAt k (g0 x) x.m0).WFRo := by
  have hs := hx.stack
  have hb := hx.big
  unfold StackOk at hs
  have hgot := hx.rtAt.2.2
  have hl : "memcpy" ∈ runtimeSyms := by decide
  have push : ∀ i < 56, scratchRet x.m0 x.S (g0 x 17 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [g0_17]; exact (hx.pushByte hi).2.1
  refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
  · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g0_17]; simp only [Ctx.rsp0] at *; bv_omega
    · rw [g0_5 hx]; exact hx.inv.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _ data_mem)
    · rw [g0_18]; exact (hgot.1 _ hl).2.1
    · rw [g0_19]
      exact hx.inv.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨maskTable, maskTable_mem, rfl⟩)))
  · show (x.m0.dmem.get? _).isSome
    rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact isSome_of_not_unm (hx.stackOff (push i hi)).2.1
    · rw [g0_5 hx]; exact isSome_of_not_unm (hx.dataByte hi).2.2
    · rw [g0_18]; exact (hx.gotByte hi).2.2
    · rw [g0_19]; exact isSome_of_not_unm (hx.maskByte hi).2.2
  · have ro : (entry.envAt k (g0 x) x.m0).roRegions = [1, 2, 3] := rfl
    rw [ro] at hr
    rcases entry_regions h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;>
      rcases entry_regions h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;>
      first
      | exact absurd rfl hne
      | exact absurd (by decide) hr
      | refine apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ ?_
    · rw [g0_5 hx] at e; exact (hx.dataByte hj).2.1 (e ▸ push i hi)
    · rw [g0_18] at e; exact hx.gotNotStack (push i hi) hj e
    · rw [g0_19] at e; exact (hx.maskByte hj).2.1 (e ▸ push i hi)

omit [Host] in
/-- The mask's bytes. -/
theorem mask_bytes : ∀ i < 8, Sym.byteOf (BitVec.ofNat 64 mask3W) i = 0x88 := by decide

/-- **The entry is at the cut `entry`.** -/
theorem entry_at (hx : Ok x) :
    At2 k x.m0 48 x.Out NoH entry (fun _ _ ↦ True) (g0 x) ⟨x.m0, Host.addrOf k⟩ := by
  have hl : "memcpy" ∈ runtimeSyms := by decide
  refine At2.entry2 (entry_wf hx) (fun w hw i hi ↦ ?_) (fun r b n h i hi ↦ ?_) trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · show x.m0.dmem.get? ((entry.envAt k (g0 x) x.m0).base 2 + BitVec.ofNat 64 (0 + i)) = _
      rw [show (entry.envAt k (g0 x) x.m0).base 2 = g0 x 18 from rfl, g0_18, Nat.zero_add, byteOf_eq]
      exact WordAt.byte (hx.rtAt.2.2.1 _ hl).1 hi
    · show x.m0.dmem.get? ((entry.envAt k (g0 x) x.m0).base 3 + BitVec.ofNat 64 (0 + i)) = _
      rw [show (entry.envAt k (g0 x) x.m0).base 3 = g0 x 19 from rfl, g0_19, Nat.zero_add]
      have ht := (hx.inv.2.2.2.2.2.1 maskTable maskTable_mem).1 i (by simpa [maskTable] using hi)
      rw [show cpiL = maskTable.1 from rfl, ht]
      simp only [maskTable, List.getElem_replicate]
      exact congrArg some (mask_bytes i hi).symm
  · rcases entry_regions (k := k) (g := g0 x) (d := x.m0) h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
        ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g0_17]; exact hx.stackNotOut (hx.pushByte hi).2.1 (hx.pushByte hi).2.2
    · rw [g0_5 hx]; exact (hx.dataByte hi).1
    · rw [g0_18]; exact (hx.gotByte hi).1
    · rw [g0_19]; exact (hx.maskByte hi).1

/-- The frame's ghost at the edge to `c10`. -/
theorem g10_20 {d : MachineData} : gOf σ10 (entry.envAt k (g0 x) d) 20 = x.fr - 8#64 := by
  show (Sym.bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 51496)).eval
    (entry.envAt k (g0 x) d) = _
  simp only [Sym.eval, BinOp.apply]
  rw [Env.base_eq (env := entry.envAt k (g0 x) d) (b := g0 x 17) (n := 56) rfl, g0_17]
  simp only [Ctx.fr, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.sub_sub]
  rfl

/-- A cut's alignment bound `(base 4 + o) mod 32 = 0`, from the frame's alignment. -/
theorem alignAt_ok (hx : Ok x) {b : BitVec 64} (hb : b = x.fr - 8#64) {o : Nat} (ho : (o + 24) % 32 = 0)
    (hlt : o < 51496) : ((b + BitVec.ofInt 64 (o : Int)) &&& BitVec.ofNat 64 31).toNat < 1 := by
  have hf := hx.fr_toNat
  have hfr := hx.frameByte (i := o) hlt
  rw [hb, BitVec.ofInt_natCast, BitVec.toNat_and, show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, hfr.1]
  omega

/-- The pushes' and the frame's ranges are on the claim's stack, above the outer stack. -/
theorem Ok.dirtyIn (hx : Ok x) {E : Env} {l : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, (q.1 = 0 ∧ q.2.2 ≤ 56 ∧ E.regions[0]? = some (x.rsp0 - 48#64, 56)) ∨
      (q.1 = 4 ∧ q.2.2 ≤ 51496 ∧ E.regions[4]? = some (x.fr - 8#64, 51496))) {a : BitVec 64}
    (h : InLim E l a) : scratchRet x.m0 x.S a ∧ ¬ InRange x.lo (x.fr - 8#64 - x.lo).toNat a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rcases hl q hq with ⟨e, hle, h0⟩ | ⟨e, hle, h4⟩
  · rw [e, h0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact hx.pushIn (lo := q.2.1) (hi := q.2.2) hle h1 h2
  · rw [e, h4] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 51496) (Nat.le_trans (Nat.le_add_right _ _) h1) (by omega)
    exact (hx.frameByte hi).2

omit [Host] in
/-- A stack byte and a byte off the stack differ. -/
theorem apart_stack {a b : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (ha : ∀ i < n, scratchRet x.m0 x.S (a + BitVec.ofNat 64 i))
    (hb : ∀ j < m, ¬ scratchRet x.m0 x.S (b + BitVec.ofNat 64 j)) : Apart a n b m :=
  apart_of_ne hn hm fun i hi j hj e ↦ hb j hj (e ▸ ha i hi)

/-- **The prologue**: from the entry, the machine reaches `c10`, the frame aligned. -/
theorem to_c10 (hp : Placed code k) (hx : Ok x) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out NoH c10 (P10 x) g' st') ⟨x.m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hx
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk : Kept x.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hW := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) chk_entry.1
  let env := entry.envAt k (g0 x) x.m0
  have e20 : gOf σ10 env 20 = x.fr - 8#64 := g10_20
  have e17 : gOf σ10 env 17 = x.rsp0 - 48#64 := g0_17 (x := x)
  have e5 : gOf σ10 env 5 = x.y.data := g0_5 hx
  have e18 : gOf σ10 env 18 = gotAddr "memcpy" := g0_18 (x := x)
  have e19 : gOf σ10 env 19 = (Kraken.label! cpiL).toBitVec := g0_19 (x := x)
  have frameIn : ∀ i < 51496, scratchRet x.m0 x.S (x.fr - 8#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ (hx.frameByte hi).2.1
  have hc0 : RtCur x x.σ0 st'.data.dmem := (rtCur_entry hx).frame hx hk hW fun a h ↦
    .inl (hx.dirtyIn (E := env) (fun q hq ↦ by
      simp only [List.mem_singleton] at hq; subst hq
      exact .inl ⟨rfl, by decide, by rw [show env.regions[0]? = some (g0 x 17, 56) from rfl, g0_17]⟩) h).1
  refine .done _ ⟨_, hA.next hm hpc (B := c10) (σ := σ10) (p := 4) (lim := [(0, 0, 48)])
    chk_entry.2 ?_ (fun q hq ↦ by cases hq) ?_
    (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h)) ⟨e20, ⟨_, hc0⟩, hm.df.trans hx.df⟩⟩
  · intro r hr b n hb
    rcases regions_rs10 rfl hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩
    iterate 4 exact absurd hr (by decide)
    rw [e20]
    refine ⟨fun i hi ↦ hk _ (isSome_of_not_unm (hx.stackOff (frameIn i hi)).2.1), hx.frameNoWrap,
      fun r2 b2 n2 hne hb2 _ ↦ ?_, fun _ i hi ↦ hx.stackNotOut (frameIn i hi) (hx.frameByte hi).2.2,
      fun h ↦ by cases h⟩
    rcases regions_rs10 rfl hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩
    · rw [e17]; exact hx.frameApartPush
    · rw [e5]; exact apart_stack (by decide) (by decide) frameIn fun j hj ↦ (hx.dataByte hj).2.1
    · rw [e18]; exact apart_stack (by decide) (by decide) frameIn fun j hj ↦ (hx.gotByte hj).2.1
    · rw [e19]; exact apart_stack (by decide) (by decide) frameIn fun j hj ↦ (hx.maskByte hj).2.1
    · exact absurd rfl hne
  · intro q hq
    simp only [c10, frameAlign, maskAlign, alignFactAt, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact alignAt_ok (o := 8) hx e20 (by decide) (by decide)
    · exact alignAt_ok (o := 2920) hx e20 (by decide) (by decide)

/-- **A byte off the frame, the outer memory and the unmapped** is as at the entry. -/
theorem same0 {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH c P g st)
    (hd : ∀ a, InLim (c.envAt k g st.data) c.dirty a → scratchRet x.m0 x.S a) {p : BitVec 64}
    (h1 : ¬ x.Out p) (h2 : ¬ scratchRet x.m0 x.S p) (h3 : ¬ Unm x.m0 p) :
    st.data.dmem.get? p = x.m0.dmem.get? p :=
  (hA.frame p fun h ↦ by
    rcases h with h | h | h | h
    · exact h2 (hd p h)
    · exact h
    · exact h1 h
    · exact h3 h)

omit [Host] in
theorem shl5 (a : BitVec 64) : a <<< 5 = BitVec.ofNat 64 (32 * a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [Host] in
theorem shl8 (a : BitVec 64) : a <<< 8 = BitVec.ofNat 64 (256 * a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [Host] in
theorem neg_ofNat (n : Nat) : -BitVec.ofNat 64 n = 0#64 - BitVec.ofNat 64 n := by
  rw [BitVec.zero_sub]

omit [Host] in
theorem add63 (n : Nat) : 63#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 (n + 63) := by
  rw [BitVec.add_comm, BitVec.ofNat_add]

/-- **From `c10` to the head**: the claim is not empty, so the walk reaches the head at the claim's
first task, the environment's words in the frame. -/
theorem c10_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c10 (P10 x) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out NoH head (Ph x) g' st') st := by
  obtain ⟨f20, ⟨σ, hcur⟩, hdf⟩ := hA.p
  have g17 : g 17 = x.rsp0 - 48#64 := by
    have := hA.fixed.base
    simp only [Ctx.rsp0] at *
    rw [← this]; exact (BitVec.add_sub_cancel _ _).symm
  have g5 : g 5 = x.y.data := (hA.fixed.regs .rdi).trans hx.rdi
  have g4 : g 4 = reg x.m0 .rsi := hA.fixed.regs .rsi
  have g3 : g 3 = reg x.m0 .rdx := hA.fixed.regs .rdx
  have g18 : g 18 = gotAddr "memcpy" := by
    exact hA.m.labels (gotLabel "memcpy") 2 rfl
  have g19 : g 19 = (Kraken.label! cpiL).toBitVec := hA.m.labels cpiL 3 rfl
  have hd0 : ∀ a, InLim (c10.envAt k g st.data) c10.dirty a → scratchRet x.m0 x.S a := fun a h ↦
    (hx.dirtyIn (fun q hq ↦ by
      simp only [c10, List.mem_singleton] at hq; subst hq
      exact .inl ⟨rfl, by decide, by
        rw [show (c10.envAt k g st.data).regions[0]? = some (g 17, 56) from rfl, g17]⟩) h).1
  -- the environment's words at the cut
  have henv := hx.inv.1
  have hws : ∀ o, o + 8 ≤ 40 → ∀ v, WordAt x.m0.dmem (x.y.data + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (x.y.data + BitVec.ofNat 64 o) 8 v := fun o ho v hv ↦
    hv.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have := hx.dataByte (i := o + i) (by omega)
      exact same0 hA hd0 this.1 this.2.1 this.2.2
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w10 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply] at hc
    exfalso
    have h := hc.1
    simp only [low, Width.bits, BitVec.setWidth_eq, Bool.not_eq_true'] at h
    change BitVec.ult (g 4) (g 3) = false at h
    rw [g4, g3] at h
    have h1 := hx.rsi
    have h2 := hx.rdx
    have h3 := hx.claim
    simp only [BitVec.ult, decide_eq_false_iff_not] at h
    omega
  · intro st' ⟨hm, hc, hpc⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply] at hc
    have hk : Kept x.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hW := hm.sameOutside_within hA.wf (lim := limF) chk_10.2.2.1
    let env := c10.envAt k g st.data
    have hWs : ∀ a, InLim env limF a → scratchRet x.m0 x.S a := fun a h ↦
      (hx.dirtyIn (fun q hq ↦ by
        simp only [limF, List.mem_singleton] at hq; subst hq
        exact .inr ⟨rfl, le_rfl, by
          rw [show env.regions[4]? = some (g 20, 51496) from rfl, f20]⟩) h).1
    have hc1 : RtCur x σ st'.data.dmem := hcur.frame hx (hm.kept_ro hA.wf) hW fun a h ↦ .inl (hWs a h)
    have ld : ∀ o, o + 8 ≤ 40 → ∀ v : BitVec 64,
        WordAt x.m0.dmem (x.y.data + BitVec.ofNat 64 o) 8 v.toNat → env.load 1 o 8 = v := fun o ho v hv ↦ by
      rw [ProverAsm.Runtime.LibcWitness.load_of_wordAt (v := v.toNat), BitVec.ofNat_toNat, BitVec.setWidth_eq]
      show WordAt st.data.dmem (g 5 + BitVec.ofNat 64 o) 8 v.toNat
      rw [g5]; exact hws o ho _ hv
    have e21 : gOf σH env 21 = x.y.hp := ld 0 (by decide) _ (by simpa using henv.1)
    have e22 : gOf σH env 22 = x.y.pad := ld 8 (by decide) _ henv.2.1
    have e23 : gOf σH env 23 = x.y.np := ld 16 (by decide) _ henv.2.2.1
    have e24 : gOf σH env 24 = x.y.clo := ld 24 (by decide) _ henv.2.2.2.1
    have e25 : gOf σH env 25 = x.y.wo := ld 32 (by decide) _ henv.2.2.2.2.1
    have e26 : gOf σH env 26 = g 4 := rfl
    have e20 : gOf σH env 20 = x.fr - 8#64 := f20
    have e17 : gOf σH env 17 = x.rsp0 - 48#64 := g17
    have e5 : gOf σH env 5 = x.y.data := g5
    have e18 : gOf σH env 18 = gotAddr "memcpy" := g18
    have e19 : gOf σH env 19 = (Kraken.label! cpiL).toBitVec := g19
    have t4 : (g 4).toNat = x.cl.start := by rw [g4]; exact hx.rsi
    have frameIn : ∀ i < 51496, scratchRet x.m0 x.S (x.fr - 8#64 + BitVec.ofNat 64 i) :=
      fun i hi ↦ (hx.frameByte hi).2.1
    have push : ∀ i < 56, scratchRet x.m0 x.S (x.rsp0 - 48#64 + BitVec.ofNat 64 i) :=
      fun i hi ↦ (hx.pushByte hi).2.1
    -- the height's and the rows' count's words: new read-only regions
    have fresh1 : ∀ (b : BitVec 64), (b, 8) ∈ fillEnvRegions .keccak x.y → ∀ r, r ∈ head.ro →
        ∀ r2 b2 n2, r2 ≠ r → (head.regions (gOf σH env))[r2]? = some (b2, n2) → (r ∉ head.ro ∨ r2 ∉ head.ro) →
          Apart b 8 b2 n2 := by
      intro b hb r hr r2 b2 n2 _ hb2 hro
      have hro' : r2 ∉ head.ro := hro.resolve_left fun h ↦ h hr
      have off : ∀ j < 8, ¬ scratchRet x.m0 x.S (b + BitVec.ofNat 64 j) := fun j hj ↦
        (hx.envByte (envRegions_of hb hj)).2.1
      rcases regions_rsH rfl hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [e17]; exact (apart_stack (by decide) (by decide) push off).symm
      iterate 3 exact absurd (by decide) hro'
      · rw [e20]; exact (apart_stack (by decide) (by decide) frameIn off).symm
      iterate 2 exact absurd (by decide) hro'
    have hfr : Fresh2 x.m0 st'.data x.Out head (gOf σH env) 5 := by
      intro r hr b n hb
      have one : ∀ b', (b', 8) ∈ fillEnvRegions .keccak x.y → b = b' → n = 8 → r ∈ head.ro →
          Mapped st'.data.dmem b n ∧ NoWrap b n ∧
          (∀ r2 b2 n2, r2 ≠ r → (head.regions (gOf σH env))[r2]? = some (b2, n2) →
            (r ∉ head.ro ∨ r2 ∉ head.ro) → Apart b n b2 n2) ∧
          (r ∉ head.born → ∀ i < n, ¬x.Out (b + BitVec.ofNat 64 i)) ∧
          (r ∈ head.born → ∀ i < n, x.Out (b + BitVec.ofNat 64 i) ∨
            x.m0.dmem.get? (b + BitVec.ofNat 64 i) = none) := by
        rintro b' hb' rfl rfl hr
        exact ⟨fun i hi ↦ hk _ (isSome_of_not_unm (hx.envByte (envRegions_of hb' hi)).2.2.1),
          hx.inv.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _ hb'), fresh1 _ hb' r hr,
          fun _ i hi ↦ (hx.envByte (envRegions_of hb' hi)).1, fun h ↦ by cases h⟩
      rcases regions_rsH rfl hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      iterate 5 exact absurd hr (by decide)
      · exact one _ hp_mem e21 rfl (by decide)
      · exact one _ np_mem e23 rfl (by decide)
    refine .done _ ⟨_, hA.next hm hpc (B := head) (σ := σH) (p := 5) (lim := limF)
      chk_10.2.2.2 hfr ?_ ?_ (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
      ⟨⟨e20, e21, e22, e23, e24, e25⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨σ, hc1⟩, ?_, hm.df.trans hdf⟩⟩
    · intro q hq
      simp only [head, base, baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] <;> rfl
    · intro q hq
      simp only [head, base, List.mem_singleton] at hq
      subst hq
      exact alignAt_ok (o := 8) hx e20 (by decide) (by decide)
    · rw [e26, t4]
    · rw [e26, t4]; exact hx.claim
    · show (Sym.bin .shl .W64 (.var 4) (.lit 5)).eval env = _
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      exact shl5 _
    · show (Sym.un .neg .W64 (.bin .shl .W64 (.var 4) (.lit 5))).eval env = _
      simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [← shl5, BitVec.zero_sub]; rfl
    · show (Sym.bin .shl .W64 (.var 4) (.lit 8)).eval env = _
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      exact shl8 _
    · show (Sym.bin .add .W64 (.lit 63) (.bin .shl .W64 (.var 4) (.lit 8))).eval env = _
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [show shiftCount Width.W64 8#64 = 8 from by decide, shl8]
      change _ = BitVec.ofNat 64 (256 * (env.vars 4).toNat + 63)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    · show (Sym.un .neg .W64 (.bin .shl .W64 (.var 4) (.lit 8))).eval env = _
      simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [← shl8, BitVec.zero_sub]; rfl
    · intro c p ⟨_, h1, h2⟩
      have : 8 * (x.cl.start * runRows) < 8 * min (((gOf σH env) 26).toNat * runRows) x.a.height :=
        Nat.lt_of_le_of_lt h1 h2
      rw [e26, t4] at this
      omega

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
