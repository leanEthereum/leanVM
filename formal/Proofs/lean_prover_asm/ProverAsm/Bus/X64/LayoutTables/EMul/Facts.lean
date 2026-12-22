module

public import ProverAsm.Bus.X64.LayoutTables.EMul.Cuts
public import ProverAsm.Bus.X64.LayoutTables.EMul.Arith
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import Elf.X64.Sym.Cfg.Call2

/-!
# `<E as Mul>::mul`: memory and the calls

The function's outer memory `Out` is the stack below the frame, where `clmul`'s scratch stack lies
(`callee_out`); it has no heap memory. Every cut's region 0 is the frame, 128 bytes below the entry's
RSP and the return address (`frame_region`), and the leaves' and cuts' ranges are on it
(`FrameLim`), within the scratch stack. `clmul`'s constants, off the stack, are as at the entry at
each call (`tab_kept`), so its precondition holds there (`callee_pre`). `call_step`: a call leaf of
`clmul` from a cut, its contract, then the cut after it.
-/

namespace ProverAsm.Bus.X64.LayoutTables.EMul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The outer memory: the stack below the frame. -/
def Out (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 128) a

/-- No heap memory. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- Ranges on the frame below the return address: region 0's first 128 bytes. -/
def FrameLim (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 128)

/-- At the entry: the direction flag and memory as they were, but for the scratch stack. -/
def P0 (S : Nat) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => d.df = m0.df ∧ SameOutside m0.dmem d.dmem (scratch m0 S)

/-- At a cut after `n` products: `P0`'s, the limbs in ghosts 18 to 23, the products from 24. -/
def PAt (S : Nat) (m0 : MachineData) (x y : E) (n : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => P0 S m0 g d ∧ Limbs x y g ∧ ∀ j < n, ProdOk g j

/-- A word's value from its eight bytes. -/
theorem ofNat_toNat (u : UInt64) : BitVec.ofNat 64 u.toNat = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- **The environment's load of a word's bytes** is the word. -/
theorem load_of_bytes {env : Env} {r off : Nat} {x : BitVec 64}
    (h : ∀ i < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i) = some (byteOf x i)) :
    env.load r off 8 = x := by
  unfold Env.load
  have hl : ((List.range 8).map fun i => (env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0) =
      (List.range 8).map (byteOf x) := by
    apply List.map_congr_left
    intro i hi
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, h i (List.mem_range.mp hi)]
    rfl
  rw [hl]
  have := ofBytes_byteOf x 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt x.isLt]

/-- A product's ghosts outside the call's results are the leaf's. -/
theorem gC_old [Kraken.Labels] {res : List (Reg64 × Nat)} {env : Env} {d : MachineData} {j : Nat}
    (hj : (exOf res []).contains j = false) : gC [] res [] env d j = env.vars j :=
  gC_gok [] res [] env d j hj

/-- The products already made, with ghosts unchanged below the new ones. -/
theorem prodOk_of {g g' : Nat → BitVec 64} {n : Nat} (h : ∀ i, 18 ≤ i → i < 24 + 2 * n → g' i = g i)
    {j : Nat} (hj : j < n) (hp : ProdOk g j) : ProdOk g' j := by
  have e18 := h 18 (by omega) (by omega)
  have e19 := h 19 (by omega) (by omega)
  have e20 := h 20 (by omega) (by omega)
  have e21 := h 21 (by omega) (by omega)
  have e22 := h 22 (by omega) (by omega)
  have e23 := h 23 (by omega) (by omega)
  have hA : opA g' j = opA g j := by unfold opA; split <;> simp only [e18, e19, e20]
  have hB : opB g' j = opB g j := by unfold opB; split <;> simp only [e21, e22, e23]
  unfold ProdOk
  rw [hA, hB, h (24 + 2 * j) (by omega) (by omega), h (25 + 2 * j) (by omega) (by omega)]
  exact hp

/-- **The new product**: its words `clmul`'s results, its operands the call's arguments. -/
theorem prodOk_new [Host] {Sc : Nat} {g' : Nat → BitVec 64} {j : Nat} {d1 d2 : MachineData}
    (hq : ClmulPost Sc d1 d2) (hlo : g' (24 + 2 * j) = reg d2 .rax) (hhi : g' (25 + 2 * j) = reg d2 .rdx)
    (ha : reg d1 .rdi = opA g' j) (hb : reg d1 .rsi = opB g' j) : ProdOk g' j :=
  ⟨hlo.trans (hq.2.1.trans (by rw [ha, hb])), hhi.trans (hq.2.2.1.trans (by rw [ha, hb]))⟩

/-- **A limb's load**: limb `j` of the `E` at region `r`'s base. -/
theorem load_limb {env : Env} {r : Nat} {a : BitVec 64} {x : E} (hb : env.base r = a)
    (hx : EsAt env.mem0 a [x]) (j : Fin 3) : env.load r (8 * j.val) 8 = (x.limb j).lane.toBitVec := by
  rw [← ofNat_toNat]
  refine load_of_bytes fun i hi => ?_
  rw [hb]
  exact bytes_of_usizeAt (esAt_limb hx j) i hi

/-- The limbs, with ghosts 18 to 23 unchanged. -/
theorem limbs_of {x y : E} {g g' : Nat → BitVec 64} (h : ∀ i, 18 ≤ i → i < 24 → g' i = g i)
    (hl : Limbs x y g) : Limbs x y g' := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hl
  exact ⟨(h 18 (by omega) (by omega)).trans h0, (h 19 (by omega) (by omega)).trans h1,
    (h 20 (by omega) (by omega)).trans h2, (h 21 (by omega) (by omega)).trans h3,
    (h 22 (by omega) (by omega)).trans h4, (h 23 (by omega) (by omega)).trans h5⟩

section
variable [Host] {k S Sc : Nat} {m0 : MachineData} {x y : E}

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : EMulPre S x y m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1, hpre.1.2.1⟩

/-- The scratch stack below the entry's RSP, 128 bytes of it the frame's. -/
theorem frame_scratch (hpre : EMulPre S x y m0) (hS : 128 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 128 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat) : scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- The outer memory is scratch stack, below the frame. -/
theorem out_bounds (hpre : EMulPre S x y m0) (hS : 128 ≤ S) {a : BitVec 64} (h : Out S m0 a) :
    (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 128 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold Out at h
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  omega

/-- The frame's base, ghost 17. -/
theorem frame_base {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 128 (Out S m0) NoH c P g st) :
    g 17 = rspOf m0 - BitVec.ofNat 64 128 := by
  rw [← hA.fixed.base]
  exact (BitVec.add_sub_cancel _ _).symm

/-- **The frame**, region 0 of every cut. -/
theorem frame_region {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 128 (Out S m0) NoH c P g st) (h0 : c.rs[0]? = some (17, 136))
    {d : MachineData} : (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 128, 136) := by
  have hr : (c.envAt k g d).regions[0]? = (c.rs[0]?).map fun p => (g p.1, p.2) := Cut.regions_get _ _ 0
  rw [hr, h0, Option.map_some, frame_base hA]

/-- A byte of ranges on the frame. -/
theorem inLim_frame (hpre : EMulPre S x y m0) (hS : 128 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 128, 136)) {lim : List (Nat × Nat × Nat)}
    (hl : FrameLim lim = true) {a : BitVec 64} (h : InLim env lim a) :
    (rspOf m0).toNat - 128 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [hq'.1, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [rsp_sub (by omega)] at h1 h2
  omega

/-- A byte of `clmul`'s constants: data memory at the entry, off the stack. -/
theorem tab_byte (hpre : EMulPre S x y m0) {t : Label × List UInt8} (ht : t ∈ clmulRodata) {i : Nat}
    (hi : i < t.2.length) :
    (m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)).isSome ∧
      (((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i).toNat + 1 ≤ (rspOf m0).toNat - S ∨
        (rspOf m0).toNat + 8 ≤ ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i).toNat) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨-, ⟨hmap, hnw, hap⟩, -⟩ := hpre.2.1 t ht
  refine ⟨hmap i hi, ?_⟩
  unfold Apart Statement.stackOf at hap
  unfold NoWrap at hnw
  rw [rsp_sub hS0] at hap
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **`clmul`'s constants are as at the entry** after a leaf from a cut, both writing the frame. -/
theorem tab_kept (hpre : EMulPre S x y m0) (hS : 128 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out S m0) NoH A P g st) (h0 : A.rs[0]? = some (17, 136))
    (hd : FrameLim A.dirty = true) {Sy : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) Sy d) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : FrameLim lim = true) :
    ∀ t ∈ clmulRodata, ∀ i < t.2.length, d.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
      m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  intro t ht i hi
  obtain ⟨hmap, hoff⟩ := tab_byte hpre ht hi
  have hr0 := frame_region hA h0 (d := st.data)
  refine (hm.sameOutside_within hA.wf hw _ fun h => ?_).trans (hA.frame _ fun h => ?_)
  · have := inLim_frame hpre hS hr0 hl h
    omega
  · rcases h with h | h | h | h
    · have := inLim_frame hpre hS hr0 hd h
      omega
    · exact h
    · have := out_bounds hpre hS h
      omega
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at hmap
      cases hmap

/-- A callee's scratch stack, entered 128 bytes below the entry's RSP with `Sc` bytes: outer memory. -/
theorem callee_out (hpre : EMulPre S x y m0) (hS : Sc + 128 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) {a : BitVec 64} (ha : scratch d Sc a) : Out S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h128 := rsp_sub (x := rspOf m0) (n := 128) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 128 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 128 - Sc :=
    by rw [rsp_sub (by omega), h128]
  rw [inRange_iff (by omega), h3] at ha
  unfold Out
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **`clmul`'s precondition**, entered 128 bytes below the entry's RSP with `Sc` bytes. -/
theorem callee_pre (hpre : EMulPre S x y m0) (hS : Sc + 128 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) (hk : Kept m0.dmem d.dmem)
    (htab : ∀ t ∈ clmulRodata, ∀ i < t.2.length, d.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
      m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)) : ClmulPre Sc d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h128 := rsp_sub (x := rspOf m0) (n := 128) (by omega)
  refine ⟨⟨by rw [hd, h128]; omega, by rw [hd, h128]; omega, fun i hi => ?_⟩,
    tablesAt_below hpre.2.1 hS0 hS hd htab, hpre.2.2.1⟩
  have := hk _ (hpre.1.2.2 (S - 128 - Sc + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 128 - Sc + i) =
      rspOf d - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
      toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h128]; omega), rsp_sub (by omega), h128]
    omega
  rwa [he] at this

/-- **A call of `clmul`** from cut `A` (its regions none born, its dirty ranges and the leaf's writes
on the frame, RSP the frame's base at the call) to the cut `B` after it: `B`'s facts from `clmul`'s
contract, memory changed only on the scratch stack and the direction flag kept. -/
theorem call_step (hc : ClmulSpec Sc) (hpre : EMulPre S x y m0) (hS : Sc + 128 ≤ S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out S m0) NoH A P g st) (h0 : A.rs[0]? = some (17, 136))
    (hd : FrameLim A.dirty = true) (hborn : A.born = []) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call clmulLabel i))
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {p : Nat} {lim : List (Nat × Nat × Nat)} (hl : FrameLim lim = true)
    (hok : callOk2 σ res [] A B p Sy lim [] [] = true)
    (hcov : ∀ (d : MachineData) a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) a →
      InLim (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) B.dirty a)
    (hfr : ∀ st2 : MachineState, Saved st1.data st2.data →
      Fresh2 m0 st2.data (Out S m0) B (gC σ res [] (A.envAt k g st.data) st2.data) p)
    (hal : B.aliases = []) (hbd : B.bounds = [])
    (hdf : st.data.df = m0.df) (hsame : SameOutside m0.dmem st.data.dmem (scratch m0 S))
    (hP : ∀ st2 : MachineState, ClmulPost Sc st1.data st2.data →
      P0 S m0 (gC σ res [] (A.envAt k g st.data) st2.data) st2.data →
      P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 128 (Out S m0) NoH B P' g' st2) st1 := by
  have hS' : 128 ≤ S := by omega
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩, -⟩, -⟩ := hok'
  have hr0 := frame_region hA h0 (d := st.data)
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr0]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hPc : ClmulPre Sc st1.data :=
    callee_pre hpre hS hrsp1 hk1 (tab_kept hpre hS' hA h0 hd hm hw hl)
  have hs1 : SameOutside m0.dmem st1.data.dmem (scratch m0 S) :=
    (hsame.trans (hm.sameOutside_within hA.wf hw)).mono fun a h =>
      h.elim id fun h => frame_scratch hpre hS' (inLim_frame hpre hS' hr0 hl h).1 (inLim_frame hpre hS' hr0 hl h).2
  refine Eventually.mono (At2.call hA hm hpc hc hPc hi hok (Rc := scratch st1.data Sc) fun st2 hq => ?_)
    fun st2 h => ⟨_, h⟩
  have hout : ∀ a, scratch st1.data Sc a → Out S m0 a := fun a h => callee_out hpre hS hrsp1 h
  refine ⟨?_, ?_, hfr st2 hq.1, ?_, ?_, ?_, hP st2 hq ⟨?_, ?_⟩⟩
  · exact ⟨hq.2.2.2.1.mono fun a h => .inr (.inl h), fun a h => .inl (hout a h),
      fun r b n hr i hi h => hA.outer r b n hr (by rw [hborn]; nofun) i hi (hout _ h), hq.1.2, hq.1.1⟩
  · intro c hc
    cases hc
  · rw [hal]
    nofun
  · rw [hbd]
    nofun
  · intro a h
    rcases h with h | h
    · exact .inl (hcov st2.data a h)
    · exact h.elim
  · exact hq.2.2.2.2.trans ((hm.df).trans hdf)
  · refine (hs1.trans hq.2.2.2.1).mono fun a h => h.elim id fun h => ?_
    have ⟨h1, h2⟩ := out_bounds hpre hS' (hout a h)
    obtain ⟨hS0, hS1⟩ := stack_facts hpre
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega

end

end

end ProverAsm.Bus.X64.LayoutTables.EMul
