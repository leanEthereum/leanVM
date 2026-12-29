module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Entry
public import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.RtPost
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.MultilinearStackOffsets

/-!
# `stack_offsets`: from the entry to `malloc`

From the entry (`entry_step`): no sizes, to `x` with the dangling pointer and `0`; else
`malloc(8 n)` through the GOT, to `pm`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The edge from the entry to `x`, no sizes: the dangling pointer and the log-size `0`. -/
def σN : List (Nat × Sym) := [(32, .lit 8), (37, .lit 0)]

/-- The call of `malloc`'s edge to `pm`: the byte count `8 n`. -/
def σM : List (Nat × Sym) := [(27, .bin .mul .W64 (.var 3) (.lit 8))]

theorem and64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

theorem mul8 (x : BitVec 64) : BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = x * BitVec.ofNat 64 8 := by
  simp [BinOp.apply, low, ext]

theorem mul8_toNat {x : BitVec 64} (h : 8 * x.toNat < 2 ^ 64) :
    (x * BitVec.ofNat 64 8).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]; omega

theorem and31 {x : BitVec 64} (h : x.toNat % 32 = 0) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 31)).toNat < 1 := by
  have : BinOp.apply .and .W64 x (BitVec.ofNat 64 31) = x &&& BitVec.ofNat 64 31 := by
    simp [BinOp.apply, low, ext]
  rw [this, BitVec.toNat_and, BitVec.toNat_ofNat, show 31 % 2 ^ 64 = 2 ^ 5 - 1 by norm_num,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Where a run of `stack_offsets` ends: the return with `StackOffsetsPostK`, or a stop `Stp`. -/
def Done [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ0 : RtState) (sizes : List Nat)
    (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ StackOffsetsPostK rt S σ0 sizes m0 st.data) ∨
    Stp st

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData}

/-- The entry's RDX is `n`. -/
theorem g0_3 (hpre : StackOffsetsPre rt S σ0 sizes m0) : (g0 m0 3).toNat = sizes.length :=
  (g0_reg (m0 := m0) .rdx).symm ▸ (pre_parts hpre).2.2.2.1

/-- **From the entry**: no sizes, to `x`; else `malloc(8 n)`, to `pm`. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : StackOffsetsPre rt S σ0 sizes m0) :
    Eventually (step1 Host.exe)
      (fun st => (∃ g, At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) x (PX rt σ0 m0 sizes) g st (rtRel σ0.own)) ∨
        ∃ g, At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 m0 sizes) g st (rtRel σ0.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hS : 80 ≤ S := by omega
  have hA := (entry_at (k := k) hpre hS).toRel (rel := rtRel σ0.own)
  obtain ⟨hrt0, -, -, -, -, -, -, -, -, hdf⟩ := pre_parts hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hn8 := len8 hpre
  have h3 := g0_3 hpre
  have hrtA : RtAt rt σ0 m0 σ0 m0 := ⟨hrt0.2.1, ⟨hrt0.2.2.1, hrt0.2.2.2.2.1, rfl, rfl⟩, fun a h => .inl h⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no sizes
    have hc1 : (BinOp.apply .and .W64 (g0 m0 3) (g0 m0 3) == 0#64) = true := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64] using this
    have h0 : g0 m0 3 = 0#64 := by simpa [and64] using hc1
    have hn0 : sizes.length = 0 := by rw [← h3, h0]; rfl
    refine .done _ (.inl ⟨_, hA.next (B := x) hm hpc (σ := σN) (p := 10) (lim := [(0, 0, 80)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, .inl ⟨hn0, rfl, rfl,
        rtAt_leaf (lim := [(0, 0, 80)]) hpre hS hA rfl hm (by decide +kernel) (by decide +kernel) hrtA⟩⟩⟩)
  · -- `malloc(8 n)`
    have hc1 : (BinOp.apply .and .W64 (g0 m0 3) (g0 m0 3) == 0#64) = false := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64] using this
    have h0 : g0 m0 3 ≠ 0#64 := by simpa [and64] using hc1
    have hnpos : 0 < sizes.length := by
      rw [← h3]
      exact Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have h17 := base17 hA
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := entry.envAt k (g0 m0) m0) (b := g0 m0 17) (n := 88) rfl, h17]
      exact BitVec.add_zero _
    have e27 : (BinOp.apply .mul .W64 (g0 m0 3) (BitVec.ofNat 64 8)).toNat = 8 * sizes.length := by
      rw [mul8, mul8_toNat (by omega), h3]
    have hrdi : (reg st1.data .rdi).toNat = 8 * sizes.length := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .mul .W64 (.var 3) (.lit 8)) rfl]
      exact e27
    have hrt1 : RtAt rt σ0 m0 σ0 st1.data :=
      rtAt_leaf (lim := [(0, 0, 80)]) hpre hS hA rfl hm (by decide +kernel) (by decide +kernel) hrtA
    have hPc := callee_rtPre hpre hSr hrsp hk0 hrt1
    have h80 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
    refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, by rw [hrdi]; omega, (Coarsen.df_leaf hm).trans hdf⟩ rfl
      (σ := σM) (res := [(.rax, 26)]) (resM := []) (p := 10) (lim := [(0, 0, 80)]) (clim := [])
      (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inr ⟨_, h⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    refine ⟨CallEff.of_rt hpost hk0 (fun _ h => .inl h) (fun a h => .inl (.inl h))
        (fun a h => .inl (callee_scratch hpre hSr hrsp h).1) (fun a h => h.elim)
        (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => ?_),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 26)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
    · -- the callee's footprint misses the entry's regions
      have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
      rw [entry_regions] at hr'
      rcases List.mem_cons.mp (List.mem_of_getElem? hr') with he | hmem
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hfr : (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i).toNat =
            (rspOf m0).toNat - 80 + i := by rw [toNat_add_ofNat _ _ (by omega), h80]
        rcases h with h | h | h
        · exact (frame_ok hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)).2.1 h
        · have := (callee_scratch hpre hSr hrsp h).2.1; rw [hfr] at this; omega
        · exact h
      · have hmine := ((rest_facts hpre).1 _ hmem).2.2 i hi
        rcases h with h | h | h
        · exact hmine.2.1 h
        · exact hmine.2.2 (callee_scratch hpre hSr hrsp h).2.2
        · exact h
    · -- the pools' alignment
      simp only [pm, List.mem_singleton] at hq
      subst hq
      obtain ⟨-, -, -, -, -, -, -, -, ⟨-, -, hal32⟩, -⟩ := pre_parts hpre
      have hb : (pm.envAt k (gC σM [(.rax, 26)] [] (entry.envAt k (g0 m0) m0) st2.data) st2.data).base 5 =
          labelAddr ".LCPI1167_0" := by
        rw [Env.base_eq (b := gC σM [(.rax, 26)] [] (entry.envAt k (g0 m0) m0) st2.data 21) (n := 32) rfl]
        show g0 m0 (18 + 3) = _
        rw [g0_lab (by decide)]; rfl
      show (BinOp.apply .and .W64 ((pm.envAt k _ st2.data).base 5 + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 31)).toNat < 1
      rw [hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact and31 hal32
    · -- after the call
      have e22 : gC σM [(.rax, 26)] [] (entry.envAt k (g0 m0) m0) st2.data 26 = reg st2.data .rax := rfl
      have e27' : (gC σM [(.rax, 26)] [] (entry.envAt k (g0 m0) m0) st2.data 27).toNat =
          8 * sizes.length := e27
      refine ⟨hdf2, e27', hnpos, σ1,
        ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.got, hpost.threads⟩, fun a h => ?_⟩, ?_⟩
      · rcases hpost.2.2.2.2.1 a h with h | h | h
        · exact .inl h
        · exact hk0.isNoneRt h
        · exact h.elim
      · rw [e22]
        rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, hal8, hl⟩
        · exact .inl ⟨h0, hl⟩
        · rw [hrdi] at hl hH hal8
          refine .inr ⟨h0, ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.got, hpost.threads⟩, fun a h => ?_⟩, hl,
            ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩, h0, hal8 3 (by decide) (by omega)⟩
          · rcases hpost.2.2.2.2.1 a h with h | h | h
            · exact .inl h
            · exact hk0.isNoneRt h
            · exact h.elim
          · rcases (hH.2.2 i hi).1 with h | h | h
            · exact .inl h
            · exact hk0.isNoneRt h
            · exact h.elim

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
