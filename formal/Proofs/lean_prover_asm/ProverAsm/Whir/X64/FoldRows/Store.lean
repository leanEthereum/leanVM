module

public import ProverAsm.Whir.X64.FoldRows.Loop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.FoldRows.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirLanesFoldRows

/-!
# `fold_rows`: the `Vec` stored

The empty `Vec` in the frame (`vs_step`): no rows return it, its capacity zero; `w = 0` (the loop
at `.LBB693_15`) is not reached; else the challenge's Karatsuba operands in the frame and the
chunks' loop head (`oh`) with no chunk done.
-/

namespace ProverAsm.Whir.X64.FoldRows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

set_option Elab.async false

@[expose] public section

sym_walk wVs := run code (jumpTable code) cuts vs.i vs.S

/-- The edge from `vs` to `oh`: the rows left, the chunk, the length, the challenge's limbs. -/
def σV : List (Nat × Sym) :=
  [(28, .var 3), (29, .var 4), (26, .lit 0), (30, .load 2 0 8), (31, .load 2 8 8), (34, .load 2 16 8)]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData}

/-- A ghost tested for zero (`test; je`). -/
theorem zero_test {env : Env} (j : Nat) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = b) :
    b = true ↔ (env.vars j).toNat = 0 := by
  rw [← h]
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.vars j) (env.vars j)) (BitVec.ofNat 64 0) = true ↔ _
  rw [eq64, and64, beq_iff_eq]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact BitVec.eq_of_toNat_eq h

omit [Host] in
/-- No rows: no capacity. -/
theorem capOf_zero (w : Nat) (hw : 0 < w) : capOf 0 w = 0 := by
  unfold capOf
  rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul]

/-- **The `Vec` stored**: no rows return it; else the chunks' loop. -/
theorem vs_step (hp : Placed code k) (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) vs (PVs rt σ0 m0 rows w r) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 rows w r m0 st' ∨
      ∃ g', At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) oh (POh rt σ0 m0 rows w r) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, h24, hlt, hv⟩ := hA.p
  obtain ⟨-, -, -, -, -, -, hlen, hw, hw0, -⟩ := pre_parts hpre
  have h2 : (g 2).toNat = w := by rw [show g 2 = reg m0 .rcx from hA.fixed.regs .rcx]; exact hw
  have h3 : (g 3).toNat = rows.length := by
    rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]; exact hlen
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hk : ∀ {st' : MachineState} {Sy : SState}, Match (vs.envAt k g st.data) Sy st'.data →
      Kept st.data.dmem st'.data.dmem := fun hm => hm.kept_ro hA.wf
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wVs ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no rows: the empty `Vec`
    have hn : rows.length = 0 := by rw [← h3]; exact (zero_test 3 hc.1).mp rfl
    have hcap0 : capOf rows.length w = 0 := by rw [hn]; exact capOf_zero w hw0
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(0, 0, 176), (1, 0, 24)]) (by decide +kernel)
    have hv' := hv.frame (hm.sameOutside_within hA.wf (lim := [(0, 0, 176), (1, 0, 24)]) (by decide +kernel))
      (hk hm) fun a ha => wr_of_lim hpre hS hA (by decide +kernel) (by decide +kernel) ha
    have hb1 : (vs.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
      rw [region_get (by decide +kernel) (by decide)]
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
      rw [(base0 hA (by decide +kernel)).2.1]
    have w0 := usize_leaf (off := 0) (v := .var 24) hm hb1 (by decide) (by decide +kernel)
    have w8 := usize_leaf (off := 8) (v := .var 25) hm hb1 (by decide) (by decide +kernel)
    have w16 := usize_leaf (off := 16) (v := .lit 0) hm hb1 (by decide) (by decide +kernel)
    change UsizeAt _ _ (g 24).toNat at w0
    change UsizeAt _ _ (BitVec.ofNat 64 0).toNat at w16
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h24] at w0
    rw [show (BitVec.ofNat 64 0).toNat = capOf rows.length w by rw [hcap0]; rfl] at w16
    refine .done _ (.inl (.inl ⟨e1, e2, post_of hpre (p := g 25) e3 ((df_leaf hm).trans hdf)
      (exit_frame hpre hS hA (by decide +kernel) (by decide +kernel) e4) ?_ hlt w0 w8 w16⟩))
    rw [hcap0] at hv' ⊢
    exact hv'
  · -- `w = 0`: not reached
    exact absurd ((zero_test 2 hc.1).mp rfl) (by show ¬(g 2).toNat = 0; omega)
  · -- the chunks' loop, no chunk done
    have hn : rows.length ≠ 0 := fun h => by
      have := (zero_test 3 hc.2.1).mpr (by show (g 3).toNat = 0; omega)
      cases this
    refine .done _ (.inr ⟨_, hA.next (B := oh) hm hpc (σ := σV) (p := 5) (lim := [(0, 0, 176)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, h24, hlt, chal_load hpre hS hA (by decide +kernel) (by decide +kernel) 0,
        chal_load hpre hS hA (by decide +kernel) (by decide +kernel) 1,
        chal_load hpre hS hA (by decide +kernel) (by decide +kernel) 2, 0, by omega,
        by show (g 3).toNat = _; omega, by show g 4 = _; rw [h4]; simp,
        by show (BitVec.ofNat 64 0).toNat = _; simp, ?_⟩⟩)
    rw [Nat.mul_zero]
    exact hv.frame (hm.sameOutside_within hA.wf (lim := [(0, 0, 176)]) (by decide +kernel)) (hk hm)
      fun a ha => wr_of_lim hpre hS hA (by decide +kernel) (by decide +kernel) ha

end

end

end ProverAsm.Whir.X64.FoldRows
