module

public import ProverAsm.Commit.X64.Merkle.CCall
public meta import ProverAsm.Commit.X64.Merkle.CCall
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `MerkleBuilder::new` from `cL`

The head of the levels' loop, level `j` below the top: `calloc` of level `j`'s counters, to `cC2`. The
branch to a level of no nodes (167) the run never takes: level `j` has `2^(k - j)` nodes.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleBuilderNew

set_option maxRecDepth 100000

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wL := run code (jumpTable code) cuts cL.i cL.S

@[expose] public section

/-- The ghosts of `cC2` from `cL`: level `j`'s units and their bytes. -/
def σLC : List (Nat × Sym) := [(44, unitsS (shrN (.var 40))), (45, bytesU (shrN (.var 40)))]

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Srt lanes : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

omit [Host] in
/-- Level `j`'s nodes, `j` at most the top level: at least one. -/
theorem nodes_pos {kk j : Nat} (h : j ≤ kk) : 1 ≤ 2 ^ kk >>> j := by
  rw [pow_shr h]
  exact Nat.one_le_two_pow

/-- **From `cL`**: `cC2`. -/
theorem stepL (hp : Placed code k) (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S)
    (hcal : CallocSpecDf rt Srt) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) cL (fact rt σ0 m0 nl rw dw lw 5) g st) :
    Eventually (step1 Host.exe) (Next k rt S Srt lanes σ0 m0 nl rw dw lw 5 g st.data) st := by
  obtain ⟨σr, hbase, hbox, h41, h40, h42, hsl⟩ := hA.p
  have h0 : (cL.envAt k g st.data).regions[0]? = some (g 17, 616) := region0_of rfl
  have hb : g 17 = rspOf m0 - BitVec.ofNat 64 608 := hA.fixed.base_eq
  have hgot := gotG_of hA rfl rfl
  obtain ⟨kk, hnl, h62⟩ := hbase.cm.pow
  have hkk : kOf nl = kk := by rw [hnl]; exact kOf_pow
  have h4 : ((cL.envAt k g st.data).vars 4).toNat = nl :=
    (congrArg BitVec.toNat (hA.fixed.regs .rsi)).trans (NewPre.args hpre).1
  have hj : (g 40).toNat < kk := hkk ▸ h40
  have hY : ((shrN (.var 40)).eval (cL.envAt k g st.data)).toNat = nl >>> (g 40).toNat := by
    rw [toNat_shrN (by show (g 40).toNat < 64; omega), h4]
    rfl
  have hpos : 1 ≤ nl >>> (g 40).toNat := by rw [hnl]; exact nodes_pos (by omega)
  have hreg := regs_rsL hpre hS hA.fixed hgot (c := cL) rfl hbox (j := (g 40).toNat) (by omega) h42
  refine At2.walk hp hA wL ⟨trivial, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
  · -- a level of no nodes
    rintro st' ⟨-, hc, -⟩
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (shrN (.var 40)) (shrN (.var 40))) (.lit 0)).eval
        (cL.envAt k g st.data) = true := hc.1
    rw [andSelf_eval, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [hY] at this
    simp at this
    omega
  · -- `calloc` of level `j`'s counters
    rintro st1 ⟨hm, -, hpc⟩
    have hrtf1 : RtF rt σ0 m0 σr st1.data.dmem :=
      rtf_walk hbase.cm.rtf hA.wf hm (lim := [(0, 0, 608)]) (by decide +kernel)
        (fun q hq b sz hbq => by
          simp only [List.mem_singleton] at hq
          subst hq
          rw [h0] at hbq
          simp only [Option.some.injEq, Prod.mk.injEq] at hbq
          rw [← hbq.2]
          decide) hreg
    have hu : ((bytesU (shrN (.var 40))).eval (cL.envAt k g st.data)).toNat = 8 * unitsOf nl (g 40).toNat := by
      rw [toNat_bytesU, hY]
      rfl
    have hu0 := units_pos hpos
    have hsl1 := Slots.walk hpre hS hm hA.wf h0 hb (by decide +kernel) hbox.blk (by omega) rfl hsl
    refine (calloc_call hpre hS hcal (B := cC2) hA h0 hreg hbox hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hu (by omega) hrtf1 (hm.df.trans hbase.cm.df) (lh_walk hm h0 (by decide +kernel) hbase.lh)
      (by omega) hsl1 (σ := σLC) (p := 7) (lim := [(0, 0, 608)]) (by decide +kernel) (by decide +kernel)
      (P' := fact rt σ0 m0 nl rw dw lw 6) fun st2 σ' hrtf2 hkeep hdf2 hlh2 hsl2 hcal2 => ?_).mono
        fun st2 h => .inr ⟨6, _, h, ?_⟩
    · refine ⟨fresh2_none (by decide), fun q hq => ?_, fun q hq => (by cases hq), ?_⟩
      · simp only [cC2, List.mem_singleton] at hq
        subst hq
        have hal := hA.m.aliases (.var 46) 6 8 rfl
        have h6L : (cL.envAt k g st.data).regions[6]? = some (g 42, 16) := by
          show (cL.regions _)[6]? = _
          rw [Cut.regions_get]
          rfl
        have h6 : (cC2.envAt k (gC σLC [(.rax, 43)] [] (cL.envAt k g st.data) st2.data) st2.data).regions[6]? =
            some (g 42, 16) := by
          show (cC2.regions _)[6]? = _
          rw [Cut.regions_get]
          rfl
        rw [Env.base_eq h6L] at hal
        rw [Env.base_eq h6]
        exact hal
      · refine ⟨σ', ⟨⟨hrtf2, hdf2, ⟨kk, hnl, h62⟩, hbase.cm.cut, hbase.cm.len⟩,
          ⟨hbase.nodes.ne, hbase.nodes.al, hbase.nodes.blk.keep hkeep⟩, hbase.args, hlh2⟩,
          ⟨hbox.ne, hbox.blk.keep hkeep⟩, h41, h40, h42, hsl2, ⟨?_, hu⟩, hcal2⟩
        show ((unitsS (shrN (.var 40))).eval (cL.envAt k g st.data)).toNat = unitsOf nl (g 40).toNat
        rw [toNat_unitsS, hY]
        rfl
    · have := W_big
      simp only [μ, phase]
      simp
      have e : gC σLC [(.rax, 43)] [] (cL.envAt k g st.data) st2.data 40 = g 40 := rfl
      rw [e]
      omega

end

end ProverAsm.Commit.X64.Merkle
