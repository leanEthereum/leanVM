module

public import ProverAsm.Commit.X64.Merkle.CCall
public meta import ProverAsm.Commit.X64.Merkle.CCall
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `MerkleBuilder::new` from `cB`

After `malloc` of the counters' outer box: its failure (`handle_error`, 293); with levels below the top,
the levels' loop at level `0` (`cL`); else (one leaf, the top level `0`) `calloc` of the top level's counters
(`cC1`). The branch to a level of no nodes (197) the run never takes: the top level has one node.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleBuilderNew

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wB := run code (jumpTable code) cuts cB.i cB.S

@[expose] public section

/-- The ghosts of `cL` from `cB`: level `0` below the top, its slot the box's first 16 bytes. -/
def σBL : List (Nat × Sym) := [(40, .lit 0), (41, topS), (42, .var 30), (46, .bin .add .W64 (.lit 8) (.var 30))]

/-- The ghosts of `cC1` from `cB`: the top level `0`, its slot, its units and their bytes. -/
def σBC : List (Nat × Sym) :=
  [(40, .lit 0), (41, topS), (42, .var 30), (44, unitsS (shrN topS)), (45, bytesU (shrN topS))]

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Srt lanes : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

/-- **From `cB`**: a stop entry, `cL` or `cC1`. -/
theorem stepB (hp : Placed code k) (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S)
    (hcal : CallocSpec rt Srt) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) cB (fact rt σ0 m0 nl rw dw lw 4) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Next k rt S Srt lanes σ0 m0 nl rw dw lw 4 g st.data) st := by
  obtain ⟨σr, hbase, hmf, hbox0⟩ := hA.p
  have h0 : (cB.envAt k g st.data).regions[0]? = some (g 17, 616) := region0_of rfl
  have hb : g 17 = rspOf m0 - BitVec.ofNat 64 608 := hA.fixed.base_eq
  have hgot := gotG_of hA rfl rfl
  obtain ⟨kk, hnl, h62⟩ := hbase.cm.pow
  have hkk : kOf nl = kk := by rw [hnl]; exact kOf_pow
  have h4 : ((cB.envAt k g st.data).vars 4).toNat = nl :=
    (congrArg BitVec.toNat (hA.fixed.regs .rsi)).trans (NewPre.args hpre).1
  have h31 : ((Sym.var 31).eval (cB.envAt k g st.data)).toNat = 63 - kk := by rw [← hkk]; exact hmf.1
  have htop : (topS.eval (cB.envAt k g st.data)).toNat = kk := toNat_topS (by omega) h31
  have hY : ((shrN topS).eval (cB.envAt k g st.data)).toNat = 1 := by
    rw [toNat_shrN (by rw [htop]; omega), htop, h4, hnl, pow_shr (Nat.le_refl _), Nat.sub_self, Nat.pow_zero]
  have hz63 : (SBool.cmp .eq .W32 (.var 31) (.lit 63)).eval (cB.envAt k g st.data) = true ↔ kk = 0 := by
    rw [eq32_iff, h31, show ((Sym.lit 63).eval (cB.envAt k g st.data)).toNat = 63 from rfl]
    constructor <;> intro h <;> omega
  have hboxc : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 30) (.var 30)) (.lit 0)).eval
      (cB.envAt k g st.data) = false → Box σ0 m0 nl σr g := fun h => hbox0.resolve_left fun h30 => by
    have e : (Sym.var 30).eval (cB.envAt k g st.data) = 0 := h30
    rw [andSelf_eval, e] at h
    exact absurd h (by decide)
  have hreg := regs_rs0 hpre hS hA.fixed hgot (c := cB) rfl σr
  have hrtfW : ∀ {S1 : SState} {d1 : MachineData}, Match (cB.envAt k g st.data) S1 d1 →
      writesWithin S1 [(0, 0, 608)] = true → RtF rt σ0 m0 σr d1.dmem := fun hm hlim =>
    rtf_walk hbase.cm.rtf hA.wf hm hlim (fun q hq b sz hbq => by
      simp only [List.mem_singleton] at hq
      subst hq
      rw [h0] at hbq
      simp only [Option.some.injEq, Prod.mk.injEq] at hbq
      rw [← hbq.2]
      decide) hreg (notGot_frame hpre (by omega) hA.fixed (.inl rfl))
  refine At2.walk hp hA wB ⟨trivial, trivial, trivial, rfl, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨hm, -, hpc⟩
    exact (stop_leaf hp hA hm (by decide +kernel) rfl hpc wS293 (by simp [stopEntries])).mono fun _ h => .inl (.inr h)
  · -- levels below the top: `cL` at level `0`
    rintro st' ⟨hm, hc, hpc⟩
    have hbx := hboxc hc.2.1
    have hkpos : kk ≠ 0 := fun h => by
      have hc1 : (SBool.not (.cmp .eq .W32 (.var 31) (.lit 63))).eval (cB.envAt k g st.data) = true := hc.1
      rw [not_eval, hz63.mpr h] at hc1
      exact absurd hc1 (by decide)
    have hrtf' := hrtfW hm (by decide +kernel)
    have hfix' : Fixed m0 608 (gOf σBL (cB.envAt k g st.data)) :=
      hA.fixed.of_low fun j hj => by simp only [gOf, fixed_sv (σ := σBL) (by decide) hj]; rfl
    have h42 : gOf σBL (cB.envAt k g st.data) 42 =
        gOf σBL (cB.envAt k g st.data) 30 + BitVec.ofNat 64 (16 * 0) := by
      show g 30 = g 30 + BitVec.ofNat 64 (16 * 0)
      simp
    have hbx' : Box σ0 m0 nl σr (gOf σBL (cB.envAt k g st.data)) := ⟨hbx.ne, hbx.blk, hbx.nodes⟩
    refine .done _ (.inr ⟨5, _, hA.next (B := cL) (σ := σBL) (p := 6) (lim := [(0, 0, 608)])
      (H' := Hp Srt σ0 m0) hm hpc (by decide +kernel)
      (slot_fresh hpre hS hfix' hgot rfl rfl hrtf' hbx' (j := 0) (by omega) h42) ?_ ?_ ?_ ?_, ?_⟩)
    · intro q hq
      simp only [cL, List.mem_singleton] at hq
      subst hq
      have h6 : (cL.envAt k (gOf σBL (cB.envAt k g st.data)) st'.data).regions[6]? =
          some (gOf σBL (cB.envAt k g st.data) 42, 16) := by
        show (cL.regions _)[6]? = _
        rw [Cut.regions_get]
        rfl
      rw [Env.base_eq h6]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 30) = g 30 + BitVec.ofInt 64 (8 : Nat)
      rw [ofInt_lit]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · intro q hq
      cases hq
    · intro a h
      rcases h with h | h
      · exact .inl (covered_all (σ := σBL) (ex := []) (fun _ _ => rfl) (by decide +kernel) h)
      · exact .inr h
    · refine ⟨σr, ⟨⟨hrtf', hm.df.trans hbase.cm.df, ⟨kk, hnl, h62⟩, hbase.cm.cut, hbase.cm.len⟩,
        ⟨hbase.nodes.ne, hbase.nodes.al, hbase.nodes.blk⟩,
        hbase.args, lh_walk hm h0 (by decide +kernel) hbase.lh⟩, hbx', ?_, ?_, h42,
        ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩, hmf⟩
      · show (topS.eval _).toNat = kOf nl
        rw [htop, hkk]
      · show ((Sym.lit 0).eval (cB.envAt k g st.data)).toNat < kOf nl
        rw [hkk]
        show 0 < kk
        omega
    · have := W_big
      have := (gOf σBL (cB.envAt k g st.data) 40).isLt
      simp only [μ, phase]
      simp
      omega
  · -- a level of no nodes
    rintro st' ⟨-, hc, -⟩
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (shrN topS) (shrN topS)) (.lit 0)).eval
        (cB.envAt k g st.data) = true := hc.1
    rw [andSelf_eval, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [hY] at this
    exact absurd this (by decide)
  · -- the top level `0`: `calloc` of its counters
    rintro st1 ⟨hm, hc, hpc⟩
    have hbx := hboxc hc.2.2.1
    have hk0 : kk = 0 := by
      have hc1 : (SBool.not (.cmp .eq .W32 (.var 31) (.lit 63))).eval (cB.envAt k g st.data) = false := hc.2.1
      rw [not_eval] at hc1
      exact hz63.mp (by simpa using hc1)
    have hj0 : kOf nl = 0 := hkk.trans hk0
    have hn1 : nl = 1 := by rw [hnl, hk0]; rfl
    have hrtf1 := hrtfW hm (by decide +kernel)
    have hu : ((bytesU (shrN topS)).eval (cB.envAt k g st.data)).toNat = 8 * unitsOf nl 0 := by
      rw [toNat_bytesU, hY, hn1]
      rfl
    have hu0 : 0 < unitsOf nl 0 := units_pos (by rw [hn1]; decide)
    refine (calloc_call hpre hS hcal (B := cC1) hA h0 hreg hbx hbase.cm.pow hbase.nodes.blk hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hu (by omega) hrtf1 (hm.df.trans hbase.cm.df) (lh_walk hm h0 (by decide +kernel) hbase.lh)
      (j := 0) (by omega) ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩ (σ := σBC) (p := 6) (lim := [(0, 0, 608)]) (by decide +kernel) (fun _ => cover_of (by decide +kernel))
      (P' := fact rt σ0 m0 nl rw dw lw 7) fun st2 σ' hrtf2 hkeep hdf2 hlh2 _ hcal2 => ?_).mono
        fun st2 h => .inr ⟨7, _, h, ?_⟩
    · have hfix' : Fixed m0 608 (gC σBC [(.rax, 43)] [] (cB.envAt k g st.data) st2.data) :=
        hA.fixed.of_low fun j hj => by
          have h43 : ((43 : Nat) == j) = false := by simp; omega
          simp only [gC, List.find?, h43, fixed_sv (σ := σBC) (by decide) hj]
          rfl
      have hbox' : Box σ0 m0 nl σ' (gC σBC [(.rax, 43)] [] (cB.envAt k g st.data) st2.data) :=
        ⟨hbx.ne, hbx.blk.keep hkeep, hbx.nodes⟩
      have h42 : gC σBC [(.rax, 43)] [] (cB.envAt k g st.data) st2.data 42 =
          gC σBC [(.rax, 43)] [] (cB.envAt k g st.data) st2.data 30 + BitVec.ofNat 64 (16 * 0) := by
        show g 30 = g 30 + BitVec.ofNat 64 (16 * 0)
        simp
      refine ⟨slot_fresh hpre hS hfix' hgot rfl rfl hrtf2 hbox' (j := 0) (by omega) h42, fun q hq => ?_,
        fun q hq => ?_, ?_⟩
      · simp only [cC1, List.mem_singleton] at hq
        subst hq
        have h6 : (cC1.envAt k (gC σBC [(.rax, 43)] [] (cB.envAt k g st.data) st2.data) st2.data).regions[6]? =
            some (gC σBC [(.rax, 43)] [] (cB.envAt k g st.data) st2.data 42, 16) := by
          show (cC1.regions _)[6]? = _
          rw [Cut.regions_get]
          rfl
        rw [Env.base_eq h6]
        show BinOp.apply .add .W64 (g 30) (BinOp.apply .shl .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 4)) =
          g 30 + BitVec.ofInt 64 (0 : Nat)
        rw [ofInt_lit]
        simp [BinOp.apply]
      · simp only [cC1, List.mem_singleton] at hq
        subst hq
        exact align40 hpre (by omega) (region0_of rfl) hb
      · refine ⟨σ', ⟨⟨hrtf2, hdf2, ⟨kk, hnl, h62⟩, hbase.cm.cut, hbase.cm.len⟩,
          ⟨hbase.nodes.ne, hbase.nodes.al, hbase.nodes.blk.keep hkeep⟩, hbase.args, hlh2⟩, hbox', ?_, ?_,
          ⟨fun _ => 0, fun i hi => ?_, fun i hi => ?_⟩, ⟨?_, ?_⟩, ?_, hmf⟩
        · show ((Sym.lit 0).eval (cB.envAt k g st.data)).toNat = kOf nl
          rw [hj0]
          rfl
        · show _ = _ + BitVec.ofNat 64 (16 * ((Sym.lit 0).eval (cB.envAt k g st.data)).toNat)
          exact h42
        · rw [hj0] at hi
          omega
        · rw [hj0] at hi
          omega
        · show ((unitsS (shrN topS)).eval (cB.envAt k g st.data)).toNat = unitsOf nl (kOf nl)
          rw [toNat_unitsS, hY, hj0, hn1]
          rfl
        · show ((bytesU (shrN topS)).eval (cB.envAt k g st.data)).toNat = 8 * unitsOf nl (kOf nl)
          rw [hu, hj0]
        · unfold Cal
          rw [show unitsOf nl (kOf nl) = unitsOf nl 0 by rw [hj0]]
          exact hcal2.imp_right fun ⟨a, b, c, d, _⟩ => ⟨a, b, c, d, fun i hi => absurd hi (by omega)⟩
    · have := W_big
      simp only [μ, phase]
      simp
      omega

end

end ProverAsm.Commit.X64.Merkle
