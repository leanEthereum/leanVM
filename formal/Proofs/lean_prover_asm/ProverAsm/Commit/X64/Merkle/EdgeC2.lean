module

public import ProverAsm.Commit.X64.Merkle.CCall
public meta import ProverAsm.Commit.X64.Merkle.CCall
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `MerkleBuilder::new` from `cC2`

After `calloc` of level `j`'s counters: its failure (`handle_error`, 195); else level `j`'s slot of the box
written, then the next level below the top (`cL`), or `calloc` of the top level's counters (`cC1`). The
branch to a top level of no nodes (197) the run never takes.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleBuilderNew

set_option maxRecDepth 100000

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wC2 := run code (jumpTable code) cuts cC2.i cC2.S

@[expose] public section

/-- The next level, `j + 1`. -/
def nextS : Sym := .bin .add .W64 (.var 40) (.lit 1)

/-- The ghosts of `cL` from `cC2`: the next level, its slot, `8` past it. -/
def σCL : List (Nat × Sym) := [(40, nextS), (42, .ptr 6 16), (46, .bin .add .W64 (.lit 16) (.var 46))]

/-- The ghosts of `cC1` from `cC2`: the top level, its slot, its units and their bytes. -/
def σCC : List (Nat × Sym) :=
  [(40, nextS), (42, .ptr 6 16), (44, unitsS (shrN (.var 41))), (45, bytesU (shrN (.var 41)))]

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Srt lanes : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

/-- **From `cC2`**: a stop entry, `cL` or `cC1`. -/
theorem stepC2 (hp : Placed code k) (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S)
    (hcal : CallocSpecDf rt Srt) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) cC2 (fact rt σ0 m0 nl rw dw lw 6) g st) :
    Eventually (step1 Host.exe) (Next k rt S Srt lanes σ0 m0 nl rw dw lw 6 g st.data) st := by
  obtain ⟨σr, hbase, hbox, h41, h40, h42, hsl, hun, hcal0⟩ := hA.p
  have h0 : (cC2.envAt k g st.data).regions[0]? = some (g 17, 616) := region0_of rfl
  have h6 : (cC2.envAt k g st.data).regions[6]? = some (g 30 + BitVec.ofNat 64 (16 * (g 40).toNat), 16) := by
    rw [← h42]
    show (cC2.regions _)[6]? = _
    rw [Cut.regions_get]
    rfl
  have hb : g 17 = rspOf m0 - BitVec.ofNat 64 608 := hA.fixed.base_eq
  have hgot := gotG_of hA rfl rfl
  obtain ⟨kk, hnl, h62⟩ := hbase.cm.pow
  have hkk : kOf nl = kk := by rw [hnl]; exact kOf_pow
  have h4 : ((cC2.envAt k g st.data).vars 4).toNat = nl :=
    (congrArg BitVec.toNat (hA.fixed.regs .rsi)).trans (NewPre.args hpre).1
  have hj : (g 40).toNat < kk := hkk ▸ h40
  have h41' : (g 41).toNat = kk := hkk ▸ h41
  have hnext : (nextS.eval (cC2.envAt k g st.data)).toNat = (g 40).toNat + 1 := by
    show (ext .W64 (low .W64 (g 40) + low .W64 (BitVec.ofNat 64 1))).toNat = _
    rw [low_W64, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have htop : (SBool.cmp .eq .W32 (.var 41) nextS).eval (cC2.envAt k g st.data) = true ↔
      kk = (g 40).toNat + 1 := by
    rw [eq32_iff, hnext]
    show (g 41).toNat % 2 ^ 32 = _ ↔ _
    rw [h41']
    constructor <;> intro h <;> omega
  have hYk : ((shrN (.var 41)).eval (cC2.envAt k g st.data)).toNat = 1 := by
    rw [toNat_shrN (by show (g 41).toNat < 64; omega), h4]
    show nl >>> (g 41).toNat = 1
    rw [h41', hnl, pow_shr (Nat.le_refl _), Nat.sub_self, Nat.pow_zero]
  have h43 : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.var 43) (.var 43)) (.lit 0))).eval
      (cC2.envAt k g st.data) = true → g 43 ≠ 0 := fun h => by
    rw [not_eval, andSelf_eval] at h
    have h' : ¬(Sym.var 43).eval (cC2.envAt k g st.data) = 0 := by simpa using h
    exact h'
  have hreg := regs_rsL hpre hS hA.fixed hgot (c := cC2) rfl hbox (j := (g 40).toNat) (by omega) h42
  have hfitL : ∀ q ∈ limL, ∀ (b : BitVec 64) (sz : Nat), (cC2.envAt k g st.data).regions[q.1]? = some (b, sz) →
      q.2.2 ≤ sz := fun q hq b sz hbq => by
    simp only [limL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [h0] at hbq
      simp only [Option.some.injEq, Prod.mk.injEq] at hbq
      rw [← hbq.2]
      decide
    · rw [h6] at hbq
      simp only [Option.some.injEq, Prod.mk.injEq] at hbq
      rw [← hbq.2]
  -- level `j`'s slot written: the slots up to `j + 1`
  have hstep : ∀ {S1 : SState} {d1 : MachineData}, Match (cC2.envAt k g st.data) S1 d1 →
      writesWithin S1 limL = true → wordOk S1 6 0 (.var 43) = true → wordOk S1 6 8 (.var 44) = true →
      g 43 ≠ 0 → Slots σ0 m0 nl σr d1 (g 30) ((g 40).toNat + 1) := by
    intro S1 d1 hm hlim hw0 hw8 hne
    obtain ⟨hblk, hz, hap⟩ := hcal0.resolve_left hne
    have hw := hblk.noWrap
    have hwb := hbox.blk.noWrap
    unfold NoWrap at hw hwb
    unfold Apart at hap
    have hb6 : (g 30 + BitVec.ofNat 64 (16 * (g 40).toNat)).toNat = (g 30).toNat + 16 * (g 40).toNat :=
      toNat_add_ofNat _ _ (by omega)
    refine (Slots.walkL hpre hS hm hA.wf h0 hb (by exact hlim) h6 hbox.blk (by omega) rfl hsl).snoc
      ⟨?_, ?_, hblk, fun t ht => ?_, by unfold Apart; omega⟩
    · have := usize_write hm h6 (by decide) hw0 (n := (g 43).toNat) rfl
      rwa [BitVec.add_zero] at this
    · have := usize_write hm h6 (by decide) hw8 (n := unitsOf nl (g 40).toNat) hun.1
      rwa [addr_add] at this
    · rw [List.length_replicate] at ht
      rw [hm.sameOutside_within hA.wf hlim _ (notInLimL hpre hS hA.wf h0 hb h6 hblk ht (by
        rw [hb6, toNat_add_ofNat _ _ (by omega)]
        omega))]
      exact hz t (by simpa using ht)
  refine At2.walk hp hA wC2 ⟨trivial, rfl, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- a top level of no nodes
    rintro st' ⟨-, hc, -⟩
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (shrN (.var 41)) (shrN (.var 41))) (.lit 0)).eval
        (cC2.envAt k g st.data) = true := hc.1
    rw [andSelf_eval, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [hYk] at this
    exact absurd this (by decide)
  · -- the top level next: `calloc` of its counters
    rintro st1 ⟨hm, hc, hpc⟩
    have hjk : kk = (g 40).toNat + 1 := htop.mp hc.2.1
    have hrtf1 : RtF rt σ0 m0 σr st1.data.dmem :=
      rtf_walk hbase.cm.rtf hA.wf hm (lim := limL) (by decide +kernel) hfitL hreg
    have hsl1 := hstep hm (by decide +kernel) (by decide +kernel) (by decide +kernel) (h43 hc.2.2.1)
    have hu : ((bytesU (shrN (.var 41))).eval (cC2.envAt k g st.data)).toNat = 8 * unitsOf nl kk := by
      rw [toNat_bytesU, hYk, hnl, unitsOf, pow_shr (Nat.le_refl _), Nat.sub_self, Nat.pow_zero]
    have hu0 : 0 < unitsOf nl kk := units_pos (by rw [hnl]; exact nodes_pos (Nat.le_refl _))
    refine (calloc_call hpre hS hcal (B := cC1) hA h0 hreg hbox hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hu (by omega) hrtf1 (hm.df.trans hbase.cm.df) (lh_walk hm h0 (by decide +kernel) hbase.lh)
      (by omega) hsl1 (σ := σCC) (p := 6) (lim := limL) (by decide +kernel)
      (fun _ a h => by exact coverL h0 (by exact region0_of rfl) (by decide) h6 hbox.blk (by omega) (by decide) h)
      (P' := fact rt σ0 m0 nl rw dw lw 7) fun st2 σ' hrtf2 hkeep hdf2 hlh2 hsl2 hcal2 => ?_).mono
        fun st2 h => .inr ⟨7, _, h, ?_⟩
    · have hfix' : Fixed m0 608 (gC σCC [(.rax, 43)] [] (cC2.envAt k g st.data) st2.data) :=
        hA.fixed.of_low fun j hj => by
          have h43 : ((43 : Nat) == j) = false := by simp; omega
          simp only [gC, List.find?, h43, fixed_sv (σ := σCC) (by decide) hj]
          rfl
      have hbox' : Box σ0 m0 nl σ' (gC σCC [(.rax, 43)] [] (cC2.envAt k g st.data) st2.data) :=
        ⟨hbox.ne, hbox.blk.keep hkeep⟩
      have h42' : gC σCC [(.rax, 43)] [] (cC2.envAt k g st.data) st2.data 42 =
          gC σCC [(.rax, 43)] [] (cC2.envAt k g st.data) st2.data 30 + BitVec.ofNat 64 (16 * kk) := by
        show (cC2.envAt k g st.data).base 6 + BitVec.ofInt 64 (16 : Nat) = g 30 + _
        rw [Env.base_eq h6, ofInt_lit, addr_add, hjk]
        congr 2
      have h40' : (gC σCC [(.rax, 43)] [] (cC2.envAt k g st.data) st2.data 40).toNat = kk := by
        rw [hjk]
        exact hnext
      refine ⟨slot_fresh hpre hS hfix' hgot rfl rfl hrtf2 hbox' (j := kk) (by omega) (hkk ▸ h42'),
        fun q hq => ?_, fun q hq => ?_, ?_⟩
      · simp only [cC1, List.mem_singleton] at hq
        subst hq
        have h6' : (cC1.envAt k (gC σCC [(.rax, 43)] [] (cC2.envAt k g st.data) st2.data) st2.data).regions[6]? =
            some (gC σCC [(.rax, 43)] [] (cC2.envAt k g st.data) st2.data 42, 16) := by
          show (cC1.regions _)[6]? = _
          rw [Cut.regions_get]
          rfl
        show slotS.eval _ = _ + BitVec.ofInt 64 0
        rw [Env.base_eq h6', h42', show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        show BinOp.apply .add .W64 (g 30) (BinOp.apply .shl .W64
          (gC σCC [(.rax, 43)] [] (cC2.envAt k g st.data) st2.data 40) (BitVec.ofNat 64 4)) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, h40', show shiftCount .W64 (BitVec.ofNat 64 4) = 4 by decide,
          Nat.shiftLeft_eq, BitVec.toNat_ofNat]
        simp only [Width.bits]
        omega
      · simp only [cC1, List.mem_singleton] at hq
        subst hq
        exact align40 hpre (by omega) (region0_of rfl) hb
      · refine ⟨σ', ⟨⟨hrtf2, hdf2, ⟨kk, hnl, h62⟩, hbase.cm.cut, hbase.cm.len⟩,
          ⟨hbase.nodes.ne, hbase.nodes.al, hbase.nodes.blk.keep hkeep⟩, hbase.args, hlh2⟩, hbox',
          by rw [h40', hkk], ?_, ?_, ⟨?_, ?_⟩, ?_⟩
        · show _ = _ + BitVec.ofNat 64 (16 * (gC σCC [(.rax, 43)] [] (cC2.envAt k g st.data) st2.data 40).toNat)
          rw [h40']
          exact h42'
        · rw [hkk, hjk]
          exact hsl2
        · show ((unitsS (shrN (.var 41))).eval (cC2.envAt k g st.data)).toNat = unitsOf nl (kOf nl)
          rw [toNat_unitsS, hYk, hkk, hnl, unitsOf, pow_shr (Nat.le_refl _), Nat.sub_self, Nat.pow_zero]
        · show ((bytesU (shrN (.var 41))).eval (cC2.envAt k g st.data)).toNat = 8 * unitsOf nl (kOf nl)
          rw [hu, hkk]
        · unfold Cal
          rw [show unitsOf nl (kOf nl) = unitsOf nl kk by rw [hkk]]
          exact hcal2
    · have := W_big
      simp only [μ, phase]
      simp
      omega
  · -- the next level below the top: `cL`
    rintro st1 ⟨hm, hc, hpc⟩
    have hjk : (g 40).toNat + 1 < kk := by
      have h1 : (SBool.cmp .eq .W32 (.var 41) nextS).eval (cC2.envAt k g st.data) = false := hc.1
      have : ¬kk = (g 40).toNat + 1 := fun h => by rw [htop.mpr h] at h1; exact absurd h1 (by decide)
      omega
    have hrtf1 : RtF rt σ0 m0 σr st1.data.dmem :=
      rtf_walk hbase.cm.rtf hA.wf hm (lim := limL) (by decide +kernel) hfitL hreg
    have hsl1 := hstep hm (by decide +kernel) (by decide +kernel) (by decide +kernel) (h43 hc.2.1)
    have hfix' : Fixed m0 608 (gOf σCL (cC2.envAt k g st.data)) :=
      hA.fixed.of_low fun j hj => by simp only [gOf, fixed_sv (σ := σCL) (by decide) hj]; rfl
    have hbox' : Box σ0 m0 nl σr (gOf σCL (cC2.envAt k g st.data)) := ⟨hbox.ne, hbox.blk⟩
    have h40' : (gOf σCL (cC2.envAt k g st.data) 40).toNat = (g 40).toNat + 1 := hnext
    have h42' : gOf σCL (cC2.envAt k g st.data) 42 =
        gOf σCL (cC2.envAt k g st.data) 30 + BitVec.ofNat 64 (16 * ((g 40).toNat + 1)) := by
      show (cC2.envAt k g st.data).base 6 + BitVec.ofInt 64 (16 : Nat) = g 30 + _
      rw [Env.base_eq h6, ofInt_lit, addr_add]
      congr 2
    refine .done _ (.inr ⟨5, _, hA.next (B := cL) (σ := σCL) (p := 6) (lim := limL) (H' := Hp Srt σ0 m0)
      hm hpc (by decide +kernel)
      (slot_fresh hpre hS hfix' hgot rfl rfl hrtf1 hbox' (j := (g 40).toNat + 1) (by omega) h42')
      (fun q hq => ?_) (fun q hq => by cases hq) (fun a h => ?_) ?_, ?_⟩)
    · simp only [cL, List.mem_singleton] at hq
      subst hq
      have h6' : (cL.envAt k (gOf σCL (cC2.envAt k g st.data)) st1.data).regions[6]? =
          some (gOf σCL (cC2.envAt k g st.data) 42, 16) := by
        show (cL.regions _)[6]? = _
        rw [Cut.regions_get]
        rfl
      have e : g 46 = (cC2.envAt k g st.data).base 6 + BitVec.ofInt 64 8 := hA.m.aliases (.var 46) 6 8 rfl
      rw [Env.base_eq h6']
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 46) =
        (cC2.envAt k g st.data).base 6 + BitVec.ofInt 64 16 + BitVec.ofInt 64 8
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [e, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl,
        BitVec.add_comm (BitVec.ofNat 64 16), addr_add, addr_add]
    · rcases h with h | h
      · exact coverL h0 (by exact region0_of rfl) (by decide) h6 hbox.blk (by omega) (by decide) h
      · exact .inr h
    · refine ⟨σr, ⟨⟨hrtf1, hm.df.trans hbase.cm.df, ⟨kk, hnl, h62⟩, hbase.cm.cut, hbase.cm.len⟩,
        ⟨hbase.nodes.ne, hbase.nodes.al, hbase.nodes.blk⟩, hbase.args, lh_walk hm h0 (by decide +kernel) hbase.lh⟩,
        hbox', h41, by rw [h40', hkk]; exact hjk, ?_, ?_⟩
      · show _ = _ + BitVec.ofNat 64 (16 * (gOf σCL (cC2.envAt k g st.data) 40).toNat)
        rw [h40']
        exact h42'
      · rw [h40']
        exact hsl1
    · have := W_big
      simp only [μ, phase]
      simp
      rw [h40']
      omega
  · rintro st' ⟨hm, -, hpc⟩
    exact (stop_leaf hp hA hm (by decide +kernel) rfl hpc wS195 (by decide)).mono fun _ h => .inl (.inr h)

end

end ProverAsm.Commit.X64.Merkle
