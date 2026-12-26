module

public import ProverAsm.Commit.X64.Merkle.Gen
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import ProverAsm.Commit.X64.Merkle.Gen
public meta import ProverAsm.Commit.X64.Merkle.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `MerkleBuilder::new` from its entry

The entry's walk: the asserts on `num_leaves` (a power of two, `panic_fmt` at 280; the capacity,
`capacity_overflow` at 30), the branch to the dangling buffer the run never takes (45: the nodes' bytes are
not zero), and `malloc` of the nodes, to `cA`.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleBuilderNew

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wE := run code (jumpTable code) cuts entry.i entry.S

public section

theorem bytesZ_eval [Kraken.Labels] {env : Env} (h : bytesZ.eval env = true) : (bytesS.eval env).toNat = 0 := by
  simp only [bytesZ, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  simpa using this

variable [Host] {k : Nat} {rt : Runtime} {S Srt lanes : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

/-- The ghosts of `cA` from the entry: the cut, the nodes' length and bytes. -/
@[expose] def σA : List (Nat × Sym) := [(22, cutS), (23, lenS), (24, bytesS)]

/-- **From the entry**: a stop entry, or `cA`. -/
theorem step0 (hp : Placed code k) (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S)
    (hmal : MallocSpec rt Srt) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) entry (fact rt σ0 m0 nl rw dw lw 0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Next k rt S Srt lanes σ0 m0 nl rw dw lw 0 g st.data) st := by
  obtain ⟨hnl, -⟩ := NewPre.args hpre
  have hN : (entry.envAt k g st.data).vars 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hgot := gotG_of hA rfl rfl
  refine At2.walk hp hA wE ⟨trivial, trivial, rfl, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨hm, -, hpc⟩
    exact (stop_leaf hp hA hm (by decide +kernel) rfl hpc wS280 (by simp [stopEntries])).mono fun _ h => .inl (.inr h)
  · rintro st' ⟨hm, hc, hpc⟩
    obtain ⟨kk, -, -, -, hbytes, hpos, -⟩ := condsEA hN hc.2.1 hc.2.2.1
    have := bytesZ_eval hc.1
    omega
  · rintro st1 ⟨hm, hc, hpc⟩
    obtain ⟨kk, hpow, h62, hlen, hbytes, hpos, hlt⟩ := condsEA hN hc.2.1 hc.2.2.1
    rw [hnl] at hpow hlen hbytes hpos hlt
    have hbase : g 17 = rspOf m0 - BitVec.ofNat 64 608 := hA.fixed.base_eq
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 608 := by
      rw [rspOf, hm.regs .rsp (.ptr 0 0) (by decide +kernel)]
      show (entry.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (b := g 17) (n := 616) rfl, hbase]
      exact BitVec.add_zero _
    have hk : KeptOff σ0.own m0.dmem st1.data.dmem := hA.kept.off.trans_kept (hm.kept_ro hA.wf)
    have hreg := regs_rs0 hpre hS hA.fixed hgot (c := entry) rfl σ0
    have hrtf1 : RtF rt σ0 m0 σ0 st1.data.dmem :=
      rtf_walk hA.p.1 hA.wf hm (lim := [(0, 0, 608)]) (by decide +kernel)
        (fun q hq b sz hb => by
          simp only [List.mem_singleton] at hq
          subst hq
          have : (some (g 17, 616) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          rw [← this.2]
          decide) hreg (notGot_frame hpre (by omega) hA.fixed (.inl rfl))
    have hdf1 : st1.data.df = false := hm.df.trans hA.p.2
    have hrdi : st1.data.regs.get64 .rdi = bytesS.eval (entry.envAt k g st.data) := hm.regs .rdi bytesS (by decide +kernel)
    have hspec : Spec (Kraken.Labels.label! "malloc") _ _ := hmal σ0
    have hn0 : 0 < (reg st1.data .rdi).toNat := by
      rw [show reg st1.data .rdi = _ from hrdi, hbytes]; omega
    have hPc := (⟨rtPre_call hpre hS hrsp hk hrtf1, hn0, hdf1⟩ :
      RtPre rt Srt σ0 st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧ st1.data.df = false)
    have hcall := At2.call (B := cA) (σ := σA) (res := [(.rax, 25)]) (resM := []) (p := 6)
      (lim := [(0, 0, 608)]) (clim := []) (cp := []) (H' := Hp Srt σ0 m0) (P' := fact rt σ0 m0 nl rw dw lw 1)
      (Rc := fun a => σ0.own a ∨ scratch st1.data Srt a ∨ (fun _ ↦ False) a ∨ (st1.data.dmem.get? a).isNone)
      hA hm hpc hspec hPc rfl (by decide +kernel)
    refine Eventually.mono (hcall ?_) fun st2 h => .inr ⟨1, _, h, ?_⟩
    · rintro st2 ⟨⟨σ', hal⟩, hdf2⟩
      have hn : (reg st1.data .rdi).toNat = 32 * lenOf nl := by
        rw [show reg st1.data .rdi = _ from hrdi, hbytes]
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
      · exact callEff_rt hpre hS hal.1 hk hrtf1 hrsp
          (fun r b n hr i hi => (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi)) hreg
      · intro c hc; cases hc
      · exact fresh2_none (by decide)
      · intro q hq; cases hq
      · intro q hq; cases hq
      · intro a h
        rcases h with h | h
        · exact .inl (covered_all (gC_gok _ _ _ _ _) (by decide +kernel) h)
        · exact .inr (.inl h)
      have hcm : ∀ σ'', RtF rt σ0 m0 σ'' st2.data.dmem →
          Cm rt σ0 m0 nl σ'' (gC σA [(.rax, 25)] [] (entry.envAt k g st.data) st2.data) st2.data :=
        fun σ'' hf => ⟨hf, hdf2, ⟨kk, hpow, h62⟩,
          by show (cutS.eval _).toNat = _; rw [cutS_eval hN, hnl],
          by show (lenS.eval _).toNat = _; rw [hlen]⟩
      rcases hal.2 with ⟨h0, hlive⟩ | ⟨hne, hH, halign, hlive⟩
      · exact ⟨σ', hcm σ' (rtF_post hrtf1 hk hal.1 hal.2.2 (fun _ h => h.elim) (keeps_eq hlive) (new_eq hlive)), .inl h0⟩
      · rw [hn] at hH halign hlive
        have hblk := blk_alloc hrtf1 hk hH (by omega) hlive
        exact ⟨σ', hcm σ' (rtF_post hrtf1 hk hal.1 hal.2.2 (fun _ h => h.elim) (keeps_cons hlive) (new_cons hlive hblk)),
          .inr ⟨hne, halign 4 (by decide) (by omega), hblk⟩⟩
    · have := W_big
      simp only [μ, phase]
      simp
      omega
  · rintro st' ⟨hm, -, hpc⟩
    exact (stop_leaf hp hA hm (by decide +kernel) rfl hpc wS30 (by simp [stopEntries])).mono fun _ h => .inl (.inr h)

end

end ProverAsm.Commit.X64.Merkle
